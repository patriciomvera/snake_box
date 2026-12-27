import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2401419 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 3309923) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 97318390292645) (lf 972894631594852500) (lf 69826572574767)) (node (node (lf 1728667) (lf 12080021511) (lf 1728667) (lf 1728667)) (lf 12148162708) (lf 121510733455517) (lf 8523849851)) (node (node (lf 120409073885339) (lf 13893009460) (lf 120409073885339) (lf 120409073885339)) (lf 12752126112) (lf 6913040483) (lf 9482770506747171700960)) (node (node (lf 15100813465) (lf 123159530176596) (lf 15100813465) (lf 15100813465)) (lf 14027432133) (lf 16175145189) (lf 3506485))) (node (node (node (lf 10268844169) (lf 3441003) (lf 10268844169) (lf 10268844169)) (lf 7449600047) (lf 136903762043093) (lf 62129856946257)) (node (node (lf 12147990677) (lf 100065759117336) (lf 12147990677) (lf 12147990677)) (lf 855784546461073558) (lf 1826911) (lf 16846250171)) (node (node (lf 121506572230797) (lf 123157516910646) (lf 121506572230797) (lf 121506572230797)) (lf 11953940561512599404548) (lf 13134568226422340206660) (lf 3178761)) (node (node (lf 12148121765) (lf 131956428636256) (lf 12148121765) (lf 12148121765)) (lf 1695943) (lf 15906726115) (lf 3195205))) (node (node (node (lf 385041) (lf 3391859) (lf 385041) (lf 385041)) (lf 1369155862660497452) (lf 16711884953) (lf 141303419347177)) (node (node (lf 14429659287) (lf 100066027552796) (lf 14429659287) (lf 14429659287)) (lf 1126004372998078634) (lf 122610245099679) (lf 2089087)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 15638143175) (lf 56631493189671) (lf 3195163)) (node (node (lf 11879637157) (lf 138555109113976) (lf 11879637157) (lf 11879637157)) (lf 132506252353681) (lf 68727060930605) (lf 3490125))) (node (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (lf 3691421747) (lf 68725987057755) (lf 1666398938913718322)) (node (node (lf 119307817394327) (lf 102266124582956) (lf 119307817394327) (lf 119307817394327)) (lf 12819325087) (lf 123710025212121) (lf 141304359002337)) (node (node (lf 53328528793625) (lf 14362992726) (lf 53328528793625) (lf 53328528793625)) (lf 1695949) (lf 62129454243941) (lf 3162407)) (node (lf 58827831877675) (lf 46734814781461) (lf 139104396091597) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (lf 792728653582860428) (lf 52232641470535) (lf 132507192090855)) (node (node (lf 46731190542357) (lf 1695751) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 123709890928797) (lf 8523833451)) (node (node (lf 981886983952629915) (lf 125356405981236) (lf 981886983952629915) (lf 981886983952629915)) (lf 140750240481440) (lf 6913024035) (lf 3227907)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 14832738501) (lf 16712081641) (lf 3506487))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 16711885015) (lf 62129722695761)) (node (node (lf 117108525703317) (lf 13892780056) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 69825498701911) (lf 208915598884972)) (node (node (lf 8117288054694580748428) (lf 136351656640566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125908377247941) (lf 13134568226422339960868) (lf 3211535)) (node (node (lf 125356406571173) (lf 126459138850916) (lf 125356406571173) (lf 125356406571173)) (lf 62128917192781) (lf 16846282987) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 6376087579) (lf 9445818464107210014928)) (node (node (lf 12282224791) (lf 13892812828) (lf 12282224791) (lf 12282224791)) (lf 9224227823600260169882) (lf 9371954918370892693662) (lf 1720444884831944766)) (node (node (lf 12819112095) (lf 1695811) (lf 12819112095) (lf 12819112095)) (lf 15638143185) (lf 13208364209916567142438) (lf 3326235)) (node (lf 15637815463) (lf 6107603027) (lf 59930162339885) (lf 3260753))) (node (node (node (lf 11879456905) (lf 3506557) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 53332555767885) (lf 1859795)) (node (node (lf 972865490711134344) (lf 117659287601196) (lf 972865490711134344) (lf 972865490711134344)) (lf 17114325175) (lf 123709890961617) (lf 17249067249)) (node (node (lf 53328528744465) (lf 15302516836) (lf 53328528744465) (lf 53328528744465)) (lf 1925327) (lf 1621361843598311524) (lf 3309867)) (node (lf 129205167038635) (lf 1531270608053633044) (lf 139104127590573) (lf 3539287)))) (node (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 1433647) (lf 1540282755446259734) (lf 140203907735727)) (node (node (lf 29139004465157) (lf 15301640199) (lf 29139004465157) (lf 29139004465157)) (lf 4228309031) (lf 121510330736797) (lf 8255135803)) (node (node (lf 18143888187405) (lf 138550545711156) (lf 18143888187405) (lf 18143888187405)) (lf 680003) (lf 15772475619) (lf 3326211)) (node (node (lf 29140078338083) (lf 125358687682646) (lf 29140078338083) (lf 29140078338083)) (lf 14832738445) (lf 1925227) (lf 3391803))) (node (node (node (lf 9887797112474236461060) (lf 3309935) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 136904298930389) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 8120606745) (lf 105784551419033653416149022) (lf 141304224768237)) (node (node (lf 990879889489035404) (lf 12482895930) (lf 990879889489035404) (lf 990879889489035404)) (lf 12027736546106338197510) (lf 1044961022799544484) (lf 3326223)) (node (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (lf 12396716465226540220432) (lf 62129722712165) (lf 3162443))) (node (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 14832853203) (lf 9445818464106941382832)) (node (node (lf 1253401) (lf 125354795368476) (lf 1253401) (lf 1253401)) (lf 69823216705591) (lf 53332690051105) (lf 141304358887615)) (node (node (lf 14966579355) (lf 15301640259) (lf 14966579355) (lf 14966579355)) (lf 1044953874094915720) (lf 131407143526567) (lf 3473693)) (node (lf 127554490237064) (lf 14698586323) (lf 132507057873125) (lf 3227987))) (node (node (node (lf 1237141) (lf 3408255) (lf 1237141) (lf 1237141)) (lf 12550856883) (lf 53332555702301) (lf 2039929)) (node (node (lf 50031738724379) (lf 131952938975276) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866551) (lf 141302345474209) (lf 17249050873)) (node (node (lf 10805829785) (lf 16107823216) (lf 10805829785) (lf 10805829785)) (lf 5436448837) (lf 15638257893) (lf 3522861)) (node (lf 1417261) (lf 119311307530437) (lf 9298240007368015970476) (lf 3277151)))) (node (node (node (node (lf 13745036271621) (lf 3539303) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 10182836931263069331460) (lf 16912449543) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 105015642841255) (lf 8265136760400524181660) (lf 16980598971)) (node (node (lf 88521223397525) (lf 12214460470) (lf 88521223397525) (lf 88521223397525)) (lf 46734412128261) (lf 57731139264549) (lf 3449251)) (node (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (lf 647239) (lf 7449960547) (lf 3309887))) (node (node (node (lf 94568470151309) (lf 3441009) (lf 94568470151309) (lf 94568470151309)) (lf 1450033) (lf 136903762026649) (lf 132507192107241)) (node (node (lf 10256777031044749778950) (lf 138548666662936) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 11585104751532957909018) (lf 140202833862871) (lf 140754468946156)) (node (node (lf 6375612447) (lf 123157785346106) (lf 6375612447) (lf 6375612447)) (lf 14564253893) (lf 61029942616163) (lf 3277079)) (node (node (lf 15503581351) (lf 139653412798566) (lf 15503581351) (lf 15503581351)) (lf 132506252353741) (lf 68726792478765) (lf 3293515))) (node (node (node (lf 5436088337) (lf 3539321) (lf 5436088337) (lf 5436088337)) (lf 1974449) (lf 14967070875) (lf 1007667)) (node (node (lf 2214797333) (lf 138548935098396) (lf 2214797333) (lf 2214797333)) (lf 69823216672799) (lf 12986944728738600452128) (lf 9445881521099197104318)) (node (node (lf 8191210140627843104918) (lf 16912449603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 745549) (lf 1044962122311188646) (lf 3359011)) (node (lf 32438747504683) (lf 1794259) (lf 139104127639725) (lf 3424597))) (node (node (node (lf 1269911) (lf 3539327) (lf 1269911) (lf 1269911)) (lf 3557187605) (lf 68725718556701) (lf 17181909208)) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (lf 9371806279240076607646) (lf 9445746397716005126304) (lf 141303956250849)) (node (node (lf 10805813401) (lf 16913129596) (lf 10805813401) (lf 10805813401)) (lf 7315497029) (lf 16712016103) (lf 3375413)) (node (lf 11068532859376786292772) (lf 121510599237781) (lf 62129856929895) (lf 3408225))))) (node (node (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (lf 130304007577771) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 945853788618670228) (lf 12214255623) (lf 945853788618670228) (lf 945853788618670228)) (lf 99517749035156) (lf 139103053766813) (lf 8389615723)) (node (node (lf 12550660251) (lf 116560312827956) (lf 12550660251) (lf 12550660251)) (lf 17181425840) (lf 7181475939) (lf 3162371)) (node (node (lf 15100813457) (lf 125358553464916) (lf 15100813457) (lf 15100813457)) (lf 14832771277) (lf 16712016101) (lf 3522869))) (node (node (node (lf 1187977) (lf 3457387) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 119311441764505) (lf 62129856946225)) (node (node (lf 14295474325) (lf 102264782405656) (lf 14295474325) (lf 14295474325)) (lf 104465887019174) (lf 53332690034775) (lf 16846119099)) (node (node (lf 121506840682645) (lf 125356540198966) (lf 121506840682645) (lf 121506840682645)) (lf 14295867589) (lf 13134568226422340206628) (lf 3211529)) (node (node (lf 15369347237) (lf 136354475212896) (lf 15369347237) (lf 15369347237)) (lf 1827023) (lf 16846266603) (lf 3227973))) (node (node (node (lf 647185) (lf 3424627) (lf 647185) (lf 647185)) (lf 11879702701) (lf 9150593986187843240088) (lf 141303419347153)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (lf 1126004372998078618) (lf 140202699579551) (lf 69827243663423)) (node (node (lf 6375858207) (lf 138550948364346) (lf 6375858207) (lf 6375858207)) (lf 14564253833) (lf 13208364209916567371846) (lf 3244315)) (node (node (lf 11208532105) (lf 139654620758136) (lf 11208532105) (lf 11208532105)) (lf 8855446076609906966672) (lf 62129722466349) (lf 3178833))) (node (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (lf 3959857203) (lf 53332555816989) (lf 2056419)) (node (node (lf 720660063086346376) (lf 11543371820) (lf 720660063086346376) (lf 720660063086346376)) (lf 17114325179) (lf 123710025212113) (lf 17249067261)) (node (node (lf 18143888220177) (lf 15033172047) (lf 18143888220177) (lf 18143888220177)) (lf 1794253) (lf 66527500755045) (lf 3211559)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 139104396091565) (lf 3408215)))) (node (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907620) (lf 1540282755446358086) (lf 140203907735787)) (node (node (lf 29138736029701) (lf 14227767303) (lf 29138736029701) (lf 29138736029701)) (lf 4228309043) (lf 139103322218701) (lf 8523833435)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 17181311136) (lf 106993846205060452603936802) (lf 3252619)) (node (node (lf 6644080675) (lf 138552693194836) (lf 6644080675) (lf 6644080675)) (lf 15906480325) (lf 16712081641) (lf 3522871))) (node (node (node (lf 42334217707533) (lf 3211631) (lf 42334217707533) (lf 42334217707533)) (lf 11745452199) (lf 14564384921) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (lf 3691421721) (lf 53332690001951) (lf 208915598884956)) (node (node (lf 990879889489084564) (lf 138550679928886) (lf 990879889489084564) (lf 990879889489084564)) (lf 125358554316997) (lf 130307497435301) (lf 3244303)) (node (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (lf 53331750395921) (lf 16040943787) (lf 3260743))) (node (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 16174686383) (lf 6107586587) (lf 9445818464107210014896)) (node (node (lf 14429708439) (lf 116558702215196) (lf 14429708439) (lf 14429708439)) (lf 1564735) (lf 9371950412022486253726) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 14227767363) (lf 14966595743) (lf 14966595743)) (lf 1044953874766020804) (lf 13208364209366475784230) (lf 3375389)) (node (lf 15637815433) (lf 6107619411) (lf 68726792233005) (lf 3293521))) (node (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 12282405043) (lf 68725987057749) (lf 1859763)) (node (node (lf 972865490711117960) (lf 123156845821996) (lf 972865490711117960) (lf 972865490711117960)) (lf 17114325167) (lf 141302345474265) (lf 17249067233)) (node (node (lf 10625473221738958618640) (lf 15435874383) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1925339) (lf 132506789404901) (lf 3375405)) (node (lf 129205167055019) (lf 12544200348022960848916) (lf 139104127393965) (lf 3359067)))) (node (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 3288719403) (lf 999917878962176198) (lf 140203773485231)) (node (node (lf 46731190509573) (lf 15435874311) (lf 46731190509573) (lf 46731190509573)) (lf 4228309015) (lf 139103053717661) (lf 17114833147)) (node (node (lf 10478164982626875818004) (lf 139650057355316) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 811075) (lf 128658297356515) (lf 3350935)) (node (node (lf 55528357404707) (lf 126458199326806) (lf 55528357404707) (lf 55528357404707)) (lf 15906480269) (lf 7449976939) (lf 3440955))) (node (node (node (lf 9887797121270329483268) (lf 3342703) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 171527438237720) (lf 105785658223678075989245982) (lf 141304224768221)) (node (node (lf 1302559) (lf 13893058618) (lf 1302559) (lf 1302559)) (lf 15503909063) (lf 1062975421309026468) (lf 3490065)) (node (node (lf 10846928735012479320070) (lf 131956831289446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15101206733) (lf 62129722712109) (lf 3195211))) (node (node (node (lf 113261375897744) (lf 3449251) (lf 113261375897744) (lf 113261375897744)) (lf 11879686289) (lf 16846135515) (lf 9445818463007429755056)) (node (node (lf 18143619768341) (lf 126454307012636) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705583) (lf 53332689952801) (lf 1153061709118554334)) (node (node (lf 12819095703) (lf 15435874371) (lf 12819095703) (lf 12819095703)) (lf 1044953874766020744) (lf 131407143297191) (lf 3522845)) (node (lf 127555161342088) (lf 1745107) (lf 139104396091627) (lf 3277139))) (node (node (node (lf 1269909) (lf 3441023) (lf 1269909) (lf 1269909)) (lf 1499315) (lf 68725987057693) (lf 25233924200)) (node (node (lf 1270046982769180699) (lf 136350985551916) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 140200551866543) (lf 9445746397716005191888) (lf 141304224686305)) (node (node (lf 123705863954585) (lf 16643981391) (lf 123705863954585) (lf 123705863954585)) (lf 6241787981) (lf 16175145191) (lf 3178801)) (node (lf 26941055131685) (lf 121510330785989) (lf 9298226494919463764140) (lf 3318163)))) (node (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228243499) (lf 999917328870719638) (lf 9372022478413690945710)) (node (node (lf 10537345173) (lf 85772107743256) (lf 10537345173) (lf 10537345173)) (lf 105015642841239) (lf 9298167940976811344028) (lf 17114816747)) (node (node (lf 88521223397517) (lf 13893025846) (lf 88521223397517) (lf 88521223397517)) (lf 55530505150469) (lf 55531981545509) (lf 3514795)) (node (node (lf 55528357404677) (lf 139652339056726) (lf 55528357404677) (lf 55528357404677)) (lf 778319) (lf 7449960491) (lf 3350935))) (node (node (node (lf 112160656195725) (lf 3457393) (lf 112160656195725) (lf 112160656195725)) (lf 62125695688749) (lf 16711950553) (lf 141303419363565)) (node (node (lf 10256777044239291965446) (lf 139648178307096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 11585104751532957843482) (lf 123710025162911) (lf 140754468946140)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 13356277897) (lf 57731273482311) (lf 3408153)) (node (node (lf 15503646887) (lf 136355548954736) (lf 15503646887) (lf 15503646887)) (lf 16175079633) (lf 68727060930661) (lf 3342667))) (node (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 16174686353) (lf 9224371956933029675162) (lf 811091)) (node (node (lf 10330320810210796666888) (lf 139648446742556) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11732412989545260630046) (lf 1585320401457348640) (lf 1153061708313116862)) (node (node (lf 1318945) (lf 14227767375) (lf 1318945) (lf 1318945)) (lf 745551) (lf 1071984270166769830) (lf 3457315)) (node (lf 58827026571307) (lf 1744981) (lf 139104396091621) (lf 3473749))) (node (node (node (lf 1466519) (lf 10200743943) (lf 1466519) (lf 1466519)) (lf 3557072917) (lf 123709890978005) (lf 16712007896)) (node (node (lf 120407194837147) (lf 102266661453876) (lf 120407194837147) (lf 120407194837147)) (lf 17248542897) (lf 9445746397715736690848) (lf 17249018097)) (node (node (lf 10805813393) (lf 17046683727) (lf 10805813393) (lf 10805813393)) (lf 5167947789) (lf 1908967) (lf 3391797)) (node (lf 11068532859376786292748) (lf 121510330671253) (lf 69826572574827) (lf 3440993))))) (node (node (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (lf 95119232770189) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 1220629) (lf 12482723847) (lf 1220629) (lf 1220629)) (lf 99517749035156) (lf 123709890928845) (lf 8389615707)) (node (node (lf 120409073901723) (lf 117659824472116) (lf 120409073901723) (lf 120409073901723)) (lf 17181425824) (lf 6778806307) (lf 3187075)) (node (node (lf 8264866511433774596240) (lf 126458065109076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15906513101) (lf 16712016101) (lf 3359031))) (node (node (node (lf 1253513) (lf 3539307) (lf 1253513) (lf 1253513)) (lf 11879702695) (lf 15101272279) (lf 62129856913489)) (node (node (lf 14295670933) (lf 10201096216) (lf 14295670933) (lf 14295670933)) (lf 104465887019158) (lf 69825498701915) (lf 2072701)) (node (node (lf 121506572181645) (lf 126456051843126) (lf 121506572181645) (lf 121506572181645)) (lf 15369609413) (lf 13134550210374361710628) (lf 3178765)) (node (node (lf 15369412773) (lf 138553498501216) (lf 15369412773) (lf 15369412773)) (lf 1958095) (lf 15906726059) (lf 3162439))) (node (node (node (lf 647199) (lf 3473779) (lf 647199) (lf 647199)) (lf 11879702701) (lf 1794139) (lf 141303419347121)) (node (node (lf 118208171548823) (lf 10469531676) (lf 118208171548823) (lf 118208171548823)) (lf 1126004372998013082) (lf 8265145767599913156766) (lf 1720444884832075870)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 14027366537) (lf 13208364209916567371814) (lf 3277083)) (node (node (lf 15637733541) (lf 139654889193596) (lf 15637733541) (lf 15637733541)) (lf 1728595) (lf 68726792429645) (lf 3211601))) (node (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (lf 3557187619) (lf 68725718605909) (lf 2056403)) (node (node (lf 972865490711134356) (lf 13892943916) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819292335) (lf 123710025212065) (lf 141304358969585)) (node (node (lf 53328528777241) (lf 15034081376) (lf 53328528777241) (lf 53328528777241)) (lf 1925325) (lf 66528037642343) (lf 3227943)) (node (lf 102816082665643) (lf 1531274456545771588) (lf 132507057627309) (lf 3424599)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539301) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1062946280693907596) (lf 1540282755446358038) (lf 140203907735783)) (node (node (lf 46730922074117) (lf 14362001415) (lf 46730922074117) (lf 46730922074117)) (lf 3691405351) (lf 139103322218653) (lf 8523833403)) (node (node (lf 18143888236565) (lf 131953475846196) (lf 18143888236565) (lf 18143888236565)) (lf 565315) (lf 15504023779) (lf 3285391)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13758931085) (lf 1974505) (lf 3178809))) (node (node (node (lf 24740957888517) (lf 3244399) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 136903762043033) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 117657945423896) (lf 117110136348821) (lf 117110136348821)) (lf 8120623157) (lf 69825498701855) (lf 1711436586065690716)) (node (node (lf 990879889489084556) (lf 139650191573046) (lf 990879889489084556) (lf 990879889489084556)) (lf 1630279) (lf 1062977070778040516) (lf 3260687)) (node (node (lf 30239724199971) (lf 136354743648356) (lf 30239724199971) (lf 30239724199971)) (lf 62128917192721) (lf 15772442795) (lf 3293511))) (node (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (lf 1450157) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (lf 34638576148527) (lf 1843297) (lf 14093884496544365527102)) (node (node (lf 10671579287) (lf 14362001475) (lf 10671579287) (lf 10671579287)) (lf 972891882010476680) (lf 131407277777123) (lf 3391773)) (node (lf 96768164659336) (lf 12470404365078758056002) (lf 110016382146554406048989228) (lf 3342673))) (node (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 12550840499) (lf 53332555767837) (lf 1728691)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (lf 17114325151) (lf 141302345474257) (lf 141304224751857)) (node (node (lf 88521357631641) (lf 15436734566) (lf 88521357631641) (lf 88521357631641)) (lf 128657491869900) (lf 136904835916005) (lf 3391789)) (node (lf 128654538801323) (lf 1531274456545656852) (lf 9298240007368016167084) (lf 3539291)))) (node (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 3288719399) (lf 999917878962176150) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 16107044871) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 139103053652125) (lf 16980599019)) (node (node (lf 10478164980977407000588) (lf 102266795671606) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1613893) (lf 1876069) (lf 3416479)) (node (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (lf 8707854109071898083468) (lf 7315742819) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 16711885013) (lf 13577312605488242360368)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 123710025195735) (lf 141304224653533)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 126458200178887) (lf 1062977070777794724) (lf 3277077)) (node (node (lf 10847144907794593103878) (lf 136354877866086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16174948557) (lf 68726792478821) (lf 3244363))) (node (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 14832853147) (lf 1007715)) (node (node (lf 1677910037) (lf 131951865233436) (lf 1677910037) (lf 1677910037)) (lf 69823216705567) (lf 53332555735073) (lf 1153061709118554302)) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (lf 1044953874766004360) (lf 1071984270166999238) (lf 3178785)) (node (lf 127555161325704) (lf 14698602707) (lf 132507057873069) (lf 3375445))) (node (node (node (lf 1466517) (lf 3473791) (lf 1466517) (lf 1466517)) (lf 1532083) (lf 68725718556749) (lf 140754200363224)) (node (node (lf 1270064574955225115) (lf 138550008840236) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 140200551833775) (lf 8302034753247350751392) (lf 17249050865)) (node (node (lf 15100813471) (lf 16644694136) (lf 15100813471) (lf 15100813471)) (lf 7315529805) (lf 16175145191) (lf 3211569)) (node (lf 24741897609229) (lf 121510330785941) (lf 9298240007367613317292) (lf 3342687)))) (node (node (node (node (lf 1188963496369373188) (lf 3359083) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 7449468971) (lf 123709622509781) (lf 1974385)) (node (node (lf 12147957909) (lf 94568200896536) (lf 12147957909) (lf 12147957909)) (lf 100617327796375) (lf 9298154428528259072156) (lf 17114816731)) (node (node (lf 121506840682651) (lf 116560447045686) (lf 121506840682651) (lf 121506840682651)) (lf 55531042021381) (lf 57731139018789) (lf 3547567)) (node (node (lf 55528894275589) (lf 125359358771296) (lf 55528894275589) (lf 55528894275589)) (lf 909391) (lf 109412288176133265261609002) (lf 3547567))) (node (node (node (lf 112161729937549) (lf 3482023) (lf 112161729937549) (lf 112161729937549)) (lf 62125695672337) (lf 15101272217) (lf 132507192107217)) (node (node (lf 10671562903) (lf 94568469331996) (lf 10671562903) (lf 10671562903)) (lf 105015911211163) (lf 140202833862815) (lf 139105000063196)) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (lf 14564335815) (lf 61029942616135) (lf 3490073)) (node (node (lf 127005875364007) (lf 138554572243056) (lf 127005875364007) (lf 127005875364007)) (lf 15101206673) (lf 62129722662989) (lf 3391821))) (node (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174686353) (lf 1810525) (lf 811059)) (node (node (lf 119307280507029) (lf 98967589650476) (lf 119307280507029) (lf 119307280507029)) (lf 12819325111) (lf 1585320401457250336) (lf 1148555359906676926)) (node (node (lf 18144022470681) (lf 14228774996) (lf 18144022470681) (lf 18144022470681)) (lf 876623) (lf 1071983720075411622) (lf 3178789)) (node (lf 32438613270563) (lf 51132995625029) (lf 132507057823949) (lf 3490133))) (node (node (node (lf 1728663) (lf 10469212167) (lf 1728663) (lf 1728663)) (lf 1387137825643986964) (lf 139103322218715) (lf 140754200363224)) (node (node (lf 12550643867) (lf 12080144436) (lf 12550643867) (lf 12550643867)) (lf 17248542881) (lf 9445746396616225063072) (lf 17249018081)) (node (node (lf 15100813469) (lf 17047347326) (lf 15100813469) (lf 15100813469)) (lf 7315628109) (lf 136905372803301) (lf 3424565)) (node (lf 11068532857727317475340) (lf 990910679573217476) (lf 69826572574823) (lf 3490145))))) (node (node (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (lf 130303739125925) (lf 1761367) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 647175) (lf 29139004497941) (lf 29139004497941)) (lf 12148048020) (lf 139103322218709) (lf 8389615675)) (node (node (lf 14698373275) (lf 123157382692916) (lf 14698373275) (lf 14698373275)) (lf 140750240481440) (lf 7181492323) (lf 3195139)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 14027432077) (lf 1908965) (lf 3424567))) (node (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 136904298930391) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 10201194520) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 53332690034719) (lf 1711436586065690716)) (node (node (lf 720662262378037388) (lf 131953610063926) (lf 720662262378037388) (lf 720662262378037388)) (lf 15369674949) (lf 13134568224772871192612) (lf 3162383)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 1712209) (lf 16040943843) (lf 3211591))) (node (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 1450159) (lf 6376104027) (lf 132507057660081)) (node (node (lf 118209782161559) (lf 10469629980) (lf 118209782161559) (lf 118209782161559)) (lf 1126002723126591642) (lf 9371954918371161129118) (lf 1720444884832075838)) (node (node (lf 10805829783) (lf 647235) (lf 10805829783) (lf 10805829783)) (lf 14564237449) (lf 13208337187768711561254) (lf 3293467)) (node (lf 11879637129) (lf 5839167571) (lf 68726792429613) (lf 3244369))) (node (node (node (lf 10805715081) (lf 3473789) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 51133398294557) (lf 2056371)) (node (node (lf 972861642219094152) (lf 116559775957036) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819292319) (lf 141302345490593) (lf 17249067257)) (node (node (lf 53328528777233) (lf 15301640271) (lf 53328528777233) (lf 53328528777233)) (lf 1794255) (lf 66528037642341) (lf 3309863)) (node (lf 129204361732267) (lf 1531274456545771540) (lf 139104127590605) (lf 3490135)))) (node (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 1062946280693858444) (lf 1540278906820018198) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 15033171975) (lf 46732801155093) (lf 46732801155093)) (lf 3691405335) (lf 139103053717709) (lf 8255266875)) (node (node (lf 15944730714125) (lf 136351522422836) (lf 15944730714125) (lf 15944730714125)) (lf 581699) (lf 15772459235) (lf 3293443)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 15906611405) (lf 2040041) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 15101272277) (lf 13577312605488510992464)) (node (node (lf 954862087519273109) (lf 123155503644696) (lf 954862087519273109) (lf 954862087519273109)) (lf 8120623129) (lf 69825364451415) (lf 208915598770268)) (node (node (lf 990878240020267148) (lf 12482797626) (lf 990878240020267148) (lf 990878240020267148)) (lf 12027664488512300269574) (lf 1062977070778040484) (lf 3293455)) (node (node (lf 56628540137507) (lf 138553766936676) (lf 56628540137507) (lf 56628540137507)) (lf 12396644407632502292496) (lf 1941613) (lf 3342663))) (node (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (lf 11879686289) (lf 14967087323) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 123155772080156) (lf 118209782210711) (lf 118209782210711)) (lf 34638576148511) (lf 53332690051153) (lf 141304358887647)) (node (node (lf 12819095707) (lf 15033172035) (lf 12819095707) (lf 12819095707)) (lf 1044949476048404616) (lf 131407143526599) (lf 3440925)) (node (lf 127555161342116) (lf 14430150867) (lf 110016824868412175078228012) (lf 3195219))) (node (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482931) (lf 68725987057741) (lf 137454121795762)) (node (node (lf 32437673631771) (lf 126455380754476) (lf 32437673631771) (lf 32437673631771)) (lf 105015911309487) (lf 123709890896033) (lf 141304224751841)) (node (node (lf 10805829789) (lf 16107044943) (lf 10805829789) (lf 10805829789)) (lf 1679437) (lf 15638257893) (lf 3457325)) (node (lf 128655344124075) (lf 121510599237843) (lf 8855504637150434525356) (lf 3162463)))) (node (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 972895731106496662) (lf 8855513644349823500462)) (node (node (lf 46732801122309) (lf 16643981319) (lf 46732801122309) (lf 46732801122309)) (lf 11437260579116744491030) (lf 9298167940976811344076) (lf 16980599003)) (node (node (lf 10478164982626875768844) (lf 12214362166) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 55531042086981) (lf 57731139264581) (lf 3424517)) (node (node (lf 29140078338053) (lf 136353804124246) (lf 29140078338053) (lf 29140078338053)) (lf 663631) (lf 7315742763) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (lf 8781505959783715651750) (lf 14564368537) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 11585104751532957909034) (lf 123710025195679) (lf 1153060609606910172)) (node (node (lf 4228128799) (lf 117660227125306) (lf 4228128799) (lf 4228128799)) (lf 14027382981) (lf 1892455) (lf 3227927)) (node (node (lf 12282355879) (lf 138553901154406) (lf 12282355879) (lf 12282355879)) (lf 14027432081) (lf 59930565189677) (lf 3260747))) (node (node (node (lf 3288604689) (lf 3506553) (lf 3288604689) (lf 3288604689)) (lf 1450129) (lf 14967070931) (lf 1007699)) (node (node (lf 2214797335) (lf 136349911810076) (lf 2214797335) (lf 2214797335)) (lf 69823216672815) (lf 1585320401457348688) (lf 1153061709118423230)) (node (node (lf 14966841503) (lf 16643981379) (lf 14966841503) (lf 14966841503)) (lf 647245) (lf 1071984270166999206) (lf 3211553)) (node (lf 1400875) (lf 1761491) (lf 139104127639781) (lf 3391829))) (node (node (node (lf 1728661) (lf 3506559) (lf 1728661) (lf 1728661)) (lf 1482805) (lf 51132995575837) (lf 17181909224)) (node (node (lf 1270064576834289691) (lf 139649520484396) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 140200551833759) (lf 9445746397716005191840) (lf 17249050849)) (node (node (lf 88521223381137) (lf 16912449615) (lf 88521223381137) (lf 88521223381137)) (lf 6241755205) (lf 16712016103) (lf 3326257)) (node (lf 59926672416805) (lf 121510599237829) (lf 1957999) (lf 3375457)))) (node (node (node (node (lf 10268844169) (lf 3391851) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 14564384981) (lf 62129856946281)) (node (node (lf 14295441557) (lf 98966247473176) (lf 14295441557) (lf 14295441557)) (lf 105015642742935) (lf 9298167940976408625308) (lf 17114816699)) (node (node (lf 121506572230805) (lf 117659958689846) (lf 121506572230805) (lf 121506572230805)) (lf 11953868503918561476612) (lf 59930162274341) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 126458870415456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1712335) (lf 16040960235) (lf 3178821))) (node (node (node (lf 112161730035853) (lf 3359091) (lf 112161730035853) (lf 112161730035853)) (lf 1369121227842879504) (lf 136904298930329) (lf 132507192107185)) (node (node (lf 12282175639) (lf 98966515908636) (lf 12282175639) (lf 12282175639)) (lf 855786745484361882) (lf 140202699612375) (lf 140754468831452)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 14027382921) (lf 61029808365639) (lf 3522841)) (node (node (lf 126456052433063) (lf 139654083887216) (lf 126456052433063) (lf 126456052433063)) (lf 16174948497) (lf 62129722662957) (lf 3440973))) (node (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (lf 1466419) (lf 53332555817045) (lf 679987)) (node (node (lf 88520954929289) (lf 100067101294636) (lf 88520954929289) (lf 88520954929289)) (lf 12819325103) (lf 1585320401323032608) (lf 141304359002353)) (node (node (lf 53328528793629) (lf 14362001487) (lf 53328528793629) (lf 53328528793629)) (lf 12175328519692063703106) (lf 1908841) (lf 3309861)) (node (lf 58826892337187) (lf 51132995624981) (lf 132507057823917) (lf 3539285))) (node (node (node (lf 1466523) (lf 11543085063) (lf 1466523) (lf 1466523)) (lf 12148162724) (lf 139103053766869) (lf 2056315)) (node (node (lf 14698127515) (lf 12080242740) (lf 14698127515) (lf 14698127515)) (lf 17248428193) (lf 1859683) (lf 17248952545)) (node (node (lf 10805780625) (lf 117661971955796) (lf 10805780625) (lf 10805780625)) (lf 100344827939109294114897932) (lf 16175145189) (lf 3473717)) (node (lf 11068532859376786243596) (lf 990910679573217428) (lf 62129856897071) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2401419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7e28683330ade15625eec571039d2f6e34084a908d61b245a686aa900b20144308bd98a4619543544bd796a61ae41c48b548afb15f437d867680630ea41d6835f00621ec442d8724978b11fc5e24bd590de1f825e9c27105ba0b0a5e8c17f04ae0c223cbc72d105e1e5a5e7c5670b762f3633989ed0d512f2e0a58bc980d6014a5e3c32907f92f161e8840297871434193856f0a612f0625a83d508252efe0618052977b1bfc0c084fc946b28d43c74bbb90da21bc3bc4bb98b5219ba5dbc5d1176b143c2964bb38c1a06ec2ab4baf93f62eba596c69316592ec62c68652975f0c8c1fe4bad84ba092c0294bab877e014a5d4c06b0452014a382c7050f620d7a5d3c5fd09521b2a5d2c5010a452e8e1d6863697431a043544b9f84c609f450a86a8973b214c4324b538d7e1aec2e985e116a52e6e1e3840c973306ac0dd89b5172f14042a24b958d1a0ada5c9c6590d912e464c386f313012e3e4328b8d90a61f625c5c6590d552de60f28b7896d707945b54b89848e0c045c3c23103a52e16193852c970717f43174b818cc61af2538c6e314e12dfe199841a96fb163c53d4b7b8f660d7a5bcc2ef05812dde135828096eb098c13e4b738abe19ca5b8c2ad123d2dbe34c869f0e012db651d827c8dc31b8425c86d696d703e40294b698e3e1e3c15c4b6781522d9624983cf07fd2bd616f8af496c712a43644b61828a2cee16182c702922cea121c24300a52d7e17882a496bb163c59e4b5b81420a025acc58f16af10ec33d4b558d2a2d4e34b836c96a30b9c1804b4f94f622e25a6ca5f10bd2d2e17582ed00a52d260bc80e8968f11ac26f4a7b8de219da407ca7b101d2d1616e82a4968706dc0294b418492074a59fc2510346075259ec4410cf928ce519827c967708b40294b398a1a14b259bc5e90a5d1d36431874c966b199435e4b33834209440ea4b3190721c6638c88510ce52cbe1c583890d6d2cb630686d496571a4c35b4b2995ca0d441a9832507851eae41787aa964f02741414b258d3e0b22591c333082d2c863408b1f8b8e1aa258ec47916371a1c3554b198cae1aaa58bc2ad11412c5641e8866962709340d081d49623163c587c4350cf52c36185814906052c2e1938530961314042b18524960f060421f80e8960b0ba436a4b03855a248a580c2ad12392bfe1b0839f07420cac1a74afd855a248257dc26b04fd2be6185830105d21c0257bc7dd0ce61c6c42b4af585c2014a579c1b705ca0aa2578c7ff10d12bbe280852515db2014575c715109e19ca574c2270292014a573c247036e074a572c39f07420d4a552c44115491d4e38e875295c727ac4024ae1848e014a56fc83715bb218c4024adb8352075256cc2e305851d462e384790ea207fa56bc4410cf52b5638a87f909bd2b4e2208ad18b1e19ea567c5e30d710e061a9835107020caa566c7190ff52b2e2398116959319a4563c09f08012b161e383e89587177c12a83bb0dfe194a560c4410edf160c33d4751822e1dbc41e8750957f11e43574abd88f21ab255dc3330ab12ae642e8740956f196c1f44ab584de271a534ca690fad2ace126825911e12ac612681a103992abe2f486b8955b10dc04f80e6955711b41f64aa9834223b2553c26d04fd2a96378867c9547110421b8988954319a41fe4a9f92ba014a54ec3d301052a6e4298806953302ac54bc1a5050d2a563338a5c952710f40c080e89523045c3a78a8f8e321f641f64a8d92221bc44874a8b888210ac4cb4a8984b21942543c5850cf92a162c2867695071b14540ca5f0fed29fe335853094fb108433c4a7b90de20d253cc2d10d9129de2ff85f914eb01241af872910ba1eca539c4930d7529c634986b88ffb1ffc3fe4a6f887219ea536c4db14d72184534c8630ff1299e507883694cb297c41a4a6384de2972409c8531025298605f82a48f171c743c54a5f90de21b252ec0a50501296e4098a5990a621ca52bc26b0549295634c866e94a7214c4284a51901e1512527c50d0ae2155a526c545149728144264a4989521c7c3f0840c948f12a426d4a4589261af2521c8730f0f214c3c34a41881a28fe4398a3d90a61f9251dc71d0f0528e61e78412946f1984355883f146b21bc42f4a3394261e02518c09f145f0f4c1ff4a2d831e0752515c83f0cc128a60b88052944f0f1c23c83e68e4309640b883088037012400d872710b61c82512c035041d288e05582868e2701243898730944311cc26d4a1f806a01ba50ec1750306014a50dc259039d286618a83e8942f0f1c3304a158efa2192509c71b0fb928460f7820c941f218c4304a0d887219e2505c1a5050528261e084f8940f200c502c86f101d1e1643787849407045c089802d01de280600080490e0e217439449ff8b1619da385c0010e131c2c38449fd907a20224fdc47f13f3123c1b649f790c61f5a4fac00106be1c2442587b493e70dac24e477d8e321df24f8c3c104b61942388c0010e261c424f7c6870d5127b643089eb90c6213a4f4c84f13cf218c3bd49e58e4e216c3b949e3834209fa15ec2bd0419278634d869d06d9277e2ba81bb03a52776241849506d9276e0d885ff0a8927661d4847109bd275e23184a309b5275649289d38aca249a4e8c99f0aca26824e7c32707f927364e589a90aca26aa4e5c5670ac626ca4e4c9230ace249a4e3c09d0501) (ReplayFast.packedGroup 6 0x6ec45985f18aca19ca24fc3c70ce622b42b28c7b1165072635283db03e217c422e849b02f2127c0c7880519120ba40e485350712125c1b583670d3a113c36e8c7f0c2e08a411981ce8393157c6468b1b0d5e170449f8271054607241804c89992a0ab46444c95900a063c29a8315055a09ec49383ed0b822bc63ee8af10d5d2726355865707c920160c78aeb0d5e323440282ad139120162af89cd037600940e8449f88ba127c40282e915d61abc42f886110de218c3f0884f0ce6157c4e68c690ace25a40dd802505522b9c0e980c31927095c0294c6983760a8c154866b0162031c2ac8995065a2ca61e3840e95d7171c2e089aa900b0ab449389c9124617045758804893f117424f82ad0d4a0f6c24d81791926220c48b89191236249c64485c10d5e217c430886510de218c42987e10ff2213c3ec8c950a6e1434645809b16520c5401280e3016202f40608053123e01541e38b9b081e30b4255832d06620d3c3d283a710b631a426f4c9593aa19ca649c2e9192309cc5304c698eaa31a2644c55f19212ca649385c10d5e2184432886310a6213c3ec83e5078e19cc48f89d51912009421583331651324649385c1191f1abc646caeb10c117c61c785f106d6125a645c1b90c2a155a644c01f0182038a24fc2b1093e22ba643c0530c2215fc3254c858a1a1552640c57f0a59127e640896519062bf224dc49f06c6126a641c2e917a2320c0db805302e20c12641c2a30552199c06380c30dae113c2624c8188ba1ba4156892105d226842e086af10c2218c4278c7f13a219ca63fc1bb18fb09cc1514c7b83762f7a5cecb9d0d5531e61e3876c98ef16ac0f64c7584b61f1601181d28f631e843cf885d10b61f143d883b106be016423084da98e70f2c251840a98e31a043644c6f806a05dc0984c6d90b61c0c00047a390961e8a635c5670ce531a6047809502d5319e0ad84de98cb03a4631c07101d531860dd8c5f804a074a62ec85110a620e262dcb9b09ae136c09a83ad06421d5e0b587a110ba1d5a566c60d0aa91f9656687e498b304ac09384510722125a56acad510c1315e155892c98ab09341814c53872200ea628c68717db11cc35547bb8f760d7a377c6ef17d9313e2d786bc96cb107c5b24c4d89260ffa625c3cf083e0ffa624c47f08b5311e20a8343083531160db82a2988705241524c41984630b261fc6a117a530f6135828298770a0c3368400987316ec3574c37804a05e404d80ea986b196432e86ad186720242914c31804a0d42617c5070a1227d2616c46b07cd30ae1998bc10aaa14441b64c298cae0f9a613c3c7184b0f9c611c7dd0ffe21a43554c218d5a307e5c783e6983b10a45684c1b8df627fa60cca9b0a41090e129824293cb08fc4f28048962b059426f4809962a202260bc4310dfa19e239ecaf10e7930562dd86a8952b1a4c1db898d0cce297434983b7131a25f45aa891306461a4c3db8a950de2270a54ac693076e26344be869513f60ac460588ba8e7f3044489471d8e3a1cfa3dbc6930f6e270c2c78a9498271ca40244a958d261edc33b89c28f6f1a4c3db8913076e2a544c647b78d261edc608c2b11175303e12c89de981b14042a14c0b8cca302604f8402980f02ac14047b78d260edc4c684370f6d30160568280980715dc33a4c018bce146a28cc1bb05450ede34985190cce271c45d83b7125a2df45fcc2af13850ede28c86670d260a0413f8071034223dc5fc89b1031e25f45aa869515e60a9c15281bb038a070417389b90c36014c1db8a7b1386158c60186f51801300e2b18651180326fc2df8bff8ce62b8c5d24bfd870a0e0c35f4bfb80e20a025fcc66717ef069413f46ed8dda27fa5fac32d0ab11ed63da835e97e7199c13f4bf1878e0f9228cc6930a322df44e14a178a020f1c1f48a170faa21bc41f4bef8b1e19da55bcab70a492fb62c7867489b3128426c4be5885a19e238ac6f10d7d146634989130a321c544cd49dd819a0a9a3b6c08f07d11c7e06382a48e2b1a4c4be8667055a0ac449688bb018e2bcc15282e700a605fc00f86b1885603a228dc3250a59146634983c70a361ac446d80950a321bdc1f3846d134d1ac634986b10562026c45d46b18a361acc35886990d2625144be8b550dea098c33f89bf055a0ac449688bb02f204c40958027071a00dc0768be511ee26c40cc85670b7e19cc426884f0e3e1c543c7876d057207fc16582390601146e349897d16aa1a5428d8085012a023c46d88bb13ba05e435f83930261146e3498699128a25f45aa82630a3617842f385eb137e26c447b856717d706643bdc27d0e372bac3bd451b8d2625f45aa871b1362146c2af8567137e0ed45f4c2590ca51c6e34982b111760ab449683c717ca0c5428c83e88a371a4c34c894504c60ac445d82ad125a0f1c33f86670a360fa43ea87dd0e3e1c6c41f87810cc209f4280818f033226e447b81bb049a0a9c1858be781be073228dc6930d32251413183c70a3619ca5f2c6670cc614cc29681c5175f02fc153451b862a19fc331884d109e1c7c38a883f0ef6198413e818f0a3614cc4d847b78d2625f45aa86950cca2eba28cc6990d262514131897d16aa19fc33187d50fae1f7438f87150e3620fc42787810cc219cc13e855f0a32063c4d885e70a5d1c361af870d0f6d2f8e3328323083e0ff25f0c22b03dd)) (q (ReplayFast.packedGroup 6 0x2a4e6318a92958731a408f8c9b049a047c56186a507b62bfc5b5c73106011e5e3cb80488e5b20bc3964aff849a2bfc35283db0e62327c3388b4b0e020c2a57fc6a507b6126c3988253004200d40378383092e115404d812695872b0c63442c58936327c5b5811d02de014c0f282bf858a199c15f4a1f84aa05ec50f4ac3804a0f6c5618afe994f12a46384b6b994e2dac1c7849696d7327c24d8ca7092e0e440938b6b041932a618a83a7065a0d3a653c275194b114c22a82c2993f0d841b38496967f24e44a284a9126d287e1df8a1e95ff1a94398849b04b216345c483011936163459f8aff0136038c0a9807900a600d40934ac399362b0c0128c69855a0ac44504ac38dfe0954634858d15860eec2c68653071e0f6c64f842506560d3c32883350aa6074a64fc32b06a9326e15688de992715cc306865094a321bc5284c9182161272634c2550b1a278262dc02300dd316634086aa9857196c1f0852486f7214442988650d5d072601a8804823f0ac40e4811f06f52f7e063841497170f1c1f34b498cbe09e41f34b43874a0e842ad4121854a0a8c0618b42823f0f6c08f845d0d4a214442c88530f3a21943c18b8b0d561abc34085c7117626c4398857f004a09640ea818f04fa0ab404289d51259047e08f88bb02420eec37f845d0d021aac42f886f10da163412c86510bee1b1c14cc2cb0605048608f88a907b61a9424d82ad0ce622842af825905322d24090429982de2d42090c2590936014c0bd8c7500460efc180829900de0a7c092812118b2020a5e0c02304e613841514b4985ca2b9c0118a4980a61f761398c44823f0f6c08f8673055a1a94398855f0fba126c0128c370856247c3fac0bf0fc3026c07147dd887a1bfc1dd84fb0746113c12c87b18ca2194c1c7859f06d9047e3398025023d169e34084a90d8a135c2cc83710f620c8208fc3c7055a1a941ed873108ba169c54980e30936021408f83e70fba1ffc43486ab163619fc340894517a624b2398c1790302126a2d3c45d07b61a942d3849b087a318a2d3c0b1078e0ab412c85a713be24b461b8681087a1aac4908a4910bd169e05883c7055a1cc434086ab10be21bc3f08b9b0b4e103a398c0bf1259169e1e3868109521aac42f886510de214c41f87d907ce021413c80eb0cc210f429d899e86f70724158845d07b61a941bd88b5137e1a04355885f10c22194437886310a61f8441f884f0fb2169c4d98673004a1cc44ca83c707ce021413c80950cc2235429d8179081e02c40714731804a0ab4493842b0e62031c5a4849a8e630ab449380c7004a2a4a2d3c9710ce60ab42af8927037631a401282e505ce324c0e9437b88ba1704357886510a61f64435879d0ee22184431884f0ff2217c437886d0fc2072415883db0d4a169c24d87310fea0f1c33983e707ca31ac156855f010a025c13d8bc117be24b445d802506f52f7e34084a90d8a189426b437b861a042c0dd81d3047207fc1bd8c5b095225f40bc8ae704ae31fc071815300a52f064578179124200944eac0bf01c51fd622e82b10d4a0f6c2d381c909361cc43fa80250af627544b08b7103762b9c0e98257162f09cc648805302a60a9a4eac42b0666328c24b89d188a2113c20947f58b821abc4308863109e0ab445688a118d606ec5ef88b08e631704357886110c6213c39886730fea159445947f582f21704357886110c6213c33982ad0aca27544c980c70856009407447318b821abc43288530fb22184431884f10be21bc3f083c70ce60f9c4e88565010a22cc4dc81790952009407180b10819169e0e482b11936133422e85c10d5e2184431883710be21bc43688bb10f6229c3408c9f115a1cc42d388b28e6317f42b286c50d8e18bc318814300b608ec02487310f361fd43e684b106b20eba2d3c425115215ec1998bc1194630ac1b685a70ab206ec58b4ca387120e0c1a54ca18af6155264fc5c10d5e2184431884f0d02217c437886d0fc20f1c3398c6b055a157c2b288b1114222cc28681bb0aae15642fb832d0d8e103c16580b10551327601280ea9937060421e84e9804a3192272c3050616054c57044e185ce0b9402941c983920ac427486eb09c222a417484e50dae199c15181b7143a0c12272c4e5097a0c24643c25715c113860c082e917a20c2412c82470b52138c2708c868b531b6c36b83a50cce16a415181bb0c2d325e00f827314c2320e17a82f700a513a60e486eb03920ac46418b1709d213bc64b8c99803e319264bc39f16960c1264ac2570615320e1588b17039206046418257048e10f46434c8997aa2132643c4fb074612f40294c8383020c2a4f9c2ad1235201600f806e8db30d944f945d18ba2143c29741c98562072440286a507b61b643748c7b84b20c2a4f0c3a5073e194236cc6e9093605ec0b78179115209640298c8705d618442ee849713c2113c36c480583920ac4374880504b20ab44508b0385d20c0a402c6e908ba1a941ed849b02f22014428885310ca2c6c35785c712760964403c2e30611201635283db093605e4374845d100a25a46418b02900b06642e386af055a217c432886f10a620fc3ec88070ce631ec402865b0a2e0f92402c8050a4d31ee374825906120b8c1748914900b098c3438b9f07c219820e4c45d0562072445a85c10d5e2184431884f055a228417482730546) (ReplayFast.packedGroup 6 0x638780008393072456147b193c21ec2018c39700610bfe1ce82fe80a30c4c617401b80a22d82007c00f003520fe13882a4839309540e447d98b1a31d23ebc3d118911ece2b18ba48f2f09c45bc41b3802606ca0dac01303690f3618883cc8a170c4c28543b1872e0ec2190c30d0641181e1ce860689670e6c25944b1873612c218fc30d063d0076007801c86630054198432f802a0cba1d7c397075d02ee00880ba8173004405c478385e21eca30dc3a5175118661d18bca87870e7c1e14617845606fa2d3c3a50c2d131e1d184c68b2b0e9430c44cb8746132a262c3a3098913261d184c88a3b0e9430d418b845e31da0c4c1891692062a24fc2e90dd20c22162c5fd172d062e158818b08f202542d3875f0ce6157c16288a3163621ac432879d10a61e0c3ec8b7507ce0fb40c7851d062a22c424f8cb711690b162d382c505d20c243748796858b1d7c2ca8681058a1aaa3cbc75f0ce6169c3cb8b1b058b21ac432879d10a60b123cbc55f126624fc64b856703aa068c49d475f90a2213c429886310ca1f5c381cc290d5516562ca89448b4f0ab463489150b2b2c6c430886b10ca218c3ce8853109e0b163c187d9004a28b20c5c2b1055a230c44d88c104c61a1c0c58b1b10be2184432886f10c6214c41f886d0ff2213c3ec875f11b619cc3cb8085012e0b1446a8bcf0b2a068c46842c5918e231430e82c5119e1c0c2d38c6f1199169e1e3866107ca145c2d3470391920b2c2708bdb003e1c0c466479796362184431884f0ce6157c43288530fb221ac3ce878316ea0fb40c7851d062a165446885350bbe23523afc2e906121ba446a85f118fe234a0c5c68704c6231c462887d03e211ac2328475119e2dcc46d82c511aa2f3c46881a3186e31bc46683c70b2a2134437883f0cc2062c04b8c2f11a606ec5ee418b90b21e743c1868704c6062c5ba45958ce617c42af88d30376073a0c5c3c7109a2144427886f10a6218c41f88650fae19845d0818b0b2a1d7c3cb87f30f7131be063819f84e60a920c5c3c7158a1984005818b033d30de46482cb09c2007c0e681d50376157c4698a5994b219ca5cec01f09c12dce1748b6b8dd60c225a4c189055a0c0416e82df05c20b8c634891b1182014c4968479012a007c34086ab10c221ac43288630f3a214c42787830fb228b63398b490abe28b413e494986661552444c3c7016a1032403c33318611cb6396804883931ba44034189823e06241588c69060222a40e447b38d3e1b723cbc46516d51e3e3cb82da8393072427047078e0e00020e4c035025a01cc098418983e2047c06882ad06020b2c3c783a3073e22244a4891b039206244b284f5887a13d23c7c3010f1e1ecc270478f96e60c0416582ad03e2220c48b89150312248421e8c3683131a1c131846b1636217c430886b10ca21bc431879d10a61e3c42787830fb20ae415b80ed031202140954b7386021ecc57a4b6b88ea0d7a52cc5fd10a2296436347958f3a1e52574c86f0f1d2a4e0358ae893d721844f585f094571974291475d819a0a92381c0c701c506262358b7507da19cc0c4851d001600040cf870310b61d72358c0c70d6121fe4378a2a8f67026c63747418d420b02384c24f00a513c600087090e850bfe1af86070f662174415412594be213208fc11f1526049417f84f10562227413988e504ae0482394c8510d022e72278c8e5093b095c27042ff85fe1a941ed849b11ca117424e86eb0dfe13b427888f70d021aac430886510c6214c42787d916e61ca427083008e5320141c8803e893b0f6c352887f0e620c2a17fc87f0e822dac17f845d02161274472809b0e512dae43f845d021612741ed86a516d51d063a0887f856222723a0c45d021612741ed86a50e620c12394c257048e014c06180e3038e09cc150449d91ca238c43f82cb05d20b7427088f711c2015434082631636217c437878f10da2e5415c86c718e2087409e844900921ca442e874101e904965498125049a1272655c0cf05492bfe33386d688a7114c22786d693e30e3c1c8820c893b2bfc24e86a507b6126c18084f10605127616e82e905961a941ed849d09361174655885f10c22194437886310a621b442787d918221a0436385f709c227c45b9c6730562226c45a80950ace0f9c24f88b093e31bfc5b989f095ff1a941ed873106020f6c352849d09c21a941ed8aff09350b1637f830a824b2a4c162824d024913ae0638418824b05f4180817d08ba0b2c158830b09da13ac0e482630d0e2c6c42f886f0f1e0ae415b80ed03ae32f401a8125193a32ea65ec687024e083410480850b5e063c5cf41c985ba24cc45181c909c132ee45484e09973167c3694c9f84e2292635081e905810b1612682c48c87323435342c58d4a0f6c64f8a93058a0c040bd816f14910b1635283db058a327c33882e905ca13840bd803506161c0462d83830c86125c1b58a10858b0b7416283008c9f0e0c1c7864e996f177c29a4ac39586201a65ac01f01c527b64f686ac996709341854ac38d3e0b8c12586e9175a03e415f8c770da90b160bd812305891d56374860d0c9505ae024816b0e4e216c3aa4a9395862a4c6344cb1809a012c17c4a938d4a0f6c21e8731004a2a4a657c3a3073e13ea656c9ed0d5532ae22e8b1b18b2251264dc333083112761b0836709392bfe21e87310042))) (q (q (ReplayFast.packedGroup 6 0x362634586c483c70eb40f14d87847218d26c2c65b0a4d360e206865716c5360619684109aff15e433b4d7d8d2e11fc35d4c03886a300a6bdc4a909ad203e40785429af30bac2d34d778cae35526a0c58514f52b866ba8d4109c205bc57083029aeb05ec64a4d738d2a1ae26b8c46d1adf0f1c1f3840b1adb27dc3f14d6b8d2e1aea6b4c3cf0cdd2f5e2ed86b917ae198c2964d67886e1002142c26f0509359648a86871255307e0448479183e2c72210c42114710e561da83949ac708ac0f64d6183422a9a6afc26b05452d161388b449abb1c1c6804ca1865e1ea43da4bbf8cd6328240ac8150712218a0dec4e105460a940de8bbe9ab709bc5ee4d598d8a29943174a679742299c3184d5793fa219c3544d5589521b126a9c6a914ce18ba547c08908f22a3c58e4d5184aa0c2a6a7c865171a11ac5c58085050119d621386748e93148432d83e48b2f0adc15c859701ea1d243dd4a839506135a6a6c3c708d61a9c42f886510d22f545c687fd07ce034c047891294ff069c53f8bdc9a9709bc1404d498ed222f26a3c46b151e1a9a6a2c3ad02d22d1a0aec0ef02ba044a53bc6370c620eb41d48a7681a711ac1e384a9185a103406984da9a871b9c33b4d4189c20c1269fc2cf059a1c3a1ecc3d91a7b09bc3374d3b81e204e2547ca8f10c9289605088d28283094c5124135826a050426d482b9056181a69cc2690a0a1f3a299c1a70a6534de1ce839909fe14342a1896a9a6b1ed4282870a9a6721f44628a7499c709540c448298ffe34046718a748b9b0b44363435f8b9a0d7c4144d318bf61b1a697c3011956090a696c13b057134ae05088ce9a5309ac5bb827f034e028445e4d27872e0e6c26b4d2586220c341f24d23872e0e743174d218a1a15bc2974d1f92ce25444488a749a3b17e42a14a098596138436484a11411346e3cf87a50965338666b8ce10b7a1ffa68cc26b05d20a8a68bc26b1a2b0ba41524d1392f20db2688c95d06d9343e18a85329a1b176c35b4d0b8bc617ac684c97106d9341e48685db1211341634a8697197d340e46e85eb0bb232fa680c2d905ae304a5aac8a916a933fe0b384de973f18dc5cf83ad182533f66748267122d33ee22f84da99f31b8c37b89a699ef0e5c1ce863490431eec38287110f3e09a4410832099eb1b8c4bd4cf3875211a426b437787ce0ddc1f4444d8dee1bd44d04447879203c42338447089933c6188830d07d133be371891299db17a435e44478792111c1f341398792117c252844c826f04dc09c86c899d70e741cd86c499d30c44189887e99cf17ec3624cd18d1a12b46684b9f8c6e18c41d48b9e99cb1a341698ce38c021b1a670ccd70a520c5c3ff4b81970214ca66fc7d110e533762de87b497f709ac5fd82a699b70b2c18045838b0610a433d4cd98bfa1b123e5c3af0f961d9a66bc5b10a06148a66ac3c908be0f9a669c5fb0b6218c2668c2d50d9132061928c8096a725d45a94ccf864a15bc2964ccd81da128422d4ccb94ca18c2664c6950bae1af2663c30b060a0b9c1214cc5933e264c1e38c7499870ec438287c29983179c2eb8cbf92020db265ec59f0b4d32ee03882a6996f246c1b64c9793ee31d263bcadf0c6131d6044846d07cd312603e866e986f1a345b14c2f8d1a2de25eec1a704fd2f2e2aa8559046616525d4c6c5147e102a114c2290b4d2e9622f84690f752e7e2fd87fe96f715dc33d4b798bfa1b1a5b0c70f0f520cc25a4c14f02ae116a592c5e30d7d2b6625284ad14e92b0e0ee8509031921be4ae886e949324045a946cf926621ba20cc419082e1b3c33485548ed309bc5ad41e3875229d2000c0010ed2078a516c3330aaa19a4209486f8d761afc34a86970bd60db2436c1d91401218e33283fe90c3253c4b1888f1401217600f805290b70b74429c24d0601214613a8a4906d9212e351845a9093143c337484784e20bc4592484584ca1c2a421c84113e208341c6840290830e3c1c58402907b1a8c08382c2907709c4178882f8d3e0b02413c69f15b12096281887e9047129425487bb0e1a1d6438888218a0a21fa40fc27507a602f40818082903b2bd402980f9057d205633284008fe719b420141c98dd207223ebc687173d1e6e34b87d6866b0e8419a433187320cc2197c399065d0cc61878330865f0c3c19747778f361dda3a4c79b0e910d7e3f9835e80931fcc02440018fe600023a3c7f30e8d1f2e3f987ca8f5b1fcc3d647c9905e1f221e6c84b07991d9642587648e6f212c39b47a990961ea2399c85d0e651ffe42e8b7a8e0f217438347ef90ba209a3d0c85d0f411c5e42d87168ec3216c3b047a590b61fba3cec85b0f491dc63ce87708fa3214c3e8400d90a600323e7c8630f9d1ee643187b88e57218c395479190c61e42397c7ff0e5d01763ff805c8fcf1ffc3f347bd907a1ef2393c83d0e4d200641e883a8fdb20f440a47c190de1f02226c86f08990636437818c8cc3211433047eb908e19823e9c8490cc11f4642186608f9f2104330459d904216723e0c81d0b391efe412859c8f7b208c2ce47b9903e1672285c8010a1511363f5844c8eb71fb422643cd8fa20f323acc7d307991cce3e783cc86ff1efc1bf472f8f820dfa395c7bd06fd0d7e3dc835e831b1d640c647278eb6063202ec73300b9012639780488e2f1c9c024470f8e560122006c7170019) (ReplayFast.packedGroup 6 0x1ed438585050a4614942d78315166a100a637c0030562250258bc257048e2c5a514c0c305510a860dd89330af6009421b8ae703a6095c51482a0981f02fc5564b3f8a0217f42a281ab09e300940e641158006250415682b1122a228c08a85630ace24f449f8025181d04560018941055a245415888a30ce6213442c885717aa297c51d87530ffa045463780031282282449c8673109a2f5452f885914761d4c42b87fd022a30cc4a184f102b6136c2508b3f0dc61a4c36b44f18006250415689150562228c339884d17aa297c42c8a3b0ea6213c42b87fd022a2b7449984f1060209641268247127e238402985bf0332030c29180250cba038c5c9c08504f913c600189410ce621345ea8a5f10b228ec3a988570ffa045412b8300822b282449c800312820ab448a82b1114624cc442892f05961384174825702fe007c4a286b1126e2cfc5b184db1726135c32b868b02be0e9c20688050162009c071808504fa04540ca819d09e203da619ca09127211cc6198dff04b236b26ffca09127230cc2398dff1b5b24fc2dd86af10ca294c6d64dff800625045048939186611cc339884f10ae283c3fe86ab0cfe1a044a286e9055a245424f82e902b61b5c2508a209b5b000c33989409867000c4a085630ace24f449f8c330562228a619c2590006250401289df055a2452504c00312820ab41588915114606046ff8943087a0a8450485630ace24f449f802513bd28260c0843d054228225b9cc33164128265b989450d02000c4a08933179e19cc49f884d109e1bfc52f8a0f061236b45044dff8006250415888a3055a245421e86f7030224cc150830919321382150c93304ae091c2708053018637dc07281c700ea0a82596c6931b2e2cb45d682eb175537f66368dfb8f3e0c7a6fcc61505d61b526fbc0c301d10866075814701cd085610c82150a8937d60dd80bf055137ce01281d49bd706543854ddf892a376e2f086bc9b7f05ec6df4dd98c1214444a44dc98c1214442ab4dbf82de014a5d5cc931b2e2eaa6dac179061536be174830506062bfc30d4d79889e114c6bc86d29b2f183436981570da9356e2c6865095ab008c1a74003800619d44a2473b95aa1aba33ac58f1a85000e5be89430d0236fc48a8ddf055623ec001824d04b237cc470893f0dfa170449c86a910be21944348bd5171a1ff4588893501a636d2001cdbf122a19d41488daf1022000c2af85790b0a37646cb40038cf619d416583011b7e24546ef86751b5e1fe45be89430d02356c3548865171a19dc37e89390df624fc39d82d705b20a4c15588fb1262056c58889351bd237246a280db0006003a6adcdbf122a377c1558d5b11f536be6df89151bbe0aac47d8b7d1286283c6ed467596fa250c3408deb1b5e19d26f5cb7d12861a046df89151bbe0aac47d824d04b237cc470893f0b821aa450788710dfa1b045be89431bea31c26d7cdd91b5e2d3436346759b7e24546ef82ab11f62df44a186751bb72e846adcd5b183624fa33acdbf122a2df44a186c11bbe0aac47d885f10ca297c5c68c711bb637dc49c86fd0cea37aa6fbc6c1099a10a459f4df5983a2cfa6f5c431126e37ac49a4daf96fa250c3408daf0d5137ce6bf893d16fa250c11c8259127e356c2fe8a670abe19da6f8c5fb03c5378e2b08de29bdf16ec5d04ded90122e8258cca0f13ee11ac58c8c2c9bd737a41e38b7d12862e2c61684791272230c37e817d061537a60428d4a88330ccc20c4de788d6136a540c6c91502136a665cccb0d8d37964388add0a41023604687069bc72de42fe8cca9bc3297c6aa4ddf95a6228a6e7c68518e6373c3554daf96fa250c2c585851b5e24fa6eec50d037d376e5be8943128a1a04363867b1bb315e42c5893d0bfa24fa6ebc179015203926eac9f707c9374e165815b060137462b6867a94b717f452d4a0d8dce28326e7ca0f0fc51f963f284d69b9b12ac2518a749b7f36fc5f74aff828e052c57f4da382f605bc2708da29b9717043574dc996fa250c56283ed126e11ac21389389b8f18046e2c5fb14e931061e3846b1881370e1e3808f185929b653686aa9b7f163c37389450dfa24e456988a316fa250c6da86fb127e101c59f8dbf1b8621c44fb88770fce1ff40698b0f1269370e5be89430d0231c46aa82cb0bee17f4151893d0cd615e42ab4dc18b0a068c0e74dbf96fa250c37389450d021bf449c86fb127e36d456988a3037624f42fe8d5510e221dc4fb8a0f0fce1ff406989351b7e16ec49d8585161d36fe5be8ba1128536f60b28a209ab72df44a185c10b7623846ad893a9b7715e42ad4db9941e1aba6dbc1a50a5d36d660e89369b672d345d04a5b96f2296c2a44a6b8d4e29ac26b47e58fca102a6d8c5610bfa3032162c561058936be2dd893a9b5b11743554dab987a063c29188090d5d28fe6aa8a3f082130ee0558c3a9b530d346d3c3150a41369623586ae95ff2bfc15247d38fa621fc51d87d510be09f41f5851f0d59368e12183029b431af4331852e9b0701c420b478987120caa3c3c7890f0e1f9c4398d829b3f11b463a8a6994d2136a520c2a3054e0b2c0588a410d95367653483e49b231a246c84d9b8c021b2a6ccc3c70815365e49e8b97127533762d88cdc9b2b0f3c1fe4d938bfa2de4365868915b136463458a749b1f196c2a14d8d8a2219ba6c5c47f07fd)) (q (ReplayFast.packedGroup 6 0x197c73bcd9d04f939d65b688789c5712a46e18d6d9ada2e6a546c6fb1329188e31186fb1219188e3388a8d0c461b9c48946239622240c37e890708d6188c60e89049a8f39146a38bef0dce315c37d8e170dfa399c3388e2b151a2b4421a84291cd238e47144e2b9c8a351c5f786e718ae1bec70b86fd0de20aac4958ad1086a10a47158e2898af315c4894e7390e2283c3534e6f962224726a3cd4717de163c7228e6f162239c6378898a9cdf1bf433d84350852260413786e716b72d6c72d4e5585a230ba728c0a507fd351e2c7867b14862fbc722843b0852351c1ed86f104de1b9c4444d4f8de226926a3c1a1034a353c4a6888d12be247c4c7899111d211ac2e3826f05021b9c37d80850142266c4ca88cd0d02395411e823b02ca1aac6a38c7519aa29b4637885f063a0c5c32d84ad1c9629d46e3870703be1f026a7c3c71a9e23ac4ce826f0b8e0a0437380851a56269c23c8e509cdb0a040428c410cfe1a1c001807300ee0b0c163866f0b5a39ae11681ec9a9f1b9c37d8e6b000609b41408d4f010a11ac62086af0d022bac47b4e6b88d61a1c355826f1a9d39a648e82ab1205399e48382ab124139966ce8b749cc735d418182cb05c62bd44be89611c6a2592730ca3b16e9397e16e83029cbb0f1c04484790b8e308272dc98d12fe232c72cc6811c2712a47094e578d02171c7074e55971a2194729c46b18b139463408c20992f325c3f14d9f8952367a444c9c51332262c4d2892b078e12a4155888912221f8c4fb8c7516b623626cfc1651b3d393e17586110da939167228675117539362dd8e469c97340460984ad0d91392635388651536149c1f08a369c8f14042b085229c8b2fbc72286f11171391658888ab17de163c33d843b085222bc456846b0c461bec45a4e4388ba056c26d4e4189522f5452f8b9b05262d8a71ec5af0ca5290e2c78a430ced188e34084a90c45290e5218c1b116a30744568ad1086a10ec45588af0dce1bc445d88b91c731a04254846b0c4738e46aa86270c4629aa71cc87110ee283c3fe86a70c56135a706c5bb0d023832711cb111155290e711858f0cee290c718c6e70df626fa521c58f0cee08e433d843b183a388c0e781ab1c0238c43408e371c7a2a9c37d8003132a25c45218e389c7f02146204e3d8b1e19dc71dc6fb12e224341558e399c42249a71bc6fb134138d634084a908d62d8c540887101b238ce4fb8b8a9c4f1bec4c34e239c46163c11c81cf1c0238c470f8e26948702d41688e0914862d8a718c58f14f6387c7164e278b1e389c33b4e2f92ca25746f089609c5b25e448882ab1c4224aa713c6fd0d822c442c7823903aa073c70086811c4e19ac33d8c1d068e14c46a68e2d04e638a2716c2731c5535364818907120a24242dd8d4c9c570aac48e8de1124138a648f82ab1209389e34086fd0d822c4470e8e251c52240c483846b1c4e24142548d4d0c4618ac5414e278d0206ac21485831c4e24240dc85bb1c1a242a714ce250d0206ac155891d124211ac6f0891f0852160c7138923037216ec4928e0d9c1a1a9a713c3d7037e014c0658b229bc31a043608dc31a9a1f543118de09c4b2404155891a9c3b1bf4588858f036e06ec70e896512da24044ae8e25054a30741658bdb12c138962fe8681019a25846aa88710cf627dc21a8dc312b938762708e1c9c47163c11c81cf1c022fbc373897d1c3e244c155892d1c4306dc702c4e100a609cc7024e1f84de09fa70ece0500a5386e1d283a30da538660298b4b0612052c36b473d8e7a036a70bc9270556243270ac59f0a39384e239816514d938465078b209c1f353c3534e0d8bfa217c5028e069c1712a42fe8e07102e204c3f388731aee1032704c26705a20a5a703c5010ac21512702c0c90549380e2c78df29c03163c6ffc02303a937d60f186270f8136b60548437080928ae515827c9b3b1e043be8a1310ca1c0a034c1cf00d20742127c34303a2074c12781a897db025404388aa8e1336742bc867b03762d0c13982a70546054c5f68dbb0aae0d0c28681d103a606a4113870897db06ec6bf86fb00f92ee6340847314d91b463408bec80fb09cc15182350da20a9c03e8dad177216524eec27313b936b6335851105461b442ca4d9d83762fea637c68110e221dc50787fd18de2c84355847311d531be458899d132205942548a20986709b41614c0b91920db25e4cd9d09ad2e7637a8a88967f05145e44b3592ea17842e9836c960715ec199855a94131a643518d12910b30a435346cf8dd22c0a341c6830b6a1aa21f4c3e90543196c290411588c6129426d40dd98de228c6198943141224e408a846d126a11740018941055a24541508673109a21644278a0514be28ec56e8885166a09f412f86590cba148c29285af062a2cfc47086cf0d7a24f433281bb08060ff406e82a6967f0c542d78c33128616fc49f86f518161ada367c6cf14e21af437a89450cca24fc2fe83fd1aaa108c49b4b359866250c0c7819911c2093436786e30dea251449f8b35167e24f259ac933037637d45ce81cc910b282449c846d126a11c4231845d1866250c0018941110a24bc4988085012209ec59a893f0dea36b469ac5031a690a8600189410ac60a8449e4dad8ce6213c56e85230a4a16bc18a86b70cca100a59ac0031282221449789310ace19cc4278add19ae) (q (ReplayFast.packedGroup 6 0x1e643ed800304ca23ac1268dc1034606dc7008e0484cb023c612846508ea17045d087d710ca065c5c682650ed91f6e13882dd054a0a8c0db8e83049a095c029881d029a30fc0f6424f8b1e29ec4d2850114ce023c4b2858f1c6e268433e82590852263c1e3824f10fe1f545c5847915c2233a127c98f078e098c0018ded1cc6233a113c5fd0b7615843ed8631059620d41518a050356381a03ec58f00fa2d5c457407d81b219d445d8a571162306c45a8889162222ac03e868d000609c460e88ad18461c24459407d916a22c45a788b303762c4445588a90b1e307433b867b00fa22b425483c7148217dc2ab855b0cd6093c15382a30192089c0294a4194822ea43358bf4969f2c4445585010bfa307445683c71aaa308c438825f0f9d22264508675117630745f786f111722c4444488ab10be394a52bc58f0cea22ec58888ab14ae217c7298b4e96b717a40f6426586421e7c38285070fa209946364a578b062c444558675117622b42548bd514be22245cd88a101622df445c8c710596067a444c8ad0cea22ec2c78b1114f622ac45c86811c811d46235827b0d5e2e3c61640d98ea2163c5a7875101b22d6445747db8d0216ec6f140d98ea219d445d8c1d115a036471184a90fb628f45cd80b117b60b2c1498a5711411f6e23584a90d0221943fd88730d4e135c3108d548ea3163c33b8b110ea21bc46a1888913891e664c789811a9e233c1e38dec8ea3163c3a886c10cf610ec33b826b01b2307457d8b7717ee063c5ad870900e22fec52b8c6f05961e644cf87db13391e6671a846b0f32264a5adc0a116ed1d462c7875116b6350c53d89c496b71d445888889983a163c6a18b59133626344d38e1f034209bc7364751983a22243a8891f16b2248406a8e6e94cf17f4533475191121d445ad4d5d81420a1a5adc6c1183a163c58886770dfa09bc5ad898098df10d472d898094cf158453347519112163c60e80d905b62d5c3408751131e0f1c6f68ad18ed2233a3a8c68108d603544a6888d12be1da4466808902ca2b44001826d1ac22a9c5fb88e9031e26442e08751174230845368c6f005e00a4016885f0cb60f242568dc710521b1c3e081df1ab92b460b2846b0d020b4458e8c1f1502217c43483c9095a297c3fe8ce50d8e35144ec8dc481ab12a406a4889983a163c588867715a239c421d8d4f14f609bc1ed86c1099a2222722c2d1186d38fe1b584989c73163c717ca7b1255299e2dd8a669c5717dc3194799831e06943cc89909c23022423c8af107cd383e0c781a51c8e26726f6c08908f230926b6c2cb150130ce34c8c329a8f1da446040d98b1e036433b4a4388ba1aea06cc6fb148503561e380d501b2035c6b68c2c94871bf471b8e311cfa1a0452188b51bda2a9c0018b11130e38d46a382d1124d37b637e8e311cfa38dc34081a5034226ac478826f0b8e37b45318e269bdb11ac7074d479c7e30f206ac46b01a9290e60e8a8c9013307448f42db94862fbc6a382db183a202454681a51cf638c46f686a51cf9035626d87f70ff22f544fb8b9b01aa2e2a6f6cb110342163c33d843b1c6e09ac37d898711e226f42358e569b670e2c1954dab9c2221c2404c58f05b6351c33d843b183a290c0d28bef0472187403e880917f5308e1e384a9068617f40d58a4097f709ac37386f117f6353c4e289af133226dc0d5834290132fbc6a382db0b1e19ec21d8c1d14860694588818f0dce2fec0d58809136226744c18e391321202637382390c3a01f42c7867b087630741358b1110121f6c4c68981068625fa3edc79908d611e46958b768f33158428085bb0fb61e62404c6e70c3a08e44dc8de1133e38e44c947db810a36aa16dcd4717de391416d8a428f3316ec726880b1536188e509886511090b6e3118239184639d4588818f0dfa1f6c34088090bfa399416d808f0e8e260c2c181a312fe239c6aa85c11b651d1e2dd8ded1c990b6e11c8e650bfa1a04588818f05b61f5c5ba85bb0ef21df452f88651aaa2c6c23589830b0625fa16dc18f1cc208e47328b110512163c001827105460a940d581c3036e02c416d87471d062b942148e2e8e8f232c2358e2b1c1a23342c188d085b717f4340816508e61aac42f886b14be1d4c5bc86c50226085c0a184a501ee0b6c3a387989ccb1a04588818f12ca26040478e611cca1f5c0018271054606ac0db8e83119e11e43558e0d10ca26745c685831716263a741cdbf060139962e085bb11d6068c4ce4e618d020b2c16e8b790006398443c480984721f6c37e861d1bc2202403e899e9bc32c4403e898490131a040c7808f08d63784732800304e20b7415181bb1326160c4d485bb1cf230823edc6fd0dce1874588898d134e1f6c03e89b88fb711ac047818f0fb6370c4cd8583136216ec726880911091f6e0c787db171a27f44328e4d1362068c6e588f69ceb39d437886e713893a0632c827c868717f47038e0b102602c443982a505962e9a03ec58f0cf606ec0e9834300fa156a73acb111ce2163c37886fd12f2353c73a89b703762f065e081d29ceb023c0c782731cfe0b2c16e800304c639d46174e7f8bfa0a9405880cd00f226642548b9b147a21cc6aa867f0d1a2f4c0014c239c62308c73ec6fb0de226f2611c6230dfa308a73dc6fb1355308e5888e271c6e11ac340818f184611ac0478c2d1cf3) (ReplayFast.packedGroup 6 0x2c2d784631206061c48485670b7e16f42d8867311ba2134427824d140a297c4fb8bc1095208544828db1121609960dd857b04ca2aea5e0c9010d8a1b2c33f86570d1a0b2c63a88fb060222fc3cb8dbe842b12a42528ca0830f243c24e8215121615940c385f1035621345028a5f0a8a152432a832d1aaa1b1448289fb89422d62005c49d121e220447e88ff0016242410a890b0aca17c44268855140a297c40081870c5e18c40d583a9075a151432a85070d8a1b1c10b8ad8830f24040c34215920206ec0c3c18704ae091c70241878b0e24045e0400b893a240444088fd11fe159c00586731206215440086310472061c48581bb0af62f020c3c5670ce62154400862f075a0ea4318884f15ba213452f8a0517aa0a242808e070a861ecc10a81ab030e364c0d982cb0ece0aa43d6804901620cbc2568b9a84cb19ac0dd857b04c9127648085fd13f6242c33581bb0af61272005c5670ce62154400884f15ba213452f83db11fa23fc31783a919661b1432a86890d16148c2908705001637ea659c4d3099e389a4fdc5f70bfa242c0dd857b0aad1276151849d04c9118e2668cb3117e05946d18901121e27ec4848e2708ba118c5f1c67f0d7927ee2c38bb5170a198c4fd86bc88c73874487888111fa23fc266861d08ba118c35e866316de341447d8be3064624142548e29121231ac426885714be1ff46aa8cd119ca37c426e4e298b0e14b2713c5670ce6213442b8a050ffa136c25084a9120a107c51c832d066636c44854e238b7e08ec3184bb5864e161c5da4e1d8d7e1ae42478d049b47243c488868108e62f3c6d186aa9967243c3608e1d12221a046598bcf1742368e48488650b0e0c9c529852d0be214344854cb38c3a1c044888901196617046d188dc9c3b124c35e86651a0a0c8c05184029967187448887010b8232cc46e4e1394a617c2700c6950bae1ae26f1c2cb186d37864098873185d286627f865b143214c2437c86f11cd3716336829d0835370e3358caa95bf16fc64b8adf170532ae2708cab00a5370616e82a285df09c40db82ef0545355e03883fe9a9f125435f4d4d81a201f264bc1990b7e391a637c24d1b8131b60688c5780fa30fe61f82ab056224a261fc90f055e23e25fdc18f04f92fd61818305048e36fa5a6cb4d185d2f6e34086c696b30f5c066841a96af0a9c0a982a2969f1a043624a9f8b3e194a546c6531c2a194239dc73b187916762fc81e10b39295e185830305d636fa520c3c708f2022461049c986ca38fa444c6ad10ca2e3454d8748901f066413e48098d0e355a3edc80f0c5d1e664fb8a0f13911cee0c782268b070594239873a88eb06dc17a82a2849f16ec28085471022205c50787e70d52195c20742278b76355c72640d587a601c4201407d8b1e29ec06a807d01b319d45ac89a680fb163c33d82271622036403e80d5085219d44c6899b138a2fbc6e18b8d0ff621943ea8a05078e11ac047897d1c622c6c00182710fb60b7415188db0e1206ac0b28e11137231045a386550c4218a42a240d981b2035433a8912844f035403e80d90b1e350c62b40d5844e03642c780d50d0211d2113c0d50d0201f42c782ab049e2c442c182270b1e2d6453d89a48b0729ec4c5424f81aa1a0471c422780fa0354340868d0006307432b858f04e20b7453d82a512f2266405887db09522e6c64b88d881ab01f406c824f044e160c155880905562c44734858f01aa38ba2c1c07d01b2089c1278c1d1c52160c58889028b0703542c7847594f624421a1c1bb054d0b6e73c8c24844f2fbc127807d01b20b6c2c78343044e11d444480d50b0609cc520879904ca0a9c06689608f33068c11386fb162206ec60e8798948309cc444858f1481160e2c188898df6163c53d8a571112073a2c1c58f01aa09cc2c1857d031e29060e78e011c3a38ea2c1c2730df6163c480890d120a09942c181a91c023872444c9111cea26f223ac2fb048e095c2c78a7b08ea035413982a5019a2584702447592f23812113c2730b1e29ec5888e2712ba262c37d847505960bec2708de11c02089c5bc898310e2068c50788e70b822e8223ac58f14f62c444ae898b054606ec0db8985044e17f44c1858312fe22246aa8dbf10e2283c5d085c110a6239a1a1c00304e20b741518bef0df6163c53d8b11049e01f406c82db068610a42c18cab148211d44c58de11c4e089c4c14a41836e095c0e38ae500a511d6520827105ba0a8c0db8a8d153e089c48689710fb6014c23a88d4953f09c416e82a3036e06ec485896d0fb6014c23a88d2951b09c416e82a3036e24244b487db00a6234423ace011bda063c32f8474948309c416e82a30376163c53d89bd1cfe26da1a1cbef0686093a444c98b12fe384c465434384e20b741528079054606dc0dd81ab0df62c4403e80d905b60afc61f81ed049a0c040a38a5714820d0c4448a9e94af1bec2c78a7b122226f47168e751c01290606a8a8d12c2264c1138053132222260d18e008f3313343608889011e1e62444cd4d12191e6662089951322089c4c9457d84c611d21a1c97f130e260c1a1898488eb023c2358e7684cb0a8c0e9802309c1093e1328b110b1e093c5ab8709133d099603e80d90b1e2d5c733424f80fa036416d858f16b2241c4c0894f12ca258c4478a7b134a093c4ce85830afa2a144c789a1078e))))) (q (q (q (ReplayFast.packedGroup 6 0x31a470c80a9003e248c56d891d0b8e06642af846b186a39da713c11d0dea1afc6f885e11ad632da6e1c46b1b85388623583ec9c17246c705891515ea37f2705c91b092e24b4705808511be096418586f50df624ac4948e1912462c844358a3b1c3a028447c4e1d84c6203a70ccd3b11f2026c6344e0b91be047448d8131025638641c983871c3a24ac24b8e0b125a246c5d6805306160c0437d8235125219342af8581124632345904e1d8dea353a70cc11d007a04c2705c14f1bfb09641804df18ba61afa52bc6e90c161b6a24bc6e914ae125c0b78bac823b04746ebc8f91b9b042c6a34d738d920884362485d8d4207ae16f81eb0581125e185830504ba2d2a125c43f0cf9072648d8b1b18b2072448a411d823a31ec1258d730df624a408f891d0dd224b434086ff124204746f8845d0d56217c52f891b18d2096418082cb16c6247c2118dd701d6054c42e424b9ae61bec494811f123a1ba449686810dfe248408e845d04961aac42f8a5f18d20c041658b63123e108c0608dd6823b09dc0bc88a1023a1bec61f411d9ae6246c6df816f175a05f44908179114204740bd82770d4a11746e6836506d6125c6fe89151636217c52f830305962d2c4968c37123e29f461f4dfd95ea07ac15f4dfb93ee283c4424dcd9b9a35ce6b9892a9be3028447c8d73125637c437d8929023e37d648e80a918d137c60918c7a9b9b373448e811f1bb327fc4944dc38b8e06646e341c9839224b26b9c6f5090612546e18d73196d37362488481196d370e1c78dc29b8f1a1c5ba8a150d591d062d287409b87120c39cc5d3196d1cb62e986b881771cb439c80ba9b471a043418ba10d5617142308a74984f11e46134d798bca17546894d5788fe1ada411cce91045093e2b0824e9a77069470f4d0b8d3a342a10ac30f042934ce34f869b0d3a2db22fac46b0d021aac42f8a5f1aaa2f541e384a9081621945c683e510d21ff45b18221173604fc1ce801109b6135c02c870f0f520cc41b887170f8617f41d845ed8bda0d942fa48238736208a410c30d104128066788a00905333ac4144341872e0d0253bccf714ed347670d8e189a170dac6bc4ccf873a371a0f1c39703c51a461cd8dcc888f1a442234ad987362b6210ac39b042932ce3348d56965b0c346fe46df8dbe2cb257fc8c71a650bde17b8afe99431a4469d4ac384d22b0a06bc6a301ad32063748e4e82731a2c09c4c798a1a333a636c5dd1901006e025801a97831bf471b4b998ae637625c9c5d91a152c9637a8b2496db24cc1b64a0992ea0db240fc09f103d25063508a088007000c4a04b5b87921c443d787bb065e347241ec69110fd18ae0f482c6893b0c9c20044638bb21ae21a0c62b1be9035e083827506d620f4059ce6b058d002e6368d4d00160ac41a0894105ba09c43ae8c6d1a9a002c1588341128209c416e80b3135a265c2548463136a0cd42fe849d0fc61fe44388cd9169e19fc32b89c1081a02c406b82c115e6136c22e8cc916b61af224ec587132e0b744fb8b6d1576095c011834f00da0c021a0cd4d00160ac463680b3135a1334068868d068212744cb858708c626d419a85fd19b221c443b89f70ffa2db45c9802306a20d3c22183a707a62a0c26e845d02ca100c05188d697270ac455d4b6d862a0c9c63c8988957725d42708e2118f912761a0868d1a9a002c1588c6d016626b424e89b513ba33640db887914761e5455d89750b0e38145abc2571bfd2aee131818f04e603341eb82a505960ae40768b9301050d0600582631a9a0ac463684a10952265c24e89b50682063c13980cd07ae0a9420a82cb083e30bc4c48879011e2db21a0cd4d18da002c15880b3135a12a44cb89dd036e12844ba8abb195619ac3368dc5053a105419c83410a612aee6a68c6d00160ac405989ad04ae008c51fc58703a927e63ca8b948f3717a4107449d92ea09920c3c2dd093902ce158818708c626d42fe85611576265c059879b04e60a9a3cdc463136a17f42b08a3f1006325c4798abb132e09342808975099a1b0403c8b990cce0a8c5ab8c2309c213244c48023039a063c726852513820c543cd869513f203525ccc463136a17f42b08a3f10062aec03c87f7132e1d2c28086c117a6250434682631aaa21c43e783c5078e26244da8c9711e609342b085010a2a25d430e8b9909c20a6c011866f039a144c0c785a10b5a393410689c1004e00d435e88d708ba059404381169733133418183010e02056c26d807108ba1af420185af1b4d02ce2fe8561147e20d43fb8973112e255c0d58b991c16204c06b80b310e6136c26e86c5169e1b2c22e867f0d121a2c4e081e3042e313c3184abb93ba2e6440988730d8a19fc346894117a601e45a24a3f940a297c5cc86c50d961a341658941093b09c4151446392ea06ec2bd8265132e118c270802304ae074a231c2a9054602c433582710ab2155c4a0832d0bee1a3451f42658af606ec13241878952265c0c3846313b9099619982650ab2095c1238dc288c712a44cb84a1035606ec4da85fd0ac2381c4088a0515ba20d47238631031e08e406683d716b2311c20a834103a9061e2548997095a12944ba897312ae16fc2de85b111e608543dd824d04ca26d46d8881313ba06dc439897512e6225c0668e05168a01544a08ce50e25002e6a68c6d121e23fc47e8901093a) (ReplayFast.packedGroup 6 0x246a1cfc41b12fa0d841cf886514a6177c1b389751686106c4be85df06ce25d41b0839f10ca294c2b68c6b12d10e7e3438b1d11921aac20d897d073e0e8c22e846b12ca1bac72b441b8bbe0d9c4ba86a50c3a0e7c1d186c108361c045b68181087224044f0895d023e13d221ccb6d087206944f98a2312b927ce5b689f3087132166468b1c96db10e44f0895d16da213c5078c5908f223246428d33120132161b38e6512e92db61b3897508722db433949e1887227841d0839f0b0e398a394c7290ce527862ef861d06ce1b04352841b085e1c02275c24d031110e64f0896888370d9c4ba85df083610e448084eb13e625a464289651af310f432049f386ce25d40d28aa7126635d44648b1d10ca294c339836716da25d2275c4391202106c1b389750bbe13ac4f98965190a25a4699c1a51ab932163408b938b76159c70c49f388722404275836712ea22a434085df073e0e8c0be830b09f2093422e88e50b821a9c15788651236294c135867317ee159c4b444eb86ce25d420d88a90d020e841d188c9055e246c6f683c716b2258221cc41b087225841b38975023e0ac445484eb0bea2592275c39f0746060427c443986ce25d415682b1123622a421584ea8837257421c896113c225a4642890106ce25d44f9843912c227844b48c85079e177c20d8b931152002c4b24c8587420e8c6428b59123532160d28a23115231be1b382af12e927862ef836712ea19d63408bce88730d9c4ba86810bbe10e44b6856d179e25a22b6c3a1074a14342b885548873177c1b389750be2177c2fe8681073e0e8c426884f14be283c6aa8965085e35e4279442d885a1dba210cad700f90d9e1b3867512f90da63738b5c86cf10841b3896d0bbe1a045bc836910e206ac50786a90b7617044b48c6f11c91086165842112fa0da40d5829118fa246a210c3a3074a1b9c36d436986ce25b403e836912ca1bf44f043698bbe0e841d1836912c21084216895d0ede11ac706896886d317d44ae84390b1e2b921b3c5df07420e942b683671b7615e44b4891b0aaa16ec331866b1a8635fc33d897d0dfa1a045d0896510be297c60e89611c822d8c4ae82cb05a224cc1b484391c4a22a21b4c3691ac2358c1604b6d8bbe0e841d2855f0aca32125a1c5f112d90d9e0dd857916850a16056828486c30da41b3836116da0e8c1d28d3305c61b72727c5c10d5102ce05982c288370e841d1841a9c7f05e41804e3789522e6a275c3a1074613aa70dc3a3074a1a4c36e431986322b626e9c65719b135e622e8c589aeb029c143418d8a0a06322b6c56d1cd1278621f864092e32f5405884108bbf0e941cf85df12e2278412c864c995f07b41604b9387420e8c20e8a3893c316344b8441b818e106a37cc1a1050d1bb60568b768dcb12a45b18dd309b519161d183a51cb519060c08cae8bbf25c41b38645172635e412885df12ea162c4f086f90dca25944be8e370bea35d22efc9710c8a0d9c5c98d791c9e177c4b485af1c36190471f896d04a2073c0c787b3153621943764e1b9c7e25b42b18e1a9c9f25c43228367172635e412885af073e0e9472786510abe386e5e6867f0d02386c4be4e5b85d21b6a727c9710c8a177c1b38b931af2190472789011cb6213c735891b055e2ccc01288a89cd739ac4b44e4f92e219142ef89691c9e0ab448d8e6b8376382c4b64e5b941e16bc6b089ef1265393e4278a0f12e219141b38b931af216bc376c6e91c9d19164b886ed12ea191472d4ae5804a2b92322c6410c8a0da41b086f50be639ac48081a51cda0752642cc8512d939b60d2802511520abc57d891a9cd7190432283a1073e0ac44548025069e14ac1588df31151396e4b8839f074a09646ad46ed92e2396c37689789cb70da41b086a50be61bec72d4e6987420e946424e678b02069450d4e65856222a2731c32706952ffe2b18bfe9cc32bb42914e5b8b0209644f04e5782fa13e238cc71910ca2e82729c1bb1685393e5d0897c9c7f15d45a14e3b8ac62f3271cc2ad120138de60e89609aeb2c444ae4c778b7e325c2b08c7697eb35d457a8bf4839307247234e358efe1df44fe886517b138be43886c69c5b083410485af031e148a713c9ad137616ec4e04df595c61eca6ecc9bf194e26f26ebc5bb0a51320635c838f0d7530d6095812f00c200f25b4c26d050117962f486970d79125e6fd884e870b0b8c41742bd85be0afa0e4c5fd18ed047608e81c905fa0af46ec437d8cce32020e4c11d02f2246c0b78bad06061bec0e48928857b04740bc81c998d2375a0a7c651070a192a08ecc3504aa0c040a78c3504aa047448d8af5006a04b415e81010bca175465b414f823a37d409580ed186a04c401a8915164a24ac5b488f904c6359412a81f10c3a246c48c8917092e0c2c180892d0dfe1bec165814f124224a415c80530f262ba43c8821114a6217c43886a903921b1c1be84610b260d7c17f8e0b8ac619ca6fac11d186a2c944958b6911f2095418586fb125206246fa4b699c1603b461a825519b62da2705c11d014204aa5b4c11d186a2c944958d65122a246c24b8d51125a1bfc4908d4b010a02b448e846b18b2309442f865f16d130d661a892d1236125a61ac6c11c16047461a812b04ba0c0407e8cb09c3311ac3214c359c160974713892b06161bfc37d89290142248404288df11f2)) (q (ReplayFast.packedGroup 6 0x3b8e001855f0aca159c49e8b3712752d6e1e38b5a9d9b07147664e2f8d1238ba2cec5b30b39201e2bd88069dc31bd44994b178d262c5a3e6cd270f993a4674a8e909d9b06ec7664833873a20ca6e7c4611b9d07262b081c89a6b0c4c69a459d8d1e167256fc56115bd201e215880696c300545b04e7b804639ea2f2c4830bc932d60bf8cb486c30f6c1b0424b8dfa092a76fc0a116d131862af8c6113992cde2868b369dbb227c75c889c9db7330435e40cf819e014a6f2cb790a02379276cc5e31a593b5e2d0851298171a5434b8c0a9dab257c1e38399073a0e6c5d44ed381422362768c30d06261482767cceb14ca33da766c1b703823b22765cb2f06553b2632886530ba614726ffc58d0f7a0fac0db81ce87d716343de8dff00a50a8615083ea9d8f03140744ec58d1a2962761c1a5154d11de23b831707c935d60d08d749d830c3c189854294b3159452c444b94aa01dc5b440f7889603da75fc07d134535766ae88d88177028446b4011802202ea75ec3d7019a10526c2cd850d4d07e60eb81f89d7727c41c8864f045e2842759c4951d653ae613589e29d6f01f445b4b3b8bc21afa3e6c71315b21f3459d4eb5843e1512759c5e70d793ac62f48da0879b0f3443f4eaf8bb207a41054ead862e0fb2755c4690752137a754c49509060db26efcddf0d761ae42418ea78ba60db2752cd9114ea333c28187b89d471254750c5eb0d793a7e34584a50d911db6188830d12961db44524e9d88f2233a593c26f164d362e1e88d8a9d3711fc6604d859b0a2192118c2310581361654d8b8d1b0a0f9274ccc1d119930362b18c0c9d2f08e42784e95873a0e6c3654c778bfa31da4e3c26d138d20ce0f1860705fe20cc1d587129d1317f47444e93831e391a748cccf1b221b1a747c5d31a213a362bb8ad69cef029c5b44b4b88fe2d2a1cfc39f066138960808e2494ab09b452a405780ae39da745c31d07c929be2c78a6e9d13281452f85450caa33626e9cdd308193a1e339812519b13a1673286729d0700941a8c3270b0e0d42626c0a9189939ee2c68e7a9497292c3394e7f9496151a73dc3bf06a539e605f8a9c827f04fc2064e7780b6137267dc4a519f525063e887928ddf25043774e75991a1aaa737c9bf192e23da6b8c0951ae139b63838763036539ae3558e698ac63232732c7fd10ad398e2fa88d882ef007c0bb80e29cb719cc2b1890896872d0c1544e2f8a0e180c3e78e2e9caf0c3c188894d0952102a729c011002a104271cc5e1197d3896241812a874311b41d04e1b909a19ca702ca5318d51d9e3d687669b8b12a46cc4b6187322d82446c011002a2ca44464d2d8d321ae22cbcd2d0b2d36fe34a8d8c9b77031c0128aac9b5f36bc36b4975837625d26d7c4c300a535e612e86529a6706ec4ba81d29a5f02140714d1383760aa267fc01f01d1331e0bf817100a532ae0638b44804300840754c878d3a12fc3694bab9756235a641c0c101cd2cde0d18b36883315c421580c108312d9e2118b6691931ef44ef47a591920482392c7a50e4931be198879d0f3d2fd6139875c97af1b8c3498a92975b1b8c35d4bab890612545044b6d8a1a2d7e139866e9697123c1b64b43836e014a59fc3d70cdd2cee1d884d686530ca41b64b178dc629ca57ac6bb190211fc5044ae584e22d7a570c60d0ae61922566c57315992a4e6d78b04943b113c36949f38dfa1b9c4d344f5879e13d2142c28517e90996142826493c30a14643497d850a3a0a4bcc285167d25d61428b1692db0a147024969850a32aa4b2c28515c125861428baa92bb0a146df46df850a1b7a499c28517ad06f614281bc92370a146974901850a331a1b6c28506d92146142885084870a14121481d850a2072270c28509c123961428a9291930a1464148a9850a2d2a272c28509c9048614281208f7b0a145d64787850a2872377c285167519161428af480a70a1402945df82ae054c20a45b188fe123c50445798b6229d22b6c2fd054913d620f89ce86c30dac23f836086e7136c1b984dc86c3262c46c84910902344a142c5df050a0d8427a455d84d62fda21cc57914dd106e254878686c301f42c7844115c90a16142897515a60d821d2c43f0ddd0d86142807d12e90aee2fd87bc850b0a141b0897d05d20aea1d1c3ad19fd0d862ef82850596213452f836112360b744998c2f12da15ec72943a1878e02541f3436186c219121cfc7110f5d0d9e0bc8852850b0a1415dc91b05760d861568ab512010aee322891a850b177c14289791c3625f415d896d0bfa15944268a5f140a31f40d58e070a8a25a432a8cd906c222a4158827317ee24021b0c28512f2386c4be836112c212a44b286f71af10d861d083a3018e371415242bb87420e940dd82a30cd61572142c56d06c2213c507884d15d20e7c4ae85df06ce25d420d8687050a22a43558bcf0d5202a40bc845d12d216bc2e088e5049a068c429820b02560b2c0eb80ed0575106e20d897d06ce25d41d183a512661e0c48d84391c71191615788a888730e7c531895c86c3213c507843912ca106c4be88c918a20d82142c84f141e0e7c4ae85df06ce25d43438bcf0d5225a42e088e503460a1415889008c831a1c5e7456d8bbe0d9c27ac9750be219cc4b685670ada25a221cc39f12ba106c4be86eb087222a421986408873106c4be864518de) (q (ReplayFast.packedGroup 6 0x38a208cc11905793dd6185830504a619123b7cc3500fa11042c78025183a0cd43b783809df332ac4c946858d0a3be27b9ca6f13692b2621b8ac8986b01bc485809f11660ac404f8c349ecb1a6437886ba84bb0c1412e830a9eab17846a7425d84ba191237dc6fb1eaa2fbc4da4daf915236ba7aacf55124a01bc7b246fb80de242c7aa89250df60ab44da4f559eaa3dc6459806f12163dbe1588c349c2b0efc026858d0ca238547924f5584b213347b78f7105960ba427082e51372331c00f87d9053e03a4185842b0dea3d527b8c259004a16345738cc706010df612c86e9093e2f44663837d0f493dbe2c68f6e93f70b2c5b186c913f6264a7b7c259004a074c7b784e1053e026c65a4f6f84b238fa7b6c2dd1c7d3dae15888b29a5f01bc485802503aa2b9c0c78cc7017e34bc5ba4f698b0209640128ae7198e0c2a7b3c6f504b2176c05f8af3198e0c2479284e09eaf0f3c21183fe8f331e643fc44978b76125a53cc68d14f13d06026804f03090e1613683848b131bec2c44c3580fa26d2037c06f136a353461a4efb8d2e3ace34a836c99ff09b45b480731df602ca0b1c163022d01be0378925055e30d2662c6870d0224f417189b8986b2ad44594b15983a264a512c15f09b51e1e2368b148403080411181ec80df09ac037893d05ba2ddc33dc071054901be5318ab5116619ec4db8b7717ae26e40378985144a01c45798787186a1bdc624c30b060a0b9c4f04c359326267c662816518691e1e4c9815b0f0e267c6628c3588da2c7e5c68f408cf719ec4328b8d00de264c54688b316ee02945128f2713092a3605f809d140700944e5caf30e9f331c071467b8d0e2bec0d081a511de2c7c4d4456d814a0a0a037cb7700de24f4214c2dd17e901be57d8a25056a021421489b50cf6298c4c2826b17ea03344ee82cb05ce0ba427082e513721a344f081c503863ae45fb88ef135215b4185806f133e1bdc37f89b7139611e46dc406f936a26e408588b3130a11b40b28a8109423af45ac833d00de009c01f8393022e0d943a7851d14a6193463589b28adb01540ad856d030601b44cf846d14062a344e64a0393721a344b58953112619cc5d9884d10b226dc5748a5f0ea63b2413486c7140618044d9467b885619ea600c085196919ee135871f09c205fc0638cfe885319ec37389b90dfa10a44cf467b84d609fc140867700e2071415344298de226dc135827f050201c415282a70596071475c855d0cf623bc4d48f570852264a51ac2b9146a1aa22f2c6e70dad03fe2af8c4901fe198c34b8c0106d903fe2f28eb306da120c04d80ff1869312601286950a1e026c0bc80e300f701ec62441fb804e07ea2f2c5e50b5510862c784209ddf1a0462c8eef10bd3d96156890a9ec700241904f61804a15ec0e842bb8d1a078415d438d871a0caa7afc2630d1a21fa20bc3d70182105a7aec4731b9529861748a6095eb2d4c57a86950b613d6e185830302fe1912436c68d05722e54077886c8b13162459e4f5982fe0c2a7abcdab194d3d564c9899f136e234c7a9cca710e2283c3684f5194de306c4c346ef820209d43774f4f987e3d3644f8f4b98d222da7a4c2af124d374e5ea8a5f1ba5173634685cc9e8f11e435388690112284c1f64f458d0e21fa7a1c18f03322acc0ea49338afe24ca7a0c7fb148d3cfe03982c297832f042fa8e308f471e8c3e3470393ee283c3814f3d877e194277ac3d3139d0b562548410827b0b5415c813d0d9117e62fc8ef4857b25740f282bc9d03179c1b64a0b84d6282a10ec2d3056e08743634e358b76089c71a8e809e770d8c1b585ee9e731a6435d4f3786c60dac2f940bd817a06a404e80e29e6b16fc0e44f33878e0e7e1cf840a9e63103420580b716c13cbe36286cb042e36425d9c4731ce915d62ba8bb29e5b1bc4479475d84d61d72795c5c717b136e673a86870ce6238449d884f0b8e36e26c6c69b1b193ca634e845a9e0b06942c081d4995b32b42f84ef7804e045a194c3291ded2bd63968af49bd706746f543e388d2117c1f18f049a7334e41904f278112289a792c3bf17613c8e472806703a53c8618a855f069d3c7e78b890e9e3b11a47564f1b84c2098c48a4f1986da174c4d042f185e20a8a78bc76911ad3c562b285448dc31b8435d4f138daa1aec2298c810d72167c1b64ea3810a2dda2d5cea306d908be2d5822f0b4d3c461e483e68dc31b84640845309313c3e23681129e1b211c0a8845909893c2e1cd83991b32257a62dc7bd18b51f263e487449e1316ac6b14f0799d61a044bb4f059a6a1492134c26903ba2e5277dc6a11df518ae350862a8ddf04bc0958037006a1bba781c18f1611172e19285ca966716345994eed9dda1afa599c0251665290e34c8a4309b53c061fe8eff86460db277ec6691ca137962b08de49df7169416347bb8d2a2d2a2e5c5dd0a6916e62e585b90f753be623283c918492c2e0cc8b0a9def17742964ef58a0e150a779c0a307fd2dce1368c049617171c5b94ac9864e161c5648b0a9de31a6435e417382e637da777ca5f1ae51ce62f087389ddb17845aa413b802a004c2a3401182760042775c92f0d1a33f24a8c30d062625442b385248b5b16b42894ee984da30cc03982809dc73b8c4704ee79a8e23e2150c3170b7a0a824e3c9c711f13b9645b8b37956a243a2b8c571166d) (ReplayFast.packedGroup 6 0xac4156827b11662494294852316ce05e458b83150caa0cd44dc87f313f60de415244d38af226dc05784d3130915e61cf806f12161bec4d984d1139a19cc4278a0f15ba26a42dd827b17b10e7e037890b0df613444e68673109e283c56e821111a626a433884cd073e1a9415882ad116624940bc857911de06647954579849a2be21cfc0af130a084446989b7073e2c5c4dc439f815e2614037890b0df613444e68673109e2b744268bd50422234c4d4804109a60e7c18a8bc508060f1433283cf132612a420680b10af223bc5f5893d055a2d1449245798b56176452244d38422234c02085af148a199477d832308050e7e037890b0a5214840ce81950cb6254c4498b65132612a41cf42118df613444e689a9136601bc48580410ede26dc3fa898508da0254339884f13ee2b745c58cd507ce0a844c983c509a626e41db8f6b13521bec4e6876f136e1b8c037890b0ce6215c3fe884f15ba10ac431842b13521bec4d9806f121625ac4a9889302b6057c0b384d5042200846d744d58e1e2e3c53a44d380de242c04a846d0df626cc339884f13ee0f9c1e28b8b13262b741508cd518522154400884d14be25ac4a98893056222cc21589d502be059c26a8ccf09a618d4363862f042e15e24eac06f121619cc42b87fd10c7136c25082ad17be24923fac06f12163dac21b86fb09a22734339884f15ba01044d4876f136e10144318d8b062a01bc4858c4f0a52066447786bd0bb217ac1b6476f8df626cc2dd85e988e6323a268c0af130a01bc48582b1055a22cc4928dbb066a0462267ccc701c22bca08cc4371d0502be057811911a50de60958301029a278208cc06f12160ac415688b3124a00940bc87f4815f01bc485804108da025415882ad116624940578993171627dc42786730abe00945738cc713a902be0638a0280831bec0378c350ede26d402083790abe27340d1824d023237cc05741198ede26d437d8379008227340d18c35130a01bc485855f010a3ac44db84eb15ee046449e437986f226e4037890b186a1dbc4da89850ce6213c50789f7099e234c05783a1132613446a7893c89a301bc4858c51136e2f5c0cb44cf8ede13444da4379986a26143b789b50ce6215c3fe8379099e137c23688d309a301bc512890a899f30d4037890b00821dbc4da86fb136626143398b6f09a226dc50084a91326021442789f719aa2b744268a5f12d6254c44983ad099e0fb418a8b19127a33940f1870f171e26a42f481a317012e3e6f58cd6963301bc48582ad124a32ac7b544d1930a021458c884e86f301bc485876f136a0ac445983790136234a1bccc35130a1dbc4da80850ce6213c4fb8a0109a20fb4614815b16de335442a8801109a297c020816703e21bec4d9896b12a6224c42982cb0d8e180466789e506f22e7a500cb6f186a26143b789b5010a1bec4d98673109e27dc66a88551002215c3fe884d14be25ac4a9889319e6280426a81691166026c0b388d289ab333c3628f2f1852135431a4a018df626cc3b789b5186a261433988570ffa33cc5b78085109e27dc66a88551002213452f896b12a6224c26d84dd08d60eb44db8a01199e16bc5f186c496df30d4037890b130a1dbc4da867310ae1ff4256819111a6289604d8f6a857b37ac3da419188da2892020cc35130a1dbc4da86fb136601bc04284cd121625ac4a988ef057a2e3c339884d109e215c5ea8a5f13ee1ff466a8191127a2dbc7bc89b70dc626e462782b1116601042568cf3195e1ffc3448ce6995f01bc48587a7066237147bb40419126254c4b5806f12161bec4d982b1116619cc42789f719aa215440088570ffa213452f8041140212a47bb4a0199e62802020c0411a1d28066678f2f0c61065e1568924832330d44c2876f136a01bc042890b0df626cc5c78673109e27dc42a880110b228ec4268a5f057a23bc4b589531126098c5f5827d15ee063c0c88197136e1b8c4dc8ce519a233542c38a01047a2e7c2d78da0971f0af461a89850ede26d437d89b300de021448589531126157c4e68caf127a098c57b82b1055a26dc45989250dc6009407f89b915ce234c3468cc708da1ac44c983c7171612a43ea8b8d14be328443f87fb19ca33445c74caf8ede26d437d89cd186a26142af82bd11de02142668b6f1ef226dc664806f12160ac415688b3124a009413882dd15ce32ba7bcc6fb136601bc7bc890a857b23bc61a89850ede26d437d89b3010a01bc48582bd127a3ce44db8f7988d6170435782b1055a21944598925171a32ac5c589929eef264c6a7c2ad1956249215ecc35130a1dbc4da8085057a2bdc4db8efb0d75343e11e8b9e971f35542cc883309ad2bde037890b055a249415888b308d636743438c41184a39d44c983c50abe10ac06380251a5e03a4579861908290af63b789b500de242c04286fb136630d44c282ad124a0ac4459896b12a6224c1b782bd136e11ac2e087d7031e2bdc3438c41184a39d44dc8993078a157c174842b018e10545ab84c316852bde2358c59171e353a15ec6fb0ede26d468782bd15ed2fae037890b04c626a44e68bea9a9f3354346846b0b821f5c62c8c250322065c433865b057627d2687c76f136a01bc48580850df6098c61a8985057a19cc42c8a3b04fa063c0cc89a90bce353c35b88d30cc6343c55542bd939a179c19286b70cc6)))) (q (q (ReplayFast.packedGroup 6 0x212c042809501c6233c06189e11c7d212e32e884f13ee216451d827d031e286240fc9a3103e09cc57e481f93460ab449081bd003e15ec4c244c986020b0c07c89e0808306ec020422596fa2692035c305044a051c0358052870b3dd47ad81710485081e12b88048407080c49f838504ea081c4dd881f05ba305c56a82a507a62fd403c80d5019213241c5884b1a11207e1038a6307b62b3a103c275040e249c15682af121a301c45a420784ea0b7452e890d056222d405f809f103e32d45a14107927e0e1413a86990e823d944dd8a5d121a0ab44938bd30102298c083890d17a6293a083c10700e6081a1c2c5a50b4608441ed8385159a298c70b438584ea2b8445a8c070b4a168c1088385124d2b862d285a304223d22567ce17159b26ec7a888b48e83123c23f8d088bcb0ac44dd4203840624fa2bccacd12190e16156890c840f2104684420385c6081c4dd86c11c6215e434f82e30bca080c15f81510709080e171820306050e161218302840f0b8c103869f159e24341368741070a2eb456ac38f194a34221c2c927070a09b41718ad5040607941578301198e22d256acbf70bd92b3e1718207149f0ab44934379855a26ea103c6c11076293c1018acf13760de4103890c959f38c472f437986f22b3615888b4949f20ec13887411ac6061a1bcc27105e21d0441d8d6304560de2103c271070a357c3a08d63040e2bea2efc66d06160c142ef89e0823b230408e8926826f12b409b84da945b107c2094a278b1a0efc56a462388f2025429b827d0f021df431145378cb2197c61043f98a6e0fe2512c5371c2908a629b82288b5b14dc2d6422f8a6e08ba020cf610081280e63f80408aeb15d40204a019b1a01024fdc5371979277e29b8ec893ab28b402049cd9d1a01024dcc5371dad0d0e1a180408a33146402045718ae201024dbcdbf008125d64ba80408833106402049b5949e0102464c8c9008126ce689804093532b84020499f96da01024c9cacd0081201e4038040930b34cc0204439887201024b5cc9b008125865bd804084cb0994020495396fe01024a4cb03008124f66fc80408e131c2402049258a6e342a485c961008123be4a4804091a72f2c02048b396720102449cb990081218e6e4804090b7300c02048279afe010240ecd9700811fd66e880408dbf1b7c0204797977e01020dec1bd00811dbe63c80408ecf348402047558eaa0102398cc8b00811bee64980408c2f2f0c0204615964601020dcc1b90081154e2a9804086670ccc020460f8c1e0102306c6150081182630480408a9f153c02041bb837601022bdc57b008115de2bb80408adf15bc02045738ae601022d3c5370c2d15ae29b85a6837f14dc0df455b8ab601022abc557008115662ac80408aab155402045518a6e27322a6c60d008114762a680408a27154402045118a6e144a286c511008111962868040866b14dc19a43c18a6e14721d2c9df008107ee2b58040839709b4413419788ca3c420b9c3310ece06d20a9c16909bd03fe37486d681cb1bd4567406f88f239d2020c0e500de26d40208f71074a267a037c041133e039437b8f71030201bc48582ad18922492072cf7101fe26147b980ff130a3dc404f8041133e3dc40c0806f12160ab449286fb017e039207fc9b70082267c7b8818100de242c07f89b502a624f40b989b3039623bc42d8196839701044cf8f7103021bec037890b023e072c4f087311372012c02782390b822e8443588650ee22e341e088d301f2207409681d703f51cc637584bd09ed072e020899f1ee20604037890b031223bc2e081cb10ca2e341e088d31eda065a1e0cf7100de242c04a82ad144e3be449241cb8082267c7b881810d522e846628b6b137105ce0a9893d00de242c4da811f0df601044cf8f7103022ef437f83c10c8a0964184415380de242c4da811f0df601044cf8f7102a605cc5de86ff078201044cf8f71030201bc485830909c2065a0b9c06f1216065c7b88041133e0604037890b031223bc4d986871c9e21ac51d886514a619cc2af8d2e82a726d4037890b0df601044cf8f7113c200940b9819681ff3dc407f8041133e060418589e103020c14185824b02a6072c58346fb8082267c21e8f708d633d6c18285ab84ae19122bcc69f0daa062c13a82c089a71a1c72743f9846a147207fc0410dfa267a020c06f121601047b788b280830104037890b01fe249415689b5004a11045ae8a6f0de21b9c4c289b70e6226e40758681010a310458a40ff808201bc4858ad3136a03fc4db811f130a36ec19a81190df626cc020845d13520dee2dd837b18d503fe07f8bd7137103fe56989b5018e264c19a86fb1366010422e8953112612a41fc80b101fe2614249848f08fe0464469836d13521644635884d10ae2f5452f87fd081a135c26d86570796057c6b981e281ff1bec037890b17361f8c5ea89f7109a0e8433988d301fe27321fccad3136a031c4c984a9004a1bec4d9804108ba2d14579893d198e1a3407180e9010a0fe44c28b8b0faa2e344fb8a5f0ff6213c36284d70c4a19ca063c025018e1ac45798cc689a31a4c17486e30dad0e7e34c885b0f2e331a1bcccc710b5084616e8271058102be2358b1a8083010421089b48083084446986fb09a227344d4806f12160104339884d109e297c56e80af130a0e7c2bc89b709a6) (ReplayFast.packedGroup 6 0x253c1414963886a268c3d9806903ce22bc3d1c66107ed0ebe1b8831f0f460eba034c069031e030c0158907086a268c4d088eb0b8206944ce8567179e24e632a8e6080d3030c0158907086a268c4d088eb0b82079c457893912c60abc49080690ada260423c8e110cae39d2034c55f0aca06ec28c806909c1258e0158907086a268c0f3894f115d24e60158907086a268c0f388af1a5624e44a7c26b07ed24e60158283120d223e3438bcc90db17044f586ae90c300ac54b89068bbb099c7a2402182fe00821cac30302fe22a2192c2591eb5018e35780c28073177419283b5072a194c03180388e43030c354868716d224e20f3c02b03cd0fce21583f28cdb069459342f184d60d0a015c8eb018600ac490866d0e42268c17889a7017e21844ce8b21103e21ac4d98a3b168a138449c8cb5010a3872430c02b124219b417889a7017e030c340886102e20b9c15481bb004a031c19a87e101c6263c08c88cf010a309c4c047e182f21f82430c02b0cda0bc449089a7017e030c340802515e6031c5568053131e260465a83c7010a026c74e8c24903f158c2808b0a8feb15ec3ddc02513090bc6336802b124202fc178802b12420ba44d942f18cda00ac49080c70056248433687211346030c47587bb103e219417885c10fe90bc6015892105d2030c35489ef0cfe24e458286d704e20bc47848f0c903f384c3fac37d13411eee06186e9134217042b28c8d018627bc49c827114c11c86569866d959e3afa330c1bb0fb21384501402b8f7600aa1efc38907060d52028c32702320cd41e78ac6805719b440f88eb0cc20f7c4ce8721085a263c0618681134217045d0885f14be1fd466c84af10d61dc451d886505ae0b64130886d04fa253c06185c112c6223c1e380970fa201442848861047a00ac0ff47f588821fd2436c18f04f610b44c780c30e421a042c2826110da253e537898090db2e341e38a190fa1198606188eb05560ab445789a30f7626842e0886d133a0f7e0cc80c31342170413089cd0a0239343a3880d153627f44d389f314762194506880f13020254467828512721a1c33083df0d5921b639086811742217c52f8b7913991eee15588af055a16244d1472193e62a12336c2ab115d1136232866e886b353456988ae844b10d44b040c3818608944d1441782e21ef20fdc1fb1dc10fce1998416837b153436940df883e1852061c9a50186241c0de8d2b02160fcc45780df1342113412c830b06063d040a4805300da09bc038827f07ee2f5c76682a687ef0abc49043f38186079e55a890681bf037c49082af115d06f60618d4b120d037e06189071d722bec5bb826b0aba23ac4ce80710b7e0d0c6358ae31c1d030e4d282251346030c0f388eb037a1a5c23f83d1055a0ac449088af07e626740cc80df0ace16fc604831515da14a206fc8eb033211fc34b8277111e253c4b189a1089a09641be86b714e6037c1f889a70b5e233c49c83f70f66200c4068ae9147609f404280911b16133c18482cb09c201541fa43f78ae62bdc50143f3933e36ec19a8118837b08940de872087e31a6472f82dd17a60c14123897887df2d2c78041bd83ce2694061822507de3bfc1f7831511d6268c34a83f310da2684156892112ea06ec0c3893904c60fdc4ce8c61033216fc294880d147609f404281bd04e626da0dec66d07e2297401081bc87ef0f4c4cf43f387de23ac4d183f3103e24821f9c3150f760fec1fb89c915fa1a5452283f30a1e2d7a522c315133a066457749c98b3e169435a80251892086466389e105ca06dc11b47bb8d2a0d9452287bb0b5e175c4e4899c8f771594339884f15ba325c57c43ef93460fbc3dd4afd8ac62be65da899c87df0fbc57e4ad58bae2ed2436c5730dea09642e986090c950fbe21b83ee87eb09a443643ef958e19b41f783f514ba03ac566c01f09c2048252ec66d198e05fc1728120948b113478c86b68f770f4c60441e7934a030c11287bb03ce2d2c21b8a309393159c2808aed0a411eee1128721959e268a0f3c9a30d2a079c0f4821115f9079e2ec8695148a1af41b5824d134624e413182ad05622484457872103ce214c27082e7003e04243dd81cd053e2ab23ddc18f04fa02141398e7883cf0934663817f03ce314c10647218e4226844f3884f0f7617c42b847bb93ce213c39082b1115e0ab4490824d18c219ca390c6f50bc62c943dd86b884bf10dc77a42238c8a0b0a061c22513460ac406140df84be098c49c869905ba0b045e98c491cbe088c4bc40c3959a260411289a3134a22bc39089a101be2784123881f124225944ba82e701860aa44e489a714ba17c24e4c693160a15ac4fd89c91655207e15689a281bf268c57e8f5b1272098c6da88cf130202544d187211342037c18482cb05d2269c762881e81bf331c57981b701be074c0e6855f031e1dea390c25915aa0ab44908af917a21c841848b4300a6037c2c68ae695f30964270801f144a0e9257bc25909c2007c7b38ada95c3280c00f84e095ab2bf41bec2e906f92b3611289a3159a2b3e15888ae959b08944d18afd044a268c4d28cf9089a207c2f8884f15ba21344c080c7131e0f1c0128a5d1452074c2c3899d0a02325c7af88eb073e24e2514c2fb1452278252ec2251346213452f8025140a17f42b281ab036e0b142a28cc7133a19542c38b790596)) (q (ReplayFast.packedGroup 6 0x3a1426b46df87360ecc1cb85850ec21aec22e84d70fee297c2b3896f0dbe09644bd830305963a523b0c39b073a0e5c33f86950d2e1edc1b6876f110e2a0c4b3887308ba294c35f86730bc2159c4b743b38b0a0e741cb83ef12b61d84490867f0d2e1edc76a836d066610941d9848b110e1afc43a85af07161784400834b12de157c31749218d76320423e836c8ec3161434a86b90b5e174c4b7894f0ec10fbe1f784870d75161637a896f129e1eec47f86f70ce6215c49087fd0b09253e3dd88ff06ba0d6c1ab8047008a010c2b389479a76347a490ccf50dea25bc426890b14be16bc44386bc92170d741ad8357008e0114021839b073a213442a8a5f10021b14691868d0ace24c47618d1e920f014c3de860f0ca1233e21e818109f922be2b08aec807315fc01c483f8d0e28d210ec68d043904f6346813c86530d8c1944497892e15da380c04b18b50cde2c6833689f7052441f420782fe081a1f7c42f07dd13362668700888713342214185899a061224cc4cd09310f0e26683c2898f133426344c5899a131224dc4cd093500ae27d802a89f313e401544f789ee00aa279c4f3005513f627e802a8307060c015417582ea00aa25ac4b5005511f623e802a88f711ec0154181830200aa20ec41d00551096212802a887b10f401544ed89da00aa277c4ef00550ef61de802a87770eec01544e389c600aa25dc4bb0055139e273802a897b12f401544b7896e00aa25cc4b900550ee61dc802a890b1214015448b891600aa1d9c3b300551226244802a891b123401546ff8dfe00aa219c4330055121e243802a887f10fc01546f38de600aa37ec6fd00551bae375802a884f109c0154431886200aa0bec17d00551bde37b802a885f10bc015488787360e7433f86930d8a25ea3b7c5e70edd0c9637a83248f770fdc4b987bb0fb51fbe62e862e8f7705dc2bd83f712e61eec3b143ef8cca1a5434b83ee8ab30ccc2ac47db8562229a3d2c96f0ee70fdc4b9817705620ab4453891912ea0e923b1c2ad12311d865988d228cbb0fdc33989728aeb15d448c45cf88d6349a2c2c45d1a4d10ee21d802a8a970e6c1ce83970d0235621fbc1770aee0fdc53d897687ef05dc413822512b6092e33883f700561a942358d270dce1fdc4bd8a5f1e0d05de2a5817712e6092c1b4897a8497152c125896702ee25cc1cc858912de36c4408881315ba21cc64b88e307360e745a789771d2a1bc41658c548a9705dc03e8972849705dc4b9807d02ee25cc216858512be092c1be897684970e6c1ce83990496350c015897b169e21dc3f38a6f1b8a256a2a4c6e71679125e1ce8399072e157c2c5858512de259c21ac5bb0a021f6a1fbc6fd12e50df62c78aa486bf2f54502840b0cb60af2028c43700a105de0bb897b05620ab4453891905d20d7c5e882730f490d7e15888a702ee25ec156891906fa25bc2b2835f0cb6195437586e3005625dc0fb895f1b76256c2358cac83ef0e6c1cc86731912102a0bbc35f0caa07dc675887314a60ac415688a7123205dc2f8896e82ef33ac4388a0f0dea096437f8977005602fc5798cc706020b74173893102ee314446341f786be14044b385090caa0ac415688a7123207dc4bb8f0710ea1fb41fb8f6912dd0fde023804307360e741cc83970aca356476785490b8206cc11f87610ee507de15689190562229c1af850112ce142432a865d128e0d741ab8047110e0e6c1ce8399072e1a944b288c71ece25bc2b28d5919d63b3c43c887514761fb42a481b30ec61fbc2e781f704fa0244736435f87360e741af89670ac60af44098873086a25bc15882ad114e246412c837d12f63c1c36286f51eb60fda1afc35f12de10d62b282bd140a21342f843f78d1a24c21afc39d0732160415882ad114e246412c837d12f63d9c78388750fda152c0d58c5e866f096462f42bd87320e742a1416d857a0d7a061c33d066e1002015c94f005622bc06182b115a2241a015c02b0186233c6ba890702da2484156894e82db030c467816d02ef02fc04d817700a60b945a1416d87ee030c467816d16a10fde126802a8187253c1fb84350056093424b899d034623ac061866d120e13ac564898091d7331c0db8be715e50e9657083a4892f00ac21a83f70186009424b89a10b1a2ccc5738907198e338c4854497886a0fdc01288eb018616ec339884f141e125c485cc0f1301125e55f80c2886b0fdc01580c3124210d44d182ad120e093437c81a1010a02ac4c0826f08f22f744ce8b331be615ec4d084970be10fde457890b07ed253e21a89a292173afc457802b05623ae448348eb8abe158c3dd483f828e20fa430c1a304151e8e1998d828e4308cc0df41e78b1a37ca031c273175d00ae031872103ce00ac483826b1975079e0f388af07ef10d41fb89a28e431c840f388af086a268c0dd83f68e43018c042802b120e1c844c080c311d621844ce85c71216213c3d18d2a9217218421a89a31c162672430c02b1a76241a3d1ca0f13ee11e444240698dd2242a031c1e7115e00ac483843513461da4467894f018600ac4838721130211e447581e7115e10d403489a3031e06944ce85c700c6219454d87b30f451c8639080c311d6171c4ce802b120e15b60d2826f0ad91c860158907014a1c84430899c8e4300ac48381e7115e10d44d1872110ca2a6c4b1818f129f) (q (ReplayFast.packedGroup 6 0x1fec5298bd51e160d741ad8357008e011402186e912de09242f88d1f083209944bc88a6834f07ec4bb84970cee030c4ad81fb049625da061c963018619ac0e3896703ee257c1af840111fe069c50282bd0a1a3bfc1fb8322834f100447f81a7018619ac1cd83970fee0ce426b440186be07dc4af80c30cd605dc2868eff0fb60fde0d3839b073210dc04f8a3108ba11546938a9d12e21fda1afc0c30cd20d7c47f82b1114e10dc563435f834e07dc4af80c30cd619a419c80a51a4e10043fb843706471d8c45341f7818619a420f81f708020c8c05288fe8647107c334840102ee1e8a0fbc41f018619a419188ff02ee1434199861503ee32ca191c0c3038e259c124896f0646158c52582bc8647107c1918efc8187071c4b380c3067709244b743238666224c0fbc9d11dfd030e061877311fd030e06181c712ce07ec4bb81a707360e740fb8563064609bc1e983391a4e1fdc52f8b4f06be25ea19cc1a703f625dc23983f683ef030c0e3896703f625dc0d3839b073a0e5c339884d10ae281452f87fd057a2d3c26b897b08ba11cc2a685731326231c4778339015a257c1ff83c503ed030e19d80c312dd0cee0e3824912cd030e19d88a7086210dc21a897b038e259c0d38d270fee281415e857313261dcc01288ff06aa02ac1e980c28677071c4b3824912de115c0bb8563067623fa124c5671662092222bc43512f60abc2ba443583f625dc0d3839b073a2d3c43b87fd086a229c1588dbd11fe231c15786ed123110d60d384311a4d0af62b182bc8863069c0fd897708ba11cc6d688c6838f15b447f832703f625dc0d381c708ba11cc4638dad0fb5071e2b688ff08620c9c0bb856f08ca14b42d781fb12ee069c1cd8399072e349c53587f70cfe195c5ea8d69038d10c619381770ade119429685af03f625dc0d3839b072e09d403a89310fe61a1c22e8a6a87ef3014463435f940219bc34e836c867707ec4bb81a707360e641cb8673109a215c5ea87fd09ae117423988c7015a100c1e283cf038f102c4af41a783f625dc1ae835b06ae011c022804307360e741cb81a70dd61bfc4bd896f0d023c1c1fb81c71ab221d447f85af0b8216ec3f688e306be347a0e3c1a7038e0d741ad8357008e011402185671a3e0fdc47f81a7038e159430b424983f625dc1ce83970b76159c31741c78dfa25ca0d3c1a712e610c433c41a7834e23fc1fb87a4834f069c21a896703f625dc2a5855f0cba158c4b783bb038e182432887bd04a212f4471897b1b563c1a0e3c1c7077610bc0d384570ca21ef412484b706763bfc1aa4457838e0eec21781a70c1e0cec1aa8eff089e115c728433b885e069c011833b00a60ff40a5836d090a13f20e3c3bb085e069c73d834b06a60c8c0e3860f0c12014c25b836c838f19440e3855a8a97152c3b0c76112dd0af628082bc8ec707ec1cd839917aa297c2088f07016202d44bd8d171231152e0fd8977086a259c1ce83970b762cc43174435886a25bc1fb8a6311fd10d60d3842f064e15fc5db83fd06da12145508c6c87fb113c22b83fc876706942e841a7886a069c21783b307760c9c2bf84f3176e14ce23d836c886b10bc21a867912e510d60fd843512ce158c28082bd102621cc783897b034e10bc1d983bb09e600ac23d836d0c161b6c4728d5a886b07ec4bb81a7085e0ecc2b983bb09e600ac22e847b06da1ec430488e50c921b6c2d7897b0d0239cc78343b98a9a321c1b643b38772121427941a7885e07ec4bb896f086a19741fb88ff034e25ec783854b10ea16bc2e087ed11c60d7e69b83270a65069e4b7843507ee23fc30b896f076610d44af865d07ee23fc0d3835f1069069e4b781fb12ee0e741cb862f19ee16bc2e0823911c6069c105820f045e1b6c454818300ca00aa21ac96f0cba259c3f78973086a1d8a3f7c1fb12ee25bc2dd865d073a0e5c3178e0510711d8e21889608cbb19744b385670ac2216c4b9465d8cba15944b98431150d19761fb88ff0c2f069430b43f786ba0d6c1ab8047008a010c1fb817712e610bc485865d0abe159c68f8ef508ca2e14242847b06da168c1e9899f0ec519761ce83970fde1972485c17703f625dc1ae835b06ae011c02280430b5e16ec68f856f08ca2e121d9c96f0766242c47f841d079e0d741ad8357008e01140218a39084e0ccc21a8d1f064e0294200443583f625dc1ce8399072e10d2485c3cf02ee1b7e1998a2c884f159419943b394fa25ca0fdc1fb02ee23fc4ba86f7076625bc4c0890b084e25cc36f894e884f109c33c43b392ea1bdc49086950765261624586be924325d437b872d124126064ba86f7121625ec3db8a71097232e44904975921625d460e897292eb25d445381fb02ee23fc1ae835b06ae011c0228043072e298c3b4895b15fe1e1c732894e92f30abc48c497583f605dc55a88fe921725d4485858f12e525d64858a7b12e5258e58889729217257c0fd890b06be21344a7490b83f61594485494f83f617c4339890b92de07ec1ae835b06ae011c02280430abe158c7708d1e86bf0e6c1cc835e910f0eec329476198f606040ba8183114e1ef4157830309c2246236fc84d1216297c2d788870d7107ee0fd89730b0b15dc53d43b38d2e0db42458b3a83f70d741ad8357008e011402183b3129e1b7c4b781fb1a3d0ece2c283b30ec21aec1cd839708ba) (ReplayFast.packedGroup 6 0x2e425483ba8f770abc27dc6611239051608a898b09f62ad408a86cf0ae609643dd830b06060134025806700da051446486510a9a0be241ac3710c2913ee30e84fa8e2f05d425d802a8d9f2ad4455843b1312045438b8835055e1b3c48e483584b2045238bcab5115610ec4c481150f561c5c157891c8f770c2c3b483030f6305240c247ab84b628923c7c18f1bfd1c5e08a82590e0b138418146798b1a09643d844fb8e0a1a5434b878f06ba344221dc71702290b865c18a65185d08062c7843b0cf9045608a89890f7604544c48aa30cf1045608a893509f6247400d82e113c23d6c3da41458fb6262c34c8cff1a59006e1368303060a278400d81450d420afc1008aa689f7045449a82dd1cbe0c1427d89e0822b04543d5482185da22a44f0818306151eae3f987ab103b13840c18c488fff03c430447f386060c140ba89e0822b2ad408a47b785da278208ac115119622ac15789651239045645581650216261c4c185670fb6239c445894b0ce62134427885710aa297c50787fd1002134c4c58115131a1edc3368a71190217bc2efc36b093104564ec85bf19a2339408a8497047a177c0f0843084a309445d847f18cd62fda3f7c20f04160184389c1490e251f6e3ed8ab5115635344c447db9d721eae3d5891c8f77353445547b5855e22aa3d5c2af0ee51e960ba818300a51b1609286c48f330d5c686478f8bc23a3a382c98717221ae435d8c810ba61c123b9cab511551d8e3fd84d68ec30ac4481475f8b1a192a1a9c3bb06a51c5e03e861d1ea11c4e11680528e1f1634443470d9eea0c0c0c186448e0b11f468846fb8dfe060c0ba890688f70f4423d89ce8ddb1eb441846e18f561fc236fc3cf0dbd19b63498bac82db1c2c1c44043808605b21fac04307e9135602184d48cbb010c66e464980863cba30ac04319850f8e02183e28b73010c2dc4609808627d2008c0430021177e0218ea48ba3010c6c845cf808634d22cbc0430f1d05ae021816a8aeb010c5ad456d808627922a5c0431b4514d60218ba48a37010c72544b78086364a25ac0430b2d125e0218b9e88af010c69f443580863402218c04314e9109e02188208833010c670440180861c121fbc0430e190ee602187fe873b010c389439b8086304a024c04300910e660218716872f010c3da438980861c3a007c043001d0d5e77d83570cc6161c28d435f94b223c21aec6f713090d6e0c184e086af1a5c34a8e8086770ab465b43399602240a0fdc2cb14b1011e45482eb05d2157c023855103ef06fc3ec403988d61a9401c82e911520b8c6b28e750abe158c4918047834a2d5a01cc1f7008e0ba401c8047078e09ac5fb85510ce6213c4fb8ea31859011e4e9804683ef1ba40e3c259060505de0d28aa8829b283c067c46b1b9501163718a7106060c1412c82470c3227ec36d4039808a0f6c48f8dcd007224ac37186930dc100e66e683db0d4a126c023855f0ac6274c49186e904b2069462a83091be617445ab8039030a32dc261814507aa3ca2023cdcd118219cc4278a0f163a24541368bf7124611b40d386af010a171c37c88de808b09ac68a8475008a05dc12b89e1049a033c0a68155039613444cc8bf7008d05de1358bf702ed069e235875f0ce505de061804506061b8c339884f02ee069c3ae8994834f11ac507875d187226420bbc75d1331030e12c86ce808f11ac6dc404584d611d42b285630eba26444ca81a50dd2096424f82f707d5010e1cb839b00860114023835706b60d740fd89770186256c0d3897303ee05dc47f81c708d60ce426b855f0ac61fe468f89f7141e06941c483150a6214d433585af0506021444242bd82ea014a0e3c3990736069c4b981f70186256c15e895f1b322f5442681c70be21d8215ec1fb067612e44bd8f0710ea1fb40fb817711fe0d74021804706ae0d6c02281a712e60af44a3433b884a07dc0bb88ff034e25cc0e380c312b607ec4bb835d06b60d5c02380450086092419d88a90c8a25ec4988f0710e221d450787ed163a0af44638d1f02fa177c5fb433b838e0cec48c81a712e60d7c15788a686bf1094012818101d20c2406289e0867710940fb817711fe071c135824912d213840db8d5e84930ef40c1802a83ef069c4b981f712ce0cec12481c70186256c0fd897707360e741da83bb0b9e1fdc5ea8a5f1e162d3c44983b912f50926061895b03f625dc1af85730492283c1fb897b0d023c1c76a887704961ff42e743f7838e07ec4bb86fb13521ef42d7881d0cfe1aa21afc315071215cc1af438983f625dc061895b08d61e642e7435f838e0d7c1fb8a890186256c0fd89770a9a167c1c443f7838e030c4ad81fb12ee19244d48609071325ec1b686811daa12d41ea8333084a104a1afc1c70186256c0fd897707120e2c32486530a9a183c4bd86811daa109427e861909e50ce60d3897303f625dc061895b1d0a173a191c4bd0db5092e1998425069509262b980c312b607ec4bb87e30ff23c2c2e78333084a0eec1a541f7834e25cc0fb88a70f760abc47f855d123107de3fa8919034e25cc156866d11fd071e0d3897303f625dc061895b06ba0d6c1ab8047008a010c0e386ff12de092468f86eb12f61a047838ed510e6294c33985f10abe109c23288d311de1eec2cf8db711fd071e0fd81a712e6030c4ad89770b9e1fdc52f8f0712f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d407047e1921211942af890311923a6c5c2476389522f545cd841104620cb477483ff0ace046229fc7630a7e0eb426e815b102a23ec45f83010d321e5e13a885a8ec711c42368167046213741d68ee907fd14fe14a881507fd11c646384da86e712a44268bd51ca6101c72b88570ffa297c5b08f3118e635dc147c5fb199e078c1b984d708e205aa040c2af0101020e52f8bd50952196c29f840a8103016416882cb051e020c4268673055a157c2b180808107020c02c84a917aa0a4c5cd4081810224fc770893a81030ffc1368bf7010114fe32a853f1aa90a56451893f1186096437a8db4851f016425485f10aca21341478dd281070ab4041428f852a3a22041c05905a20b2c25480830a2a158c339884d04620a3c04083ff8f2e227a147ca05058a0a546e940818d3209b461982c10b5a0204337423191f6298c49a4083810623ec49a88a3153224ea041c407066a04645538b69034a02944c1405980b2020a08cc903113e04644844059855a016411889110d0239041478e1a846301641ff82af0d820a243b18673109a297c7208e45194e2e9c6ec867f128622e419b826d037e169c118476380b20abc47f828f878e0ffc2548b6310e221dc3f38b9b1b8a0a3c29d87ce80b31d8c15783c707fe12a420387e10faa1fdc42686730be2158c3f2887110ee1f9c72b8b9b1b8a0a3c29d8e2f0f9e1a34345881508da0f9426b84db00b220d23f2c3c7095239145b186cb102a1a2c34486050a7a11b40c88d6f0fca0f9426d808500b20dc454b8d1e8fc31d8c15783c707fe12a42038bd514be390472b8e531736371472286cb016e2054302853d08da19cc427885713ee1ff41f284d709b601641b885d08ec70ffc15782ad113e1d8c4268a5f1c8a2e9c47d8797864a24323b1c2890ce617c42af8563121a341c390c259066e1bd4390864a87ff0ab41ff82af0106227c3cb891111fa12a4012857b0ec61a34345868911f60c9448687e117aa297c5cd8dc50d9602c419683310bee156c3d381b90772331c2348cf301c61fe40428e328fc30ab41ff82af0106227c3cb89110ec61a3447d8325121a1a24345867f11fa12a43fb884d19e619cc63583b912121e9c1988d99147a21cc365862509ae137422e846d02b63b6c45f809b1c491d8e15683ff055e227c0128083078e12a45b18e4110e221dc3ea87f7109a1f9c3398b9b1b8a02c414787cf0ec611b43f088be8f2f0f1c254868118e211ac72088770faa1fdc3f383e509ae3714012857b19511d8e1e38c6f01c10ffe157808307b612a4203857b07fe2f5452f8e411cae371472286cb0d161a2419683310bee34ec3d3855b102a0ee4236836f0f2e0a0413f808503862e2c195834f171a0e9c3b148ff8d022ad445c43ff8faa0abc04183c707fe1a3440a846d11c737a41f34815956a226c76f88a287ff0abc041884d0ce61fdc3ea83c70952101c5b1887110ee1f9c72b8b9b1b8a0a3c19887cf1a761e9c3d080e108be11a41dc850303d72ad445840e187ce0f9426b851706e23d8a041c2ad11c6240c15688ff12220abc44f809f095203840418109804a10dc07540e187a610dc6264083813e0f4c0ad8cc702e2020c070843707fd038622e848f08fe2a041b6868d11f609d40f54083813e0f4c33386970d323414084881501c2020a47fc2ad055e227c2548c7110e2283c1e986d118b222fc22e84371de5238e1578a630ee52326484890304be227a463c05909ad22f637f81810611229e2548056910f1bd476c48858d1a19cc4268a5f16c6233436385f714b206ec4a4455797ae236c33988551002155c4268a0506061bd446a8a03058a06ac63e45578472096412b824d11aa138445e85bf0c6217dc2fe81bb0a3215ec3358556905b1bdc431457784b215dc37f83028aef1bfc40e45498aee15222efc085101d061e0dd818680cb09bc59f405f80ca017c1a7410384ea088c0818052876f0ab448980d98ed220b41db89c501b22ddc0388b44876f20b41358a630aba26345bb83b700ee01c41a188850cde26e428886bd06ca177a442ccf910c720743f940d9928a236c431888501b2270a442c8db128a218c4428887137d224e2708c4512d1221e37f8259105a09ac2c6866107761c3c328859f07f231141e048858d0e20b42ae8bcf1361218e4168863110a3ae447b4863937e218c71889fe90c71a1c6288865171a2ad445d89c3105a09ac2c686611766158c4d881a51416399c5ab81b712d202944314885905a3d744328b8d14a622144e1855d18d626c2442cab511762c4460e8863931a3c9c4cd482d956a22ec496882d17f1216e4f0825701f2088a416cab500f91f6e37f8d508c430e9c3108da88f7711b435747b5830203aa3b2c58d07760d523aac1b916811d262b981bb10c51cde4fb8add0e911cc60d286cf84b2079a21dc581138a11ac15882ad117624b413980bf054a0b742708945196a007c131808503aa36745fd432384520c8c4f043a58b821c620dac7b5123905160d2825906120bac17683ea822b191416040b985ce032415440699a761f6c4738983022a10ec4c486cf028a1eec45586a50ae609641d28f5b123a24d405c898d0a9a1d540a785f30b42168c398806881731a1c133861d05a22c8442f878515d2297c10e8269056e29e42e6813d03c217dc3038651105a1cdc3b281b51c12) (ReplayFast.packedGroup 6 0xb2c04181c103560a540c787f50312068c14f80c70dea0c6437b40c78fea0a540d582cb0106070417482dd03120a7c367818f018e26f434082db14b214d2063c08303820b2c17482dd03120a7c0c78577018e11ac16d40c7810609dc0db8cc703820a543fa88d9018e0e7a14fc2dd05d20a54041818f0fea1b242bb86f50875062613b81b7198e020c0e081ab052a063c3fa81a903120a7c37a86c90fea0a5437a85510d861daa29ec53d151a0b7417482cb052a1fd448988fb12121a342b18a590ce6243442785770dea283c05789108a7b0b7417482cb03560a5404187f5034a244c47d868d14b224342bb853d018e241214fc9af1286158c14f46c9937e25143b185f086330c64367893e8633098c346827d14b21de43c0889512aa23544788ae914be284c1fa8b95043a1b2455581e1063118de04181b7198e0704180453d92260f6c2fa863712221bd448643cd919a398c46d439f831e1bd41cf843b138a13ac0d4439f88da0b6c4cc84a9074235c43ea87df13ee297c51d884f04fa19cc32c853d1aa90b6e34082da817f0e7c5738cc7181e2a3413980bf1206272c68a80850136232c1e6871f05510f364c6888b0fea0a54041818f0596138416e8055126a098c5ba868d0ef2279c52c8ae914be213c4c382b901e203bc2bb8c370d8e08743398539079a0e2238fc083038206ac68a8295031e1fd4144871f061225fc267898d010a222c31b84a9130e1bd44c58f530da211cc5dc886b1dde059c0af8a3b16ea165a1cfcc0f073d1dae14a8083031e243414f893e8ec727a45ba439f8106031c2c68587038a25fc4c389830ec60a54041818f0fea31ac426884f14be2b743d98e4d0b7e262c473839f126a2f5c05f898d1bc60aa23b1c181017e133a3abc8af192d1c6e0c0843301d50a7e38d8b74852b0a543fa8025018e163c5888ac108820cd41c0429b89c20ba414d829f0fb2270c61189ba852b031c4cb80250106063c5468c0f017e243c4c48af3198e133c07180850136235c1d087df14762dd414a46ed8bea26ba367c5650d8717f452c86730caa2932267c025087a03a2092c673024a30da041c083099e312231bc5650ce6213442789f70c0e027404d898d0c6e244a303c4a91d11133e10188ea85f70a7c180408381060bec0db8cc7004a03a46fb829f13c20c0217dc27314522b340e641218dfe26ea041c12115462a2c220843d004a133c13980bf078e1fd468a80e31386027404d890f11ae0e843ea80831ebe0a565a28002824310f43678273052a095c17d8120852b10dc06380250fea19c426780d1060237cc0e682cb09c20ba416e829f0abe161c0d58cb5099a2bec339884d109e281452f89f70c3e1b0c3038ba7186e042c14a46c399de263404d86368c3f265430f899a8c6f0e8446d4629940a181c4ca861f858a2642303c4a91d12261c46a83a11219166622784c487a319bc36e83d10989164e23c87028a7f243c00189c11c4e1f5a29ac47911a91046217840d877613f21b9c37307ff0abc44d437597ee23421b9c2ad06cf2ad445f4293887a3272145c0210c89097e238816b09b5046652f8119066235543d3868907710466361887f01060d9a070c2ad00b10206051889a80b3012402c82d905a20b2c25486c10ce2097c04083c7055e0a2c1498b9b0fc62f543fb884d0ce6038408c88b881c327dc340846b0f9e11c426d875701c104664a1811911b1020612f808100b20b441ba82af06e50dd61ba88c3119609b460343759cee24d41378c0486e722ac4518b7311350d9e2cc8331051f1ea41cb425f8102012402c82d1059612a436086710526097c2368b9b0bea2f544a187f70036136c266815b1bf9097e157805905260a2c02482d705b2097c142ca631315097e254868108e6097c3fb87f90ff62f5452f8a0f14a610445a786a70ce6164c30f853d06621bb4303425f88e61a04254847109ae097c5ea8a5f19d2394c2068411169e0e641e58b610f860a3c29e83b10ce60dd44f6425f90be3162118c2af117104660bc811881030124488868100b20b2c25485f51206020448482af113e00945e7890d04b21634180815b02f2331c45f87551442158c7424203848e331a08cc2850602096426640818a2a0124488868100b212a41ed820308ca15bc0408b8508ba16bc3538293055e217c08c8bd51b01080e2038335055e0462040c25f055e227a024c4a900b20b2c1688081055e08c433988570ffa21345ea836706e6297c16b82d90a6a12a47298699064a0ffc2388049106214fc4c382030d7a1d042c886071aaa195c798453f88e20f1c79843ff864a1a6422e83ff11aa11b44c382030d790ffe0bc879706010dce45188b50dea0964183815b14850d9e118867310aa200442b87fd055e020402c82d705b20b4416584a906e6229c23883ad08ba137431b81670b5e0d9c77888a286cf16bc77885af11860d9c47085bf12760d5c35e42d580ea3cfa118c231031e387c16a4231855e016416882cb09520ab414987630ed61f543fb82d507fe3ba411843ff878e0ffc7748535927e071e37a81c687ff205423684db09ae0f9c3168629010a04440ff8b691dc50b56254805905960b4404082af055a0a4c3b187f70a7e1f5414582d705b223f444088fb07fe10d41ce85670f422d8416a8a3d0fce21cc3f083c719e617443f58d550b32)) (q (ReplayFast.packedGroup 6 0xd4c5ab856302ed0c6e15e831a86a706ec2bd835288131bfc38743d180b615b21e5c0c90aca280a14ec9e105390da60d58b9703750cf620e8d948637239c53188dc85ef0af446e416b894a1a2c67d8d7308e204dc0b542bd81920a5615880c2828332c43d840d59a922372064c0c9113a23cc2c788f301aa3cb433b40d591e603540a088f5052a0af458788e6857b0da447b82bd0b1223c215ec46b0d0216ec70686a70356009443281d115363a4a14ac8ed158223ca0a0c9cd11e50356479843f0dfa19f2064cd4d11e5030e031889c811700b4014826707e9020e30181e113f21efa02bc39f011606dc02b80830f4a030c0c781a5135a14d429e8c4881872bec02b408380ae022c1cf829501060cd42ae8afb0386071453184430701020e04189c300ae09dc04581b7035603241cf8295116e030c001868d01aa270478f855d15f605944d681c514c61d744c482cb08da03341eb89c31502128420a8b59067a0cb407f89bb0ac2296a07fc6f513bd035604189c30186000c346805704d6224c02a839f011606ac44b895701aa063c0d081a511e626b43ae8b210a02171c165885f10ca297c5618a9b19a231c43638527094a1814301838908620c6c38540d584d6224c025843b131211ac62c885f14be2fd431b8dff1375030e02b808f85ba1d72041c05705d21d7406180830096015c1358d150192022c0db82e9053a0e7c022807900e213140e586f906d62f8404789bb093e1ba40338f051e6e3c92061c05705d2032404581b704d6345402981470601020e02b839f05d201144e080c9011606dc1358d15052a22dc041849f0dd2295c07f895d00ce3154332867f0d3a235c78288f3141226b42e380c3132e01c4520898910823c92061c2e90eba015a041c39f05d2022c4dd8083011f015c1cf82e9008a27041358d1500e220ec00186870e76282c4d64057811606dc064839f052a22dc487808f13120af417480c313761aa44cb8abb053a03542688083138220ec001868705ee26b402b8e27044e12ac0a08301031e17b4030820885ef000c48784d113820ba414e830112ba019c46b808718a221ac51d8b75031e28fa14ec6eb05ed035602582e9036e1664262836b0ad60f2c14e80d482831a1c4f7822710d2063c0cc87fd11e636f40a088d681ab1a741b583d101aa0c9c28843cb84e63452127c1b712d9015e1cf808b057a030c4dd89ad0ac2243c28086a9132e0ba40d5889712ae134404189c11c4e1b0c0588079049e211c00182630d0e27bc113885f10ce21a40cc8a0510fe20043fe8e070796102453b85ff00ae15b2361c2e91a2a2b9433380030dba27bc2fb8a5110bd1aa61748bf4857b0a541cf80c90116023c45b80b9057a16040478989064e1aa42708023077e289c1aa841f06691aa60478989064e06dc5fa8335144e25b229fc6ff05ef1e9418442bd921e270c4c481b70aee0af44e082f70a7e235c0438e5902ca1b444cb886b0ea62b2c0138bf50afb138417e83bf0e0114fe4ae830105ce13846ff8023143e06a217bc6cf06050af637a8af481730a541cf80c9011606dc05c82bd138102e64dd89c3121e22dc005853e811f243c0db88b70172270417b89bb011e270c364853f8f4a0c0440e82cb05ba000c13186c30d5223ca047c0b9138222dc0db890f011e0bdc29f86eb05d225f448788b7011e11ac38187f905d2235c6de84a1010615f40018271105d15f63438c410e3d14fe17485a9061212840ad895d0f4a235c23587030ff2288217bc0b91382243c0db853f093e1ba417b895d00a6235c0368dff031e071471e86228a7f02e44e088b7121e14fc37f873d05ce0b74001878f0af91cf605c89c10a7e1bfc39e89c28a7f270c05c89c1036e14fc367873d8bea1c7e5fa89968a7f1e9436783088173243c0db853f0e7a02e4174871e8e7b1bd41f880030b1a259446b8263036e1cf424f84d10d26347403680670ca6075459a818f097e0c644cb473d8dea16340db871f13be0c240368053028e09cc621471f8dea1b3e3d584e08a7f0f6c0db82bd05d21b8c3498b05017225944fd856b06ca0dac24c8b2a857b1c7c45b40b98dee1b3c15e83088117032414a88b7017209cc15182e9011614fc38fc9bb1386002c416408b85ba138402a82e906a61f64011855f0b0e26ec0e68e27031e022a367c1830dee0c22364c9c3001626ea354c2e913861a0416e800305961a9437f89bb0c6e21e44388795141e0adc35481d70b5e218471346c3969a134a31bc2cb05d230bc4e1453f8fb2138229ec6eb0dfe270c3a389ba817302e414dca63131102e605c89dd132e06944d6818f073e34644e1826b1abe0a9c27087d9053626ec3a38535905a270205cc26b0192073414180b900e22bcc0118052833f059439e86d08193278406482e7033d032606489e08877029461e439f837615ec501835385ce13844f087c4811726b4487800304c6270c30e889712ae27041a98ba10a7e141442f808b15d2297c385821d027a0e221a9c9ad0c3a270471388090a450c661d0809514650a7e2c6829e85f7179c2eb836c853f009421e8352845f03c4077843083130cb473f4083845e1b743c1869b17c1018e012808300c502fe73789128107020c0db81c1198e0bec05f40c78be216fc6fa40bf836e331c05f89cb010a18dc624853d0136138402a82dd05d2) (q (ReplayFast.packedGroup 6 0x199c4f18f4c845b2d542f586990d2a092c3598ea9072227c4508804d009e08b40c28306879b3adc1c5c0bf1146092c1e688b5073e17c44268a5f095e0e2c61788ad05962fd2257c0b9073d0f3637a825917ae0dfe181837f09c10e2e2b284a90d1a3a1a1bfc6f50f561982125c6f7005e22ec09ec8210fe500be416807d116e1bdc39d873d11621c7c45a88a10fe60b2c125845d09161234243870916aa226c455859108c61ae41e680c319fe228c3af82670d1a21ec452838b1006203454d813d14be1dc418b802f0d8e07fc313837e8717159c43d88a50a520c7418b861b1c0a1e4a125c6f70e7601f445b87f305961cf4458871f116a159c43d88a50d763ce435f87450cce19fc5aa88a30b5e278c140836f17fa0e2c13380c3014a0284455889b027a335c72385290a4615ec18e865b0a0a173c125861b0ffe119c4568795095e1d6a09ec267100620345748a5f0ee20ae409e821d011603c4748823d03fd1d7e39d8747831e387a3a2c18f0dee1cec5f986ba8e87099c43f473b8e76227a3a0c5f90ce51cee03e873b116d1cfe1d38e2a8e7b035470087088df70eec2b986fa8e3f1bcc38f872c8e7720b4634472d9dda1aea38fc7090ba7174c37982590e1d1c2623e848b06d91c0e34980648e0310bc4e746c58d8a19ca0d1c587034637ca226c69308991ac61e386b117351be61dd843d0df61b2c227802a8d9f0b4436646cb8776233a364c6950e591b0e5e483e50c4a0ea408c87d48d6337543f146a794d20e8230fc3530a31181e2808cdf19b116761ab8aae8b17068c06145798b8218c22abc5070b3915267348b208a6b06043758308827f12ac09f41198952297c5ea8d550d221b2c32c86570232102a289c26705a22e5222ccd7308e20e6a224c46b0d4d0a7625e829c84ab095406144398ba638e221ac48f1bb510a605188be87e311c46b987cc82471c1c21a41079a9609bc37181070cda048c3498a9314e20e3c78980a511520bac03b81831e4606fc33784990a2628721b9c37311ad0b96005889e81ff03fc46b82e504031bf410042e581fe0b941f888d90d0e235c53188d10b76232c23586a71d32217c43288690b1e2b4c5ea8b8d0ffa350c44d80d311b50fc65be88d685cb03fc46b88d105ca2df446c43cd8b5e1ae2172c2e5117d0e5628083170ae90b96172855f0ac21c2446082ab15ae226a172c5bb0d4a098c4f7886b10ca28ec54d82e50186325c29a880f0e120c5404288c10556226c21c88cb004a152440383cd08b10b9612682e511b61b9c03e8395020d0b960f885bb13de219c40088651536217c52f8ae90d0e098c462887d027a339414a85fd0bf61c2446082d114f20aac15c8449113610e446580f50e861d146f583f7062e375a07fc0ff11b21a1c5e788d084570ac4156889b00c6230207fc8d101fe08461b988c0820f0c143db830a81ff159c5eb882d11b6155c2b382cb110902e65eb806301b222ec48980b90dea0964624830305ca138403680ff0b160ac402b40b980c62f5c45d80d912260ac45be80b8817f20b413882dd0d32084411582a3017e1ac46b1836506d6175c6648bb5093102fe03182dd04e20a8c0d583f10de2015c5eb81871dd21bd441685510ce621344278a0515ba10a430f8107017e181c2bc46298562243205fc0bf1361041e1f886f505ba09c434c82a303562f5c378818700ae1544774882d0ce6213450284290c3e213c4fb822b056a327c36186290c0e1d040838ef08d873ae4378805700c61cfa358cced049a068c3cd839104e20b747578ca506d91aa645089c712291a462528d888cfb117c1f2463787ca0f24304422184423ad230dc68d057209a43ff43af847a0eba2fcc859109e28ec56e8a2a8bdb08f45d145898ace14d216cc8bb01c222b202dc5fd065e1ebc3d48589170618c402d83a9073a0b6425b45898b66170c10a8d89072d13264bf80e1123908ae11582dd04e213222bec2ad120514fe13b8c3f1e95016647c8059120914f602b89288a6b0664294452787a6100a268ccd50c11131636986d505da1312251c4a31e6511ee331850d0d7232042f7420384061ac20bbc9e118bd03260dc8c5e8187030c46f80c902ee032406188df055e11ea24fc26705a21a3415c8ccd14f111ee55a889c88b310f43da441d93a2312a1f7c6f707dd10560ba861b0605054622c815109890f8630e8ab30ebd0f46217847a879715ec477438d8d223cc21afc5f90c110c6e0128a3e857b0f8443f42958c620f443174177855a237206ac3570d75030e061831b02ee23a41e3829506be0af446e826b1a2a23dc6cf80d486bf0af446e807116ed0bde1ab844c82ef2fd40bb82f706a505de17488f705ba238434680c909c20b2c24f831b07b60d4c52c88f1077e0af446e8177034a10542be80230b1a1f642808673071a0d3c0d58188852b0d7c14a42f785d223dc16e88e10d1a138416580c914b21eac478429597ea0bdc42780c90796107414a88dc879710fc47880c9079619ca17bc8e900c6227418d89f705ee0af446e835f09a20c1437b88f51e4e3522268c18302ea01c45a1435f81920b2c17482dd11ee238434683530aee0d7a21fc6ff060a10fc18142f796ee0bda24fcafb05ed01ae0358302887f05d43de422b842209c44ae822b1b8110ee1358289007211d429f441d819219cc20ac55f09c2) (ReplayFast.packedGroup 6 0x7c405e457183e23cda2b7c6ef0185153e31580c28a3b2ccc06144f78ae2030a275ceaf0185131675c80c2816707c405940d783e2035a257cc55018511d64f180c288b32404061445594fe030a229c91b0185113642880c2885b214c06142438486030a1eccb2501850f2e42180c2831707c40c543799626030a1b7cab101850d660f88ada806b00d40614205840a030a122c245018500fe0f8803e83d307a406143078bb2030a16fc1f10be50b1e0f885ee849b0934061403d83e200f2106c20d018500de01b80c2856b17ac06141a983e206a2105c20b0185083e10780c2845b175406142098bc6030a0d0c1a101850116022820913760b1c45a822d030e3d2211fcf5b0b56006a116c209137608b445a82b5047e243216cc6810c850ad6183822d841226ec15a8551135608b44de804505be235415882af121a249c16e8aa7031e0684531875d0186261c4ca8aeb1272397215ac045041226ec1588ec3121908b602280bf056a249a022c22d124e011416c8b771219011602280a5121a08b449382d980c60b62116c045045a298c4864307956a22d215ac209055e26ea022c045041226ec15788b5060e0ad2191c2350ad50c1e10489bb055a0112037c1810dd60924454853509ee1b64191404586f208244dd82df11aa261c4938063116a0d641b78307135602241e581ab00de0ba402289bd034e0a76375829c80df140410489bb05be235449f8063116a02244df868d00de20b423681650ce621344278857140a27dc3fe85450a8e3c7426d8603042901be10489bb05be01bc46a43cb841226ec4c3892700c622d4158890d127e34644df868d00c622d416f88d513ba26541e383cb183e26f21e5cb7700e220b4154846d02ca12a46b64379924e187c1b7c2091376018c45a826b0c510d664938063116a08244dd855d0c510a761748475053a16a2037c06f13790c1e2a8861e85bf0b7c3b4890c85bf0b1c16cc8b504121792163c2091376018c49382ad056b2ad4486425389d6030a11fc063149d08b61bc82099a9a2b4c45a42039ac2030a0fac0951376080c031892704c208b4104886b10ca28ec5c6827d03ea063c4d5880f1566380a116cb5d1375082673e86d11c61080e4dd86fd16b907d610181f51379080e4dd8203116a3c9c60e8994840711e404a820317ca2e2c4ca4203978210b44ca41f59a8226ea0f7cde1058907960f280c283db11b425486a68397080c7ad4001832a067400041398412030a079c3c9094a1a2c1ac86c50ce61804426884f10ae297c09c89f70ffa04dc22c8cd50cfa11c426d83890f422ae4004810d0e1634e407941bd8d1234c20a0c7db0185041e03489028093024c12583cd1142012411f81070bce320453886f1116e0b643f88064820f012411f83cd1142024c125836d0bae143c7008a710de222dc03282d88093024c024866d0d760ad437a86f11162041c76188a2820f092c1e688a1116e0b6445a88bb06d61a341688a5908ca15bc19988d280930f3445080930092228c08386f50dc61bc40a088b5117622dc458868d05a2296411641078092228c228844f06d6024c35c8bef03ea16bc45b88b1020e039445d81bd08a61b4c49e88b51e7622a42b382530ce6213c56e826f0cde13fc28e854f03de1484716831500bd012622a836b012609b465281cb058e0b7c45d81ed060e2fbc0fa8ed9116e22c402488b4860f09b437a86f1116a22dc5ee804911610ad6049866d0d7622ec37a86f1056a22d211fc8b1047e0c1c37a86e30de222d415a88ba860f024c64086b906da118c67f42b5809222da11fc8b11146050411f8bef116d08fe45888a30282024c640836d0d7216842cf824b01ca22ec38184c482831b8c37888bb01ca22da083c8b101261ae435d844f08a211545f7823f116a0ad4451814111761b4c31c8106856b09b452a85ad058d08fe45b861d124a012445d41f5879a22845f788b701261ae464086bb0bb638042ce88b506da11540fa88bb047e17c42fe884d14be1734451826d016508fe0498c811c020db4116c46507b107d604986bb190238041b684510d72176c492826f089904f6375813c809307d41c5804883eb0e2c04980e5114631a444f826d089635845b4850d00e602ca024c56704962284024887b114a17c402dc5010bfa213442a8a0514be20046d889db0d220cbc02d87af0f521ddc32e862f0c620eb411f40e583ea030c1e688a105a21a3412586c105b2039445a856714b219cc4268a5f0d8e17dc634889f079619ac4f140e5812603920fac3cd1142092c43d88a5045a22ac0fa88b50283024c37a8ddf028107d616885bf0ace0c1c3398469062e0ea4426884f15d22b74395851303ea14a20a0c2b50d820f3437a824b04b20c2c0a08302845b0f343388a631e99024e04984af1169024e34a86f5012622ac5a5872c812708b406186991146164444d83cd1142099c34988bb05a22d541b78357116219fc125887b114a11b460d88b7076a189c15c8513011609a407780f103b207843048431063a024c0b38a908c4f1e4c3c88a5310e219cc363855f0bee2e722c8cb55095e22d437a8f54895f0d5c458822d01860f34450869911461a4c45d82d116aa0dbc125887b114a0c1c5be88b6860f16fc2b38673109a215452f880119ca334474f8e91047a125a116cb550bd609341168715079a)))) (q (q (ReplayFast.packedGroup 6 0xea01cc127007104b60968038825304a401c412f825e00e2095c12b00711236246803882df05bc01c4035806a00e20bdc17b007105e60bc80388927124c01c409b813600e2051c0a3007102860508038814f029c01c4037806e00e2248c4910071125624a80388203040401c40fb81f600e207cc0f90071046e08d803881fb03f401c44cd8d82133217cc6c105f1131e36084c687831b041e045958d821652265c6c10995036636e80d88da71b4c06c46d78dae036236ac6d501b11a7e36d80d8897b12f406c469d8dd60362309c61301b10bce17980d885db0bb406c42eb85d6036217ac2f501b112fe25f80d88987130c06c460d8c1a0362171c2e301b10ba617480d88c23184406c460b8c1603622a6c54d01b11a6e37480d88d1f1b8c06c46258dce0362310c69d01b1179634d80d88bc71a7c06c45758cb615d22b7c6250c41096e12d85e481071a3c041436186c215ba000c19900010d961b285e28cd311b433445898b7e162215dc5b305751b661ab8eda8d9710845a94629834218a212ec25b04b9102612c8408876716041d946b38ae61d522d5c8e50b5519b62108af48b97096c792447d88fa19b22bfc57f0b9514a613b85288d4f09ac28c469388422cd2345c0a5108119fe01780448cfb108444b46798842255a2ecc48f0bb115be01c88a3010215ba337c6e31caa0362035c26b1abe01ac152466d8dee35aa334c08902ca045a32ec407004a2a2c6f989e102e23b1a327c7611155190e21089888c6f0554074432987a210bc193857f176e0db41948669081917be343826319d112e625c80d8884f10844d640f584b21bfc21340f3813a320a047c45f01e50046458857704d60a2435286c1130622442f7899111260044047893a8023015423586810d5621945c688690ffa217c52f813715d2001401c817b1bfa0b2c74f800f0cbe238a007c21d01ea0ae2002c68108d61aac43487fd10be297c09b886b0ea62ba45478ded0112059432f8113022e08740088005001d18ae31582ad00c6248a315c2770a5222c21fac2af1245058e133808b02c60fd2314c24d0271187e1f98996826304c401c45d384ce1f422e8c3bf1af10d0e37f834285930b2400145b793320384495455d8a620a0c18a80851c41120e24180388903120401c436f86de09345f08138881b12145e3402f805e1a5c379847d0d75021e044808712050a7e04a840c83a715cc1dd829f004a19442a981d283bb07740f08608805f174c017442783020c2a1aec317063a109a017c421005e2cd41ae8a088a5310842948c3e845f140c2db8522827b0adc15c81d9045d00be017835d06d900be09e80d90aba00bc15785770e7115760c086f318f50cee504833b197d14d6210890e8947091c18040ad815a00e224ec3cf083e12720cfcecb0695003e007819e81e31a1c3c98865056e0ae435681d901e203bc30f4489971a294c1f28f210ce510360cc806304fa1e04509877b0abe158c20686cb077610ee37c8678881b0e845558315055a0ffe403891e87f3289c029434180c624aa0f9c1f3095a0d021dbc4a90bfa0e840f681670faa2e340af8a5f0ff635545d38cf305ae17421bec37d13150a56126830a8287050c14a40a9815200e206cc0d90842270a06cc3b701b10f76193809f07a6359a06cc0d9122610844e18c1100c624b21bac48900710dce2b08e3486cf025466a4343885e1bec206417d82fa00e212ec58d1e79084637f825d087d00e601c88cb0422298c45f431b8b8e158c447429d886e30ea115c5230a42066c0c98b2c834716bc10540df879e037a0a2c24d034503fe2518608817f1a3c412406f84d62ddc0388342807300e4037839f118101be2108372808f1bfc3654039808e108446b889b0c52084445f826b0842235c03780bf11b200e434080ff1a5238ec46840ff8842235c2a4837480df01bc46882111a7622fa037c0bf11b2171c10888bf0342387c45f40398072226c023c21106cd00e621088d711b6011c05f88d9042222fc01c8421055e235a023c047042222fc03788c104d60a72037c42111ae0ffc02388d50dd6084445f80bf07b608fc46180ff034a0c6c21e89e1097a01ba023c6eb042222fc05f88d90842235c1ee82e311520ba4461818311821a1c0a08267008e0514468822b0ce50f7610888bf017e236421088d707f20f7446043f98842235c12c853507fd0f761748259087508ae4278a0f15ba21342b185010b8e148443f83dd0d5902fe05f88bf0423108411588d6817f02fc21088d70aba08421bfc5811dc102fe05f88d50dea0964315837f14e21afc181869507f2302a315c0bf11aa1784605837f8c5602fc46a82590dea2a4c1bf462b8842084446b40bf817e03fc46140bf8842235c05f82108c530abc460462784121ae43338474835b06b439340f581ea2ae41cd461f873a16e212ec645030609722f9c3cd11710fe61fc864e8bdf1bb44d845eb80c6247a2f3c1bf03a517967928db3144d167643d8063110514a6158807d00ad0fee1fd87888a4b2c7c5c54395863a0e521f1ccd70a522adc29285bd07c6141431b44638d2a118a061c59d0185068e0d180c283e307c479d447b83e211ea2f1cebb0185176675080c28bab1c34061425184a2030a2d6c887018516ae3f780c2870b0e1406145a983e233fa231c463018516467ba80c2817b) (ReplayFast.packedGroup 6 0x9403181790d4e01142df863b06e60fd425e867b014d12f63ab8911097a240a1b9c63b00c600940bc86a7008a1b044e08b370b7e066464b8a9b06e621940428da502122622360c62516b918ee0bc868f060a18ec37946a784b21a6c2c686550611005e058801683fb021423684ab0a4607f44eb85ce845714042b385bf02ca17c45ff884d109e215c0c98a0513ee2b743fe852113b208ac109c39518e907f60ad81670222038c0ff81fd0162084c36045e98b8e17a234bc06307fd19ee0c78bfe8ccf0e9c18a83548987130c36b435586aa1b9c1a74655970e179a31fc657027d18f632088a28c3306ac14b45a98342288a2d0c9d9165912ae09a84ab173515e618b87368ae70fcc4a6455b8d5e22244328655183115462358c8e89fb11cc1bd44bd88d60dea0f8cc810d7207c435d4433884224a220ac60d0da9101629a82ab12510b1e35c8c810b3e0b1a1fdc3fb00210ef606e88fa807f27844028393007d0ade34e8405077a1a7c20a830481e3171c1338687011211e407886ad171a217c57482b703c23ab409e4405897a278434e8303077b154c34e818286eb0ef4467434586ea05f421980a9080a13f41a2871a8a33108455a88b688b310844e04453804a10f463184ce85830eec160870e884f108402b43fb8ace01121fac0a902110a8e0db82a2850316ec647424b849622e20e3c28100a5053e34d85730dda053c0e3435b87f6011a1accc4905d21f743d242c1805613ca15ac69d02fa0ba4184825913c212f436b869f0cce17941148518850309d4160427f82c212b4540425b8b42167c477420f856a083a0fdc2e9152a178419f8c490172183430c8302838300941ac419f8d2e355a008c427033e00444d781c1084226b441681fa848b1a642d48d2c838b11641ad824483830bcc21089ad038a27dc42781c113562ad445883f5084226b45bb80710be20bc20f5c7bd1eb107160f581c184b600444d786f5019610844d6825906160a0413f83030292027403888b10216013403682af124602e415381c1038a2a7c1e0425b884226b413581fb92462ad412d41eb884226b44d58011135e07ac5318983156a22c40448b8b18522644157892304ca1d740fd80b883d711b43784011802207aa098c2590ab500de24880370261004621089ad0c7e18f4491826b00221bfc4d5857914c6260c23c867b0b8215443398c85109e24ec4fb82dd1e4e264422982ef0f4915462108551135915e631f80110d3a1a0437f89ab0c7a248c21089ad06a615e200bc01701b515e62bc801102fa10b22bcc421135a00440be863f0dfe26ac34e863d12461c1418082390d4e15942fe85f118ba15e2382c421135a1a041a9c2cb14b20d4a33dc421135a18fc008869d0dfe18f449182d90aa3154403740118c7a248c135870500220ba433d40118c7e108435284cd0c7a248c0688a6300211c1631e8b7712451b6e0bd83008d930ba43534223844603e4029463f884226b436d863f12760b741fa463f884226b415786db1246138402a86c90c7e31240bd8e59000a1bc653189828db710844d686c90d0218fc1818305055e248c35389e104b215445d9816e8d9310844d683f500d70ba403546b388b205bc0bd82430e09191e0bd8052848b0c0c18282450f4918fe43189230c7b0344210825b1359060e0c18c948c77095c2a941f183e21262179c26f05e50bd603c803885e7028414042a385ea0a8a160c5e305e60b0231cc03b041918ae2f286d687e3213452f88570ffa04dc1f845e185d21b520e3c553038e0e3a053c0a7050d115e38584568a67199c35d438f8a9a1a6c36a42c183ca0b021a3c2b111710b7e07e82c283a70ac448840c98192331a0aac41f02a900ae24786390c7e00bc1c7859f03a617840e782330aee18ec31e802b05be0502015c1d5039e00bc29987a50ab63244227802b1bba0d1c29841418f4a05020e9c48f0c7e18ec2bb84211e9e22f411a81d2803f007c2a941d3866e06fc0e945e1834a0b7c0d0455b82fa0c2a2a9c2ed05d6014a247c58d07761bfc54443fb887a009414983fb0ec911fe45c8451855e24aa1fcc92b055a24421b1c5730376073a0e0c1c50382194219fc2e90dad0cae4e089971d6e1a04520425b855e22c20e3c6210bca0db20cfc62b1211032e24786970dea1ae406586f504b20c2c18181490ae6071c328833f0d66067a0e3c60f0aa61f64029419f877e191c58680528197032c37a847f126606e40cf825b00a5067e12c86f5038e052418540cb891e1bd434b86bb089e114435c836308fe24cc2b9802f0842156c307863d033e0cdc221895301960cac1fc448f8dea1b241b683b50bc21bc223fc6f51afa11fc24787091d4e1ae206fc0df0db61b7a384c6f508fe123c6be8eb288ff35f46f886bf0bc20db221cca49091e11fc68284390d711c0e1688ae914be087428982690b9a0784383882a8df30964379c17906151bc62b98be88ddf125435f46ed8ae63cf2375c6f50f311ba672d85348dcf10ac19a46e3806a04b236ec0a91ead101605483750809050e2fe885f10ce281452f880113b633640a18b7882ab0f3c06f86df0f4605546c584c68db70554263454f81fa153a107c037041d1b061e38b61081d0c8e36983230dad126e0538d4a830b1ef46ad410b8216061224cc10b0931049e085849a807f042c01f403b8216)) (q (ReplayFast.packedGroup 6 0xccc4a98017069d02fe00d806b00ca065c02280ff01b2189405f40d980d6006c0328197008a03fc41380bf8a7a270405f89890156086205fc2b71eba21945c6806b003602fc001861f004a178c171826d0586101c1e3807902a230b406c80850c1a1d3a05fc2b71eba21a43fe8865171a217c5ea8ae904ce1a1c2398011112e255c00d861f078e0e8c23b80bf071a0b3409e40ff80d607dc3128f1680db2ad4035406580d6006c15b868f152a1aec065847b058e1b5436982ed00ca1662035c2b700d60444036891100220a94338801b04e20fec2f4406d854a0444035867100360adc00880cb07f60974339884d10b2213c42b87710ffa1a3c0e583bd00c623e4065890d0b7e03fc481843700d903fe0128add13ee2f5413388fd110211b439b8315063a0c5c4038905078e2e2c05f81fd032603fa152c06b02220a9448880110ce2065c48683fb05be3d3c111864111f50b7e0bc82df0ce50bae0b7864685bf213c50784d311f6178c17184a30602095c08142a580d61a3c338863b03f63d3a138c69b03220972088c06b0ce2006c088825d9e9e0ba45014111822200440cc806b0036031c1fd80450b7e24e45e781f980c60fe2088c06b01f207e4035801b019603441fd801103320adc02285bf055a19cc2ce8859109e215c42a85f90ee22b743fe8801012a02444a885890a4617b428287070b42057c088839b047607fa115c063123907e6035863b01f319c415880b9879a3d3a035c01b03f214d405c80f9069a006c0fc80110332006c15b89c10a7a0984035898904ba000c2f182e3071e01147ae886b147608ac13e425d931211cc2e381991b8e08ae0428219804a15ec5518109042708644f080c881f3006c07c81f98c4a209a07cc0b90a6a0d340bc80f907ea262207cc179138200442e38199056e11ac109800305c60c04357823913c221ac07c877103f20afa109c9c1056e11ac29e82610022171c44b89570332006c3438dc30d5a021404b885f10ca2e34724865b0a06141401283e50e2203ac1ae87af15160cc46e741978036031e2a68259029d02e600d868f104e0d3434780b90396000a05cc63b0a6a098c00d858500d62a8c036406b8022066400d82b707b60c644cb8a8b004a15ec035406d952a1a3c01286f10aa6105436b8cc70c6e014a035c3330701006e00d80110ac601ac05c80c7056e01b402281970bd207ae44c88b912b208aa0cbc2b70036004406380b900d601b402285bf0ac6051c0f5831b031e065c13b82870aa23b9c05682231269065e0088563056e0616157855114c622aa0a3c5bf17fe063c6ae406d8ac61a6c0fb85e900da065c495406d84b21a6c174826b1abe0a941518309028e014c03685cb0b5e158c6ff8185031e17dc3d98a0706d1065e157869b03ee158c2f488b8803701ac05c80c7056e00440cb8501008a16fc2b0825d003618944ab8897116e27047ae885f10ca28145c68a9b1c9a14840c982130535006e00d825d17de15842df850112ae225c4e0853d1eba1a1c133885f10ce089c50288010326066c4ed85ed08ae1c1c41f80ef073509760fb862512ae225c4e0853d14c62624235825d0006178c171826d05bd09762b085bf0a02134c34382670ab6217c113887f140a064c1ca41f783e2095c4f0855302de0c120cbc69b0172065c00dc00305c6006a0cbc06b0842270415b80b90d3609640f88473018e3adc29e80110b8e140434386ad10be17741e28197131207dc31085e5141216341da868b0ca507de05c842100220adc28080c71d6e01ac4e0853d0d3609640f884730b8e1a1c356885f0bba0f1443487fd056e1a6c12c81f102ca07dc30585111a79065e23981650b8e1a1c356886b0ea621a43fe8865171a217c33e86790112065c71086691e3a057418e802903ee077407885f70f820b3421841f784b21a6c2c6825d0ca2154c1d384d90d3d07c6181830b02f6154a035ca9501721a3c15b82f303e202e4347806b04b20c0c2a982eb03ed02e606382b700220dcc33885630172129c48885e9063623ec7a7822385c6178c1778bd304e203e411189e10db5129e1a3819903d5105e04484d081730dcc063867101710dce063834d0c4a2fba1afcb7d069902e605c8f4e869b015c7a7429d8d721b2c2418692832306441818417060907ae2e38bfe83230bb40f58552818f004428082b700c60dcc33d80450b7e15842d8834d0c260644063818f0be217a4427898b15ba369c14e41918ac216fc280846d0be22ffc2f4884d109e215c0c9819b113225644958bd5140a1cdc3fe89db062e0e8c38387a70736064425584a7065e0d7a309c2b70d1e2a540f8ca6303e10d3600882b70cf601142d887570ac20dcc1a685e912210d360318011056e19ec02285b10eae23e42b085bf06e60094280868f152a072c1de82670c26240c21b86ed066a17c4427885515ba20042908315069a0e9c31785f70de2154c36a46f182fe3262376c02501822ab2373ca950d1e095c4f085530985184e3ab88fd110215842df850108da17c45ff884d109e294c0c9819b140a1cdc2ab8395062e20f430445b1802219ec02282b70d82034477280630d8224a41b98199192e09844068a9b1476219413e8f5d010a02544e0898915461a3c54a8109004228c466385530b62184c36a467b804a018c12c869b0b1a12f632a830286e7) (q (ReplayFast.packedGroup 6 0x1e1c67d81370a6e3c7432d802d00520ec430a87c70f861c2c1cc819303be06b2127c04108423c5a084c0bb0036010422c86f50212108402b825906160c0c122814905f2013408541098d96108414e8695175502ee55a80418082042433880bb008a06162bb8f4e81770104023c0f50089010600d81090ce20044020890d008e02ec44f8c3f0a921982023c041121a0424023867112220a0444f8f4f02ca032c12c86f50b1a06140c7822f839e2d5c1274185803600442b1867310ae1ff44278add109a28145ff822f0b5e1724329864b074e17dc0c284dc85030104486814f122107de2cd861a829f0964031806b81961bd42c6802509790106084801b008e00443388041103e01142f4855f00d619847a74041808e042433882b1008a01047a7838b068d0106156804101960d02020c0630022066400d80410ce6213c56e8b09061a0c545ff85c90a0208bc42b87fd10b228ec4268ae9055a0ac42ce83f90dea0c9412c83bd1e361a345ba8f5f053e021404883c50456186c41182cb0806390c1844041855a00442b180cb008224aa023c01b02120044338814f121a07dc2e382811742219452980471e9e0a961508672808f006c00885c71742219452986730022157c2b183bb0dfe10ec02342818212006c0fb80110b8e053c48686710502227c61f8719054300442b1866085170bbc17542818212053c0fb80110b8e006c340806311f2038448282791c320b64481845d0db909e6008856307e50976211828b1bf907de0a7890d12221bd4084867104b21be444f8c3f06060c2c0bd84e0835311a42e48578830b0854606414f803604243388011029e207c022818503ee3d3c12c81a906c507de15686ff03ee0d1411541f7823e011a0c2c01b0212053c00882b1055a207c02281850cc222820c2c01b00222c844328a5303320ab442f85c702f219cc0c283f50455061600d8681002211ac6c282db0a2e09e415e414f830a053c022810901960d1a0e0c2b1049506160848011029e01140cc8bff0b5e061429488b8830b1bd437782b116aa1ae20a7c14f021101060d48040829f018c156811c8263171c04a8abd142a203a084c4211376015c0c280bb8b1a01ae12c81c080cb26ec4c486f50cd9018602280338dfe04c200dc01b00d6019415b8011006601840fb814e80c30bcc03540338212006c035842100ca1a9415b801114c6352c0308989010a1a6c23589bb1c4e37ec3fc8d450176059475580330006178c17182d4806711ac6fd87f91b7a1a1c6288a8f0d0a2904435831d0ea6057433484b30e4a00ca05dc4210175042603282b7021211cc00d806b0a3200440fb837b008907de34d806083e302b45bb4109856e019400d806b0a32004408483fb008a16ec2a881cd893622ac09cc0ad1a9501ae03282b7039a11cc09c8535002201ac1bd890c80d7006c126806b08421a6c61f82e90605073600d806b084230fc174842d02de05ec3ee8052827301ac06885288237046c15f41098d3609540f8406b80ca006c15b801100d611cc084824d06f6011434d81390d0e0ef41718302827311cc09c414f89fa011209cce6b029d042603585351d6e07dc12e801b056e019400882810c4a262412684730b761abc4328a9b10d61d4c012810902b60a94031824d1c9a063c0e685a7027209ec77b428196ba019400d82b708e600442dd86af10d21ff44328a9b10be28144c48281131209340128aa30212056c0bf8cc70aa60a84152c57b01910a862808e4d031e07340d582330a8e151434f832d0ade1362084c09f02110a06008856104e3027c07f425d832201120fbceb7012a019415b84730d4a006c0fb800305c60e14312869b1c4e10b4357815b198e21ac0f28753057e03b478741f780ca0adc008801b032201142dd8da510ca2a6c5c6885f0bde281404a87d7032a06740c782630d0e11cc1268df30abe0a8436080bf112e14042ba87d283231a6c0c841c78c22192a035c065003600440fb825d00d61a6c0228271049a18f417181c7060109c6022864102f207f449a82e30859081e01a8206838f05bc0bd81c684bb01ac31288b7042726240fec17907e907de008806500360adc23581f703fa01ac34d8281008907f600d80110ac6053c1fd41f780360194352853500d6189434d88b71c4e05e421682cb05c6154c00181f700ae3c6c076883e83ef00d40bc809b007101960fb806480cf1314495406183420934257830b05c6154c2d5806100ce18a42d2836e83f73b4c6a541f7803605461378474817f15ec6f94065817e24440a888b9056227042c780650ced05460fc8458817f05440fb868f017d07de0a8835e832f113c19141858842101475b415180361a3c14a84af02fe154a0a7c54d04aa053a09ec24d0de503662e78522817f07ec3388f4e80db120c688406b849a07c2032c6250d1e270200dc01100ca065c05f83fb01b2006c03582b700da17a4364847e815702ac07f897f08560446012857b042603aa055c0ab07e625fa07fc57b0212331c12380c881b3006c03586c9002202fc0328277056e07dc34d804507f616fc0368ee7030a08c205fc06500d6006c15b8011032e01142df80ff017e044431280d8822316fc41380d9938222dc7ae886b10ca21a438e8b8d0ffa15ec14d801782ca11cc0448e11168e3c9c6f383ed078a0e9c4cb84a1062a) (ReplayFast.packedGroup 6 0x10600d853d1382225c4ab8033005218740088989008209dc772808902921bdc3f982cb048a000c3468267010611ec0558997078e02d405e87d517162b141bb8467063a173c4a081dc817b1e145748bd51c12144c134840f03b205ca055c57b0dee006c07b80ab0cca1ae2041c0330a7a099c00d868d0112225c4ab8011005216fc2808083017a265c1e385d3142e1e4c18e83170c3502f600880290b7e101c05e88030e8e391a05ec0110a02006c2fe82670d1a2ba45028a5f017a0ae46d886cd079203bc19786e10961053e00880290ac21404133801b0d1a16fc61781ef1bca21c443a81af0f9e1fb41ca41498112006c29e889712ae00a4008846d02ca05240a780030d1a0b4413f8a81094a05d43a587d50fee19a478e83a30116333c3c888710b9905d60b2868d08da0b4454084a504fe2ba452f808b0b9a33940de866910661d343fc8786829f1a645b4826d0896143403980b2829311b400d80290a7a225c4ab80110b7e0524001869916d22a9c0c781c91c8e0b5411d823d1006202c1658a5f14263c7425b4149802200a42b08501003616fc34682d104ce020c17081ef15020eb41d481b115b1010602b804102233d3c084c18108a5010601480110a6a00cc29e82610332262404a827d0efe27f464b857b00360c644cb800b013900ce01982011e2e0102055c57b084a0ccc3d18559050e070c1c04041803600cc0be802900821a040088c1510d628ec29a853d069a09842ef82928067108401980bb14c602aa019cf170065037e00d88671002219454d885f14be28140148681002216fc2fe85010ac2393466c89db0c6218bc34881f28067004401485bf0036010434089890892219454d8535192e17d44cb8333069a15ec0194041808208044e080410dee12340be8f1700ae037c7a740f791de096c2ac82330b29037e1ba80d989ca133a020c04101b23c5c020c041003603dc29a80290022089456f85fd0a02158463b80df192d03de020801b0052002c05dc1fd116d010602080bb01b3163c53d81fa81773c5c020c01b0052002c02040ab8052002c00d4041817603dc0208535003602ec07b857b013a00440cc89cd02f2009444b89890a7a265c13080ab04fa006c2548011033200a42df8085012e038c0588079173604ac3f18bd5147a117456e81a90fee21cc0b580d881ef004429a8199003600a42df8adf0bfa14047238c7701bf0eb41d4880304762f545028a5f1b6204ec7608691096e037c19784a91aaa18fc32440df8f4e1ebc1dc839d0d1212b466c40bb805200442af8561013a010400880290ac214d40cc801b0b7e27340bc8025131214f44cb8261095202ac13e808501c602c403c8b9b025600e43f48bd508ba009c3b887f709ae18b40ff40ab895205e43bc8bd5173602c404d80e2813b0ccc0198041916e161445c4033880e2a2c0128380805301140088041003600cc0148549013900ce210803301562622019c02907761bfc05d80d10842006c02086810022171c352803308f20cac35684250e2e217c3de8a5f0a7a0b0424784a1042217dc3678002806700a401940bb8052084405d88a30022010400d80df0636027206fc421116e02ee01480f48083010402240ab80521bfc017801b0776123c204802b085e15c42cf841109e63bfc0ba833d0995027610882590dfe0eec37d848f08121984184802b0c1e13e40ab82f8808300a404e8041005e0abc2bb892a813b00a407a824a808300a433f84588053011405d8041021200a404e801100361b4443487fd0156396415785491b7a128427d86610dbe247a055c01100361b4443487fd10ca2a6c42f8a5f08e61a042e3827701ee06b405280ab01c212a42ce82b31dde11c409b83990f1902ae00d80ab115a107c06f8333083903de12c801b002222ac115858d1be603840c787b3015502760a780410052042405d82af02220a1400d80d10b1a096437a809d06160c0c1df8149021502f63468742807f099c168851303ee1732014c109003602ec008846d007e05940448525017a171c34086d11e8e38445368583055e21ac18b84ad0ea619a40898029000a0ec43e480f6817b02ec01f82af017a04460658661125502f605d803f0036004408482af02ca11b404485250082158c339884d109e215c50289f703521ff46928cd50f0e0e9c00d858d013a24ac13580bd1126266205ec01b002201543ec86150c060da204ec2590dea2e7432983030b3e08d41e0403f821211b405d801b002201040a785c70d021b442fa854910be21944348a5f171a1ff409b8d25007e21ec4568265114202744518b69066611b40428e2118420c541e28a270c8a37f408580710296254a04eca5f15d211b400d801119420b4428985cd04ce022c0ec859b0e0620cc17f831d0e5d00fe00880bb0212053c00d86d110be297c3c285e90abe15242fa804100361a0404e83f30bd60a1c12c801b004a03240888dfd017a0b2c32286c7077e17dc01f864c8223096419b8025019204440d580e3085602c47048936829f01040a780491171053e05d814f008107760ee8512829f006c031814f125603844cc80f3804a10ac07941ad8022152400d410985e6010205dc0450842010429e829b00360044084824f164221a43fe8865171a21ac3a9885f14be219c23980bb1d6e059434085c70cfa19e40448e110cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x30342a28d7b09be0cbc0ad816902c21ea46248389036223e205ec06f0a3a2442037c20900dd02de05e800d1566005c02280d9056202da06cc00d00c624ac37a80cb095e00942c68654817b0ab400b40b7801a006c00888b901ca16b445140b596ae224a04ec3d700e20fac623814b02ae0c0200bc421002d01b624a806c802f003400b88b70a7a0aac041c1510a6900a602b8f171e9d005e21080291312020c006824d0d4a006c00b861d099a0fcc09e82991ea6265a041c53d112e005c008850100361a0400685bb0ac2050c2244017804a2ad429a853d04c211ac00d8011008a16342fa8c591e862a2c4358c651476005c0bc406b82f201aa037c3d90dea0c941b2813d095e0a540bf87130c7100a60068ab50a6a020c037801b049a00a406880250af6273462f809d019214f40d5899704c212a418082cb016a02c405b80e3013607b41d08d7102ce1f545b08a5f1b3502d620d829681070df44c4406f8036018c006824d00522ad429a8011004a01bc2208a8b12ae225c29e83c709520edc130860702f21a3418080030caa19141a4820680df0094006824d156a14d40378095016a163c7018381031e020c19a40b5803601bc236800d156a14d404a824d005200444ab88970a7a0edc4cb8083031e06740ca84f103560b144088817102627dc3fe887318520e8c0918b788107009400d800d005217f455a85350106163c29e89c10166000c34c8c83070a0b5417e8c6481672dd45dd85cc8107009400d8063001a093455a85350022195462f81ab0b4e0b14060881901ce28ec0398b75057e000a037c179004a01ae04d80ea80531084022845900ae09540354013979e0042006c013001a004401480338cea006a009c0b50066004c059892b00de020c0088501003600a42fe800d0c3a0fec2df8c6b109a213c42a8bff140a2b744008193058a1484318862f1c4606cc18b823d0f9502ce00980b5006600a430e800d07f6006c00885bf0dee010441687f30496220c48b8d4701660b2c1228c6b01122454426884f10aa2ba44fb8add01de09a422383e9063a0c5c30440b58066003408480bc80831bdc0c1818101b100ce009800d005200440208033125601bc03181eb028d00ce02080130052003400885bf006602cc57d8b77031e2ffc03882f08167298c48e40338052006c006861d07f60044339884d140a00cc00a88831b6201ba019cab5009200cc6a380a181422dda019c00d005218741fd80110b7e006c339884f15ba3b440478855100217b442b87fd035227dc4268a5f18ea022423686570cb60fa409b8523063a333c0c9860900661ee2020c00d008208c4009801b001a03844cc80290c3a19c4266895911320fcc11f80b31286063c05a4041801a010400982af0091010655a801381be010400980e91205020e00d800d002200a430e83fb0ce62154400884f15ba16fc2fe850117fe18c4041862e81d30fbc48840bd855e092a009c0df12220104009882d11f1004e06f89110082003433882891e9e1bdc47e80290036003430e83fb004a10f40c081cb01d223ec05882d100260fcc48283c70ce602f442640df80820034158824b00c60044014800d0c3a0fec2df8c690332060414980850e81010602080290036037c47c806305c903be014801b0022140c15d40df8052006c006861d07f600442df819917fe037c07880ef01ee03fc132899881ff0ac41c540f7925624740aa891e81e3004400680290b7e006c0cc8bff0c3a0fec2548c6b1272213442788550d8a2f5452f8add100218045b185230bda196c205813f16c103be115819917fe19cc07f80850bf1037e00680df18d20ac42f940df802200a430e800d07f606642df801b0ce6213c56e8589062a3b444268bd517fe03442ce808f08321e9c1988dc50d2d02d600d80290bfa003430e83fb002216fc34682d103de332c0d58e96816700a400d800d0c3a0fec00885bf1e6a391c11d823d10062a6c5028a5f10720b145c18291075212da020c01b001a038414480290c3a0fec00886710b7e19cc4278add1da20104440890500b6022e1f98f4e80830ab4006403383b6077c0b64017812a09f2006c4210019004e008802900360b440f78013029d003600683db008200cc00b801b0d0200a40088c1510ca2a6c2df85fd0a0215841138a671aa6020e290819b075d00ce29e800d0082006c34080290022305444b895701be005e53180410a7a015c00683db00361a040148011182a21ac51d85351e9e09842ef8218801b00cc020898908f2006c340802900223054435875310be297c44b89570a7a005c0418535016a15ec08488b7011239744cb8425066609bc006800301160b2c05989e1097625ac4ea807903160afa059c2cb0fe6336c0ad87a509ce044c42e841301da1994059408b8d0231c436384a10bee2752006c08908f2006c340802900223054435875310be2ba443282d102c603c4045819b063a006400640b580361a040148011182a217c52f822714ce2de40c9819b047a048a041c2610261005e29e89890082006c3408029002200cc60a88690ffa21945c6886b0e3a225c4ab85bf0bea037c2bd80170c3e22da020c04114c601044e083ef0a6a14f41558957112e14f429a808307b622dc055c09f0431020e00d802900222b7c63b8c97075a0ea411d8803140a297c1628291096d) (ReplayFast.packedGroup 6 0xcc024846d02ca02241d18c2913b204dc0748013003600a400885670ce6213452f808f199e1b1c42a8801001a20a416b856d19a50126019802b00520abc773403b8056006c0058012806700ac158802880570034019802b1dba018c015c033004e00ac45c8049113d00ae019800d00560544440402b803600a400880130ace19cc42b87fd005611b41d1884f13ee349442a8801109a297c006808f00763394668856d0736334c24b85bd077100ee01980290022004c2b38673109e27dc015846d1a4a1aa455a805a8067006c01480110026159c33988570ffa00ac23683a3109e27dc6928add109a297c5028367012a3c741f38c290cb604dc01982890b3a333c26a86c719ca08840c380dc806700a400885670056004c00d8673109a297c23688570ffa213c4fb8095185204dc1f6831507ce196c78e83a106ce0e8c6928add140a00ec66784d50d8e088416b83ff114100ae0158029004e00cc023c38b117100ce031802b803600a40198ee7005600442b38673109a011c3468cfd01ca126c440805a808f00cc0238815113d011e019849b110200cc24d80290022159c3398ee7109e27dc0238cf100b7006c014801301c200442b3867300b601861f98904808f00cc0bc801b0052003401580110ace19cc4268085008e019c095845d092a120c1b68061031e029c47d82750a9d018601480110ace19cc4278add13ee30ac745806080cf03f403f847511f5018600d80290022004c2b38673109e2b7466b808f13ee02641f18735062e0fda023c8fd16d23baa019c01b005200442b38673109a003452f8033008e063c03088a102f210b41658c2f01fd011e00d80290022004c2b38673109a00ec019868d19fa011c006884f15ba27dc52f82ad156e228418a8179085a0b2c617812507fd011e00980290022159c00d808f0d1a19cc4278add13ee213404b827b19ae30ac1ae83e2806700a401d800d005600cc023818f00c2245412684eb041e32dc2418101114205e421686e30c8901861568028808f004400980290ace19cc42789f719aa3c746788add10b228ec66b8ab7072e0c74422827c806700a40198c6880770ab42ce403382f200a4042800d055a10b448a80670c8900ae30e80290ce2009c00d8013001a133409e88b88053004c1ed8016804f006c34083db0026004400b8b930139004e013802b0026190a013c42100260034023802701062704416853e804f011c00d8013001a1a0429e8057049a3d3c0198d4b03420214014806108f2000c356885f10d62ba43a9851303ae18a410580270726045c01d815b009a012c17c83008053004c0148047802600340c0804701de2702023c013156a14d444b89570a7a01ac04a80bf0006011c00d82d104c200446f7885f10d62ba452f8a3b0a2608740de8000817f004c0068ab50a6a01ac04a801b049a14f41308681030200442c8842d01be0b2c60a885f10d6297c51d8b7904fa063c05f406b804a10f40354067806a0bd465a40618026003403082030a69018600982ab116d00ce009800d002216bc2dd80df0241004e019800d02fa018400981c50dfe011400d8681001a0d4c2164013806605f4009867108a63d3a030c03302fa0034009806100c6071412586f703a5018607783f8802700cc030801b002600340198067091a03aa033c1fb0067019c015803312060ac41568069845622aa019c02b00ce03644c580690dfe00cc4c340d98056019c37b882d1602041a033c00d00ce11e407a812280cf003407880d904960abc03386f708fa03ac0e28463091632da033c00d00cd048e022843f028208d424741218342093425785ab061503ae37b80ea81e303c406c80110ce20034090804504aa1bfc7a785d5077a2c744328a530549048623c80f5803600442b3812281e3036412582b118ae20b448840d9956a03c407a812102620364022413180360044091c5bb05b1048606c83fa81e3003423c80f081ff093405f40f785a618145ed40df8dfa0482017c0a516ed00060008b74805700ac0c0842f09d100ae100802f0056037a07ac00d01e306040fc80ef8dee0a5206fc00d0382298c06f40eb8a6611d206fc9110dee121c6be8d030d7d004e3408012805700ac019c033002100ae022802b01b306041ad402b884200ac017c057116e298c61f402b808a1bfc0068255003600bc3408011085e102424782c1005617dc25083430ac61b12017c045084203d40178a63019324441a389c0817b0114006809d002e08ac156851d1205027600b80b7017a0324022809d001a09542c680d901be1984074c15111f1037e235801b0d02004428085631c3219cc2d785b50b8a21344278857140a27dc3fe813b1a4a0fc410a8c0d0bee18143268ad9074e054a06cc89f098a228204ec0c9008a0abc2c6801b01c20a240068255113e22b46a581a106f2286c06c81b90139036600d8681001a00442b185a703463862064c46b0036004415882ad114217d439488ad0ac6099205ec0b7002e011405e8063001a006c008851d0b1a009419b88f90356038448283f3085609e428086e903120e0205ec00d04aa11ac00d801104a61ca42af8563019101be12a806e816f005c05b800d1566011405e80d902a2244206cc01b001a004410483d90dea032c22e86270a02158c440889f0dd2213442b83e104a228143fe85f7074e)) (q (ReplayFast.packedGroup 6 0x2662328000812f22cc00040938ece0002048cf050001020e36c800081030d44000407f89ea0002037ce67000101b65da800080d338a4000406794320002032c45500010176664800080b733040004007800e142a024c8490001011e5fb80008087175c000403b8a62000201bc007064100ce2958000805f14b4000402b8a5e0002014c0070ad100862878000803b1604000401b8bb6000200cc1a50001005e19380008023161c000400d873e0044006889f002b0f740004013828a0002008c617000100360008617187d001e28a80018002006433c40018002006421340018032004c00b80190866108400c802b116e006c014800d0002005403285fd14c614d41268261002214040038aa3003a037434682d10b9a07bc43c887103561e5456e87cf09e2144c1e2818f013e075c7238021079616bc31c401d80320054551800d0d3217643788645013e362c22640018032298c29a800713820044009801b0da221ac51d82ab116e217c52f8ae910d2098423986810052140451b8897002a003401780dd05a208742898c370b9a2de415c8e9f0c061ccc3ac80010e461dd428d83f701220434087801d04820eac02e402f804a006c006824d00263d6c266858d066e19542d382bf00f22ab2014c029003210ca014c01914c600a429a402b803200ca014c0190556108445b8019002a02aa00cc015003200a4115802900320ab400a8ab5120500a60148063003100a601480190036004400682ad049a00bc495806f07f60114339884d109e281456e8271058a06ac278818f00562c22017c0130036001c00886811766158c138402b813e0f4c18a8d668053006400d8013001a16a447c80e10dda241200cc02900320ac402380130036001c00886811766158c33083fa80530054014800d1206131400c40298032004c00d802f0056298c0058029008900ae0098019005e001c00d802b08e6298c005890d05421ca2017c02f113d00ae531891080531bd421c40198ce200547a78a630369001e0038679002a001c4a58313061a0c44006801b0022006424983d907f619cc426884f15ba14842d78ef11dd624bc0f88f5f11f900660038959000e00544a5801903e223f403182b11149006600d86810022001c1898311061e245c00c856300523b444018a0510fe0a342a340298022001c00d8019001a093448b830d0b5e16ec02280291dd6200c58482af031e079c4524029800e006c009891701c2253400a894b001a00ac01488a501520972014c007055e245a00cc9170036004c07082af0ae62292003c037000e006400d8029002600340244035815a10a200cc6a50026003405b804509260f62003c007084e00da003c029000e00dc00a898b03e2074a003c015000e00dc0148761001a1312003c029056200dc0068a6300361a0400980110ce2019c12686b3099a0a84339884d109e215c52f87fd006a00ec47d8cd101ee016c00382d90dca17144828019086201542708bf48033004c006801b094a3a7c26d82cb02b610b2003c01b002200a400982a10ce6213c4268a5f001a00ec47d805b01ee334456e88590e3a0054230846f0862100402a81690f3e1384216816f168602c4003831f1e0637fa003c01901b600240038b0880770b74145842c806b003435981bb1406138417e8273085200d401c8079054d00de01b803b00863b9a033c1391101016e0088a0f0d05010e157802880770ac40144037805200ec531801b002600dc005811c806f00a401d803394c60aac29a402b82de05ec121864500a6079408d820c805300ac01b802b003600cc0088501001a00540098067115621ec45c86811d6e19c42b18a63113e093435984cd0c3a00a43398729109a2164427845d08c211bc52f8f5f1476283c07b8cd113de1a0c2a583f700aa1384216816f1686014c021875916ea02140db8013001a006c6aa80790bee04bc6ff8205046d00a6451808100b60a2c014406780c600aa02dc24d045a1a840f4820d006a09d408a403b802e004a019c02b006600de03183cc806700ac0068013003600cc03180370ce206ec35984cd0e92280c013827309c20bf415380790dc500de11288b6806700ac144801500d100ae006801b002200cc352802b006e124c01d80930bb21af4183836d01ca0d8201dc0a9092610dc5174037806600ac00a891d0afa00543b9402b80561a9400a800d131239c4437846300d900ce0198671002a073401d8f4e8053009c01b8029025500ee019867103fa004c006801b017a04f430e84cc8067004c00b802b884202ea014c10106d9009e248848106d9005600983db004e02dc01483db002200342b38673109e27dc01580d1006600ec00a4049898a002a01dc76d098a23f200ac033003600a400885670ce621345028bd5007600544468db104c900ee01982890056006c01480110026159c33988551002215c3fe884f13ee213452f808f007611b40b2808918ea2aac1d18c2913b2197c18e81370092333c3638597043e085c10d8cd30c62105c28f818c807700cc050803a8093006c01480110026159c339884d14be3344672808f10aa2004006856d19a610c2019c02b0052012401982af1105012601580d1003600a400885670ce6213c4fb884d07b60034775876d040623f2019c02b003600a400880130ace19cc42b87fd109e27dc4268a5f001a) (q (ReplayFast.packedGroup 6 0xec45088ab11462c74343885f10ca32b45748a5f171a0114055825901fa02441b683d504de0a0c07780710cc6311c24f84be8077001c00c8011024e11cc0b281b5055e022448a8d65163a2a3c60f886b034e29b418a83c50ea6274c250803b022602ac07e866301da116c65b400f800a02940744005801e3d3c00484730022015c327800517da09cc5fa889305d22d5c0c782da800b0a24203889f04e603345fa8893168a0ba402a800511f5003e7a7841f002e2fd475e82e705d20ff4263400980122b4c03e8009801201ac023834d004e00247a78043000e0ad42bb80450aca0e92004c00f0936003c02989c10a6a017402b8008806300940304009800e05e410989290022009403b89bb00d2255c44b8b890bce08e44f0813300f2000c03d8007019e219434383c70ba614246208b8d08d62fc400488671002170401886310bda1c2c2ff838880f7265c5458ec68063001c34380cf10ce20044328b8d10d61dc442f8bd50b8211ac1e38bf11882174c3a880090a0e14ec29c81ff18e600c43194079800e179c12b85e3020501a6012806880ef001c01286a700d317d4030ca8b18c9014e0078063001e014c02e83f900c6001c235806110da0112030c179000e009435385f500d20ab403085ea80d32414030c42b18c90176009800e80a7012c14481fd0455012e00a8338807b00440bb400f808e003a00fc7bd038e014a007cf4f00ae009c003801f1e9e00f4235804b0562228c13180af0d0e217c4348cad15d2297c3fe804504b209cc02e82730d0e21ec2358cd10bea05ac456889317ea0154165800e8097001c00f846b00863d3c01e889f11f61a1c656804504b209cc025805d85d21a6c15182eb0611012e00382730d0e02bc43487fd10ca2e3442f8a5f17aa2ba444088fd08d603dc66880d3120a224c5fa805505960e741cd8e9f04d2003c2dc808d0a6d0126027896c80873d3c008824d01ca073c5ab81b709c20bac216403d9e9e0b7411182ef05d631246fe84cc803f007c4c4803d014206d201ec01f006b193c4c4401f8272007a010c02106d9007e7a78057003e009e0e988b8803f004400b80350562028c00f80270d021a1c11188a2804f001c22e8027195a029c0224035806a007c2488481197e01b42d183d304e60122014c011049a0394117401f802e149a003c421000d003600680d4800f0e7c0238111008e001a006c0bd1755001e00f80070052101401e88b6800f011c021801f125214d4130800d1312012c00180070116265a003c68d05a20f1c722887910e221dc3ca87cf0fce144c1348dc503c20cc43d680068097010c00f85350052032c4dd8929001a26247a7804b132e12a402e81ed074235c40af81670faa2d8452f82d71b35017601281cb0096265c04c809f001a26240bc805d08ba1ad4034809b062a038c05886b080bb017406b8a0880970f5c025404381ba00a6006801f1312270423580990af600a4075801901263c5c01d8003156a16bc18a8687116e1ab40448865171a3882014c00d003e26244e0804300c2031c4dd8f4f198e004c06785c110be21944338bd5171a20042bd800d131211ac04c83f3004a265c1e38bf1185a0c5404280e301622ca419683310aaa0d3c3ce85f7074e206c014862e8087007c0218f4e80bf0c5401d4043938200344c485f50c3d007e0238043003e3d3c01ec061198e0264012803d01c601d403b80be807b02ec03d40398176320405d80bd0d76120c65f401f801a010c00f891d125623e47a7808b123e0f1c0308cc704a6047c235857b004a031c02280cf0b82217c432875117aa2e343118bf117160c5404280e3016201e45948129065a017c1a783870785007e04580431e9e0ab41fc8191008a15ec0308cc7003e1704482800d120611ac04c8025011e1f8c3fc8837095600e43dd83a310ca2e345f88b8b062a021407180b116520cb45b08555069e08ec39f40398af60184663800d1206023c3f1802503220114663801f0b8224142358af117e22e2c18a808501c602c403c8b29025600e4196839100be00f2047c191008a053400fc24d01ca10b400f81d480c3183404e404b84ea02fa021c0470202032c0068f4f00c22474441891711f20fcc48f809f011e01142bd804b012e010c19d408f808a19cc04780e11099012e012809f122e003448e857b01ba032c22280e10faa0e840bc8483171203ec0258257020a0c02070c02509520f1c0228bd51b8a38dc1968107016233cc23487f90ff627dc2448b8b18020f0a04bc4a9078e02ec35e809708ba0c54361406181c20ab4030404784de011a083c119066217ec147410581ae0be207dc03d00a603ec096410182022ad404985af001a06d423f857b01320064340844910ca2e3413780ee812700640494101801a022c02c84c90b6e17d45b840c58d460f545a48171018a13040828158813b06e404e400d88420e7c00640c38d1e030a006c0150a7e108400640018e62000207fc6eb000103f62bf800081eb103400040f186520002077c55d000103ae761800081d3127400040e58b16000206fcad50001037627b80008187030c00040db8e02000206cc2fb0001035606a8000817f0bdc00040bd9c02000205dc357000102de1bf8000815b0f4400040ab87660002054c84b000101460288000814f2edc000409f8ede000204ec9b50001) (ReplayFast.packedGroup 5 0x3c540d58071055100a653180278192001600280238002042200ac011186100160238004801f001c055806f091e08cc1e040058002001434e83591e9d00161a680070d020014656804500020612002c005001211e401a400594c6001c0028335000200540078001090a1a7421780ad002e0044040834b0046138c2a9869f06da167c0364015800e00040788045000a0cd434085fd001e1174355885f14be2de4165800710ce20040788045085e005c008834b074e13bc276834d0aca361c184400f87a6036a002c00101e203a400780a500fe11740028044801f10bc1e780f5015a1a7425c824906da154c3154005800e1a0462c885f14be2de41658bf51e9d00062108005156a00044e081f90009000600080050012003c4cb8ab50a6a14f400a8011002609844c483190742063c5c68df310ca09647ae8044800300242398005004e00040148012804f00140318005002a0024239800f000a0044009802b11f2247c48e80951882009c6ce8659008a09f412c818f1be500ae0048005002611cc007802b055a0162007c005001e270407981f8801f0014079800f0012001400a89890a6a025400880130cba14f40c7826104fa1df443286d11eba06440fa400f800a03cc007401f8ba2154c261801e801f00242398013001e00ae0c88029804e0112007c007004a00440318473085631644328869171a1ff402580c118ca039c0ad808509be199c5554005801200a445c8165000a26644e0800f002200641378b570506298c042898b08da2e2c5c687fb055e24ac52380368053003c0028009002200640758a63005222dc4c489970a7a000c79383c704ce1a1c3ea887f148213fc2d7802a8053298c0758019002200242398029115622b44518687163a31044328085171a0a0c5f8866b00bd00a60048a63003203ac57d803a801f03240038009000a0cd41a6800f0c9e110c7a78029113e22b45f681a7188215943438045114639ec177896c8053001c23981650562021c4828b8b0a4a0f1c5c689f7183e1fec42788fb1b7a17c42f184a1008a1a6c19f400f800e005c0048473000a0cd47a78029004e011412c8a27001e22b4139802d006f0a8c4b6402d88e61a0462c885f10d2297c3fe86e4801f001c19a82b1120a3964007402790da001a007c2e9002e096434d8a27061201240854005800a270445c8027005a1142002c005001e00b61358011003202d2007c00f000a101c004801101d6010c44b8957116e24a44c480030d0e02240b28473163a2a3c53686850b26217c43583150ff221c4574875300ca1e1c334815d06e200b401f8d1b006d010e00380eb00320044004812708e6)))) (q (q (ReplayFast.packedGroup 4 0x8ec32a81e318ce0c22007c007001e004c00585fd0aca004402585f1109a213c42a8a0514be27dc4008017055a0e8404a85eb155602a421583150a860cb400a4017800e009400885fd0aca016447c842b0b9a23ec00b83df01ae126200bc0070002009400880bb01061af462780c5170627841d38df300660d52007c00702f20004009800b0bfa159405d8011004a2e242f38239009617c4426884f10aa281452f89f710023b0434886310c6a16bc2d985c3074e1af41dc835508ba1e9c18a8bf107ca0cbc6c7400b808a001c00e800100361c82004c00700a2001600080bb000a1bdc23e80d90d710016023834d000202e4003800500020024005868f017605947a7833f0942005c02280ff003a003c2278499066a110c6514017800e17c442b87fd09b611b407c8902801f000434780bb0036007400f4005800e0004004800b000a1a3c05d8f4f05d2178406f82290ad60c24026804f0215002e347803901f20032004cf4f00020f340058001016e0112002c0170002007405d86f5003610d4017819f00410006000820100460024013800511722704008801904de2d5c1578037125500260038005138222e4014898b00120224013800100220064075800f008a09bc4a182830bfa1594346867314b2213442782cb05a228144fb892b00ce) (ReplayFast.packedGroup 3 0x40bc8b890bce095c05d8102802b001c00280250022002c2fe89290012262400080bb080e10ac32e8031031e05e4663817101820254123803d01ce02cc32a85a700e601d4164401380260012005c00b0009003e0028063000a00240038001001e002c31d868f0022072c00a804b012a17c41568859109e245451d89f716ea0e840c7891f0dce37ca00ac0070002003c34781cb004a0044005863b0aca187406180bb120623e447d846d0be2213442b885514a61e143fe88010aae006400a86b7002e1264597838306a900661338133059e04d430c803c802f001c1b58196802b001c44088fd0b5e016c2228a770472)) (q (ReplayFast.packedGroup 2 0x19542f382330da9000e0038013001e14d400585fd125200244c4826112ae225c00280d1000200440128015132e12a41e383b7001a05e45c485e7047227840998017000619bc34682d110f221c443b887517521f3c3c587950ffa200429d85411c12144c679863103b212d422f825e802f001c00280250022) (q (ReplayFast.packedGroup 1 0x140318007001e14d40018009131200044948261000a0044012863b0016265c18c818f1be6074412381be8017001c012801100021a3c05d86e718be) (ReplayFast.packedGroup 0 0x421000200140208005156a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401419 : (runProg 6 (evenMask 217) (s2401419,get4 s2401419 0) p2401419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h64 h73 h84 h92 h94 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401419 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3773,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1103,(R Z2167 u122 122),Z2815⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z3903,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2362,(R u57 Z3106 57)⟩,⟨⟨Z635,Z4024,Z635,Z635⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z2490 57),Z3311⟩,⟨⟨(R u96 Z803 96),Z4133,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u101 Z1932 101),(R u84 Z2686 84),Z3569⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3805,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u7 Z1149 7),Z2252,Z2862⟩,⟨⟨(R u73 Z472 73),Z3943,(R u73 Z472 73),(R u73 Z472 73)⟩,(R Z1388 u92 92),Z2382,(R u121 Z3149 121)⟩,⟨⟨Z687,Z4043,Z687,Z687⟩,(R Z1735 u36 36),(R Z2562 u58 58),Z3351⟩,⟨⟨(R u84 Z901 84),Z4149,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u101 (R u71 Z1997 71) 101),(R u101 Z2732 101),Z3633⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3835,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1204 u20 20) u32 32),(R u100 Z2269 100),Z2896⟩,⟨⟨(R u73 Z523 73),Z3963,(R u73 Z523 73),(R u73 Z523 73)⟩,(R Z1495 u94 94),Z2421,Z3211⟩,⟨⟨(R u7 Z723 7),Z4062,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1852 100),Z2610,Z3443⟩,⟨⟨(R u84 Z997 84),Z4165,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2057,Z2768,Z3677⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1239 57),Z2332,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z579,Z4001,Z579,Z579⟩,(R u96 Z1582 96),Z2462,Z3293⟩,⟨⟨Z765,Z4117,Z765,Z765⟩,(R u101 Z1889 101),Z2648,Z3498⟩,⟨Z1032,Z2126,Z2793,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1123 u94 94),Z2181,Z2833⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,Z1341,Z2368,(R u57 Z3116 57)⟩,⟨⟨(R Z649 u69 69),Z4028,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 (R Z1657 u92 92) 96),(R u57 Z2503 57),Z3321⟩,⟨⟨(R u1 Z817 1),Z4137,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1936 101),(R u100 Z2690 100),Z3578⟩⟩,⟨⟨⟨Z261,Z3816,Z261,Z261⟩,(R u71 Z1165 71),(R u100 Z2257 100),Z2871⟩,⟨⟨Z479,Z3950,Z479,Z479⟩,(R (R Z1392 u92 92) u123 123),Z2388,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z700,Z4047,Z700,Z700⟩,Z1755,(R Z2567 u58 58),Z3384⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4153,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,Z2025,(R u101 Z2740 101),Z3645⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1215 84),(R u37 Z2291 37),Z2906⟩,⟨⟨(R u73 Z531 73),Z3970,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1499,Z2433,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4082,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1861 100),(R Z2619 u59 59),Z3449⟩,⟨(R u84 Z1003 84),(R u57 Z2070 57),Z2772,Z3692⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3878,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2340,(R u121 Z2942 121)⟩,⟨⟨(R Z597 u92 92),Z4009,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1586 96),Z2472,(R u96 Z3299 96)⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,(R u101 Z1896 101),(R (R Z2671 u20 20) u36 36),Z3524⟩,⟨Z1058,(R (R Z2141 u44 44) u58 58),Z2797,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z2841⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,(R u28 Z1346 28),Z2373,(R u57 Z3124 57)⟩,⟨⟨Z663,Z4032,Z663,Z663⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2525 121),Z3327⟩,⟨⟨Z869,Z4141,Z869,Z869⟩,(R u101 Z1940 101),Z2700,Z3591⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3824,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1172 71),Z2261,(R Z2881 u64 64)⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R u28 Z1410 28),Z2404,Z3186⟩,⟨⟨(R Z704 u94 94),Z4054,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1788 u36 36),(R Z2591 u122 122),Z3390⟩,⟨⟨Z935,Z4157,Z935,Z935⟩,(R Z2034 u36 36),Z2754,Z3661⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1221 84),(R u101 Z2307 101),Z2910⟩,⟨⟨Z546,Z3974,Z546,Z546⟩,Z1566,Z2439,Z3246⟩,⟨⟨(R u71 Z746 71),Z4091,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1868 100),Z2633,Z3455⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2096 121),Z2780,Z3701⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z3882,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u121 Z1274 121),Z2344,Z3052⟩,⟨⟨Z609,Z4013,Z609,Z609⟩,Z1592,Z2477,(R u96 Z3303 96)⟩,⟨⟨(R u96 Z790 96),Z4125,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u37 Z1906 37),(R u84 Z2677 84),Z3534⟩,⟨Z1076,Z2145,Z2803,Z3754⟩⟩⟩,⟨⟨⟨⟨Z152,Z3792,Z152,Z152⟩,(R u7 Z1139 7),(R Z2221 u123 123),Z2856⟩,⟨⟨(R Z461 u9 9),Z3935,(R Z461 u9 9),(R Z461 u9 9)⟩,Z1378,Z2377,(R u121 Z3138 121)⟩,⟨⟨Z679,Z4039,Z679,Z679⟩,Z1730,Z2545,Z3333⟩,⟨⟨Z882,Z4145,Z882,Z882⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2712 37),Z3611⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3828,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1182,Z2265,Z2886⟩,⟨⟨(R Z515 u9 9),Z3958,(R Z515 u9 9),(R Z515 u9 9)⟩,(R Z1470 u30 30),Z2414,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u7 Z714 7),Z4058,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1846 100),Z2595,Z3427⟩,⟨⟨(R u84 Z950 84),Z4161,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2051,Z2762,Z3668⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3864,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 (R u84 Z1226 84) 96),(R u101 Z2317 101),(R u57 Z2925 57)⟩,⟨⟨(R u28 Z558 28),Z3978,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1572,(R Z2457 u44 44),Z3261⟩,⟨⟨Z754,Z4099,Z754,Z754⟩,(R u37 Z1875 37),(R Z2644 u123 123),Z3477⟩,⟨Z1025,(R u121 (R u73 Z2109 73) 121),Z2788,Z3710⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z3886,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u28 Z1291 28),Z2348,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z628,Z4017,Z628,Z628⟩,Z1605,Z2485,Z3307⟩,⟨⟨(R u96 Z796 96),Z4129,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 Z1911 37),(R u84 Z2682 84),Z3563⟩,⟨(R Z1098 u30 30),Z2156,Z2807,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1106,(R Z2168 u122 122),Z2817⟩,⟨⟨(R u73 Z436 73),Z3905,(R u73 Z436 73),(R u73 Z436 73)⟩,(R (R Z1338 u92 92) u122 122),Z2365,(R u57 Z3110 57)⟩,⟨⟨(R u73 Z637 73),Z4025,(R u73 Z637 73),(R u73 Z637 73)⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u57 Z2493 57),Z3317⟩,⟨⟨(R u96 Z804 96),Z4134,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u101 Z1933 101),(R u100 Z2687 100),Z3570⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3806,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u71 Z1158 71),Z2253,Z2863⟩,⟨⟨(R u73 Z473 73),Z3944,(R u73 Z473 73),(R u73 Z473 73)⟩,(R (R Z1389 u92 92) u123 123),Z2383,(R u121 Z3150 121)⟩,⟨⟨Z691,Z4044,Z691,Z691⟩,(R u100 Z1749 100),(R Z2563 u58 58),Z3352⟩,⟨⟨(R u84 Z903 84),Z4150,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2734 101),Z3635⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3837,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1209 84),Z2272,Z2899⟩,⟨⟨Z525,Z3964,Z525,Z525⟩,(R Z1496 u94 94),Z2427,Z3226⟩,⟨⟨(R u7 Z725 7),Z4063,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1853 100),(R Z2615 u59 59),Z3445⟩,⟨⟨(R u84 Z999 84),Z4166,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2061,Z2769,Z3689⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3875,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1242 57),Z2333,(R u121 Z2939 121)⟩,⟨⟨(R Z593 u92 92),Z4006,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1583 96),Z2463,(R u96 Z3294 96)⟩,⟨⟨Z769,Z4118,Z769,Z769⟩,(R u101 Z1891 101),Z2649,Z3500⟩,⟨(R Z1046 u5 5),Z2135,Z2794,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1124 u94 94),(R (R Z2191 u44 44) u59 59),Z2834⟩,⟨⟨Z454,Z3921,Z454,Z454⟩,(R u28 Z1342 28),Z2369,(R u57 Z3117 57)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2511,Z3322⟩,⟨⟨(R u1 Z821 1),Z4138,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 Z1937 101),(R u84 Z2691 84),Z3579⟩⟩,⟨⟨⟨Z263,Z3820,Z263,Z263⟩,(R u71 Z1167 71),(R u100 Z2258 100),Z2875⟩,⟨⟨Z482,Z3951,Z482,Z482⟩,(R u28 Z1397 28),Z2389,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4048,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1763 u66 66) u97 97),Z2586,Z3385⟩,⟨⟨Z917,Z4154,Z917,Z917⟩,Z2026,(R u101 Z2742 101),Z3647⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3854,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1217 96),(R u37 Z2294 37),Z2907⟩,⟨⟨(R u73 Z532 73),Z3971,(R u73 Z532 73),(R u73 Z532 73)⟩,Z1553,Z2434,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4085,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1865 100),(R Z2620 u59 59),Z3451⟩,⟨(R u84 Z1015 84),(R u57 Z2076 57),Z2773,Z3694⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1265 121),Z2341,(R u121 Z2943 121)⟩,⟨⟨(R Z598 u92 92),Z4010,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1588 96),Z2473,(R u96 Z3300 96)⟩,⟨⟨(R Z779 u32 32),Z4122,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u101 Z1901 101),Z2674,Z3527⟩,⟨Z1064,(R Z2142 u58 58),Z2799,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),(R Z2217 u123 123),Z2847⟩,⟨⟨Z458,Z3929,Z458,Z458⟩,(R u28 Z1347 28),Z2374,(R u121 Z3132 121)⟩,⟨⟨(R Z675 u30 30),Z4033,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2537 u81 81) u97 97),Z3328⟩,⟨⟨Z871,Z4142,Z871,Z871⟩,(R u101 Z1941 101),(R u37 Z2703 37),Z3593⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3825,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1174 71),Z2262,(R Z2883 u64 64)⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2408,Z3187⟩,⟨⟨Z705,Z4055,Z705,Z705⟩,(R u100 Z1799 100),(R Z2592 u122 122),Z3397⟩,⟨⟨(R Z938 u20 20),Z4158,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u100 Z2048 100),Z2757,Z3663⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3861,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u96 Z1222 96),(R u101 Z2310 101),Z2911⟩,⟨⟨Z547,Z3975,Z547,Z547⟩,Z1568,Z2444,(R Z3258 u123 123)⟩,⟨⟨(R u71 Z748 71),Z4093,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1869 100),Z2639,Z3458⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 (R u73 Z2100 73) 121),Z2781,Z3703⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z3883,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u121 (R u73 Z1277 73) 121),Z2345,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z4014,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,Z1594,Z2482,Z3304⟩,⟨⟨Z791,Z4126,Z791,Z791⟩,(R u37 Z1907 37),(R u100 Z2679 100),Z3545⟩,⟨Z1077,Z2148,Z2804,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3793,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u7 Z1143 7),(R Z2222 u123 123),Z2858⟩,⟨⟨(R u73 Z467 73),Z3939,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1379,Z2378,(R u121 Z3142 121)⟩,⟨⟨Z680,Z4040,Z680,Z680⟩,Z1731,Z2551,Z3337⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37),Z3613⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3829,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1186,(R u100 Z2266 100),Z2887⟩,⟨⟨(R Z519 u9 9),Z3959,(R Z519 u9 9),(R Z519 u9 9)⟩,(R Z1471 u30 30),Z2415,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u7 Z716 7),Z4059,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1848 100),Z2597,Z3433⟩,⟨⟨(R u84 Z952 84),Z4162,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u100 Z2054 100),Z2764,Z3670⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1227 84),Z2325,(R u57 Z2926 57)⟩,⟨⟨(R Z568 u44 44),Z3979,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1574 u32 32),(R (R Z2458 u44 44) u64 64),(R Z3262 u123 123)⟩,⟨⟨Z758,Z4114,Z758,Z758⟩,(R u37 Z1879 37),(R Z2645 u123 123),Z3483⟩,⟨Z1027,Z2117,Z2790,Z3712⟩⟩,⟨⟨⟨(R u73 (R u65 Z427 65) 73),Z3895,(R u73 (R u65 Z427 65) 73),(R u73 (R u65 Z427 65) 73)⟩,(R u28 Z1302 28),Z2356,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z629,Z4018,Z629,Z629⟩,(R u96 Z1641 96),Z2486,(R u96 Z3308 96)⟩,⟨⟨(R u96 Z798 96),Z4130,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u37 Z1912 37),(R u100 (R u84 Z2683 84) 100),Z3564⟩,⟨(R Z1100 u30 30),Z2161,Z2808,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1108,(R Z2169 u122 122),Z2824⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,(R (R Z1339 u94 94) u122 122),Z2366,(R u57 Z3111 57)⟩,⟨⟨Z641,Z4026,Z641,Z641⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u57 Z2497 57),Z3318⟩,⟨⟨Z806,Z4135,Z806,Z806⟩,(R u101 Z1934 101),(R u84 Z2688 84),Z3572⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3809,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u71 Z1161 71),(R u100 Z2254 100),Z2865⟩,⟨⟨(R u73 Z476 73),Z3946,(R u73 Z476 73),(R u73 Z476 73)⟩,(R (R Z1390 u92 92) u123 123),Z2385,Z3158⟩,⟨⟨Z696,Z4045,Z696,Z696⟩,(R u100 Z1750 100),(R Z2565 u58 58),Z3372⟩,⟨⟨(R u84 Z905 84),Z4151,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2736 101),Z3642⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3839,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1210 96),Z2276,Z2900⟩,⟨⟨Z526,Z3966,Z526,Z526⟩,(R Z1497 u94 94),Z2430,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4064,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1857 100),(R Z2616 u59 59),Z3446⟩,⟨⟨(R u84 Z1000 84),Z4167,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z2064,Z2770,Z3690⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3876,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1244 57),Z2335,(R u121 Z2940 121)⟩,⟨⟨(R Z595 u92 92),Z4007,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 Z1584 96),Z2465,Z3295⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,(R u101 Z1892 101),Z2652,Z3501⟩,⟨Z1051,(R (R Z2138 u44 44) u58 58),Z2795,Z3719⟩⟩⟩,⟨⟨⟨⟨Z61,Z3783,Z61,Z61⟩,(R Z1126 u94 94),(R (R Z2193 u44 44) u59 59),Z2837⟩,⟨⟨Z455,Z3923,Z455,Z455⟩,(R u28 Z1343 28),Z2371,(R u57 Z3118 57)⟩,⟨⟨Z653,Z4030,Z653,Z653⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3324⟩,⟨⟨Z833,Z4139,Z833,Z833⟩,(R u101 Z1938 101),(R u100 (R u84 Z2692 84) 100),Z3581⟩⟩,⟨⟨⟨Z264,Z3821,Z264,Z264⟩,(R u71 Z1169 71),Z2259,Z2878⟩,⟨⟨Z485,Z3952,Z485,Z485⟩,(R u28 Z1398 28),Z2392,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z702 u94 94),Z4049,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1765,(R Z2588 u122 122),Z3386⟩,⟨⟨Z928,Z4155,Z928,Z928⟩,Z2031,(R u101 Z2745 101),Z3649⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3858,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 (R u84 Z1219 84) 96),Z2299,Z2908⟩,⟨⟨(R u73 Z535 73),Z3972,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1564,Z2435,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z742 71),Z4087,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1866 100),Z2621,Z3452⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2086 u9 9),Z2776,Z3696⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1268 121),Z2342,(R u121 Z2944 121)⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,(R u96 Z1589 96),Z2475,Z3301⟩,⟨⟨Z785,Z4123,Z785,Z785⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2675,Z3528⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2143 u44 44) u58 58),Z2801,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),(R Z2219 u123 123),Z2850⟩,⟨⟨Z459,Z3931,Z459,Z459⟩,Z1358,Z2375,(R u121 Z3136 121)⟩,⟨⟨(R Z677 u30 30),Z4034,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1712,Z2541,Z3331⟩,⟨⟨Z873,Z4143,Z873,Z873⟩,Z1957,(R u37 Z2706 37),Z3596⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,(R u71 Z1175 71),(R u100 Z2263 100),(R Z2884 u64 64)⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,Z1447,Z2409,Z3198⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1817 u67 67) u97 97),(R Z2593 u122 122),Z3417⟩,⟨⟨(R Z940 u20 20),Z4159,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u100 Z2049 100),Z2758,Z3665⟩⟩,⟨⟨⟨Z334,Z3862,Z334,Z334⟩,(R u96 Z1223 96),(R u101 Z2311 101),(R u57 Z2923 57)⟩,⟨⟨(R u28 Z549 28),Z3976,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1569,Z2450,(R Z3259 u123 123)⟩,⟨⟨(R u71 Z749 71),Z4095,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1870 100),(R Z2641 u123 123),Z3469⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 Z2102 121),Z2783,Z3707⟩⟩,⟨⟨⟨(R u73 (R u65 Z421 65) 73),Z3884,(R u73 (R u65 Z421 65) 73),(R u73 (R u65 Z421 65) 73)⟩,(R u121 (R u73 Z1280 73) 121),Z2346,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4015,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,Z1597,Z2483,(R u96 Z3305 96)⟩,⟨⟨(R u96 Z794 96),Z4127,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 Z1908 37),(R u84 Z2680 84),Z3546⟩,⟨Z1082,Z2150,Z2805,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3801,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u7 Z1145 7),Z2250,Z2859⟩,⟨⟨(R u73 Z469 73),Z3941,(R u73 Z469 73),(R u73 Z469 73)⟩,Z1381,Z2380,(R u121 Z3143 121)⟩,⟨⟨Z682,Z4041,Z682,Z682⟩,Z1732,Z2557,Z3339⟩,⟨⟨Z884,Z4147,Z884,Z884⟩,(R u37 (R u7 Z1974 7) 37),Z2722,Z3620⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3830,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1198,(R u100 Z2267 100),Z2888⟩,⟨⟨(R u73 Z520 73),Z3961,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1487,Z2418,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z720 7),Z4060,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1849 100),Z2600,Z3437⟩,⟨⟨Z961,Z4163,Z961,Z961⟩,(R u100 Z2055 100),Z2765,Z3672⟩⟩,⟨⟨⟨Z360,Z3868,Z360,Z360⟩,(R u96 Z1228 96),Z2329,(R u57 Z2927 57)⟩,⟨⟨Z576,Z3999,Z576,Z576⟩,(R u96 Z1580 96),(R (R Z2460 u44 44) u64 64),(R Z3263 u123 123)⟩,⟨⟨Z759,Z4115,Z759,Z759⟩,(R u37 Z1880 37),(R Z2646 u123 123),Z3488⟩,⟨Z1028,Z2122,Z2791,Z3713⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z3897,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R (R Z1313 u30 30) u58 58),Z2358,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u73 Z631 73),Z4020,(R u73 Z631 73),(R u73 Z631 73)⟩,(R u96 Z1642 96),Z2487,(R u96 Z3309 96)⟩,⟨⟨(R u96 Z800 96),Z4131,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 Z1913 37),Z2684,Z3566⟩,⟨(R Z1101 u30 30),(R Z2164 u122 122),Z2811,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1109,Z2170,Z2829⟩,⟨⟨Z452,Z3917,Z452,Z452⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2367,(R u57 Z3112 57)⟩,⟨⟨(R u73 Z644 73),Z4027,(R u73 Z644 73),(R u73 Z644 73)⟩,(R u96 (R Z1656 u94 94) 96),(R u57 Z2499 57),Z3319⟩,⟨⟨(R u1 Z814 1),Z4136,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1935 101),(R u100 (R u84 Z2689 84) 100),Z3575⟩⟩,⟨⟨⟨Z247,Z3811,Z247,Z247⟩,(R u71 Z1163 71),Z2255,Z2869⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R (R Z1391 u92 92) u123 123),Z2386,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z699 u94 94),Z4046,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u100 Z1752 100),(R Z2566 u58 58),Z3382⟩,⟨⟨Z908,Z4152,Z908,Z908⟩,Z2011,(R u101 Z2738 101),Z3644⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3840,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 (R u84 Z1213 84) 96),(R u37 Z2278 37),Z2901⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,(R Z1498 u94 94),Z2432,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4081,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1859 100),(R Z2618 u59 59),Z3447⟩,⟨(R u84 Z1002 84),(R u57 Z2067 57),Z2771,Z3691⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3877,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),Z2336,(R u121 Z2941 121)⟩,⟨⟨(R Z596 u92 92),Z4008,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 Z1585 96),Z2471,(R u96 Z3297 96)⟩,⟨⟨Z773,Z4120,Z773,Z773⟩,(R u101 Z1895 101),Z2658,Z3505⟩,⟨Z1053,(R (R Z2140 u44 44) u58 58),Z2796,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1128 u94 94),(R (R Z2194 u44 44) u59 59),Z2839⟩,⟨⟨Z456,Z3925,Z456,Z456⟩,(R u28 Z1344 28),Z2372,(R u57 Z3123 57)⟩,⟨⟨Z657,Z4031,Z657,Z657⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3325⟩,⟨⟨Z864,Z4140,Z864,Z864⟩,(R u101 Z1939 101),(R u100 (R u84 Z2693 84) 100),Z3589⟩⟩,⟨⟨⟨Z267,Z3823,Z267,Z267⟩,(R u71 Z1171 71),(R u100 Z2260 100),(R Z2880 u64 64)⟩,⟨⟨(R Z492 u66 66),Z3953,(R Z492 u66 66),(R Z492 u66 66)⟩,(R u28 Z1404 28),Z2394,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z703 u94 94),Z4051,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1787 u36 36),(R Z2589 u122 122),Z3388⟩,⟨⟨Z932,Z4156,Z932,Z932⟩,(R Z2033 u36 36),Z2753,Z3651⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1220 84),(R u101 Z2304 101),Z2909⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,Z1565,Z2437,Z3245⟩,⟨⟨(R u71 Z745 71),Z4089,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1867 100),Z2632,Z3454⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2093 121),Z2778,Z3699⟩⟩,⟨⟨⟨Z386,Z3881,Z386,Z386⟩,(R u121 (R u73 Z1271 73) 121),Z2343,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z602,Z4012,Z602,Z602⟩,Z1590,Z2476,Z3302⟩,⟨⟨(R u96 Z787 96),Z4124,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1905,(R u100 Z2676 100),Z3531⟩,⟨(R (R Z1075 u69 69) u81 81),Z2144,Z2802,Z3750⟩⟩⟩,⟨⟨⟨⟨Z141,Z3791,Z141,Z141⟩,(R u7 Z1137 7),(R Z2220 u123 123),Z2855⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,(R Z1367 u59 59),Z2376,(R u121 Z3137 121)⟩,⟨⟨(R Z678 u30 30),Z4036,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1729,Z2544,Z3332⟩,⟨⟨Z881,Z4144,Z881,Z881⟩,(R u37 (R u7 Z1962 7) 37),(R u37 Z2710 37),Z3610⟩⟩,⟨⟨⟨Z293,Z3827,Z293,Z293⟩,Z1177,(R u100 Z2264 100),(R Z2885 u64 64)⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R Z1469 u30 30),Z2412,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4057,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1845 100),Z2594,Z3425⟩,⟨⟨(R u84 Z948 84),Z4160,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u100 Z2050 100),Z2760,Z3666⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3863,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u96 (R u84 Z1225 84) 96),(R u101 Z2313 101),(R u57 Z2924 57)⟩,⟨⟨(R u28 Z552 28),Z3977,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1571,(R (R Z2456 u44 44) u64 64),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z751 71),Z4097,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1873 37),(R Z2642 u123 123),Z3470⟩,⟨Z1023,(R u121 (R u73 Z2106 73) 121),Z2784,Z3708⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z3885,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1288,Z2347,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4016,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1598,Z2484,(R u96 Z3306 96)⟩,⟨⟨Z795,Z4128,Z795,Z795⟩,(R u37 Z1910 37),(R u100 Z2681 100),Z3551⟩,⟨Z1089,Z2154,Z2806,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z3803,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1146 7),(R u100 Z2251 100),Z2860⟩,⟨⟨(R u73 Z470 73),Z3942,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1384,Z2381,(R u121 Z3144 121)⟩,⟨⟨Z685,Z4042,Z685,Z685⟩,(R Z1734 u36 36),Z2560,Z3341⟩,⟨⟨(R Z887 u20 20),Z4148,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101),Z3632⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3833,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1203 u20 20) u32 32),Z2268,Z2889⟩,⟨⟨(R u73 Z522 73),Z3962,(R u73 Z522 73),(R u73 Z522 73)⟩,(R Z1494 u94 94),Z2420,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z722 7),Z4061,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1851 100),Z2606,Z3439⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z4164,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u100 Z2056 100),Z2766,Z3674⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3873,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1235,Z2330,(R u57 Z2928 57)⟩,⟨⟨Z577,Z4000,Z577,Z577⟩,(R u96 Z1581 96),(R (R Z2461 u44 44) u64 64),Z3292⟩,⟨⟨Z762,Z4116,Z762,Z762⟩,(R u37 (R Z1888 u5 5) 37),Z2647,Z3495⟩,⟨Z1030,Z2124,Z2792,Z3715⟩⟩,⟨⟨⟨(R u73 (R u65 Z430 65) 73),Z3901,(R u73 (R u65 Z430 65) 73),(R u73 (R u65 Z430 65) 73)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2361,Z3105⟩,⟨⟨(R u73 Z632 73),Z4023,(R u73 Z632 73),(R u73 Z632 73)⟩,(R u96 Z1652 96),Z2488,(R u96 Z3310 96)⟩,⟨⟨(R u96 Z801 96),Z4132,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1931,(R u100 Z2685 100),Z3568⟩,⟨(R Z1102 u30 30),(R Z2166 u122 122),Z2813,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401419 ok2401419)
