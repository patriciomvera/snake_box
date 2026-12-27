import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13893009460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 663631) (lf 16980598971)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 68725718491165) (lf 3162383)) (node (lf 120407194837147) (lf 103916399665325) (lf 131407143526567) (lf 3318163)) (node (lf 1008894837821505680) (lf 106115557105825) (lf 110621361574202983892762670) (lf 1695879))) (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 130303739125901) (lf 15101206673) (lf 140754468946108)) (node (lf 5570207763) (lf 12282388627) (lf 123710025162911) (lf 3211559)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 1974505) (lf 3375473)) (node (lf 29140078338083) (lf 1459208065340948484) (lf 13577312605488510992432) (lf 12214255640))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 14094467220) (lf 9445881521099733975230)) (node (lf 99516339626131) (lf 846776247694688404) (lf 123709957996704) (lf 3359031)) (node (lf 6375596055) (lf 69823216672799) (lf 8389501035) (lf 3195259)) (node (lf 1368103) (lf 127557309087940) (lf 1666398938913718322) (lf 102265050841116))) (node (node (node (lf 918828891648401540) (lf 16107724912) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215908654132681342992) (lf 6241869907) (lf 1157563658807279808)) (node (lf 118209782145171) (lf 11585104751532957909018) (lf 7315677221) (lf 3227973)) (node (lf 35736342732825) (lf 140200551833759) (lf 132507057627309) (lf 10469212167)) (node (lf 11879620745) (lf 1925315) (lf 16577781943) (lf 11543273516)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 1712335) (lf 16846250171)) (node (node (lf 14026940557) (lf 139652339056726) (lf 14026940557) (lf 14026940557)) (lf 3959857203) (lf 1826911) (lf 3178773)) (node (lf 120409073868947) (lf 139100906021037) (lf 8781695141208057757862) (lf 3539297)) (node (lf 2885984291) (lf 9445602264933595480224) (lf 140203907735783) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 5839151123) (lf 1720444884832075870)) (node (lf 12013707411) (lf 1482805) (lf 140202699579551) (lf 3309867)) (node (lf 846764701413228692) (lf 35738356244527) (lf 16040960235) (lf 3359091)) (node (lf 3557138469) (lf 1630279) (lf 132507192107217) (lf 1597464))) (node (node (node (lf 1122437) (lf 138551351017536) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 122609976631447) (lf 141304359002353)) (node (lf 10537312389) (lf 1396149973036711958) (lf 140752589553824) (lf 3359035)) (node (lf 12819112095) (lf 140200686117051) (lf 7584194605) (lf 3416479)) (node (lf 10847144907794593103878) (lf 745549) (lf 2023603) (lf 10469629980))) (node (node (node (lf 1187975) (lf 17047249022) (lf 1187975) (lf 1187975)) (lf 132503030849709) (lf 6376087579) (lf 3227907)) (node (lf 18143619768341) (lf 105015911211163) (lf 1603340847951921188) (lf 3162443)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 1080994218401956012) (lf 12080021511)) (node (lf 127554490237064) (lf 6241787981) (lf 2056315) (lf 117659287601196)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 59926672416811) (lf 1712209) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 69825364451415) (lf 3522841)) (node (lf 1286173) (lf 139101174472885) (lf 1908841) (lf 3457381)) (node (lf 11476967587) (lf 581699) (lf 140203773452463) (lf 16107233392))) (node (node (node (lf 7231862348606289805445) (lf 123157785346106) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719403) (lf 1728659) (lf 14093884496544365527102)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 1843297) (lf 3211569)) (node (lf 2214846491) (lf 35738356211743) (lf 16040943843) (lf 3375481)) (node (lf 11611185315) (lf 14027382981) (lf 9445818464107210014896) (lf 15033171992))) (node (node (node (lf 24740957888517) (lf 1695939) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 1108003719927611542) (lf 141304358904001)) (node (lf 1237015) (lf 1107989974220161190) (lf 811043) (lf 3350935)) (node (lf 14966579355) (lf 140200686117039) (lf 8389501005) (lf 3539325)) (node (lf 12282355879) (lf 876635) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 1433735) (lf 15034081376) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 14698569883) (lf 3326211)) (node (lf 10330320810210796666888) (lf 9224227824150620029082) (lf 1892455) (lf 3342667)) (node (lf 106113677910173) (lf 175926223028272) (lf 1957999) (lf 12482723847)) (node (lf 32438747504683) (lf 7315628109) (lf 8389615675) (lf 138550008840236)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 103915728511147) (lf 16174948557) (lf 139105067180221)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 123710025195735) (lf 3522845)) (node (lf 10478164982626875817996) (lf 103915996946589) (lf 925801) (lf 3162479)) (node (lf 12013887651) (lf 1630403) (lf 1974385) (lf 17046757502))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 3154468903) (lf 14161584277) (lf 140204310257855)) (node (lf 29139004497941) (lf 103915996881045) (lf 53332555735073) (lf 3391797)) (node (lf 2080595991) (lf 34638576148511) (lf 1941613) (lf 3473785)) (node (lf 11611185285) (lf 15638077637) (lf 9445818463007429755056) (lf 17046683672))) (node (node (node (lf 112711552835717) (lf 15033983072) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446959) (lf 712729) (lf 141304224555201)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 1053968771877191842) (lf 3522881)) (node (lf 1318945) (lf 140200551866551) (lf 132507057873069) (lf 3441023)) (node (lf 127005875364007) (lf 1925325) (lf 17114783975) (lf 98967589650476))) (node (node (node (lf 927837191354318982) (lf 16107823216) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 68725718605853) (lf 3490053)) (node (lf 50031738724379) (lf 106115557187765) (lf 13208337187768711561254) (lf 3277149)) (node (lf 123705863938193) (lf 175926222913568) (lf 69826572574767) (lf 548871)) (node (lf 10994736881380318601250) (lf 13758931085) (lf 114248139091603012690067514) (lf 105565196386356))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 129204361715875) (lf 647239) (lf 17114816747)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 12839366271999406604316) (lf 3211535)) (node (lf 102814874558611) (lf 103916399665309) (lf 131407143297191) (lf 3342687)) (node (lf 1008911880453079184) (lf 869299194305052832) (lf 132507192090855) (lf 14362001415))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 130303739076749) (lf 16174948497) (lf 139105000063164)) (node (lf 1812127763) (lf 12550824099) (lf 140202833862815) (lf 3227943)) (node (lf 88521223348365) (lf 9298023808194401632412) (lf 7449976939) (lf 3408241)) (node (lf 3020202019) (lf 1679557) (lf 13577312605488510795824) (lf 12482723864))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1605780) (lf 9445881521099197104318)) (node (lf 10537312403) (lf 103366241058964) (lf 140752589668512) (lf 3408183)) (node (lf 6375858207) (lf 106115691405495) (lf 68726792478765) (lf 3219847)) (node (lf 56628540137507) (lf 114362498449544) (lf 2056439) (lf 105563585773596))) (node (node (node (lf 253969) (lf 16912449603) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 8255152219) (lf 3162371)) (node (lf 118209782210711) (lf 11585104749883086422042) (lf 7315726373) (lf 3211591)) (node (lf 53328528777241) (lf 7084410014100092207262) (lf 139104127393965) (lf 10470088732)) (node (lf 96768164659336) (lf 1925339) (lf 16577650871) (lf 13087637548)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 1695943) (lf 16846119099)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 3557187619) (lf 69825498701915) (lf 3211543)) (node (lf 837756402579759250) (lf 139100906021021) (lf 9076843046387410583718) (lf 3375461)) (node (lf 6644080675) (lf 1153027620231053472) (lf 132507192058031) (lf 15435874311))) (node (node (node (lf 11074183301) (lf 12482895930) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 12470404365078690807826) (lf 1720444884832075838)) (node (lf 14161191059) (lf 29140480991253) (lf 8265145767599913156766) (lf 3440941)) (node (lf 846764701413228684) (lf 35738356244511) (lf 15906726115) (lf 3391859)) (node (lf 3020201989) (lf 12027664488512300269574) (lf 141303419347177) (lf 647192))) (node (node (node (lf 1187977) (lf 139650862661696) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 1108007568553951430) (lf 141304359002337)) (node (lf 12147990677) (lf 1396146124410372118) (lf 1859683) (lf 3391803)) (node (lf 14966595743) (lf 106115691372719) (lf 68727060930637) (lf 3441021)) (node (lf 11745419427) (lf 876621) (lf 2056419) (lf 13892812828))) (node (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 14967070931) (lf 3252619)) (node (lf 1677910037) (lf 102816351084699) (lf 1603338648525766692) (lf 3195211)) (node (lf 53330676293657) (lf 1581121) (lf 9298240007368015970476) (lf 12080701492)) (node (lf 127555161342088) (lf 7315529805) (lf 8523849851) (lf 123156845821996)))) (node (node (node (node (lf 1597603) (lf 12214362166) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 62128917192781) (lf 208915598884972)) (node (node (lf 14027071633) (lf 131956831289446) (lf 14027071633) (lf 14027071633)) (lf 3959840803) (lf 69825364418591) (lf 3244315)) (node (lf 18143888236565) (lf 106115557073053) (lf 7584161895) (lf 3539301)) (node (lf 15235063971) (lf 680003) (lf 8855513644349823500462) (lf 16912449543))) (node (node (node (lf 73735) (lf 126456320278586) (lf 73735) (lf 73735)) (lf 3288719399) (lf 14698602707) (lf 141304358953151)) (node (lf 1220629) (lf 1387137825643986964) (lf 6510338129) (lf 3244337)) (node (lf 2214846487) (lf 69823350956087) (lf 16040943787) (lf 3408249)) (node (lf 12148056227) (lf 15637995717) (lf 8892402629997261095088) (lf 15435874328))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 1108007568553853078) (lf 141304358772929)) (node (lf 30238247673875) (lf 1107989974220161174) (lf 15772475619) (lf 3375425)) (node (lf 12819095703) (lf 140200686117023) (lf 8389500973) (lf 3359103)) (node (lf 15503581351) (lf 12175328519692063703106) (lf 1859763) (lf 131951865233436))) (node (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 11879686289) (lf 16846119067) (lf 3350935)) (node (lf 1269787) (lf 9224227824150619963546) (lf 61029942616103) (lf 3195219)) (node (lf 123705863954589) (lf 175926223028256) (lf 69826572574827) (lf 12483354682)) (node (lf 32438613270563) (lf 6241755149) (lf 8523833451) (lf 139649520484396)))) (node (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 132506252353741) (lf 141304224653501)) (node (node (lf 1543675923) (lf 139654083887216) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 140202833862875) (lf 3178785)) (node (lf 10478164982626875768844) (lf 139100905971885) (lf 16175145191) (lf 3211631)) (node (lf 15235113123) (lf 1728707) (lf 62129856946225) (lf 10469212184))) (node (node (node (lf 1122439) (lf 12885450816) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 1720516) (lf 140203773386943)) (node (lf 29138736029701) (lf 103366241173668) (lf 12986944728738600452128) (lf 3424565)) (node (lf 4228112411) (lf 69823216705591) (lf 7584194667) (lf 3506553)) (node (lf 12148056197) (lf 14027366537) (lf 1007715) (lf 94568469331996))) (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 794649) (lf 141303419248833)) (node (lf 84023517546408279781031942) (lf 1531963) (lf 7315726435) (lf 3547567)) (node (lf 35736342749213) (lf 140200551866543) (lf 139104127639725) (lf 3539327)) (node (lf 8486322024707295297670) (lf 1794255) (lf 17114783959) (lf 100067101294636))) (node (node (node (lf 1187857) (lf 16913129596) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 68725987057741) (lf 3547567)) (node (lf 10404368998033204142098) (lf 106115557187757) (lf 131407277777123) (lf 3211615)) (node (lf 123708011454621) (lf 106115691421857) (lf 69826438291503) (lf 1597575)) (node (lf 102816082665643) (lf 15906480269) (lf 17114833147) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 778319) (lf 17114816731)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 12839492372788972978204) (lf 3244303)) (node (lf 120409073885339) (lf 139100906021045) (lf 9076870068535266394310) (lf 3490145)) (node (lf 1335331) (lf 1153027620231151792) (lf 140203907735787) (lf 14362402902))) (node (node (node (lf 13221568645) (lf 105565599039546) (lf 13221568645) (lf 13221568645)) (lf 6936768500368374268044) (lf 132506252353681) (lf 140754468831420)) (node (lf 10134659219) (lf 12550824083) (lf 140202699612375) (lf 3326247)) (node (lf 103914654638229) (lf 1564735) (lf 7315742763) (lf 3457393)) (node (lf 3557072931) (lf 1613957) (lf 13577312605488242360368) (lf 12885426200))) (node (node (node (lf 1188959098322862084) (lf 126456722931776) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040468655) (lf 1761367) (lf 9445881518900173848766)) (node (lf 12147925139) (lf 1499191) (lf 1153045214564843680) (lf 3424567)) (node (lf 10805829787) (lf 106115691405487) (lf 8389533805) (lf 3375485)) (node (lf 56628540203047) (lf 127557309087880) (lf 2023651) (lf 10469531676))) (node (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 11879702701) (lf 6241869851) (lf 3187075)) (node (lf 819742003734659206) (lf 105016045559987) (lf 7315431461) (lf 3227975)) (node (lf 35736342732817) (lf 9371810785588751483038) (lf 1135039063399416012) (lf 11543085063)) (node (lf 127555161342116) (lf 1053962173398220994) (lf 1144050110474928310) (lf 11543371820)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1827023) (lf 2072701)) (node (node (lf 11879456905) (lf 131956428636256) (lf 11879456905) (lf 11879456905)) (lf 3557187603) (lf 69825498701911) (lf 3408153)) (node (lf 981871590655615122) (lf 106115557138605) (lf 9076870068535266164902) (lf 3391845)) (node (lf 2886000675) (lf 1153027620096835744) (lf 140203907735727) (lf 15436144742))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 1761491) (lf 1720444884831944766)) (node (lf 10403111059) (lf 169328347856932) (lf 9371954918371161129118) (lf 3522861)) (node (lf 846763051944411276) (lf 69823350956091) (lf 16846266603) (lf 3424627)) (node (lf 3557072901) (lf 15503909063) (lf 132507057660081) (lf 1695768))) (node (node (node (lf 1155085) (lf 1695811) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 999917328870719638) (lf 141304359002305)) (node (lf 12147925125) (lf 1396149973036613654) (lf 843875) (lf 3440955)) (node (lf 10671579287) (lf 106115691372703) (lf 68727060930605) (lf 3473789)) (node (lf 12282290339) (lf 745539) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 1433745) (lf 14362992726) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 16846151899) (lf 3285391)) (node (lf 2214797335) (lf 7010609527555859234970) (lf 1603340847549022244) (lf 3244363)) (node (lf 53330676293649) (lf 35738356162593) (lf 1135037413930401964) (lf 12214255623)) (node (lf 127555161325704) (lf 6241755205) (lf 8389615723) (lf 126455380754476)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068532859376786292748) (lf 62128917192721) (lf 208915598884956)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 12282405043) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 51129505521691) (lf 139101174472877) (lf 860263) (lf 3359079)) (node (lf 11476983971) (lf 811075) (lf 9372026984762365821102) (lf 16912539772))) (node (node (node (lf 188423) (lf 131953878499386) (lf 188423) (lf 188423)) (lf 4228259887) (lf 14430134419) (lf 141304358887647)) (node (lf 29138736029715) (lf 169328347742228) (lf 6510338081) (lf 3326257)) (node (lf 4228128799) (lf 69823350956079) (lf 15772442795) (lf 3424633)) (node (lf 99517413499043) (lf 13356277897) (lf 9445818464107209818288) (lf 16107044888))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 9076798001593970114710) (lf 141304224686305)) (node (lf 30238650343447) (lf 1107986125593821334) (lf 15504007331) (lf 3408193)) (node (lf 14966579351) (lf 105015911309487) (lf 68726792233005) (lf 3383707)) (node (lf 15503646887) (lf 1695949) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 1126021967331868826) (lf 3416479)) (node (lf 32437673631771) (lf 9224218816401005428890) (lf 13208364209916567371846) (lf 3342675)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 69826572574823) (lf 12885426183)) (node (lf 58827831877675) (lf 15906513101) (lf 8523833435) (lf 100067638165556)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 130303739125925) (lf 132505178579089) (lf 140754468946156)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 123710025195679) (lf 3178789)) (node (lf 88521223397525) (lf 139100905971869) (lf 16175145191) (lf 3244399)) (node (lf 8338730055520019054755) (lf 1859779) (lf 62129722695729) (lf 11543085080))) (node (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 1720468) (lf 9445881521099734106334)) (node (lf 29139004465157) (lf 103366241173652) (lf 123710025113761) (lf 3473717)) (node (lf 6375596059) (lf 69823216705583) (lf 68727060930667) (lf 3539321)) (node (lf 99517413499013) (lf 15637979273) (lf 1007667) (lf 98966515908636))) (node (node (node (lf 774704907479523460) (lf 15436636262) (lf 774704907479523460) (lf 774704907479523460)) (lf 62126769446957) (lf 1794139) (lf 1157564759124345056)) (node (lf 100615985488019) (lf 11584834533905444192282) (lf 7047241765) (lf 3178821)) (node (lf 35736342749209) (lf 140200551866527) (lf 139104396091597) (lf 196615)) (node (lf 11879637157) (lf 1925327) (lf 17114783927) (lf 102266124582956))) (node (node (node (lf 3288473613) (lf 17046683727) (lf 3288473613) (lf 3288473613)) (lf 12953460881) (lf 53332555702301) (lf 3178761)) (node (lf 10404369013426501148690) (lf 106115557187741) (lf 131407277777095) (lf 3244383)) (node (lf 123708011454609) (lf 141300197744829) (lf 110620845065368920025317422) (lf 1695751)) (node (lf 102815948431523) (lf 1062963875027648652) (lf 16980599019) (lf 13087703092))))) (node (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 909391) (lf 17114816699)) (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 3691421747) (lf 12839492374438441746460) (lf 3326223)) (node (lf 120409073901723) (lf 103916399599773) (lf 9076870068535266394278) (lf 3514795)) (node (lf 2617548835) (lf 1153027620231151776) (lf 132507192090799) (lf 15033171975))) (node (node (node (lf 10000375941) (lf 12482797626) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486564) (lf 6107619411) (lf 2089087)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 140202699612319) (lf 3195179)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 7449960491) (lf 3482023)) (node (lf 29140078338053) (lf 13758931077) (lf 13577312604388730732592) (lf 548888))) (node (node (node (lf 9731907717) (lf 131954281152576) (lf 9731907717) (lf 9731907717)) (lf 11745452199) (lf 6376054807) (lf 9408965512754617893054)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 1153045214564843680) (lf 3522871)) (node (lf 10805829783) (lf 106115691405471) (lf 7584194637) (lf 3391869)) (node (lf 10846928735012479320070) (lf 127557309071496) (lf 2023635) (lf 13087506460))) (node (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 6376087635) (lf 3195139)) (node (lf 963857191810515078) (lf 103916399648923) (lf 1603340847951921220) (lf 3342663)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 1135039063399415980) (lf 11543830572)) (node (lf 1044931881714614408) (lf 1679437) (lf 3080296) (lf 13892943916)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 1958095) (lf 68727732019293)) (node (node (lf 14026940553) (lf 138553498501216) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 69825498701855) (lf 3490073)) (node (lf 981886983952621714) (lf 106115557138589) (lf 9076870067985174806694) (lf 3424613)) (node (lf 11208532131) (lf 565315) (lf 140203773485287) (lf 16107044871))) (node (node (node (lf 13221798021) (lf 117660227125306) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 1794259) (lf 1720444884026638398)) (node (lf 12013723795) (lf 169328347856916) (lf 9371950412022486253726) (lf 3178801)) (node (lf 846764701413179532) (lf 35738356211759) (lf 15906726059) (lf 3252619)) (node (lf 10773132750418740527108) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 14362001432))) (node (node (node (lf 24740957921293) (lf 1597519) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 1108007568553951382) (lf 141304358904033)) (node (lf 810733704834072708) (lf 855784546461073558) (lf 876643) (lf 3522875)) (node (lf 12819095707) (lf 140200686117047) (lf 62129722466349) (lf 3506557)) (node (lf 15503515811) (lf 876611) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 14967070875) (lf 3293443)) (node (lf 2214797333) (lf 9224227824150620029098) (lf 1603340847951675428) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 1135039063399170220) (lf 12214919222)) (node (lf 1400875) (lf 7315497029) (lf 8389615707) (lf 131952938975276)))) (node (node (node (node (lf 1089541) (lf 13893025846) (lf 1089541) (lf 1089541)) (lf 11068532859376786243596) (lf 15101206733) (lf 208915598770268)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 105785658223678075989245982) (lf 3391773)) (node (lf 10477894764999764770828) (lf 139101174472861) (lf 7584161895) (lf 3424615)) (node (lf 15235080355) (lf 1614019) (lf 9372022478413690945710) (lf 17046683655))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 7449485359) (lf 14698569875) (lf 141304358756543)) (node (lf 29139004465171) (lf 103915996995733) (lf 6510321697) (lf 3375413)) (node (lf 6375612447) (lf 69823350956063) (lf 9224444023324234498218) (lf 3449251)) (node (lf 12148121765) (lf 15638077639) (lf 9445818464106941382832) (lf 16912449560))) (node (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622125) (lf 794711) (lf 141304224686273)) (node (lf 47832447000599) (lf 1107989974220062870) (lf 15772442787) (lf 3440961)) (node (lf 14966841503) (lf 105015911309471) (lf 139104396091627) (lf 3408255)) (node (lf 127005875298467) (lf 1794253) (lf 1126035161941164210) (lf 139648446742556))) (node (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 106114751766673) (lf 68725987057755) (lf 3449251)) (node (lf 32437539397651) (lf 9224227823600260169882) (lf 13208364209916567371814) (lf 3244381)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 62129856897071) (lf 12886007872)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 8523833403) (lf 102266661453876)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131953610063926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130304812884139) (lf 16175079633) (lf 1153060609606910140)) (node (lf 3422724115) (lf 12282388643) (lf 140202833862871) (lf 3309861)) (node (lf 88521223397517) (lf 139100905906333) (lf 1908967) (lf 3342703)) (node (lf 1351717) (lf 1613893) (lf 13577312605488510992464) (lf 12080021528))) (node (node (node (lf 1368199) (lf 13893107776) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 14094467220) (lf 9445881521099734106302)) (node (lf 10182728842672787832836) (lf 99517749035156) (lf 140752589668560) (lf 3522869)) (node (lf 4228112407) (lf 69823216705567) (lf 62129722712109) (lf 3187075)) (node (lf 810742502000967812) (lf 15638077577) (lf 811059) (lf 100066027552796))) (node (node (node (lf 918820095555379332) (lf 16107044931) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446929) (lf 6376104027) (lf 1157564758318907584)) (node (lf 118208171532435) (lf 11585104751532957909034) (lf 7315677253) (lf 3195205)) (node (lf 53330676293663) (lf 140200551833775) (lf 139104396091565) (lf 1105944)) (node (lf 15637733541) (lf 1794243) (lf 16577781975) (lf 105564659515436))) (node (node (node (lf 3288473609) (lf 17047347326) (lf 3288473609) (lf 3288473609)) (lf 16174817457) (lf 68725987057693) (lf 3211529)) (node (lf 102815008792731) (lf 139101174472891) (lf 128108608413863) (lf 3277151)) (node (lf 864779649745649808) (lf 141300197744801) (lf 110621361578709332567638062) (lf 1105999)) (node (lf 129205167038635) (lf 1695823) (lf 16980599003) (lf 12080242740))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81a52ec1b103fa089252dc1fd033929661408a57809607aa52ac5eb0c59198e39f866300011b8639786e094a7176426a85d694a3157430e4a4f850e02e447a4a4d8be2292e23f86148de31bc41e94a4988b21ee2523c459111123d615788f501e1291629485b694870a5c18082c094830a1c1654a3f8b8e10ea51ec0b9055d28ee30489fc947310fc2ea82c0946f17442874a35857e28ce2ea843e94631c44274436f864e0a3c1b788d1115928be14382ac945b0354069866a915b035c1644277839a246a133c27704ce01e23a6c261115a019a388c74d0e2128ae2a286128d230fdc21d467b8cf61a42341c68300cd28a63698372944f116c3dc4a25899a13d2511c8c9056528862e6843c943f0c941c54a1d81960af250dc5631421286607082d48ddb1bb41e94a1782c20dca505c0ad141528560b58372932f17ec434887f141e265a37cc1cd05a11bbe37c866d87a619b43774a13838213e2508c05b045d283e2e68282941b091c0ca820a94170534087468f8e0e1a3a504c30903fe08b2503c25d0a9a17c4193861311ae0dc2502c035006e0b2a501c4e9140316ec3094913850e244a4ffc8b3055927f614e834305e124be17c892e93f7052c344c09100f102fe00080bf0cc61cfc34449f9885e11024fbc3110c4127a62f389df13d127d62ab85830b5d27a63e785110f961f1c4f489f10f9a0eb42ef85190fa6107c1e089f307460f942c184d30a0927ce24c8433089527c622c879a93df0ccc1b848f191e21b224f6c8dd13a127ae217843a93d314543e849e78d821d12136c26d00f127962c481d50a0d25c62fd897093c714842dc4283874610ea137c28304de01e24f0c42300f11ba6048824500f1199633286e907a5277e22d879a93bb0a2415649db899a13a24ecc7430ccd275e12f84150b4d275628f83ae93a70bc4237864693a317ac30949cf91ba184a4e6c7370e95272e0a7810a93930eb44b585d10a15271e2fb82de938b16f431649c391920ab24e0c58d04da16da4dfc33b059126f62de861486af26bc03c80ff06ae0bc24d7c1fb135d26ee05382bc937315d42cf49b78bc60b4a4dac3ad08a926ce37583d293630eb42ef850a935f0d5417749ad8bba0b4a4d5c35b06ba01e24d4c49f0bb619024d3c1fd05e92696216843c92a70d144a949a3828a262617882f5029226224d0c26500f1267e1ac82d2933b174421e499b81820af24ccc4170991265e2fe85ff07c9265618b862093271f3c3ea87d70c96258a4c8c9090e89263e1a8835300f126361a182d2931707f41134989849201e24c3c6570abe0c543124985836a0b024c1c1b512ed1a5e3a48696930314e42d9497f84ea157c2dc497d897e13240a5817e92f717741b082d292f30fdc30e497786360aea4bac5fb0c3925ce2ec89718b1218fa35cc2b50ceb19d435c496f864e0dba4b6c60705ed25ae1d685df08a1244646683788ceb19d448849698bd6255e2a98612927b24f44ab49678db20de24b2c5f10c29258e2fd862092c30b4c4afc5c305e11d36393874c92bb255c422495b839a0a7c16a4959850e23b41584957899a14542754955869e177431f43fb844a089c1fd805e92a70d1c03c494d83a225341a589518b920b5a4a7c243029201e24a6c34b059d22d6204840b07891a6633d86988e1b22d4386494b84d601e24a4c723128f1d24386494583da07ac0c781be928706cc15d494186920bc249fc42f087924f638686750e6624b249dc5db089d238628c83770db31b6447085e6927314642f34937875a142a355c6bb0e6e1aaa49ac93504e209d442349358fbe09fc3f748eb91d61c32499c8b10da91a9e3a186a69263127423a492f852e0aea496c5150bcd24ae20f83c49253145c2f34927883e1322387c7370e1d20a64148773002924963258842924709fc2db492189ae175a0a8c1510219247e19d862c923b019c1e986830e861baa48dc2d105aa054c0734919873e10fa48bc8d10591245646b837892270ccc469c8d306e11c16383870492231b541bc490f885a1142486c7470e45242e484872091f30a6c06282bc8ea723e43a947178e6e1c5a363c67b0d8d24263aa8752920f1c5c482c7370eb1240e30085d692031cdc39a48ff829a02b407248fd891218a247dc42d089d1b1639b86c48b2b0a540ea82d10a16143426982510b2923e63aa86d28d7f19ec35f48f7885a112a47ac6b90e921a32479c34f0c8123c63aa87448e531ca42e048ef81960b02343c055045d19ce03386730d0d23b635c88eb8cea1ccc2f348e983520ab2473c17502fa01e2472c27f03c9238e39885e691c319ec39e48df85be184c108837091bb19dc3a548db85120aba46cc37311af1b543a3c7490e8d23560cf81e48e2b1d5438a48d3858e234636986c18eaa1b02467c19309b1233639a87370dad19ae00080670cce1d0c3414669800219ac33448cb89d2232635e88c78e4e1c42462c287055d230e33d86d891830d3c1ac8320917f00041e986690e5e1bb233bc6770d7522f62f886129177109414085b68ce3000433986709173184c2f388b78e8e22d63a4873291671ccc458c7490d7122be0338263115b1a0439f86ae915706dc15d48a982f205cc03c48a78a3a07540f543e187c200522bbc1c50aee13da452c45708b61eba451c81d0a2e207a450c5190a2a224a44fc25d06e1) (q (ReplayFast.packedGroup 6 0x1eb42fe85ff158d2c8e14482e09643059c1b94b1f8182031c39b481396060a3c4094b1d86220c743e14b1b852a0af258cc64d0cb22242492c92510952c5e58a889b0caa224258ac64b0c922232589c31b063a1eea588c39b073a175a587c6670d412c3632c865711192c2e0ae832b06e52c26584884b0c92211a584c64d0cae226a583c6fb092927664ec80da960b101c202862896070e4c1ca8728960317dc19e85790c55151e2a386ec95ff0cb43164afd865a2b8a57dc5750c51242e48585a095f30cb450b4af7863a188257ac38d070e0d341334ad3907e2b4a579c8db065a2bca560c009158119d633a88da95e724cc1b94ae595ca1142578c335066e19ba56ac80115a92bbe294859295db0b4416a815315d702940734ae982d605843e74ae7902e004c00480110e5d25264a485a095cb038c256844a95c717dc56f4ae1852a0aea122c2450b251d4e2fb832d06e21d4c56fc5750c552b0e0048ac295bb0c545624adb829e055c23a4ad98abe1892247c48b091e247251bca3708a92b5e3f387ef0aba2b2e0048aca95ab004c00880090e552b4e009801100121cb2562c82d15891c0e34a87028c6b1134228863515a52b3614c81b505752b165668ac495a71744282499b8536266a568c48907521132567c5270d53000435481f6959b188431285fd0bfe158c0044acb8022004c3804ac98ba2112a563c01300221cda562c6210c4a17f42ff85631587004c00888289583004c0088718957f07c43354abd8a7213a255dc5d90b1e141255cc30700aa089255bc1a5156b215c43787870cd52ace12c853d12391a1e1838686956309c41c149d5805e159411749b383fa2a3400949a390e2116c3d6485990b221c24b6c4310875257e39b84590e4d250640d893188b61e82434c74108b61cda432c8a5110211643d84861850e1e0415788b10d852176305847490b3115c4364855853a0d644b643df854a0a8c1ef485185160a3433443f9909e08ac1fc8440909f0fdc220483d853a0d6430382ee902b181c4a047fd885e182c08389308fc717244af47c792a601e407f82ec8f53185c3098479090217b4376478985460bd23c0c28705911dfe14382c68a1314242e2850c821304241ef477b8baa0a8c3bbc39708811d9e33485510dd916562f0859486af0c1c1ab476380de268a00ac79100291d063c487408e7f1e5439f47378ebe1cda397c76f0e5d1cb63bb872c8e571dac39547278f0a1c9a392c78d0e491c663b187188e0f1e6438347018ece1c023a4c5ff15611d0e20589d487cb1e041f246d18efe1b421ccc04107310ebe20583ae8deb1e0437a43ab88060e441d543e58ef60f92009c01307c9002600483e4802300441f2401590c200523a0c85900291cfe43280148e6f1ea400a472f902a0052396c83d00291cae3fe80148e4f215400a472590ba005238cc7c700291c1e43480148e031f8c00a46f590a20052368c84f00290f7e1ef801487330e6400a439b873600521cbc39700290e761ce80148d6b1b4435a46a58da21a9234ac6d10d29000638080008d471cbc35146e58e5e1b922fcc7430bf119e63a186788de71d0c4d946678e86199a36fc7430dbd019e39f80668db71cfc38c46ad8db61ab22e0c7370b811a063a486808d971d24365401f8e0e007a342c7270e4917e63a085f88b831cb42e046818e561702215c6f5085519e6379842a80cf1a04033466f8d0a019a00fc679003d00063378000945b00d45164357853a0d5a1e9c40707a5274e30589d2934701d44d149c98bbe27224b0c29d12c129662908a5894cf17645334ab1885e11d2504c55b1411276e28a89da93ab0e644ea49af853a26ba4dfc28f137d071e01b81c6839300dc0e4442b872610aa2bfc4070afd15f6203857c8b03101c2c04497880a125a24ac40509290e861c783a0808b00cc02243ab80720eaa06dc03501b52a7e1ac8a9e8dd3103c37449fb881a27ea4c1c2991305039e01e80e681cb00f40724593881e164a0edc03f03b512b620684ac919f0e7446744d9873a1362257c40d095d12ae20684aa875f0e641d74597881e165a52fc24b14bd23fe01e88fe8eab10342048754955f108403c4aad869e19441c54aab8aea2aa626684f6954f0d3c329838a954b127c2614aa38bbe0eb428249d9800227643454aa18ae2191a54fc5dd0c0e191a54ec1ef138d24161da850a8ccf199c0004755898221c239ac735120a18aa367c6db0d9d1b263aa86c8929f02444a749a184e6268254dc5bf09d12a6607082d2952f16fc1584a95893e2a4e20f84be8e531d543944a9184f609a403c4a8f83fa0bba546c60905dd1bae139807887a70f4c2be86eb0e861c6a545c9090e612a26244844a950f178c07182d2950b173c32049cd905a2732541c29d0c1207fc17744938b0a18fa248c49309222472540c5390b691a6e03386810e7e1a6a53fc58f0c7d114e2068409098d113622685c708a529f62f5861494f7177c1d6845285e714e411742ed85e6173c1764a7980aa049a53bc5610b6929d617d8349071129ce28d85890b6d29c60e882d08d7717ac35d4a6f8a3e141247ec57111f929b61a6834b00f129ae13e894a8c8b0d7c1b080788c8719142e1864294d3103c20485b694cf074c2c8850694cb09fc1c549cd8ee601e235dc6bb139a1852531c0d114c312242274a5f8a66) (ReplayFast.packedGroup 6 0x248a344c1450d1114362ef851f075a14325efc6010c162cb25d6c249049a0672153c013054d2a5e21b80a708e90a9e008800907ca0a9c5884a39874a28e2542c31911dd28c62f685410c25137e26f8bf0905702cc3b9c39f08850b5e13f81d50bc22964536838b05ae051c0c04771946225a233fc5d90cfd137e3b884df104a20b43b985e70a22145428c8833106a107c32d8a848ee31dc4413882b0e7a1ccc35f8747152e20dc5e081a5035a2eb415780b70cd21ea42a885410dda2ef623c8bbc975b16f44de885117592f0615a82ad016e02f42de828b137a19a45d6c61308f212045d64add8352154c15685bd0c252a1613f8a850b16239c2644a9789be209432c873d0d7e1e8c05c8add17820ad24f9c58512a925c62fd8bd70bb225c4137835113c11c3621d843d073e02cc54b84ea8cc7198c36e83a08d2722dc4e8468f8e1a13a233fc59106a218fa26fc7a317fe137c419851f0cfe1b5c480868e8cff02e426f88330a3e19fc15788b10e661a3e2f389f317bd19fe5f781a909be20cc0b0837306f208d412a83250172147c0d6819f0ee2209c1428287051a214440786930d6607542f082d903ce034402180f10d1a1a3c34b873b17ee179c28c826289bf2fbc0d681a509be1dc4413882b0a2a179c398873d0e2a230c35f867b0d322fac3d180b902c20abc1bc828d10a22fd433386930cfe2fdc0228bb1027e03c25f5c5e70e7a230c5f5837097df2fbc47685110a2a146441988350f4627cc5ffc45b106127ce4f98bc788b220ba4f9c41f105a0eb45f185df078227cc5e34bfd8bbe23da5f7cbef05692fee351866e97f302dc3344bf780c6059403e81170236119407e4beb8bce1cc439e871511861afc1b9815b02ca2fd4337866910a22faa5fac237046613da5f9c1d50bc20b4226fc4cd1066147c26f8bf197b220c24fac6490bb225c226fc9f5106a107c26f49f58b7e14645f844df89be20dc2668833105a19545f98bf513ea2b0a5fac4df106e19541b5811105521574312897f06412fce26f883706d604444bf85ff0caa0aa4190862097e3179c39e86bf055e2fbe05c87a289bf16ec5f8861309b6137c5f74bf18b7e1d443a586bf12020ab426e85e697df16fc2f3873d0e661afc4a38747055a13845ed497f8caa25fa5f6c1a5035a21443338beb816e0aba5f4c2ad0b7e13aa5f3c1a50cd12f960d4826297bb05dc5ee4be38b06134c5514be18b06134c2834a1184ea28425efc51910692f760b88078950b196c20f85b693c329cc5eb89e08dd30d3c2ee8387070a2a143744bdb976a184a5ecc45b0f452f5e2c485d90c7a055c31f4bd58a4216da559c18705591abe19783310ce6019c3578ab308ee11ec5d586f104c62f4e2f685430c252ace03386af0c2a185c2f685ef156624742aa826297a315144e847118e222742559c54b15652f3e22f8482979b2e8c1574bcb873e10ea5e4c49f089611342e6843501ca054c3204bc787462b0a31ac3ad0c692f16065843c9787251c273490b95be15d44854bc183521f725dfc477177b17bc30a4bbb8c2a184c1f884770dd92ee61b8837916f60cbc0b6891c976f251c5cf4bb58b76139a5d9c2b5055a02ec4284bb18d0619bc3338851016a0aba5d7ca9b05592a160a3814b15092eb62a086ec8af3067c15a453d8a7a15e25d5c259156624742bcc5ed0c2515ce2bc857312392ea64848a54974f06e402b822f044a14bc1054991932227425d2c5130aea2892555c51315552e8e059843c9743274419988d8973f0e7c2734b9d861a2b82542ca8505a52e6e228844b02aa2e6605280e4972f2b7c2dd84f4972706dc4bb45f38be62e4a2a3c33504b20dda29dc53b0a8d2e56216843a891f15d456f862f0be6123a5c9c5f512392e46068844c971f134c2eb4b8d8bea18a25c5c71509e92e260b384ba970f15242d04ac5958a1f725a4c82d0c4a155c2ae8b811585252e5c28b4914da05c44a58384970b05dc13e838c970706a415a4829818a03344144b818bfe18825bfc29904ed2df62ea843c8b8317043a54b7b86622de60af837296ef0934127863e96eb10641fe4b6f848e2dba5b9c1ad05612a3e1518a8e96e30a9408182f096df0654103426d850209b25b6c28706660b225b5c1b7052e0c0415d4b69852a0b424c6c29d13192d9e1d586e50dd92d9620f83c696c723b41574a6f8b92174c5374aaf898613242518aae885316f43154427884e10a445f4b61840a06725afc29f05420e5a53bc27b083a29da5aec49f11ed245648a861696b70c4c1c64b59861e1f02486c9d1121a16825abc6850b4d2d56309890d0b3d028e17080a316a70b7c170852501f703ec34a86f096a31ef418987d8969f038421a896a969b0c6406082c096970a5415f4b4994da0e1a5a3c5710c5104c6195813106e52d16353871b0af904c609882e0968708dc1e94339899e139a06ac28f01aa0ce25a0c6a70d052cfe2f084d503ae141a59ec33b0c552cee3cb886712391bbe0b4837889071bbc24149ad869e26b259cc30f061a1eea09cc13905c12cde3e780c1018e1d0259ac0830b4d23364668370936b177c4da4b33851e0b22598c1690cdd2cbe0ae837286730ce41644b2d90f6004c00480110e7d2cae244862c958f17fc2fe87ad00122b1a594c55f0ac62c9e43c80130012004400a4b258fb2158c2ad8ad4958f))) (q (q (ReplayFast.packedGroup 6 0x21d429c807700ea186c30c8caf100232c440b829519660d9416882cf0bc614845348cb503c222d265acaeb057d32ce2ee8c0a99631454416883f00ee01d4206840f058a0a3c19383630c8621fc2fb85e70e621cf439986c91186083e4a382df06e2083c4ed436f82c20dba657c4cd035214542748713195b1afc4ee4beb8812103c2908bea994b029437a41958a7232944dd8801052e0aec0d98194994b14e41828801137706a40ccc515195d065630084cd0a2a0654400829705ea0aec0dd89bb0de906560d488eb09d1064643c83db00ee0f740ca8b1915ae08241038b6f033206446568ca4995f23ac4ed4cad8a7214542f38733128e276c0d4880119570c1415d4bfd88b221b20cac3dd07aa15b45fe819510f1087e20584090e1e139c1cf83c0832b133443d821f043a06540fe85390a2a32ac656880099570a5c6554cad8bce1cf439986bf128e1d1c2738613073e16f415780b3088532ae1608ca9818a329e06686f48adf07542b74bfd90ea102c20687ad08b22ff44364ca1825604bc08180c70de928de2ef8a36832b01dc1ee820b041206440ca821b1941329643a8ca38a3a15ba650c52103c9327e1a48c9d8c9a190a64dc659134532663268c0a992f145c4758c44929309744a44c95850e31144e1c1a9138525262a48c450a262522649c2fd170a254c6214a899872312c03c4a6386e2235c4b44a5b926623124ffc71512122e9457d83a9151126ce531862c934f073c52d49a18bce0a1c4ff46938d26179a29bc1fd001a001c4d383070a6e26cc176805b01fe00344d08a5c929f08ac1128539033e13a2375c6010c410ede1db8507075d14de00685371926253c1218c95029e1baa64ac30702551e2614388ac8a6f07f40068007134e0c1c151805b00aa004c4a989ab09ae1e24304814f06ae0d9c5d68251044614da649c1fd001a001c4d38307054606c452e8ab900b6004c26b8789175a053c03c4c918ac6156c0094c8f836a2a12646c129025a021c0304c8b86760b1a644c8b10e8e26f41574c87817a21424d3c307020a182c1ef89a6990b0d141764c838b6e0fd42d84c81918e276a102c2050f11306e33b8c1a98ff09fc1c14c7d84fe0e2263dc057045d31e631682410c5131de14b82bc8927180c24947898c121e2263ac1fb04492a362978a8c80a705dc029812e98e70a6415e4c718aa231be23d861698db17ac51889d10c2a154423b891c8d3730e4168819d04920d920b7c69b02dd296e15184d50362296a635c42d173610f2634c58d0b612cb62b085591659319e082812c989307fc2ac85830a6d30fe304852f05ed30b6082885c9813265c30e49d5874e2752246c3910919109e006842696c3135c5b04c038c0e180c3028ac28adf102c20785088acf159c1ec856e9757097c5d548fd8bbe23f2557cc0b1811275601489d48ae7101c2b94491880a1242229c453155d1236202848c974f17446244b7f8016300a331c38f0cc518d62ec86349677001c5d349718c9225c2213c00f16fd0e4e1c9842690fb21f459d4ae58bc62b924d9c2a3136509de0068276942315845084a3d851228f23bdc2a50ef530563288c1497c717746164b6185462d825a6c29b16992b5e58c8ad68ec701ac3b14a198bc628625a8c5e3187d2ce628d8be296532ce45a84b198ab62ca2492cb1912492aee2698aba95971f9c5654ac3905a2b0a5efc60917bd1d0e0208742875f01041d74c65860e04bc094805702061c1a631c37106f20ca40b6866e984b21fc0048c2493370c3c4cd4c61805610fa62fc1ff05e9317604983c498b709d42d94c59973e10ea62bc8dd0c2d309643f801300221c1a4cdc99b128630943834c55868a0bd40c8820698a709f46004c5186860a741684c4f8bc628ea4bdc51f0bc207541d6897b0a1609f41358c4e96cf038421a844e92f7075428f897b126d1236246848b16cd25ee2e985c503aa147c4bd4c4f8ba6313248dcc2f123531365368a8700f1312e14e81d106aa0b42624c43b087a00b4052839c988f0b442ea844a988b06a42a48c0e98870e141c3826b17b9310626a81cf0a0d09de0078276987f10d40708454987b0c1c081812c987728c45dd4c3985aa054c1684c378c0e0d6431f4c3582aa2baa511c5490352288c6074c33886230c42ea82be986306cc0dd839a985f00f401f82d4985b07441af82d09843067c15f4c1983ca008c0f545318a62175a13bc29f04ed1be614f86f897df075416a4a3b815a2fba4bdcc1905a207ac0258a6c8f8f0a741a182fd05a60b440e881cd184209c413e80790f8e053451d820691fb0eb455188fd089515ee19a857b0c55037606e897a985723e4614c1b303761c1a486c5131219250e14c8942984b031c612490d8a8a2432613c601052e0c141784c2583760b0a611c84104ba1fa2608c84504ba1fb2388c5450e223042610c2fd17ba0e0a60fc6b50de1307621e843b018a0e5a60dc74b12d1306601d803f03d5305e1a18384982b0d44609c58d0c7d30462a28c0f899a144c2744c0d8a7216e2601c2a114da300c03c4c0b881e103431e4c0980f2263c1c5814b0c81301e2948596980b133428984f6980703741694c01809607b25fbc16d06da0b7c0c482310cd52fbe0a680e695830a7c1cc408d83ca02340f44a4b8bd6292a50cc2a1143125463e58ac0859f25441674beb8cae) (ReplayFast.packedGroup 6 0xffc165882d015e20fc2d58619109a21ec0c8873d1186087c311830b06121f2c3f3825d0ade0de21ffc5190321087e29c840b10e20b2c41685ab015e20fc0c887390d0a1ccc4a3873d0d7e275c3aa85a10b4e09042098539107e18641928191109a21ec2cc877d07fe0f7420683d5081e15a418486210cbe087c32388170bb20cc443a86830332133436f81ad0742139a3aac83f0c320c94426887b03221664206840f04ba1f9c18486210cbe087c32388170b8e2e8c462440b8b5602bc41f81910e721a143988715109a21ec3be83ff0812103425f864b0a3221fc1998335102e102c43a81990aea069460285a1038e097c1b4c6a315e10b2e2d58325015e20fc426887b05960cb41b488168c33213443d85fb0c0221fc196882c8b571cf446180af107e0dcc0ac87ad02d61d522b7c15902ce1d520b6c16d04be0de222ac325065a0da610f887e85bb062416e42cb815e20fc39e86bf11b627740c888c30e621b04193837104be096464e40af8e621b04426887b081a103c0578325059621fc2fd8c9f069e326441688170bb60a3c43688ad0f590b2e05783250e6224240c8807700ea189c165882d06d22b8c43a840b8a3e15ba165c0af0c4e186443682cb10020c9439886c1081610341a1881717221e02165c84d10f601dc03a83dd07aa0c444a182cb06d22f7c14b892f16d60af40dd8c55014e1bd2165c84d10f60c444a1840b081a2d4458d85ab15c102be426887b015e326c39e86bf0f5a0b2c2e1884d0c4221ea165c84d10f60c44400884d10f60bfc18b882d147a1f2a057c84d10f60b2c41682ff07aa2f7c5fc807508aa23fc07280af05e111563d68bfd0816103422642cb85962fe440b873112121b04426887b0322102c206840f051e268c3d688ad059221b40688455146e173443a864715c621fa165cbf90e621b040e08817109a21ec1ee83d50f5a32ec4168bdf05fe2cd443680d705960a1414382ef10022e4c5b74b35966a32ba65dc84d10f60a3c4d182c6995f213443d840b00ea10341ea8bdf05fe0bc42ea82a501ca115259ac40b081a23fc22648d38816103c0ea82d10ba6143a45ac0b5017619c2426cb3510fe213441f840b03c2194c45a861911a52f3639e86bf17992cd60c8869f8a322f22000c0010d3e06ba426cbf9102e06442a2884d0efa0ffc28c893911721cf439987390b7a16ec2f685ef1186251c3a3868509ce32bc30b83ed065e0cc45d5891d166a0de265cc6c911861d1c1708371026218542328baa996f15143098cb58e9632c64808938995f06442a28bf9102e21343be83ff0a3224e4398873d0e661b0446189470e8e0b241b8837317b6185c099825f04b20fb448e4ca9833e2d2a653c545194b144c45c4c9d803221343be83ff06e61e043bf809b026619ae0c3866a990f031c02b812c98b7152c627c4810c2d2f262a2869294d315343094a37881610342078a369347103420783250676327443f487985a2313c1674859990e0ad210fc40d081e17ec2ee864683c321642ed8ca48323268c3d681e110f6103c204819110f229a42d785b304aa196c327883f10fe316c3f3821f102e2f245314ca5881610346524c5b90f229a40c88409081e316a652c8f710b107865348879081e10240c881e10b5d328e2e2819c919b23342f34c8b836e290a63dc3271641302e18282bc97f3087c3d64beb834a22fa5e4c40d081e0c94199887f0c9e190a561cac90a1d29be2a988b894d3148443c49e7837231ea489c1b7058523561478c8a843f102c2068459043d234e43685db179122d6206840f11a516ae01586f483bb2fe4376419190f206440ee8ca310ea09d429c88b50b5623540cc41dd90f206440ee88b491a70d3c32148b584ea103c2048bd4843f21b42f188f683bb21e40c883db16322cb42d5821f1002234c39981b70816103c4968875039e22d4537804903ba0afa10fc87903220f6c58c8b2d0a72087c489881703aa24b443a49138382268c32d864f107e21fc10789e713a1234e3a3853916d622f4416421f8e661d1c0e0887903220f6c58c8b2d0a72087c4e8887e843f1ccc3a3873d0d7e1cc4360884d0efa0ffc1ed83dd081a0f54207864f10e2184c30b8a310b7a17c42f7847b055a0abc56186f1034a06b454f8671102e076e04d82ca832321e40c881db10f6078632a89a283b70f741ea860d0ad9065612d891c832321e4204840f032220fc13f8bd4832321e40f0819106d61f9c29c83dd07aa15b40ca81db043e20020cac07700ea1034207887f132e302c3218cb30bb20d8c0ca8874843f06a40e0819910ea14740ea8a69102e095448941db83b60dac29c851d03be21d40ca8cb1102e0a540e68ca9057d077606286f483b729a412a81dd11a6302c10f840b00ee103c2e98295053214140ed421f90fe0dac0e0807700ea0aec15f8305105a0d94196821f102e073416980a5194d234e0ee82550382172415d8305105a32d440b8327043f0a3c469420f850e0ccc16341e18fce07841ee83d50ad9078643c8ca310ea064429c8195105a2fac41f81e1102e32c440b8327051e133429c86490b5621fc2fb85150bce087c39986d70d9a083a0f0c1e1105a328c43a8539196a329465788009903320435e4c0b8bf619246054ca5852a0af44a182bb05aa00ac6524cb58bc621b430cc4590f5907864168beb1946)) (q (ReplayFast.packedGroup 6 0xb4461c826d00f209442db4d178bc60a5461c8a1904da341c0f2490d8aea243268ac1bb0e312d96010802d16c9344e3d183010f3934460db81b303761c0259acae906e510de0b486828163040c59a8c3d0162016c2e6843718bd32ae14b8caa930315c44c04d0f837606cc00a4ac58c4218045624d0d852a2e4a685c395071e13b2684c55d0c49341e0d981bb0e6d2c7e18e8943163d15ce2a585729a0b08f427b46878ac62b4a0cacbd3032909ee1ab827b0d0d340e37083a09a0303ac4624cff8ab607fc1134cfd8ac6188a62bc8e90aa6315a67dcb7b17a606545dc466b80321e0404d837106e61dfc04082330cd533e62a98ba099ef056c5f64b978aea1c544848b9699eb06c40e781e699e7073c1cc4cf184ba1d4a60dcc1b11d133be2ad830903fe2824113827300bd33b6619843c97db1a0c3378bed10b1289628a8a24880b101c202862e99d706e40f34c7584ca31d24d9c6c1121226cc3c04ce589ae3392674c537060e17542e6842f08620e6c177845503fe0022673c3090c021754217843119c607fc311856312a1338e1778ce305e933961518902859b25ac1d682cc95b30c7c56c4ce3829e043262fc2a50206317c0084429846608dc21482c6931706d44c54ce194b60dca166c0d105992b0e0de82c0859b177c16682c9038216f44e2862b091215c45614cdf806a00dc166468f8b761a3a605c29718153376041816e99b70ccc196880e99b3151445c49498aea252266ac52119a9087e01e803f00de01c44b7821f06c918662de85bb0c3129865308afa99af0c243ec4cd588460f12669c1ef033933462b8862e82bf1cf435f88db02be2772667c28b07df0fbc3314ca1863e3282666cbdf0de907660ec82ca99971c6c2bf4cc98362078c663c26504e601e2248c49115f533160e881e2998706cc0dd874099830dcc1b8808104ae05ba65fc6670d42071a65ec1b303761cb20afc01905120cb42fb87310e7a1b2446182e10596057c1b8477787361dda5a8c96f16a20b3a65dc5f715fd2ff63008bfc94f3002c0818a7900f132ce0b2867296830c7c4a944cf8d921ca417082e3099e0ca45a081f6995f0cdc5bc485990b20ab2650c6210c46157c32f4c798c02187a499cc7907a618a20ecc93313b904e62f081d906aa0b62051c1390145327e0ea829509aa06cc34d4b8f8bfa2e3a0ebc4d503ad327606589a49347003c4d14c9b818a03345884c5598aa19020afc09d02bd32663f883130fa9312600480131891324e3018605002532462118a7297f318145fc4a7f8c0629fa62ac4a900f12dc63038b70989b1814252863c9893004439b4c43865e301612c837097fb0c2430f4bf78fd6156c57a4aa1874a10fa04ac5af012a16c22d1caa10b45075e0eb850a968701e43228a8682bf057c5fb45238a462d0a5fcc4a50c812f7607782ae8b1f14742c4850889a7163c269850e8dd319342fd86e8974f0c5c4264ad181a22b424e7c8e90aa6273a3e3c7c7007e3142560c5d303aa142c60c8ac0974706fc0f34b9186b20a7416c4b7f873e27e25a8c1d100f12cd6094812d028e021c0c1493786160bc20c8c191126d0a0e216828295830a845604af58022002400987409523116c4454a8987ca29b60088013072d29ae328858912a9294e008801300121c9251bc64d1329267e14e899e93c3192c2fd849f085a269449d84090c42130c0528125019d26ae05280ce9347075c48d498f8c0e0a742eb4989807a010422849838c8a190431f84a912f7163403c46e98dd225524b8c6bb08a525be01e803f059d254e4cb86209297162428348e7864a26a2469c2a50e8101d603a8c92919701d454448a980ea25ea43fc07514d521ee03a8c908a6f01d429b468980ea1a2243ac07518850a9e03a82a68f8f01d43e3487180ea2dfa436c0751899213603a894a85af01d416b483f80ea2782416c07517b9205e03a8970900301d457a426d80ea09b2004c0750011004603a801084cf01d4133401380ea004a3f3c07514d9191603a86448f9701d44d547ad80ea263a3bec075152109be03a826e8eab01d447346f580ea26221abc07506ad1b7e03a89528b2b01d42ca407980ea01e235dc0751151186646582ac8b57156c612456f8c0e0a8c529445581920e9c221440f8ee613b2012c1b903ce00940108442881b0c2c3754409887600b421e43ff918e139a1eec00b0006033a1edc46d0bad0f5635d82ac86eb134c3048c4885970cb41b9421f853a0b520c8c4d50ba225ac057c03d174d01d603a83ff0bcd01de184862280eb1cf4461819108121034057883f043e2004165881700ea20b419381e10fce0dd412a80770f962c841b9887102b2130203bc1b7109a21ec18d8077169a2cec4c186f486eb087c400873d118602bc41f82cb102e01d4205882c83c3097420540758596213443d83db00ee01d41ea8bdf052e0c14311862106ea06dc52181e106ce0bbc1788a8f0442029c086811d1941078642681e110f50dd61ea81910b320f742b441e18c960782165c84d10f606442cc83dd07aa0a545c982cb105a2f7c18285690c450b2e0c8883f109a21ec14a8b930fce097439e88c30e62242416d840f059621fc2fd8cb30c960dd2207c82d107e064403b80750c4e2bf41b288750bc2234a205c32706e10dd6438816b0f590b2e426887b12de0dd422a8816843f) (ReplayFast.packedGroup 6 0xa940584a9985422a626d7c32717cd2cee0a28183830601b41398b3a9b5b176c6d44d23894a1d22680c1b70c0e0a5c52189a7193525c6290841f12e102360468d2303c9235e1938a4d11ae2c822c7c1d50b1d23764b288dd11b52eee049817e97631bb42f78bba94b70fa424143f3835228ba10bc37317ce1b544588d00842b1b5445881a681d3234444f80e914b507e65e9854d0c2e184c37783f3042a085c0c481f8834f28bc0d081a691bf17c436186c10d961d1c36988de834f28bc0d38bb091a3234444f4971938225c25f3c37311a323443c04a3b835a2f9a4b7c29d05e225bc51d4dab839e067258cc12d010e04a256bcb1915ae155c3f74da9886612942274031808e06e40184da788d612ba609c0790f96304a3a1c3c70e860f0a4f1c42313c5203e1438289101d369657a85571119368e0a48362894f129c3204a958c9e2a526d0c35905a1236646c861291570a544554d9f852a30ba060c31d052a2c6c0608c29057536762b189749b3715744a84ad98c922b626ccc3ad1141365e4188327103534f619388208a6734e4613424b8a66092c2c94c2787ca004469e4a3b9476309a6cac5fb0c0e20da377c5ef0bda1bba6c9c86b0ef125ee32786410c7e128c4bd46ef923a2eac3774ac383762d2a0a8c46f02a1031e0638ac29b2306dc1604c1f8bba2a7c4e981508ef3214c3c1891c852722bc1318779183d07ce14981f3138d363e0e5819c975b2eb41b34d8d847e18aa6b8c6091ae13336096812900b601546664c5f987a016c62f4d8b8caa2b62663c0150006331c4f34d898a6e1c926c3c5eb0ea21d6c4e889810c55337e27189d0919b146412e88cc8e6b146439a4429900e0eb44014405918a1adc33b86c112121b5c2028cdf06e20dcc0b2815b085222ba6a0cd410c49361628c85e70e7a230c35f8d3117d92c1658286f3160e24ca5c5cb8b0e61070e16382c9038a070c5164d838a2635da6c0c5bf09d935fe2f189029afb0ae468d4d698c020c143114a639ad2298a544c40908760e8c5444d7b802a06d43f74d798ba2135460e4d778aea2e1a6bac41f19aa25f26b9cd730f7a0c1c3ec4d7386060c043dd4d718a5e0bd26b7c28f115935b636089be9ad70c24562452393a229f41f8845f0a45359e14b8d669abb0fc424145438aaa150c3784a6392d206a4531875104ae35744618b2e8ee306a43b84d69866a0cdc4b481a90ea2357446186bf06f22ecc5984b9f899a2e7a6b3c30311dd359606680c50e8111a657982890bd61b4c581846896a7125433c86fa95e7058405c8af288d30a2419685eb0da61b54364890911621d1c1708a5511b627444b2813d08d202d45a94d6381722182514c159145133860b080b919c135860e08aaa9abf03240974d5d92d2096c3a8866f0d7e2eca6a9c1a5035a354a6adc39f1729354e4588747055e27445188bbd051a1d9a674cce91aa5356606180c90e81355e06180149aab23e4066873e9aa714dc6a84c1d881230726a8c43d087610240618396943b0a5c1818a1c9a9f033406280149a9b20245e287d29a9709645984d4981960b0a3b8c5530ee101de30080769a8f00bc1cb4d45816624fa6a1c0c301921cda6a0c55d158d21ee43d86229a7f188431285cd0d222b1a690c0cb063a10f42ea82bc98170334062873696a70fc45a948278376302a38fc039006e13e2352c28f0d821b2448488d5138e18ac11f85271a4215f4352871e9027209c2fb881297df17845f749b782061c924b7c9b70bc60aec15e894312de03840158b108a6b14d40cd84d8984f1804182829705de309c69f82bb057a250c4b7802b014e0f8269fcd0d16de0b3a69ec00900262c42690c28f0bee348446a4cef8b7e139a504ca09004e33ba67bc30b06121eea09bc37306e2020409b419584ae0652465c29d1195268e2f089a2946f17ec51b469b853e1a6a66ec30719ed10062008cdc9a7719546964cef87b233ba53cc30714f1327e2f08c9e930717744c148cb985e232a632c53718c933260068cc893470a7c4d14ac18b922b0269cc31f19f933fe1848cfe99ab012c66a498b8602262a62fc30718bd24de3008936931f17744c74c878632321a5b3c5e316cd04e614e8138989b176c6264b918bba2e424cfc5dd133d29fe2ec8a7e89a7176426941d78bc2075a69bc3111285244e1868912965b157c5964c8f8532323a66bc30519ad34d614682ae9a6700f407180789a63097c692c16506f13476398873d0d82230c35f8b6d06e6231468e8a2e9a47099403c47358bd6179c39a85e70e7a230c69188b89a27344c3cf4cf78a6e34925aac55f17f9243637986a1039110de0ae84368e23230c35f837106e6097c12c8cf686d3144c2ba85450bd62744388890d16aa1d1412f825908021c544848aab0c5600dc0c3833306d134be2fe85ff12a12b9e2b18ae69a5b180418286209a570c7c3124d298a722742693c1bd148504de09b816e966305745984d25825204bc08180570029348e2cd83709a430b7c68fc18d03910e561c7839509cd317e62f860900213476099866a86d30da40e34d1b8a4209b460081d103c93006290826d180201e268cc1cd03c92e1e12e8b869a2f14e44ed4c0b83661cfa495c5211255284e1d48a1287230e441ca84f4843f178414a81d518720b54168821f0caa147468b8aeb18160d94036841f043e)))) (q (q (q (ReplayFast.packedGroup 6 0x67c055851111a11c4e421819388b61e92055c7c90ff202ac0c9818f0166067c48d87130d7e0ad248dc7a508b221045ca839f13622572055c02b0e5a1f243fc80b3033e0ad445887330f4a02ac05285e70a2a25ca19ec545123508ee19e82df047618aa4c4c51d129717644a5497388b221144b5884092af06fc00780ce9237146430cc619117123462f388b30569228e1eb887787c615a23ffc60919c51f961eb83e30ad91f260628cbc8ddf116442046ad8e2a24245558ba515be2bec0e083a9064a122462340b1818602c2353c0c514851a3e0e68cc88cfb177428e89e48cc3301457046358aa6280a2d1c0cb052a17746178cec8adf1a3c45c45558a2a1c9220ec45b0f650fa60658b1a81cf051c073436d831e246a166c5f10bce22e439887330d921d1c16f82e10c2a14942328d5c842317c42f387310e7a32e439941a78be21cc439e87330d92230c3a382df02620dc40d3861283f317c42f388b90e621cf436488c305be04c41b881a784620844457415d82821e02074c9090d8210b416640d581aa01143ed80e90fea116c40d864f103e09742a684591032176c5ae83ad1146179c45c873d0b7a230c35f8bdd06f103a63ed89410c9e36d440f85db085a09745ae8bc50f7e05841bc86d7075a240445185e6808b011446f804501aa21943278db501d1011606a804502ba116c3f5415d8fca1f843b285db0c9e2d743f783ad0fda145c2f3873d0e66230c4a38747086e310c5158545099a1bbc30b83ed09cd011606a836b02ba1984022845b100a148410b8d9707e622c439985e70bb610b430381a70a2a2a442b780af0c69069e2eb82a5054610243a0404582ba10b422d8045178a2ba2022c957086e25ec3c3886f10ae10b41b983791b2e096c303829700ce19f42a981a7152214540cc85e7087a06ac0d1873d01660114516867b01e1069e2ed842d0bae26246bc415d885a176c222864f093e2d7449d88ff02ba069c10b880904ba10a41b885170db1069e216849f127623fc0ae85db16ba0c9c197833106da0fa40b480ef034e24e439e87330d7e1ab43a388c50ed21ffc3fd86830d4e230c0fc43e986f21b5436b88b1120224e41f9880886db0cc4197825d04b6069e0d388b1075a1ccc0cdc8a10bcd057624f842d0bb60aa45e2819b02c205742aa89e91a9a1f243e087c50ec21cf4399873904ba153430388c30e8e1a141b886130c2e0db44bd83e8833710b424f85db16ba066c36b89011b32179a0cdc37306f20c94193825d106a181c14b86470bae0bdc0cd8a5e86db0c941b685a2834f1e3c42f8877034e202206ac0d5083a116c447441d81aa250406a841d10c910de1988b2e883b0354468841d08b61fac402885710de1e1c446825d1b6610dc36a88b107e5107622d8805083a085e10b80ed01de218220ec521085a176c4c483251b2e181c31f86410b0a163425284a900f22bd4025841d07460f1a468c0d511a2116c3f5888d12ae0974503837106f22ffc1928ae90606359c5b88cc291a310b406a845b0fd623444ab8bc51669255e36a86d70e8e24042f38973106217c44ab4973885a176c4c48607052e175c28a8d791115234621685db064a365c30382970c7e19042eb85890b0a233c26c8d6711a125c6050872891a3003c0cd815105ed035606a87f1104225c44058215085a127c54a893b113203444688325064e36544d4497181aa0dac5dd821491cf2c6437a421588b2221a06ac8e701aa237c4b88aa501d325cc22c816902ba0dac3c18885184621ac42988031b6603a421b832f042925c65528be702c211643c289710f992f9e22c87851006107c29089710f9a02e467088c5065e0cc433b86d70e960de45e9825504b630345f340d591ce035446f8db592e62a940b081590aaa2f1c6c980cb0606359c09481b30376040c4af497392e61cf4461837904ba36be22c888492e7116449c888481ab035446fc4590fd11de61478327115903564b980d5154a1556147832711be03b416440d5954a17c41b5828f064e0dcc46f86d30daa22b406a86c90e8e21ac3c282df05c22f4c30a861303e211942aa8779083e25c403d897c92e725cc0ac892692f70cbc12b837092e725ec4b98aa588b220624bdc4590f0a20bc303835d06b61f2c136883f075e33524b9caa5178e181c50e897b1b5e0dcc36b89010bce116428a8973110536be19783311b5d25ee303807b04b60de436b845912021e142f3897b0bb214544414daf97a6154c5f3c6130c2e17bc5f38d9388b21f325f3c4590902364a552c7510e96230c48085e708b21e1420f89710f9a05841bc851504aa29cc44148e786d62a545dd88e70fb61f645528325064e26a430387dc954b127c216893b01a22a945f348e786d62eec24f842d127603446da8aa511ce17c4309854d103e36bc4044aa582b22a92473c36b1776127c216893b01a2176c4c488e70a9a184c2f48aa50d5626a431e82510d75239e40f88351012239c5f34db58ea2230c24f842d12762a940ac814706e6039419280a5144226a25ddc42d178a1aae24f842d12762a9425f8147177510de5038c43113e0de421b833102d21a9c0d386ab03f136ce3a888c30d7e0de407788c487d30fa437748e78c0e239a6d8c3090c41301647c8d108ec70ca46024031860e06e402b8c7500060e9c0188a33025e1d8c03c40b1860e) (ReplayFast.packedGroup 6 0x6d414c8733128e139c26588ab175925fe21d839f0bce1cf439986bf128e236c386883903521fcc03b853909ce16fc1574957885e10241f183d7016602444cb861d0c4215a418d83091682255c24d8a97019d255e44d880d10721464459c5e71166236a048c9970caa1874528855707ca024449f43e587ca004c004801105670e5c1cd843a812302cc4cb86550c42107c2648a510c3a155c4bf855f0a7212fc0a5842f093610ec3cc87f3073e255c41189a3101a06a414382b30d7a231c27684ef099a144444b826d0b6e162c3aa80909347195420f84bf0936265c30e87990c421324528855712fe052c18882b912fa01b46004957932e195420f84bf09361e64264814b0c4235f421789970caa18742af841f097e126c3cc84090c421324528855712fe195420f84c9097e052c4ab8d1a930b24fc4b6843c92ff049421e893f0baa25b62e38c26920b15c442cc5f716791d7e2c48c368d0f156c343475793da2312179c25505e51aee21784088b2b0a644c2452386061f0a19fc60705de092c31f421f884616da0eec32d076904e629b879c81d307742f38733128e1cf435f813901d22cbc19f80b318161e7c46d82af056a1e8c2df819f03521e7403b8a090a72158c2738c4903d30e7c4f540e98a3e03a40eb83ad134507760c8813901d20dac313851103aa07a43cf81dd043e2cfc19f421f8ebe14643da86550b161aec49341e983aa14442f0821f052a148c2ca83ad15d907763cd81910a220dac154851912da1ed40f4841f189225fc048893e827303a42f081dd0a22075409c899d0886141c1d185190f6a160c49f8c48827306440ee851101d2178409c879b1a8631042b880b30f6e28a43cf85eb0ebe14643da858b083e1aec26084890c521d6c3ab86bf0e8e337c15a413981d206440ee81d50a221edc514879f0bc21d7c3d587a70eba044428c896d0f6a07a46248b5d08ba1d443a586bf0e1e2164207819f03521e7413a802503ce012c48280b3019e236c05287a302721ff403c4905933a2414221440f856a0ab405985bf081d216627185410aa221643764b5d83221edc514879f03ba03a40ea851112da044428c87b503d23124217841f0bd61d7c3d587a70eba274429c896909c61e745e082750d6e1afc2d980251212361c2b88629065a12243d1885d134e04220eec7b714521e7c2f587ab0f4e1d742f388b90e7a1ccc35f874714fa0fc45ae879b177a1d1c5e08a31035a06940ee8d5296bb1e9c27887b714520ed419687a3064a1ccc3a3873d0d7e1e7c3af8ce915ba1e72514ca290f36032c2914a2981d20a54514832517e528a62f580e909e21eac3d3875d076a179c2888a290c561d6c3ab88c30e8e0dc41b98bbd14fa09540ad84810a4606540ea81e5018a3442514c7a709e20ed42f3851101d215c459f8b5c8a471d7c67643b58bd61cc439e87331212230c3a38a550c560dc44e8859b0a4503a61da87a106661eac3d3875d01d234743cf433f9a862cba074c7a1076a1cc419980e90f5e1ccc3a382a9067e1edc5b28969050a0a3c3ce87a31a2636444d38c0a867f0ed439e8b5d0ebe06446bc88c30f420ccc14c81b314521e744d387a30bee0cfa514c373119a05643da8655124d22ee2ef842d0bae0a6460e43b58f42179c28888bb0f3e28a43db8939076a2d766058b2f887a28b6221842d08620e944af43b58f6a17ac1998299039e06cc5168a550c5612242b885091882171c0c8841f0982056467c843b0f3a0ed413a8cf4945b13542f583330eb61d5c19f87470f4625a44d3879c9453064419984f112721ed469d86550f46249c2fb86a5145122ee2f387a103220dac31382a911761ebc5ae8a2d12721ed466a841f0caa2cbc4be8d3f124e049421e4b5d850e1edc5ae8b6586661b0448482c9088e29525aec7b7050e2cee35b874519be0ab2516c511145a2cbc59ac5190f692cbe20f8655124e12fc548c14b1b4d28b61b5843d08760ec449c87b50caa25fc69f8927024a024245dc5df075a31aa0c8c6271176064443285df085a243c5cd88f702aa24fc2564a0786661eac3d3875d1a39064628f81d50322219245dc3ad10c911b643285df085a0eb44b588f702aa12b42368c1d1af20a642eb41918bc20642281c4570f5d024620f8b650caa033c493897d1aea003c048808b1176140c5d1496d8a321ed4288811105520e8c2218b6512da033a202c333080907a65f085830b8e142421e84090876033c1da800f03d207ac13a81be940717746d0433f851e1b3c36382c705be0704669413d867e0b8409e862c93cb0bfc63c49b19ace1e6a4b9cbbd06e20dcc0ad8baa92e30a24474495d8dbe2a3248dc307105a07ec64248d182ce0de23e4c43118391d9e2a989690ea21d2c35f870f1b020ab2063c0c700ae321c14b8b3b025d08b639987470e7a1afc39887b106d61eac3d3875d15ba23443ce87a3045a16f44de8c3b08fe21443cd80170a6e02c439b422d8eba1e9c39987470e621cf435f88d10f462b743ce8a310f560ab4157819f035a06943e485e90bde17ac3dc822d117e1d9c637422d81661ccc3a3873d11861eac3d3875d013202dc3cd83070a6e1cdc018805718ce00240ff883d045a08943d0853904aa31bc5dc47c99876184c3e4866891a30a242f889dd11b6293430981ad034a02fc3e4c4e112e102ae3e487f90166)) (q (ReplayFast.packedGroup 6 0x73446485e708b222844418d1b0bc630e2464c73d11862be44198cab119222524b9c459089e220a493c9270f6524ce29c839f09dd249e22c89a5110521562d181b7036606ec39288f908620c8c4cf898f015a14d442a490d924e107c3278d87112d1b3e439885b0f1608e611c859d8be21b1c39e42398be20c9c14786c70ea2185430983f104661b0c36086cb0da60b8416f837308ca149425b8115090508ce2f885e70d8e1d44309861507e20c9c14782c702de1b4c36482e105be119411c818d0a4a24320b7c327051e0b1c16485f10c2618541f8840b06e608cc2ce808101da04cc25b88af02de2ef40ca46c7864e0a3c46186c70d9e102c1b982c705be04c4119808117f6347a179c5f108160bcc30948f185c223c430941f7968a07da470c0571abd14762588807112a111428e88970bd60a1c439885b1182231426d85990d6e19dc36089090e9628c44e88bbd0aa224cc582814302820b2228ec8c511621ccc2f38a951141136e2f58287118a1adc33b88b10e961ccc518861314fa179c2a884db0a3a120a102c8950fa21e3422c8883085a2e5460e83a311c20814419833b12fe22844b985e701a235b4398497f8caa2a4c24c836d12fb17f42ab861c92e717dc21688a10bce1cc439e8909118618b457c8489108a1134227865912e5081614c8bdf060a35a417a8621040a07f432a856891c32694062878d085a30745ca82c511fe0544227844d12e60ec432c8655098221144498159028a0ccc470810b02fe09546088305010e29724b9c4bf076228fa473c45911052326399874712d22dac3f648c1912622845e448b7860e246c09548298c0a180c529453d8c16182452944b98bce1ce434287330e8e153429e88b90c2e169c2f784b914b51d0e23086808e5728ec5d9472786663472355caf106e6352c1b846a9916e185a343c2a50206239a31cc0b51a6914c639987470e6217c414489651462184c1f8848309c2147623087288a2710c46a844ff851217dc39444fd8a3a2b045f940f58bee0b844e380f501ee2afa263c105025a333402b83de81d303a43d94453847600644e382e10c56149c0c4809d0d51026e11d8019067626fc46a89c70c56026c0c38ace8873131c24484a10c5a21fc50f43ff8c0614c431f43dd9886316c1e1833112e50f0e29e8bbd18b624745d58d24876f203c156436d874a0e8c536409181ae358a045c9970122022c1db843d0b8e192c22183a30baa261430e85290c7e18f425186210a5e0e94218899d134a0f0c4fb830506da0d8c038824d0eee06cc0ce436d88860e9421e84310b8e175415f8c2f06da1dda1e1c99d087a171c2188443074a0e8c2ea89850c96187429483dd0a5e110c49f8439074a0e7c21e84310baa26741e143dd8a22228455d8cf30a0d0f0e29c85e70e66251c1e1872b09de139c0cf84cd033a073c40343c38a7213bc273819f035213343808dab0fd90ede0458381934a06d2104c0b90f7106d65248888811708244cb8091036a022c406889b016614642f3873d0d7e236c41c8b830fe601dc2b183b68117192c31080b3011628dc1c083e507fe0d441bd83dd08a50e0651b89e10c9618844bc8999082e28fc21d838102fa10c4067800300422abc1e1867f075d0ffe325862105fe278430e84390a5229fc4aa863f147e0e7c1ff879d0f3e1ed43d187b309a73114464897087ff0ffc25ec45910050ffe29c880f097a2b5c3f682af0a2613341ff86bc897b203c0d488e90d7a231c45084ee81172784325861d0872022c4d144398c9636741dbc55b07c90dbe34387de811708344f0864b0c421874059808b0f3e1ed41b787a1118a0b9645887331271022e10689e10c96188430e836f01160c8409284c90986266425183e5076e29fc17243b78a5214ac31c836316ee0edc26982e588b2200c4428883192a2062045c64b0c3a103404585c90b8e28fc20483a3019e0f9400580a7187e18e427e87ca8117192c20689e10c421874045835d06b60b9421c843b0862033c001802108a601e425e84fd884212fa25ec4bd0e8510e61d1843907ca14ac2eb408b8c961874320863f094614a41f289791332105c0bf806d01162bbc1e384fd07850dbe2ee836f064223044cf8c350c810dbe2ee81250192030c264899908420f94294863f0c8a00344af4209836a02444cb80cb019a03144bf864b0c3a18844fb831b060a0ae415b86ab1412082427f80151052302c38c872d0e4e09741b7872f0bba367c58844ff8c961aac30e8b3f033a13fc1f2852912fa10e42eb85dd15da108459e84bd02fe05243214aed8c9613240ac8aed16cb210422c87a495db2bb45aecdaf0f692bb612e8aed0f461e8419388e092fb192c51f8b770c7e18f40ab81cd06c513fe4bc8999082e25f404583c7078613fc1d74b3f8ba2135c54442098a5e08241f2806d082e25f259ec00d0c96114c4cc81cb07ca135c297819c95db255c6c94a9786f228a665886d694130c6c4d1c8df0f3925fe06280cd036a265c383897f0fe60c6c43d497f8f72032c3eb80c5019a1c1c048889b1a6e212c4abc5190ffb058412e8966836b02cc0488997096210bc21d839f12ae19644928b170c961e6428c897f101a2f1460e87b90fae05840da88390bce1cf44618a1706f20c9c4118d0d04ba1fca0dac51907c60f5c1828d690ffa14e42b48a8f0bce) (ReplayFast.packedGroup 6 0x36e2f88a68808b011440387b310e6216c3c58205112a036c2cc88a1027f24e419e85450e7a1ccc0d681a511721afc4a387470b7617bc2f6863909ce185c1f688be81b7224c1028895083a222c3d980db0bd6066a06dc89302d220cc1a58845040a22540228807083a222c3d9887310b61e2c06d85390aa2154c2a087ed04ea04fc3e8816103ba1adc33b89090dae1d2c1b98379177a08d437984590d62220c1318a9500c62c1444b41dd817215042a88639055e0ad414581ad09c622fc2f3847919121cca09fc78d149214dc18389b713ce1c9461e868700b614f206dc16910660d2c4228205112a011440387b310b61e343c5861311721d443a5851111861afc33d870f0c7211640ee819f035a06940d486670fda1a2c13a81ed0086012406d87d10a6e144c39240db8c7202e40b088c506e603c409f80da83bb0114207880682d3081444a8045100e0a242f889cf02d1066e0ee889682d3081444a81691126066c2f887330e8e28aa0b4c34b108a081444a841d111605a444b87b303bb2a5447341698be2011440382890f6621cc42d878b03ba11a419685e716160b2c1b88735167605a445786c9121208ea102c34b108a0114403841d1116216c3c582050c96195421c889711261cc439e86c91212230c35f851d10660a2446d89dd065a17dc44f84528a3b0d2c422820508721cf4461841d11161954449864b112e1ecc022880710e6216c3c5851d0fda1c9c3e881610e22151c19b8d848e4f01dc2b1855b14a60c24306878d1492131a28ec6010696211410284390e7a230c20e888b0caa224c3258897008a201c3d9887310b61e2c106825d113e1c9c1bc8325103a058414e87d1061624dc3118a8d05de0eee5b78878840b1ecc0228807077610e439e86bf040a20cc20686eb0fa20c2405c8b830fd910e621c85e6840b011440387b3083a222c51e89dd0fa2362c10243bb9126011440388a112721cc439e87330d92242435f894715361fb41dd8d6b10650eee3f68045100e1ecc42d878b0512236c51e89dd0fa22d041dcc32d15dd0d2e460841d11161e341dc8271069620cc17d838d070a05f436f434b808a201c3d9841d111623041dc827107761f4405c834b14790eee0bd8b5a8773011440387b3083a222c3f6851d016602e43e8817b11821ecc20e888b008a1e3422c84430992130c44183a507720eec250887f1289147602288070f6610744458a5b055e0d2e35b88b108b2242439988830bce0d2c40e851d08731ecc22c8883085a1074445878d114225fc21d434b8a221ecc22c8883085a230420e888b0f1a178c532883312e621fc21c87550696074454c86f918321c924b9c7b308b2220c2f1841d1116038c250897288731074445878d07162a9c3f38897084217dc21c4a658f66116444185e311821074445878d0686312c450875514c9296e4608045100e16f41438289103a20cc1a18b4307160e1c13f82ff1126296c44a4b43808a201c1448833050e20743d9841d11161e343aa8c4b0bc6239a52dc5990a9a296a460c41d1116196432d8653112a230444b4b3d8bba17ec1a7864d0c812bbe2fb8452953723a40d4854915352bb62a28cb50c2d2b3e1a1829d05dd2afe18f86228a670c7c299855b0c452aee0dc8c74936f0c1c4db4a9d94761bb2536c2ff0dd5292606480c31b1126de29b812911c226da504c5db0f5a3152352c33b0d4924363988b3b0bcd20a6211806d0a4216dc60389e28d9f0bfc60b43fb905a246c0fd811f04550b8e14482e2840b06a43f640458d9e011444a830510522074375841d11160fec3258897040a1eca42ac84f086230c2022c04514110fee3d98c9d11cd011652488450c1a20a43678297103a0fec39e88c30f6605841b983250666225c3038045060206dc6c886a7151e21521fdc7b314922114367816115761fb41808a49108a1b3c0b08abb0fda06dc3538a43019a1c940fe8a9d112609d422c88830bce1444088841d111629b4192837314ba230c1fd808712192aee3068a49108a20a440e820d19f2035444b4a9d94922114414881d10e6216c3c5859914120f740cd4a098d9e1f441818a0887bb1ccc3a3873d11860f72549c3250591249e32489748d9f20cc20e888b14922114414881d0d9e249c06587b3112a20a440e8205011518462f784770c21247e2fb891e94db10b45368a0f0a7929b63c68a8f183926a61a486070ca626a2524ca09061a1fb418888951492224c2a682f9106617c452dc6130e9624040cd4a498f66116c4458829103a166450482f910660c4444a830d0fda239c50f8a95112d287e2f8833b0d4a1d144b44a0991f2250c39281bb13c303341614999871a0e1c1a6887e905320a444184590f65215606687249053178c4d280cd018a1c9442a882912b521564d280cd018a250c3924829972a0e8c4d280cd018a1c9421685e310aa0a544cc8897069e20a45b481970bad26661cf8855061a1fb4188889505f220cc4d282b901c6033406287250bc60a543c689991a3622824ccc55312d21d143a586c90e1e139c0e686f9099616fc0ce8325153923262a98bda90ab23242ee82950f1a168c4cc8be310aa0aec15f80cd018a1c9421381cd1686280c61c804b0d1e0c8a4ccc8c90c4e1074045888a91932324007878d0f9123264228897052a1e3449380cd01961c943e887b30366))) (q (q (ReplayFast.packedGroup 6 0x1cf435f851710d22a6c3f548698a7222344948733128e145c106856317ee13340f4c1e909cd20f641e8535131d21164488afd0f6220c405c840d0f9d20ce2cb85930f961e26136876e812b1134284809486c7144428a851b0129090e49c888c812b18fc31e85b1012a055c3e582430c8a0d8a335c57510b215ae54589288acb0a8c469452d87060bc407f885a80831cf446187310d821e1c42b886f1036365c020403f807e19aa22ac1d300f10fee35f8970840314dc1fd801501863372010c2a30402363a002c833106a00840024221801e07f429b8ce2800b211c002852d0aca0fdc44c800508aa21a440488470442005444d853908762e542e688850ad627441778acf0e8a0c9440f86c10f121ed22b5c1fd0acd088622a8869101214b40078431108a246c21886910686207c192889b08622264593856b0c160bd411087b510ba22dc24487d3017223145d486b692370bc43058691164d21a615d88f91af608342b34021804220d2422c0150212029c42246bb8a160b62296c6bb0a591ffe22b88848eaf10b428985d68a5b226c3da889908aa35c4297852d159e207c1f185390ffe040c3e988f9101202e43ab47ff88aa005467185370acd115615182a50029008635d8846800b211c01084550d760012029cb0d0dd50016002802f0052159c1388224800b14e42968acf103e22644bf880912be00143ff8a3300a6246a3ffc3e314661ffa22ac021108e1aec4ae82ed10d2009c015896b07ae041c22a856a92d7008442386bb12ba0bb443480c9000a04340a6896b159e170c4c6496b913214e44b5486992e628cc17785cd10d125764bf88090dbe0d0c4ae87d30192014a4bfc007052e353c16081bd0acd257640f895d11351aee3758829161911561338224804300842978601000e001435d83d70ac6081c039824908aa043417885d508111aee29786bb164d0086297802112e70fdc2b240218886226c44c85eb0a5e14e401088b90a220f1c1fa856492d725ac066880892d7207c4afc89b13da02cc462495d913214e414389d10ea21afc157894b81721ed2001c003133124de0018ba69257000c50443fb80060fea42ac00310a922de00188b68d0f000c343491b80062572263c003098d11b6001846c91fb000c48d48178006205a1b6c00306d91f2600187c891cf000c6a348cf8006304a046c00301191f4600187d09183000c6a847b380061eca45dc003180122a60018c1c914f000c68d427b800609ea450c00318651dde00187768dd3000c37448978006260a44ac003193501d600180748e4f000c393468980061a2243ac00310e9224e0018c3090db000c436488b80062aba426c00310990b5e00182d68bcb000c2f2482d800620b22c8c0030b21220e0018b5e9003000c400426d800609b243fc00316210426001810887bf000c1ef42678006099a3bdc0030ef50e5e0018396873b000c1ce43e180060f821cdc00307351f9e00187e68c8b000c32247cb80061f2a3d6c0030f591df6001877c84df000c1374873800627ea37ac0030de90d5e00183568dbf000c36f4079800601e2434c84f0ac9216e001887e908b213c5934833908e20d45ae89a9106520fe22c87b490672234414c45b0f69066e229819a903b00d44ec42b380060aca3afc58d06a2190a278c4f11051091627882448a6b13c429a424b89e2092a022c75f008911b623680448323064402248179176011219fc4f1067d13f627e80448cfb19f40224807931201123f6c94b00891f4668080448b1f163c02247b39af201123cccc4100891e565f780448f232fcc022478d971e01123c5cc9f00891e1656080448edf3244022476b94fe01123b3ca6b0089075e0eb80448eab29ec0224727915201121bac37500891c964da80448d63269c022468b91fa0112286c50d008919fe33f804485af0b5c02245e5907e01122f0caa30089177e59c80448bb32f84022459793ea01122c9cbd70089164640b80448b172d3c022458994ce01122c1ca73008915564e480448a8f25ac02241d383a601120e7c1cf00890eb61d680448a7b162c022451f8b22011228ec5830089135626a804483ab0754022451b8bb20112289c5df0089143e28f80448a17178402245098a360112283c4f10b25141628780448a03142402244fb8a0e011226cc50b008911a6282804488a713c4450444d8b12011221cc4fb008910762808044875f13c4467434b89e21362134c4f1075d022e278859680e3229c022406f89e21792034c28711d206a464040418cd61e0401fc13306e500ee0cc801d09cd003605d8b72801719344fb4003801a000c005803b10d100f61438b62807700fc3ca804100760034001803d0016257c216890f089a25ac2ed8489008a1e642f5834b0bce1cc44848afb12561e4201fc41d069600fc20e8733128e1cf435f873112120034001800b12be022c134807100de01a4020803d085a11344d28b9512d61224059839f008a247c26689cd09ce14e46b488c50ed510760068003001621a201fc03f001a000c01e800b0bce144420e874108ae1e144e48554883b179c1a5c041007624ac28c879084d31dbc1a58269008200f4487434b8bc609a600680030016257a023c04719d5098e0d48766840b181c31f8641040a297c17782ed054a0542102c00f05460544178419b91da25c20b4c26918d1) (ReplayFast.packedGroup 6 0x5dc1a3834505fa14dc02a84a7024e29e4174874103722ae2253c7cf0a6e35621f4c29905361d020f8c31d12a50786226863c808307c44478041100a07843f5831b036e0fa4063c0cb191e2d34063874087d31ec40f8884315d207c44218865085a129c0208805111e07843f58d0d103624e439e88c3063613fc1b98891132e0c946cb85db052e1f44481853505dd078625381f1108616643d8825d03c22ba41bc86d71202090a0f0c20d094e07c4421888f00822014065831d07d2206c49c873d118607844188d671ad206ec6618855020632321bbc259065e0dda27fc62706660dcc36b89010bce145423644a7911a07c442187b1111e010440284a712860a640d98305063a20c43e784ff1122219433c82e5103519e60e685e31872229a27fc88f008220142538943063a0c14432888f0bf62c54007888d0bb618742ae8da51a46129427f44a7808220146b288a1008222a440242e58bee2be436986d70d4a0b5e480892c83e3223c0208805062234dc0ecc8f90e82330c4f04041911e01040ec82e50bfe1fac42181f1094e188c17f88310512146416b44a78fd6210c0f883d70b3221da16bc869127d07d63d684a700f107c62ff888d161a188430e899505fe14e441881a9051225c435b86bd0d821b2448488c713b6164416b8891103617dc19d88d505c2271c07981f103ea347c3a486a309121c742be86308b8b2f2c27744ff93961902172c1d90fd6010444785c51036210c1728b0d081f06a428c88b710562562172c81b050e210c207888d05ca23a2207c81b050e1ec413f86cf112e26543e780b9118a1adc36086c90e2a219422c8521085a2a24207884513ca16c441885710b0a133427a889109fe0eac19d85f7137e1b8c17080d301f219e244bc5fd141e2bd2367c27f0a221b3c2fe8af50aba10642dc46cf8a2a103c1058af48b8b1fac42188650f62178c2e2873d0d7e1b3c3e787c712e220c2367c5e3022202e451e82af10620a1430082ff068627f45438a990219171621687b10b8a2234586827f126e1b3c3e78831147a1adc38a8a890e4e14842fe85570a2a278c2d888970ae2133457283a909e917164948726832f17140cb82d0916f0a1c0d485190a92270c277440f8a12103a434c0b316c5211629c8068881f195c13f85570a3a16c2105c65714a1076644780411086261c44683150f622114310892503b21f3c105840f1035211644780411086261c44685190bce1cf435f85fb0c02224441881d9147a1f3a207c7b112721cc439e87150d7e28f44188601053a0d0c4fe87911ac221e2105c843130e223414387b1017214645b141d9911e01044218987111a082c4228271062a286c57a85ff085e2afc29c851912721ccc4a381d918b10fe626a83f883b3223c020884510860c544c382710416286c57a85ff157e14e4446851912721cf435f8733128e07640d281ad0e622424360842f0f0e215c26584cd081e20c458084eb10360fe446044eb91aa26fc0e480d3161d0fe6285829f0bad076627481d909dd082e4478041108a210c4c38271111a0c543c38857033e06e40d887410a32026421885e70e621cf439988690d82242435f89470f9e28dc6ac889108820e7c49e84eb09de103c2df84d10a7220c400686231602199c2ff86a115ea07241fc805b11aa082c096881b14162532434c0b90e7a1ccc35f8947147a0ac441885bf157a01da422c843130e09c444683150bfa156c55f87cf108a07fc67f8acf033e206c28c895901721ec2422c55b0bfa2afc3e78987111a20c4172895e83b30e7c2df89f901660ac2083c30b0c4501064478041020e07643f581a90acb10e4415893c887314544768b8283b3157c03b81d90f9e157c418892705bb224457987b083b3157c56c831f157e01dc44885ff0bfa20c43d88af50512284428a819f16c603bc0ec41078082142408382dc883b146c04a42dd90ca2e542ef836c820f10bc4328409127e151c28983ad014a2e6c0eb87408083223c02081070f9e0b74194840f911e0c2c30086230d6234e42ad8d59098e2bd216ec2430e7a1afc41888db01660b743f5840f0ab6158c49f8af4881f041c3e782dd0fd60c7c1b58d2b1236197a083c10710620a24446878710ae21bc12185190e7a22cc46186bf0e2202dc05e8d3112ba234c15641078082041c03b83298fd60b764468243043715240d481878e7a1ccc35f8947081d041e0c38601111a1e1c42b886f0486186c39e87330d7e251c16e8a9b0e221fac19285630d622fdc21784090651011e21c851b0bae274c17882ef083a147c083821b008e01e2194c56502120bc216ec5191119061e3008111111a36c43f5825d04861cf446181868317180430e4041911a24a4398873d1212230c35f8869116e062c3e7804102b625741bc883104ba2ff43f5418b881a25d4418884511b5010644689290e7a230c088804117fa1fac12e818786f22ba43d84041911a24a439e88c31a621afc39889090e2a145c418828911b62bf44ee8845003202dc020899705ba177419283290c7e2ad42b88187031613da45bc869111a24a439e86bf06d6197c2fd88b70fd62afc3e7891b061220c44afca3d0f610b7639e88c312ba006469887310d920dc41b9825902260b7455a495d8656056c1b9491b8bf6188a469c329156d22de64b888c90d322344948733128e)) (q (ReplayFast.packedGroup 6 0xe3204dc0e5009a210c04d88050196244a063c0e5009a210c189891302222b3459b409b81ca013442182710082031c36686c90cee1d1446d88bd016603cc04d40c781ca0134421827101f6031c079c37f01e5031e14480410be21ec4072804d10860c4c42b8787013622f43a287510e961afc480863911b6277405d819f034a19c445c89390a2a13744328459111a177c3948a1115ea1174215409b8512010408880e5009a210c138820d10de215c3c385450aa21504446865111222434484809b103613f428a80c68137026c5e7891e81f70a2402085f101ca01344218313022209c443788570166236c46e86770e9622f429c83f113ce04040b78123045e08ac0d881ef0e820b7c17180990a8204ec23280fa82df0394026884306262ac2080c3f1051201042f8811110de215c19282df05c21494232848281e70a2402085f1064a0394189812f00aa04a4079814f11e20b8403c85390d9a092433b8227033e277204dc2890be2259446e83d50e8a1b0436489090135013602687b081db2c6437a8128807f0a1c2f389a116c61cc439e86c1118600fc16440c78486179a058c16f0bcd01361b580e5008221bc42b804d0222031c0d881b703721d0440280b11062060c12185e710ca14542c540c786d6013407280c7100a0444020886f10ae03b418382dc81db0dac02680e501da223413a80c7100a0444020886f10ae284408080b105bb20c40c182430bce21942888515085a0eb40eb88c084871cf42988cac8163039429b80b10e81060e40d8d97042d040607280570192279c112852f15ea23840968c670202060a063c0e50632031a076c04d008221bc42b87870a3204fc40280ed0bcd04fe28c813e84730fb433140ed8e661d1c39e88c301ca010418c8d67150a22ac41883e91036015c179404d80821f3c026880501da1e1c42b886f017214542f38b630e7a16f435f81dd117103b63e7804d100a02e40208ae901ca083443788570f0e03b440d8ce1118a2194198832f0cee10b436b874b0a8e0de41e180d1115e01fc52740ed81ca075407688310d62090c11c81b90e82038422c888084870a7402088570d762e441928891076a179c43285110aa908e60ea80e501a208e4021850f03ce09cc1328d3310c908e63e7804d100a02e40208ae910de215c3c388f501e216f434688b10e8e077430940ed83aa1f3c026880501722ba4072828905ba236c33a8b631162095443285110e660094121858b100e1d02026c36b01ca06dc02680ed0472206c14a850b03aa1ff45b584d50d3508e6026889115d213fa076c0e501da2dac23640ed809a224407281b70f9e0a543fe8b6b10622be4369886512122bf433c888c809b03940db8239009a11b414a85dd0ffa073407686f8809b03940db87cf15d20a5c1808a430c0e02cc6b281fd151e0bd419287cb01e60dcc13986d5044a1a5c026811688db1f3c6cb8a1705af0b5c36b42398082039443788570f0e146c3e8883108da08e440d446d8a3603940db829503aa1e443fe80ed98721914025868e81cb010430680ed100a1ec42c780e510861fac434846d100e223c19181d888db1fac076846d1009223e30685a301a921a63d880e5108603b440282970fd6223c020860d10d2224428d8da101a921a643487eb911e03b440280410c1a039442187b10fd6154c28a8855117222442f880d510620a54501488f80821fac4478897112221562f58854912f223c07688050f62039442180410c1a1fac44b80d5052a154c6108198912f0104072884301da20143d8860d1aca073406a488f90d222443d880e51086010430681d501a921a607688050c4e11b2422c50b18a10396422858f01da2014072889110d221de0d981cf0a122392434c0410bd61fac42ac51514dd201e26a81cf100d03962c780ed100a211414c8865085a10ec2ed842d0ca2003c1d18c93182a175c4958b3f00d612946d488f301c9211607688451009163e07688050b1e21166b28b2e8ffb359415f47718ae214122c7c0ed100a003c661858f0f9e223402080ed100a14643f5854d117217c46b388308d9f14642f388b90e6616ec4a3874709ce13a462d87a9003a340a2c7c88d0fd614643d8858f0ffa210a2c7c0ed100a146402087eb0a9a24bc41885f11171129e450843c881f143c34543478a2a13343b842e98aa606a428a861881db03b440d87eb00820d1c43282e90d7a231c3d8804110de215c3c385530352276c1e983ad1086163c531889085d3178c3d8804110de215c3c382e9111a154c0d48971056a20c405c87cf0f8e210c531819911220eb42c742e985d201021e9c1d504fe29643f384fc865309042bf40ed8fd603b41948041064a154c0d4828711d20d1433b874b0dae1af4463886f10ae1e1c5e986131836315c2f485bb0bde2244276813307da1944378848310860cc4197819519660de21a3c88d05d306a419e40ed80821fac14382e905921dfc07683458aa601a2076c40f03820a1c0208857111a03b444883450cee0abc07587b0868b17ac3a587591b1a0d12076c287008221bc42b87870a36201c2e588e90cee1b5c3a580ed108609fc3288c150bc90d162f58a550c562f4c53e89d108be0fc41e942e98d8622c41f987ea8267146c226863e81db0dc41b9897b17a6020409980ed0ce633045de86f10a86313a093c7cf0dbe) (ReplayFast.packedGroup 6 0x2c2121c169048504fe0b4813e809b05a402641dd82d2077226dc16909b51b1e0b486c68d5705a435543dd82d20f72119c169046516760b4859c897305a425c453b82d214ea166c169059914c60b4853081eb05a407a41f982d207e20d3c169034d0f0e0b483c2842305a4108454382d2150a388c169117d0a4e0b48292838705a40e146f582d21c42379c169166104de0b481368de305a45f6419582d20652376c169115d1b560b48cfa8be705a42f944cf82d2133a0afc16902bd1b460b4874c8d9f05a463146bb82d231b2357c16918751a960b48bc0891f05a4247469b82d21aba051c16901450e4e0b483928d2f05a4578468d82d22472241c169090519960b486648cdb05a4336468382d21bca33cc1690de119ce0b486728cdf05a4341406782d2019a32fc1690dd919760b4866e8cb705a43d4465982b21092239c31115c111ae08880ce87b711ac1ed447188e211cc2eb46558bb6194e1ea844a8c9f05d403c464b883e05f423645df852a06cc0e686f918721f9c42d804b03c516e620386428b57106c1e0458f874a171c218842f07360db428e87988af3106c21183ad0bbe0db41e045739516179a297c2f3086913fe1d6844a89931144049843483b325f4544416982d20762262c311044612c2261c41b0869130620d85b8897f13540e781828963064431044ad80f209bc255c53d0b6d128e2f58a6e847717dc11d413d8bee04f20a4c037197d03ce0a480f2894319443af40e58cae039224fc4b10cb906062588180893b12c432f449b896212b224cc4b109550106260804088db131402044518986010221ac4bf00811096264804082fb05f4020417382e601020bac1750081108e24c804088431094020441f8842010220dc41f0081105e2508040880f128c0204403893a01021f4c49b00810f5624f804085e7106c02042e3882e010216ec64f008105e60bc804084e7196c02042498caa0102116c64b008108a6329804082f705ec02042238cb20102072c6490caa03920fac7271149076628787ab08b221ac28983ad085a26944878409020202940eb86d0832317342fe85ff1511060e28983ad09b105a6266851502d205be38a88e282d3100c20384f4824f2afc69c85aa81d70a8c39640e58e26010422d80e50f6e1ee4075879b0082229421681910f561d743d3892d0e7a281c0af88c30d7e25045f88caf1642234414e85e30c020c9411a890317da14d412d82ef06121e72075c7b90082229407287b70322269414180b3158e10e4650879c81cb1c4c07287b9032208b449640e588b6010206fc45b14961ee2063c5e3014a02a416c8a1308a1001e0078007019d026e0668d26808709cc13280788083026c3e7804110de215c021888d009b15143674043808620c4075819f01ca06dc40289dd0d7a231c0d881b90e82031c02688430ca2026c3e782710a42051c09381690b6216e403c85850832219406f8dad15e9051e4f18d170edd03ae075806b01f701b445d40eb818e0394075804d10861944021883101361f3c3d680fb100a049e07285590ac22bd430286510f5a04cc26685150a721ec451e86bd118e139c1cf8865147e305449540eb818e03ac2ed886481d7148407540fb84e20c341c240eb818e013442186510086039413881690b6216e42c280fb01d6106457a41238d7e28f207dc089011e08a450681e681d718140fa40c7818e201407585991122026c3e78041008620c443788570f0e049c40d828f0be2048c07d890c824f013442180e5024e201407580431062026c3e7804d1086010443788570f0e048c28a83d2824f0834186866082470a242f888b916c6179c2a88541017a02dc39e87330d7e1d1c4ee8bbd17d503ae448809b0f9e010c418888d018e201407587510d7e257a075cbd10081031e072804d10860c340ec830d1599010e026884301ca010c40281b7125d010e026884301ca0bec04d80c700860d0c075818101e7051c0a2896081d7013442180e505f609c41a18385053a1e44541809b0f9e01b404387b1017203ac4488651135a205428380ad183d03ae02080e5009a210c13885150bce1a4c39e85390d7e15e41174043818e206c04d87cf0f6202e4143815916c62194288842d0a2a151c1d680d1028e23d40c0804318b9031e026884301ca0bec04d87cf04e2010442b878701e629d41c487b111220c941a186df0172206c03d80eb018e2232079c04d1086039417d827101e60e0a080c513075a2e6a079c09b0f9e0394026884304e20104306832506920d0c36f88910cba03ae40d828700821ec405c88c516c61afc28884231b0d031e2f588c510c21adc33b89090e9618b43158bbd0c2605042b9409b81ca0134421827102220c4c04d8831018e049c1c140c781ca14dc189882d11fa040c08f8abb0e81026e072804d10860c4c04d887501ca03ac0dc81b10e821ec402688430626026c426881b051e0c9402080f3018e20140cf89dd0d6e1b044568881086a0b2406886bd118e2424138833d111a1484091822b0a7215842ac89db02022bd439284a51121048e072805504461eb42d88905112103ae02080f3018e2014192804d10860394189809b109a206c14787b104e2089c29c88bd0e8a1d4436086bf059203ac46d4101851e17c4349890d0a3203ee28a86a481e7013442180e50626026c1388249105a))))) (q (q (q (ReplayFast.packedGroup 6 0x11e41e8046849f20a41274357885a1952127c24f0eaa1f4c3da885f0f1e114c17485e70fde00c439e87330486207c35f8747106a18e43958a310a6e0d5a127c7550fa61ed442f878f049e1cf439986bf0e8e18e4121872b14622b7441a87ef00621ac440f835786ae14e42a8865f08ba23cc0648d5691e70c1c66e8c5f02e6331a1abc9d10c26226c2de8357055e05e40598cdc8eab1ed442f878f0172093c39e87330d7e1d1c15785bd03ba184a127c5e708b2093c44246a58bce1cf435f86a5035a06943aa439b88620e6a0d0c9dd08ca0684334820f0d9d0c8610683208fff107c03c42518c7a190432287cb04a2368a2aac41f0849083e12d82570cb900c610787ef050e217c3c783c50bce16e441a8555113222ac46282ad007e226c059819f034a06b419280310fa61d563d882088063181c29b830716e2005402b803118ce2c9c0ff822505da03fc0214555841e1e3c42f83c50b7220d42aa88c5007e02cc1998b17134a1ffa2aac6011b621fba1e2cb5d049f10b42888453097e0eb428985470896055405781830bc2093c03c804b078a20a420f420f905222c439985e7107e221435b86c10eaa2db410780d1038215523aac8b10e66179c41f88850d6e1b0444d85db07aa144422983ad1592060c3aa88f18382034452048ed885a24ea2aac51108a61552469c27318f9234619983b4917f106c2d741398f461e6c09c8d428a4722fc17c8522917f2d6441248b78252009c09548af91320c7440448ab8e62242436085eb0666083c31583b509e600fa44bc91113d122460728b54896f088c25b400384fe000c1398384800709cc001488d8aa62232422c1d5108922360d4861890fb14dc460486d90da039408a486d90da155c604486d932e21b4310812510df110c49f836c90db289c3d5c41b0849127628c8a9a836b039424e40df8f2e037c0da81a5035a082428c85150f72116c3d542098bce22e439985bd0b76251c3a38b6309ce185c05b823881bf219c3cb85410aa2082406f47c98e7a1ccc35f87470d491ec62a885410413138c2f387330e8e2ef4389828d016e2d8a06fc33d041219dc458874b0e66179c28a87b901be1eae22c87b0836b06d4104c209056906d60cc833d113619dc3a5861708fe15e40da41158182203206dc34310f227f2007c00f1151030606d80c1169630a40d987c88183036c08a87b9019a031415981cd0f560ae44368543113a03043eb81611a1a1fcc28a896704aa09740f28521113521b608a80db0a862274437836b052a142c3c5886d132e2252436c0db15861c1e3e482b28a87150c0db87f30aa630a40cf87b901b606640ea8a19148d150e06d87b91696033406282b3039a032c3eb829510ce116444485e31872229c026889a896f000c25b4115822a212a1c0c5e30fce29c4436411581b61ee422c8889085a178c2ef843d019a031438340db8702150c08a884b13361eac3eb830d05f21fcc41c87b901b61d2c480845b04e621f206dc0db149a09cc44d4115822a150a440c5530c2d150e44e87b90a86212c1c088230f5621bc18e88390fae0c9c50b86d7120224e422d8b168a870c443d543818a861eac1c0831111390e061c08543018a033438387ab0572266c3eb87b910ce116c22c8889009a226c290841b11ca16740e588ba8f5723e44a18c2913c21c1a2a1c84b022a227469087d70a8620e43d5882281f703ec0bf47ab8f720c9c50b86d712021ee43d5887d9272226a08ac8230a8620e408a87d70196129a08ac5f1064e1ee4433879702c2285c46c82d70229150e50e8b6b0fae1fcc4378543113921be1828c2b1955150e3dc845b0a861b5c48085e708b224e4437454390461ee422d816106f210dc4bd825d04b6150c3a589010bce1164437c5150f61150e3cb867310ce2f4c5de8543189e21f2435c15912cd176628481d50bb121a63418cca803b007400d82b490cb06a45f448618a3228ec379865d10af097c4b3418985121cc439e86c911861afc16f837106e6277446d86390462062437980190cd116ae29085aa8b730c9c01f41358bce1cf4461813506e1091612285b910b51b2e0bc80788d8f1b7c17746c38a721a4a2cec175082e11b2278c28109e1149603d81c280071f9c0be8002896f0e141c3817510b50d9629e844d06c911961958b7887e30d842038640822b0a3c2f883270b3a08cc36386c30d821d4436586d30c2a0b7c170837307e2119429284b7022a120a3d4c4e913b6132c3d4477d8efa16d2426c17502fa01e21eec3dd1271210e21184348cb3106c32c48318666085a40dc22d0c4115be2b785e6902f215450f48158aa60662403c42108d90e2617e817b071107e614785e7064e1cf4461840b06e602040fc44c18a421302402c5db07aa19021abc60706ad079e02581e68ffb28bc35e8677118e1d2c50084ec8fd728ec270828d0e52028415747cf8bd615ae2b58ade81db182c08280ec895b09cc0be817509591ec6444889b0af310b428983ad089614242bc47ab932e116c22c841b1112187421a842d0aae108c54447a9852a142c2eb41e18a3607823c3c48909ff144c21684fe8ebf0c44161474d88f612e61d086e10cbd002e2fd800a87871ecc40b413586f204d42a687330e721d1c34285a1097209041e147418ab62b9a0b4c16917611c4e0b48a9c807f05a401f40b182d2) (q (ReplayFast.packedGroup 6 0x1f7a1bec4e7067213342c042478bda17bc32f41db8522076a122c5a107b2167a091c41b08d90296052870081b72b3c14e882d048e036a087c123021e1f6414a879d048a0e0446f4245824609f4036810f0fb223cc18887f105f21f742f88295048a1e443ce845b08b2227c45187e90fe61fbc21685e30c9d0916091810f0fb20d3c1a187e70fe61f742fb824506220df43f889a3085a178c1f384f10fde193e51589ff0e8909164be810f848a193c08746d18a1216da327c7f302460d0c3ee85f7064a0f9c2b587ef10ca1b421f3c1d50a1e1b62087c12305520dac08787ef07ce1fc40728935126e1e741c580e708b6193c3f1894c87cf043c1f3812306d624d43f7879d0a72116c47ec273098123d621688f48ecf09cc0bd87aa87cf043c1f385110ece1f7445e87510d7e27740cf87ef02460dac49a879d03ca116c0e888a28ecf1fbc091836b126a1e7422d845911461fa42f18c4a8da3048c482800287cf091434987f2821f09143f9812312721cc439e87330e72242435f87470d0a043c3f885190a8a22f43ee88450bd6048c1b587650f9e15d457d81430b42167c11a83d9810a1b421c4c2230c41043e12287f30f3a043c2f188de821f048c3ce85190bce1cc438a83d90b321be41c485d505420a7438087dd147a1eec18b80c90c4628cc42780290ad204bc09683e302e2043a1ecc5cf0b8614642f387310e2a0e263c88d6105a10916091834f07ce1fbc12283d90b9e17ec1c48c0287b3048c3ce834f08b2116c3f4822910090e263f885f1194e1e42122c3890b9e0f641f38123069e24145f187910452091444f438987ce24143f78123045225542b8834f0fc214642f3873d0e661ce435f87470d0a1d9c3f88545117a16843ee8255071201343dd4767824608a451b86210f760bfc3ee8a3d0f390f9e4c2812311fa2b2c09183e70ece172c33e48fd8ca2180c4f943e7899a145447e87f107ce26343038988931b048c2ee8c15120a194442687aa93131f742f882890fc21d942f38b6311721cc439e87330a821ca435f8747014227744b284610e2526162ee8123069e1944302864113120fa247ec1230ca216642fd8b3d11fa26144c4c4a50ca9261656b861c91fb17ec47e861c9307133427b8bf5047a0dc2450c1c1155207522bfc78d0afd160e16e85828f1b090411b837082471e7409188a10552116c22c87e9085a178c3c68423185a1f8c227478d93061e7422c87e90bc610b4091829d0fbe228416287e10eca26143f7813f0a3224e43f887310e7a240c3c68ce50e2a102459784cb0e02230406387bb064a1bd24c2c4590fd2116c3f087650af226141cf86e3899a145422c85e7127a1cc439e81ad034a1c5435f86390cce1b8c35083ab12ff13d44bf84f8930b11645ca87e893071e7422c87e9085a2a224bfc23f038d0fbe31c814905162aca121c2ad17d22ebc145828d003a0fba091c79d0486048a47ec3e915ad090e45087dd051211643f4842d032210f447e80b30a2a2d8a091c8a10fe2116c3ee87e10eca04fc3f781230bce145422c85790fd1048e39e8123048525f647987d892e7173448ec42d0862171c14a8893057e09dc44a48a18fbe1f6448e88a092d717342fe85ff06da11024b0ca2d1151257e30e893f15ad247648e895d969606cc59749598a1e12fa48ec0c5019a0acc3ce88f31626058418287dd0322247428585dd0a2a1fcc4a0c32d02bd24760e6829504ee0b441e18325123714540af48a18f3a1f6414a87e10fe223cc4508d73094e033406282b90566073422c87e90bc6013461c891a91431f64479832301962d2c45081b3118123ce4a188f31635246e45387ee92230b74099490588b61e7247ec3f908121c043ce858b11bd23d61d6854711ee055424d48f391f2033438040f5851214645b1805181721e72027c051009e0a3c07a489f8452227a451c273113f21341c548658fce0df427840e78baa171c218842d01ce0b4a41fc383070a127c426464f844620fc327838a907f05f4111838a8fc710244d5843c8eab0a7417d8c5110f21f8a0a6c14d08e91b661a687e710b6295a2f9cb130fa91696221839f12790fae20d804082bf1b641b941518c0e0d6414e82ef05e205441f5413785120cb42fb87310e7a1b2448488c302be18b411d813682271cf435f88c30e621b2416585a50226236a2d2c5f7065a2c8a248c26519890fae12587548107179c39c86850e7a230c39889090aea227c12e8335066e16944b385a107d6020c29f85f30921006e0d48439127a006c2f38733128e1cf435f81a9087223a443289db013e333a3aac5dd0c8e2a7c3018a0c8cab115c3f441f38512288a07ac1f301e90f160168882849f137c3e0405385fe014a0cdc7b50caa207c1e28031049e226422c8885032210b40cd840907f2162c00a4655878a0c9c10b87b4878b093c44c8829106a180432a87d3078a187458b8755066633843da4755906a195401882a9103e20fc442842d087a102405980cf0872162a1e2c3c50061195612788990c0200c41858623078b14e40d48187078a179a1dcc20d114500c61e285e70e66251c018881f0fde093c44c8191077220d41848077053a33f429c8ad70ab6261421780b308762d8c1cf8cee87731cf435f873112121b2412788991052217c3c7828913ba236c059893f14422b5c30e83b9162d) (ReplayFast.packedGroup 6 0x9d429084830b66117c5a345278a2a149a25fc4f5097e203227ac4591006116c2ed83d511ee10a427a854b885a0f543f1893a89eb176c1ea88f70752202c3fd87690a2a13342f387310e661c543a384f50ae214b42a587f70be2084451587f51012191416e86428a97181c3e586468a5b05e420f80408947215425185278af2146440444bf901617ac22c880308b61fec0b0804d1012106c2bc85210a2a22e42f3896702be14e42a085510e621ccc12a833712121d1c2d98bbd0ae21a0c583862884f309e400542fb85f6002a25ac47f171112c623f81671229123e25a811a883b250c20e448d862a002a163c2c70faa17c4515848b8e9611ce48089e8858f0dac4f4873d0d7e0b1c223cb1d062a1ef44b8800a883b23e468a89e10e310b1e4f4873112120b1c3eb864d12c50b1e20e87bf13e21f3419d828f15c621642b889e90e621b0416381c10a1910761b5841d0f7a34dc2398b1d11f2345220ec79b13d21cf435f897100160c5422d84b6881b28f426f43d98c022b3c42284b70a6a0f62202c0b917050f6614e88a5085a35fa1c9c2fb062a20da16bc2d70c39043e3cf810f0f350e062458b8c83e31ed43db87b90f3e1e6c32481f0847b090468241c7847a071a04ac5930a361134284809510b616c21b3c1730d95061e28c85490352061c2f342d78bfa17fc1f242838aea0eac37386e5050626e42d08085082619cc1a0848e850714fc2a7848d171a197a06dc0db06860a74296418b835213ba087c0cb088228cc218889311dd03d64d988e28043145c48486c10aea15ac2de8b9705922b44317400f87aa201432587ac80171e7446f800f0fde241420d800b0fbe09cc2168579004216743f9826f0a2a1eac5ca8435109a0e8c2118acb03b2161c3f886c30b69003e3ce845b001e1f6400587df01ea13143f840f58a3203d45e487f281eb1e7400587df01ea116c11440f5920a002c3ef80f50f5a192c1ea89a281eb03d42e686050c062a2207ac9a3120a2012052c3a5019a10fa028c84d08a2109420387fe801f02943f8800f0fe6002c3ef80510a2a14642c887ee80a3002c3ef800f0fe602943f88a370f76043c02887da814b003c3f9810f0fb6029401e80b301ea1dcc08340f58fde1e7422d8459021a1fa2052c9050315003e14187f101ea1444313800b0fbe145428c87ef001e115c3f4842d05ae12fc49f8409014a151a007c657001d0b5e28988f481eb179c39e86bf05061fc408787db00161f7c46280b312d626943f48457044626544af84b10f760bfc07a87dc850717ac08787db050e1f843b2890d12120a0c3f4842d059a144428a8547097e02bc20742cd921a17ac2f386930e7a1ccc2a085510d7e1d1c1568a7d0fd613843a1865e850717ac08787db050e1d9422b818b0bce1a4c39e87330a82154435f82ad035a069427083930d01062e00587df0a22146428a87ef04e6003e20d84ad0f55002e08787db0fc21d9400787f100161fcc19985eb03160a1c01f890d0a2a1b0448482830f02295422387e8850710b428989b28017241400589a2820f24e42a285190e6622e44a38bb48017041c00587dd0c0e10b42ed83d5021a112c32387ef07520eb42b889390a3213345c54107820e002c3ee87cb120a05e420f84250c6e01020c5c10700160e043ee410d88360082083c90513461d9408787db001e1fc43f087bb07ba1fbc20d85790a2a179c39e88c300421fcc199864e80430b741ea8434801f062c00787ef120a0922007c599020e003c2b482831345003e083818b021e1f6c49c873d00161f743f08765001e1f640fb87bb0042175415188c080431d943f0810f0fb624e439e800b0fba062c083800f0fb207dc3dd82870a56186c39989470d7e1cc43608519151a35c4192814f0042240c21687e9115a1e72010c18b00161f74087836b0b8e18cc1b3870d1182067c010400f87c6186c14b8a8d1ae2053c166800f021a34446b342cd8862224c477810c820f002c3ee87650fc2043c3ed89390e7a180408387bb03ee35a43ec423b927207dc39e418b8316002c3ee840d0f76180408787db0fc21d9449c873d03ee335c31041f78d7e230c37a8d3118860cc4378418b80161f7420687bb0c02043c3ed81f70fe6062c56b862119ae3514202418b8016062c3ee41f78c4e07dc604405180a200f20fbc00b0fba1fbc300853915ae10bc419818d925a14542668733176e10ea005c00b0dae240449c82cd0eca1f8408787db001608cc3f88327051e1b4c36082c712121b241b587ef031a1fcc2fd8649089a078416b8ad707d2313432a418d851e216411d89c70a4e06340fb42d78bf6192420e42cd85ae002a119c6d30d821b5c48082d7046508462f88327051e07e445c854b0421002e3f0810f0fb6002c3f883d90fb20c9c147879d01aa116c50b87f30f760b3439a80cb0a2214543f784430b1e10f21ecc10f0fb60c9c10b879c8017043c3ed832700160dcc0b5879c8017064400587ef0492043c3ed83270cb20dca005c3d90fe617dc08787db064e15ac36c87d907861fa449c87310d82002c3ce46d9821e1f6c3f087650e010f661ec822d0bf6043c3ed87e10eca188436c87d90e0314642dc46d9821e1f6c1938b130c9f285c3ce43d9845a1fbc1ec8ad70b030fa426143d9845a25d21c0ca1d0fb1002e08787db01ae1de44df87f30016))) (q (q (ReplayFast.packedGroup 6 0x343400581f10f3609440b382b903c21ed412e8967114a145c0418c0a83c319240f081a684a32c6c119c943181507c618e8b1f163507861b088a6834f0a543c882d317c617ec009863f0c8205540d3858503c22bac24c82bf075e0f6a0f0c5fb0c7e004c14a8be30f220b4c3208155034e161437c84490696175a0d3c5fb0c8218fc28383e307fe10b424c401383c2069c13487a103e21ee400987b50466002c12883110f4a0c143d182df04f509a60f081a704a20c443d283050f460c9c13442df84ba17743d082cb9452102a13dc1e1034e0a5411981f1132e004c30e891d0bae14ac2b48979109e2e542138c0a84d3004c3da8233001607840d38251062223343d2425183c207c44a9423383c207c44cb81a706361882118c7e7070907c600d87a503c2069c1888d3713ee173c60582bc83c308b411187b903af006c3d241a78f3e069c00987b503ae279431287a3062a078400541d7834e075c17f83150f46002c00987b503c324e41fd873c83af004c3da86210dd62b1c3d185190bce158c39e83fb0015069e0d387a50036265c00987b50c3a156c0c3800a834f1e9400d89970c3a18843d2801b132e1ee400987b5034e0fa4624856307ea002c212851904ba21aa0d3c7a500361ee4228843509920fd462482510b8e11d40a2812102fd04c620d85090959004e12481310f72006c3d281370f3e261c00581a9034e0bfc3d189710d6e1af448488c700361e9413f85f70836148447e85b70a7215c44ed84ad07a611b400987a0834f0924312855d158e188209bc9f706223502098c5fb0492188412481370aba155c62483e9086a15742ab8c4907d217ec1248599084216a431e86430bba1eb43d081310f4904de12489748263006c3dc87b5058a15742ab8c49026210bc09b873d125a2294080893e826f006c3dc87b50262157c005860d11861afc1f9879f03e20c1463d87a28263155c2ae8c490c921602058c28f064e17c41198373081602040d380b105be04c411886ec81631b3436486c50e8a02c2089ca77001503a616e83d503c1031e28485e0810714441d681d680bf1cc448485eb0af60cd41da402d822604da00dc0e901061ed402f80c70f3e039400d87ab0a2a05642f3873d11860b2c3d1860111221bac005802d1375006e02f80830f6a031c3cf80e501d207e400d8b2f0c3a02cc2af8439001507e65078ac680372294216805f01061ed4063879f01ca03a43ae843d0c42001c18f85150036002a063c0830f6a03a40fc839f018d07e602f80e903f2229464e879b02ce133428a85e70e66251c27385391ad225043d141f980be020c3da80e9049234b43d1832d0a2a1eac0ac815e80bf017c3db40c7972a031a02fc0830f6a03a43ae87a70a2a0da429c8553001609d402f87a10bce07e445587a31a261e7c14b898b1816364202fc0830f6a0da42a9800b04ea14e407485150eba1e9c2b98269018e148466a839f074a0e8c29f879f0776153c166893d00be1734144819f04f61e8a2b9c0830f6a0da42a9800b04ea154407485150eba1e9c21685210a7e1e7c2f382cd0e7a0a3414586bf0a9e0074331454f8eba1e9c0748515059a0a243d18553001624f43d8887d0f3514fe0db8b4b03ca073460543bb8aa6002c29c85150eba1e9c166893d0512067c3d887a3045e0c1c3cd436981d2145434940c784d222942d54083810603a428b80c70f460cb42b98ae2818f03a4063830506121e7c4a4800a818f0da407480c70f42133430085170776097400588eb03d10eee30086230a720a7426685170aea16844858723064a251c17782f1151a07a41dd436981d2145c2f387390d0a1ccc4a385eb0f6e17dc3d185bb0bd215d45c3800b061207a63118cfd0a72156c0f483e4818f0ccc2b540838f6e0da4074402d8a72187412487b501d200b43cd8abf0616002c67887a2805b03a428b802d00160c6c184879f0f46044c2f3402d822203a428b875d0f4e14fc2a7825d0ea61e8c182879f0106179c3d787310e7a26945ca842d0e2a242446186bf0166001c016859113de0abc15983250f4216fc06345918a2e15d43ae87a70c5618bc2fa866d0dfe020c0af815b0929153622b87cc85770aec05582bc846f169c11b859e8147092430e401389120cec318401188ee19dc3a586b70d921b0414385eb0676259445e89bf08f6028a004c013001200441cc44d589aa0e7226cc8f109b1149e2a685a0832b0dcc1bc8331032910a6007879e80430a3c19d89c6801f116c22c8803001e149c27a880d0b22088c12487f91012179c39887150042112c1d48ba5085100862f185130fea0ccc010459188b61164401800f0a4e2e541cf81910c3a14e42c8844b0a26133447584e68b3b106c42181d88b23064430e8539100613d44068527172a0e7c21683a908520ec4266843509ce108c38581d90e2a2e94404444b972a26940c8842d0896243c5cd84230fc60f145448921118113d65ca85db07aa08b447b84bf876210d2007c4591006116c25187f9097e2034114800f0c0618145078ad4897f202c25187f908b2200c22d8527097e13d440482730836167413786930a7223f227ac5eb194d12fe22d84591006149c40585eb0af2336440444a3901613d4406845b08b2200c25f85270bce1ccc3a38731121217ac3fd84a300161a4c29c85410aa2151440486150836) (ReplayFast.packedGroup 6 0x54028884708b6014a028c0150336202418280da802b20a4028881f00ba01842ea829f05422a8400a406180ea014440f87b5000a1f4c048880901720182048c4a700bb014440f805d0baa0f1421d405d816601d4028881f00ba353c4048061829e22cc41a405d80ea1ed400280070bbe178c6d7405180ea20d40488809047e036c44c830d0016065c2b38061019a353c15b82b9102e226c002805100da09ac0e5820300ba078c0f283bf077a10d41fe83e9164d01860488060832f01d4048880901b60c340058835047e226411488171135024600287d312961ed415480911136001422c854b1109024641a828f000a1f4c15786b712121b0419d88d5137e02440688885085a151c5b184f310b1053e22983e70f2101d641488470336202403a80db928623e46a7826080eb211c0cd8809000a1f4c41a885f0f1e1ed40b08075041a0c6c0db88990162207c14a8b4b019a03146a781cd01b6067410c81e50a22053c192832d0df2177444d414f82c2057a06dc19b10120a540cb84d5064a036a03ac847000a20d41918075103e053c44d845909ea22120a7c00505ca1f4a03ac0050646211c0cd880900ea0a5444d8b170bf617744ba891d0bae14ac2b4884f07ee353c5ca827680eb211c00287d302c2066c40488350c4e0cb403a8d4f0f16036e229815e80eb066c030c4a7101100163da8005108e066c1418808800b0014404830f048100160028899062e20a40bd822310ea2e141c6827110b6053c0ab812b116e11b41718060800b1ed422d800500ea20d4100836b113605ec16f800b126a2d6a002c7b5000a02cc13d40058402183424f817b113617ac1b580db001624d4189838311c20c94002883511b60b3c35b87e712122cac29640db8402183424f889b059e036c41a82df8512306a06dc2fd01b50b3e100889b0222217c26d881e81b7036c2e187c684030804423819b10120b3c4578240840308043da845b04520b7c6d742018f6a0804404819b0655080610088990f6a0b3c195c84708b605ea167c7b510be1e3c4478a1d0b46083441a80b1103d08061678627108e2c24416831706a221d2002c36b05fa0b6c0028200862b02cc4d242df87aa1142167c19b10121ed4141c0cb04f726946d742699012066c423424184823522130cd0f0585094649782f9048323e4687423f9a6e0c4447c8d4f1a1e1d7a112cb6b0015080e26b81cb040606720fdc1fb0015071611f82410efd05760a1815c82d308940d685150bce1ccc3a38947099a28c40b4861709ce18441ca874c82d314542f387330e8e116c1128a31035a069414387310d82281439e86bf0e2a115c2a285510f4e02fc166816903b61b943f581c5075617bc4348a24844b0a1c28a85e70e621b0450281f58e66251c39e86bf048507ce28a87c90bcd07c6112800a81af1e6c06b87cc83d70e7c1b684e70b0e2a020f3c42d0b3906fe0df884109ea212a0dfc99701b9069e2ee8044834301142f188a4826f13342ba87310e721c544848685174a15dc1c083ab05061b9c37286b50a76167c2d0841504c103d60fc81370016037432b80f50f6906360a3879e826f004c02287a10a0610b407a87b50cae063409b879e831b0cec14785f711d226cc35b40f5802601143d08503085a0cec2fb851901ea051e1888d3711f2302c683875e81eb03d43cf40e78d82242446a862b03821dc206ec3150c41020e18d800a808b01143d280470f46004c04187b90bee051c3f386f903ea03740e081d110e21cdc02483a5031a1ed413f86570a420e2c0f680e718c1063655588a50e2e10b4699875914c103763f386f916d20b44167879f0baa0a8439b8049074a06343da88a501ba10fc699800b005612420c6c27f0a4230620a3c0450f4a09f4025814703aa143c0f54147808a1e9404181470f6a012c13e80470f461ee42fb8013114a1ab40fc870b0e42063429c854900160c54311418d8aea14644ed859f033e12cc0f18629120e22820a3c65709e20f4a041c0450f4a1ba4188879f062a002c1a780470f46004c04187b501bb1be44528727085a2a640f9873701662a82041c34f0df21ba418a83110c9a17ec13f8c150a422ab44458c5301ce06fc015843c808f0bfc1ec404580361ee42fd80830f3e03743d18359053a01143da89390a321cf439986bf128e2a6c005830905e22a0c547807719fa312421789d30212011c238404580361ee406e87a30bf6192400d87b906b218fc2b88641008a24b428a84cd0e621ccc38a894709ee07045c8815504da233c2908147033e079a0b6c16d08ca1b3c12c865c81bb020c3cf801b0f7217ec0d0879b01ba179c050873d053e1afc4ee81a70f6a061c0058abf0a6614e4217818d07f102863cd8d430512006c3dc85fb00261d743d385e716c61cc439e873311861afc4a3846513ba00640d387b502da25c40058d39157e14e42ad8c49034a27e405f839f0142027427385bb099d069e3dc8ad90352002a0d0c0830f3e0a2400d87b900261d743d3816701ba179c4b3815f16c61cf411a832b017a02dc46186bf0342002c0d387b50abe249a0d3c75d0f4e097c37840dd966a006c3dc85fb0c9214542cb85930f121912041c29500361ee40098d0d17c6002c0f8879b02ce020c15f8d0701ba01e40f087b50c9209b40d3832512361dba0f0c25d152d020e009801b0f72)) (q (ReplayFast.packedGroup 6 0x27a439e86bf0f8a1d8405085d3050a042c3ea82af026600643df82cd06ca1f5c33e87d2821702842ea85cf05961f0c06b87bd13d21cf435f88c30f8a1d8424587bf053a0a843e08719005a1f5c04a87d3021605b451d81638c721e6a085c22d087618740b183a704d6042c4a883e90e91122e06b87bd0142175416587c30f8a1d842dc87c1054a102438c4301837a1baa050c0a10f7e12b43e180d70f7a1f143b0813309160c02099c0d70f7a1f0c4f4873d0d7e231400c87330e8e1cc436087c50ec2234401f87d7064a0cbc0d283650fa604cc26384908143067c0ea80a1099d13560ea819f099f1f4c28480db03c9028616587c301ae1ef40d684ad13d21cf435f88c30f8a1d841b287d509161f04050863916161d8c43044c78d4628ec0e481da89171f541c089e90e66251c48184cb00ee14e462c436593d21ccc3a387c50a8a28ac51881070c2e17bc1f684b8859725641f8402d805a06262fb832d0311054e0e58076829f11941fd80c5818a033415940d78f861f1420e80d7060a1f540a987bf13d223443eb814f0f35054e06b82cb0fa6142c0ea8a591195035e3e182cb0fa614243e080d70f7e142c14a879103aa1e540a983650f6613ea06bc327051e27a439886c10592034406b8473885a151a165c41d0596151423981b90f82122c45e4473859614643e187c50ec204d612e813485971f0c20e87d50be60c1412e87c105961efc14a8791064a11cc36b837089670d243038229109a1904259829e840b0d2411482048967101c133413385ba1134099876b0c8618144a8840703c60bcc22444ad8a260fc64f887cc812b03940e5809486530cc4346430d81b61302180c5b90f81058e2ee83f08283148c20e40df8396020c30f85cf0601027e0a0889d013e150c40680ef01bd050604f886d0fae058c0b089250cb104560a08496813f027c08a4027804e033a0f5c50b0bb1027e22d84591112027c0f3889d03d6037e22d8459111215e428a88670b32037c2f3803d16c61f5c39e87330ece1afc3a3884b056a28c419441eb88b611644448579099a145404f841b016602e43eb876710961eac21a84430bce259c1b384230e6609544a381ea813f1164444845b0af2219c2cc80e504e6227442584ad016602e43eb851505d2027c2218a210bce0e942988839061a018418f8687072d12b622d82731096039444e8459111215e443387970b32145404f85e7007a2d8c39986e30b7a1d1c272861289231abc638824687df14542f38733128e1334273861711720fb412340818a2a179c39e88c3099a0202194c1a5035a133428a85e70e621c5438f873d11860a3442886670d661c7435081c701030dc40af8bf501022f920e3c329038e13da04fc5150bce1ccc3a38a31099a1cc438a871f0e7a1afc46189a1127a0ad4156838f003a0a2c04f88510d4a1c7405f857f13060fbc27b44798a160a5448e83f90f52225465444218372005441243c5885e0f120cbc0cd032e28e21dec5cd0372026c110839a837f0ef41608197073503b60768420801706fc00540dd81ba002a0f4c1e900150e4e1c9800a88e31d5400544659916002a229c741001511263be800a884b33f4005442198be002a20ac8910015102e6d8800a8137026c00542218442002a093c12700150ffe55f800a8087010c00543fb8d62002a1bac37500150fde470800a841b286c0054205841a08121fac20d0fc90f9e263800a87b31a3c00543c590f6002a06ac20d01a90efe353800a877b165400543bb9b22002a1dacc7500150236046800a80ef01dc00543af9a72002a1c0cce700150da6686800a8657332400543239682002a18fc53700150c6e489800a804b00940054319965a002a189c94f00150c36632800a86132a3c0054307973a002a180cb9300150b96400800a84cf099c00542df930e002a167c9d500150ade52e800a853f29d400542839506002a13dca43001509de4bb800a84eb26bc0054271841a251202ac0550015086610c800a84cb099400541ff83fe002a135c55b00150986106856c843b0874005405780ae002a0fec1fd0015094618f800a848309c40054207841a081a115c22b0015016e02d800a80b30164005423f8ac6002a113c227001508be117800a8403083419141f38ab2002a0f1c5610015072e2af800a837b0c2400541b98602002a0dbc1b9001506c60d8800a832f06f400540db84ea002a057c1b7001501d6189800a80c30c1c00540518632002a00ac30d001500163da801500c201444238845103e00143e98075101202e401e88c508b2144435b88850d820eb44ac8513085a151c05784d880eb014403a884680a3014444c87b500c2005400287d3033605844048297032e207c3c880db16d60c9444d800b0bd6154c46c41978f6a066c4048051113200143e98061002a0b140a7889b0666285c3698459121222143c38a54829f146c3e880d480a301443da40db86b21e42030c0610f69024635485e680c300143e9885f0f1e014444c84530122202405c8061059a1a4c2f381f3051a15442a087330e2611e46444061802a0244404819b108e116c44d860704520d240304091899a114c0288899002a00143e9885f0bce1ccc4a3874701b60c0400588150aa606ac273865b0c2e0fb4681407584a20052030c8051b5d01764c5800a80a70c9429286de80a3) (ReplayFast.packedGroup 6 0x1ec139817d100d01ee01087c100321b7c03d89e90e621b041a187bf00d61f5c0a0810b010205743b085eb12120c9431581c50e661d1c3e286ba82a7050408589e90e661d1c39e86bf15ba10743de414180421f0403587d713d21ccc3a3801905fe0bec4b487d4804327a439e86bf00320dac01087d5088e042e00c87d50cae188400c87d50cae342469740218ec21f144f4873d0d7e1ccc3a3806b0fae01cc3de8969015e1d843e289e90e7a1afc399874700d61f5c03987bd0bee1cc436480190c2625a429c827916520c1c11387bf03de0082039c28913ba22f427182cc80d7042c2a685db003219440a08163092605b44a8815300e601ac507892a82db176c5fc416393d21cc43608019064a0d241a787c116661efa0a0c5db085a034422780190ca2176c068814109261294254895102a714841b6841913820f1c02580788283006413f86510f5a23b431d81238a42087a085c79b02160f546c9410b80321944250884d0245028e114829e810327a4398890900320c941a48a550fad016611482050c0e19fc259403d858e050200cc7c3007a1f5c00c89e90e661d1c4b487d513be016428a87390d0a35dc3e9824901461cf435f87311212020431689c50bd217dc31087c1060a23a43de408180b200f43eb89df010205643e1801913d21ccc3a389690faa145439c86851aee1f4c124848908a1028e4ef87c3007a1f5c00c89e90e661d1c4b487d500b20cb43e0860102161ef44a489bb0fa614e4051410b8f8600f43eb801913d21ccc3a389690faa0cb43e0860106661efc192830512dd02063e188970f8600f43eb801913d21ccc3a389690faa277c4a3873d0d7e016428a876104ba057c3e9832d04921f0469687bd0352090a01ec9df007a006402c84cd0a2a1f0c4f487310e661b044a3874711021f542fd881b09ea02043e689bb09d21ef40cf830502161f043df87790f3500f601e80810032016426685150f8a27a439989470e8e139c01d83ed074212e437086f717a61212085c2950bba0afc06bc4270189020600c854902161f4a01ec03d0e6227a201ec03d0fa6035c3ea85fb00b200642a489bb0f7a1184231845d099a1ca41428081085a176c2eb8b3f1151035e3e1805900321f143b080d6807b118c22e80590a2a042c01e88b90fa900f6324803c8217006429c8553124e1f52040c7cd08ae118c1e4845d0032016426685150f861f143b080810fa615244f4819901ae1ccc0d58487128e1bdc68184e68103006402c851505ba00f453787d4807b25d42ab8d9a8033016428a87c30f8a1d8400c89e90e621cf439987151212230c3a389df007a1f5404081b914621f0445e82110be214e42a285510f7e18543e9848308be117457f87d705ba1774085815906e6225c19282550926254417985b50ae228941d4879b06ae364a085c2dd0f55020600c810b010104ce21783bc821700f43ea810b0a8a1f4c29c801900b214543e187c50ec208443e080af01b609ec02e80c4821701644f48733099a14544a384e7073e02865ca83f0810319843df403d93be1f0c00c89e90e62242402c860d1626264c01e81cb0fa6042c57e87c0807b18344ef80191626264c3e189e90e62242402c80770c4a1f041248afd0fa500b62e683c48033016426685150f861f143de89e90e621cf439987150d7e1d1c0998019007a28c40168491177e31c435186790d061ad438d80a114fa26f430b82ad0a8a06940408169038d02863b087c513d21ccc3a38491128e1cf435f873100b21454050860f0fd6090a050c9e90e66251c02c84cd0a2a1dcc273402d8f7a27a43998747003228c4099894700b2133428a87c5005a0284273861707da120a050c7bd0266006401689e90e661d1c51887c50a7215142a887d3090629f43eb82dd061900b601e89e90e661d1c02c84cd0bde185423086810556169200cc7bd02661f0c4f48733128e016426685150f8a1d843ea801902161f0401687d70bf6025429c823f04d6028427340198f7a054c3df87d500b200640de8381060220f40da40198f861ef40f487d313d21cf435f88c300b214543e287610f8222cc4ee816d003206940b1866883d31f543e189e90f8a1d840e584150f8200b449387d682a71f543e189e900b214543e287610b72042c3e0413393d21cf435f80b311b61f0401e87d5021706f43008733128e0164266851503d100f63cd80590a2a00f43e289e90e7a1afc15a8b630b7a1d8445c84e50dc5035e28b8134812b08b430e405981ae1ef402c81a90f7a27a439989470e7a1afc4ee82ad056a1f042df80b3012a1f54300849d0fa6039430e85390aba155c27680a196fe254204ac9e90e7a1afc399874715b9016606b87bd13d21cf435f809513ba1f04399894700b21f540a983810fa6146405082b1016601dc4998440814316fc274853900ed016606b87bd13d21cf435f809513ba1f0416587330e8e0ab415a833d01661f4c1ba843d0b7a184c29c87c50ec210bc1cd8951002e0e9c02c885107fa1244179409582161f5c05084e30a22035c3de89e90e661d1c39e86bf0e621b043e287610a321f4c06d80950faa184c2de85e9055e135405987bf133a16243f685e503820b740ed8a3b092102562fd80948217028427187c301ae1ef44f487330e8e1f143b0802d0f8227443ea81530a321f4a050c0d70f7a)))) (q (q (q (ReplayFast.packedGroup 6 0xdac154801d0a8a09a400f805f083615042a885530a72230c35f86390e560ad40ee865f01de000c22e837904aa16cc28e80c107c901be22d845906d60aa400e854504d2007c02f85410aa21cc439e87331212230c35f89470e8e18e439582b5055a090c4de871d048e197c07785150242117c1bc862904aa01d401e401f824e1454266816f0e3d007622d8459003a066c49c8cb7027e1cf42de87830d7e028200ec0b508b200742f485eb0be200f40748911105e0c941ac82171031007605a8459024e166430988b90ea2230c35f86390e56049400c871d007a007c3c6857d07a2007200fc6130ea21afc09286390e561d2c387867b11861d14484874f016a18ac3148335003a119c00f80ba8033183400c82dd00ea036c136806f01a9049e2bc8782824b16fc2dd82ad09ba22e200ec8c30de60dcc19286bf0c7202d4154836b003a0ab400681a50ce210ac05d803d024a17a412381270e96240449c826908b62442093cc710c2e24441f68107033504962e08612817717ac394890c803b230c379837904aa0dcc35f86390cf61c7437e80b505520dac2de8cb70c2609a43a2874b0e9e2424387845b00ea00f419b8697092a01fc03e86290afa0f2c00e401f8e3a18e41e483d1024218ac19a83370d2e1bcc1bc807f00fa007609281ad0176007400f4125850e0a2c331881d09da0aac07841218f1a15f205ac515099a22e42f385bd0e621cf43998b630e2a1afc3a380b50e3e1cac1f7405f89c6179c39e86bf0c721ccc3a3873112121c5427085410aa214e420d8599034a06b40d484590216036c290830d0b660b742b8803d0bd6017c418862b14fa18a419b814908be13dc582410b871e214c083885f0af2106c17485150bce1cc43998715128e036c290839113020e5207dc627045a0c8a079c3d50079039e21e8b7d037d033e0978002819714f41268500805309cc01440c18746016c5ba40ab8b8e17442fb80e68147061c21440a1862a0aba04fc43505c60f92037c40706c2190a036c33b1add001e12480a10bfe01644fb809f0712265421783e30836079c3d58409086a24fc3f1817502fa0dec0988007019e0d2c05483db16a201ba02cc0c10852004c04f803d00b2028412483d705ae072c29c806d106226ec2bc8aa480b302842ff824907ae0b5c0e5842f00da030405187f9102206a414382ad0d7a231c02c841b01e610d449f8403015622ea036c0cb0492028404f803d0182028c2ff83e307ae004c21782d70c4227ac49f84090396106c3d58883086a05640928489080611bc190800702fe01b410382f7064a1bbc1b9815f0da614444848cd10b6d03ce28885150955032e06580a1084617fc21984750492114409086208197028421185ff086611d41248451028a13240bf40c1849202842ff862115ee106c3d58435127e100c15c80fa8147092405085ff014618742d6846d080609b2051c249014217fc136814b086a16b430e40a1813e092420d87ab03b210d40f38a90813f17ec04a855d013e092426183e907c9027e2fd85570129024e02181b703e1022e0db83b48103032c001407b8e661d1c5de8bd3128e154c44086350c2612040d585bb0972139a03ac41b0b0501ae11e81430489014e13583e4808f01d4001403d8f72027c44d80c1101a24e439e86bf0a32014c1438b63055a0304406803d0f7202cc05c80470005016630e85390b89014e513805311621ccc3dc809f12720012029c7b900a6027c00280c1101a00f428c89390e66251c1568baf093a0a2429c80771071014e060880d013e001449c87310e2a14640d681a5007a208c43387970c7219c433386e70d42116444483ab0bc6112c1d684cd12fd011e060880d035209440cf804700b60834097812d04ca1a22023c93f024e17f4612403d8f72027c002889d018220344338797027d00a609887aa804f05ec00140218f6e221c6b788368033145428c844d0009000e01087bd00061f4c00c836b007900863cd80030fa6006416387c10a3227a439989470e7a1afc010800d035a16fc14384e90f7e151402387d48043014c0148021004d014e00187d300320b1c3e089e90e621b043e2832506861efc4f8828700a61e043e680d108e500a600187d3043627a2013c0030fa6006416387c104820bec17681ff03fa009c2e782a50e32116c1c482cf0141009e00c80030fa60b1c3e082fb05da07fc178860b141e2542010c0030fa6006416387c113d21ccc4a38021108a0a740238c4510f2090417d81d1107e267c05681508043000c3e98019058e1f0415489e90e7a1afc3df80210baa0a9417382a305d61c641f98241036e07c40138029087d00863df80030fa6006416387c113d21ccc4a380210b8612b462282fb05de07ec22d80030fa6006416387c105f6090428c89e90e621c5426685770e721a141b58761071221343ea80a30a8a1f5c3e7857506820912010c8ff00061f4c4f48733128e1cf435f845b093a000c3e98019058e1f044f487310e2a0bec01087d713e21f34216890f07522e942a3402180060064114833f00b1000e00c815304f201ac3eb8141021600843e089e90e661d1c20e87bd00f602043df8003108a0a0c63f847101e607440c0808b010e024c694822f03be16ca040c9f10f9a10b40a0841d0f7a0a1c5e689e880f7050408580210f82006436f80810912) (ReplayFast.packedGroup 6 0x2d82114c5190a2a08a400240e381c6110a116c1610f6d08a610f822188b61eda10fc579042a1eda10ec32506660194410421b908211640eb421782c211645d0881880f701ec2f3420f81e6042c0da41ed81e6042c47b41638246066a0a1c16d02c601e2047c521083609cc491402f8a1207540f240098246172c090810d001211a2015c02b0cae08344a9402b8a1208340918657132e04c40cd8311091a05b4137816300f2050c0a485b1190616dc2ab808f054e09c40f6802f005627e20aac3b113d505360aa814c841b0f4c003808b114a001a024c473009213fa103c657175e14e44f284df03b22d220cec509043d062e13f84fc8213006400740eb83fa067404b4093821603cc47d408985ea11bc2368089056e024c084400380aa000a054c3a501520e7c6b8836d01d60ee41fa86eb01ca0aec3fc40eb815214e417a821d03fa1cb41df87f90f4a10bc42e848901520bc4192818b1092116c019899114a902a63bd80a901d5062e31186eb0a720394423851912721ccc4a3818b09ce0dbc26584cd07be1d5c37740d18912034439241c58a1222fa061c0c301921cb204bc0b503fa02f408282f4811710b423984ff0202055449f81c4809305540e24043816a03fc0818105008602f4396804900ae022c03c8179083e025a0cec5cb0339081622884c902e601e2100c26d17a907de0f9844883df04fc0cd417f88361eac2908435029600cc1368a4506d901ce39e87330d7e1d1c039411182220802095c11102fd000e0958002825304a4001405180a2000a0f4c251000505ce0b9800282f305e4001417182e2000a02ac0550005015e02b800281930324001411d823a000a0bbc1770005079e185800283bf0bf400141dd863a000a0ecc3170005072e18780028187030c001405b80b6000a082c105000503fe07f8002823f047c00141038206000a0e3c627093d0716313849a837f189c257403d8c8e00f20dac63d0079069e320803c833718fc01e41898c8600f20c2c40700790606114803c82f70d6c01e416f86ba00f20b6c3530079058e1a8803c82bb0d7c01e4153894a00f20a8c51f007905261a4803c828b18cc01e4143869e00f20a0c637007904fe2c6803c8267161401e4131889a00f2097c359007904b6328803c824f192401e41258c9a00f2091c51b00790486302803c821b180c01e410b8bb600f207dc5dd007903c6303803c8077133401d400b88b2002a077c38f097103b61a1847081d317ac31540e38a1e163a066c281024502f61518220817709fc47e40a1852e04ca04ac0cd158501fe2f18a9880cb0a543c84063891a326202fc05f1091018600981870979017e003800480b30d9c00140538cd2083a019c3e9007900661b58033003206a40c3819b08b6016422c88870aca15e201ac5e301c6105c227403388b600d40298032806b00f422d803500ca00643c98863031224e42f384590336145402f4035806a000c00c845b00ca20dc030831f017602f4031873e80cb0644018406380ae0fdc045836680a717ec01840358032058405c80350d7219d422c89670352116c26f85190a2a014c0cd805f8af2221a01ac01901720dac22d8459006a097421c819b0af20164443403588b2116c00c816101720dac01a819b00b2221c3c98863006615e401e851510622d8c0af85e705160a3411a83370e7a1bb435f867b00fe0ad407881ad103900d622d81610172146445984df00a600cc01a803c80a7180401840399186361a01ac0190a32218c3c9805e8067116400c88630f26221c216835701420ea428a810d113200cc49487310e7a1ccc38a88c30d7e251c512863904861e342cd8a3b0de60de2019c4cd0a2a00643c98863113224a40cc81a5035a1cc439e871511861afc51284f90c721e340a4843710c100c602980e90072018c04a81cb006214e428c89390e7a1ccc46186bf0cf6251c31c8baf072a259c019825910c22c2c22d80fb045a102c1274033806a00cc6a280f080c705ac0b080fb000500e602980e9012a072c0188539085e00f428c89390e621cf439986c10e2a1afc4a38baf072a018c01c8037174a0fe4217845913d610243c1858b072d018e49c873d0d7e18e44618a3b0d5601940318860812b0ffc03b809481d3014c00d803d0f4e1d7430681a70f4203a40e587b51272146439e85b903ee1e8c67b80d481d3006c01e81a70f421e9c3ae8077124e1e8c38087b480a7014c07480ef07ca08fc30e80e5012a1d743d387a300361ed4076803c812b000c22d8095021600f2077c0e900a6000c077803d0036042e579824e81df09ac074809501de20a42c2845b01ca0dac3ae87a70f46069c3d083630b7103be22d875d0f4e1e8c076c1a70e021e82074c1bd084a0f94135807680a70ffc1d7805281ab000c3d1813907cd0306116803c817b0a9407640bb8192030c39f40b7817a02dc3884037806a00dc520876c800314640c283fb099a303c01d8000816b018400140a18a360eb432940758606000a037c73d0bcd017e42b89390e7a1afc46186ab0c7228ec15a401f88b6006a00ec2dd0079006622d801908b2042a00cc2a906d6116c22c801d0a72154c2a885450a8209a420d806f0bce144428a801f0ea21d6c00c80db007a17ac6c38a7d00be0cdc22f8b0480bf106c03a85b3168e00f200fc06f0bce1454288845b08b2)) (q (ReplayFast.packedGroup 6 0xcaa067c75d019e040c043c005003a021a067c0cf05b604ac00281b90a42106c06d801d00b204fc2db40cf8f4604e414e80b500c2015406740898eba1e9c3db800b0112034c21480ff000a044c290807b0a2a048c0988799018a2cba089c7a70eba03fc002801d0102106c3d5886f02e604cc10040ff8a3204d2044c00b0f6e1d743d380ff0f3e08941ee80050162036c00e87a31a26053c03f823701e20a5c23282490a2a05bc0af80c500f205640fe8089017903fe00587b70eba1e9c0898005016200743d1815b016e145407f415b80161edc3d3875d0226001400e80b102720c340bf84428227151428c8107196e2bb41ee825d007e0fb42f785ed04be096419440d3858a0fcc35b86c1006e19dc3a586d70d7a231c0d4855312f628c430b86131a161ff42f783ed09060654341816501a503fe078841b024604c407f817b036a21cc3d5405180a202041dd40cf82f2033a07fc1310da1034e0ad866e8067036c20d80330981018605a80ff03a601e2005c00b00c203ec069811301820074424800516ca03cc0f18b67012a0a5415d872d022204bc37c41e38eea040c3fc40d380c2002c06980c1003a21240028519111a078a069c7a50016034c4cb800703ce09a400288250ff2134c12886ee83c71fe40aec08112b9034e00588490aa6018407d8b6501e608140ae81a7031217a409f8151194a0012064c0fb0191018603081130182007442480d30009044e5b280f303da12fc5ca40d390760132030c06101820074089800480c3002c0698997000e079c1348005104a1fe403084d304a1034e40887a50016044c42380d310920d1409887ab083605cc1004113801621243d28519111a034e3fc8081134a1bba04bc5190009002e04b88490182002c3d2409783c6025c3d281130a32179c2a280af055220ec3ba87310e661b044a38747117a209421080f101360efc330872d10220004184829101a62a4a0f1c225012f1dd43fc80970f4a040c089c847003a053437741038a8a146419e81a5035a0822064c1d10431025e04b826d108d025e3d287f90eea151428c89390e7a1ccc35f8747117a209404b8811050e003419e8107012218e40d28238812f03c404b80b504ea04bc14e80ff05e201e4081805502f21cb406480ce816f179c08987330f921d1c0d281ad177a28c438880b7051a2d8a0a5c99701061882095c7a30be232da043c41b010e10d2089c4810aa20242019c319006610d2043c7ab0836052c0958033010e044c09983e506da078c1fe414d81e6024c216852f03ee0f94090814d08a2132409541f7821a04cc107411383ee044c1f2427180261eda08ec11d00f109b600e87ab083605cc0bc843500f200cc09f81f70892078c569426983ba1882133c9470e8e23220f7c0f1012d06e600e87aa82f703c40bd81ee833b04b4284819d190606e2132c99d0d1507c6013814903be234a08ec0f1061207ec0e982ed054a047c08e8a3311ce07c212ec019007e179c4b3832f06621ce42008b56812f0a8c04b4251875a07b2127c1330b6109362ff861c849703c40c482ef034e092c0914249852e074a02dc05b019d091e2ef88a884630b940b8817704ce08c2122c035114d090e07d812f05a508fe0408b2e84330574168408d815e0a543308b4b018a073411e808d0432328c61c4237864a0ccc03f40a18142184c29c805d115103fe078816f01fd074e078817b03a5037e09380de81ff02d407f82f08373048c09881430012079203fc0f1037201fa084c5d502120a6c14c80a5056508b669e8836835f173c04186230a7209ac00284e709de0ce41ca83e509a206bc22e869d0db61994209823706fa167a0cdc131033500860108837064e21220f2c131025a066a0e9c1fb05dd03b617c80b992863552031c5e700361e4c0fa8849035209040318289050e20dc1c9882101da0d0c0e887b70706116c4264063909206942f3873d0d7e218c3c982af0f6e02e445a86e70352018c2f3873d0d7e0abc05982410e62242438a86c90d82218c3c9823f03a6009c067838300aa08b20e9c1a900c609040cf81c70a4207940e081d302e20e0c192834d0efe20820e9c1c11176074c26684f908ae0eaa11fc06312121b244318793071a0e140bb822d864a1b7c577883684532424364833b15dd087640580190f6d006e00d821d0851079e0f38620843b0dac00c81d6831f020421e40e796420dc4003825d000901fe10e84648037006c03f402d88b6075a00dc01f000e001428c85e70e721a1400d81dd0102089449f843d16fa360c2e3818e8037001c00285190bce1ce43428733128e1cf446181910036360c12e854913de078423c81610f41006e00380050a32179c39989470e7a230c39889090322020c0738623018a00b429c801b08762be41cf84e7099616ec266840f029e2f1a0c7c7b308860db44b081910c460b04294818f0a0a0ecc27d422581020144073421d8612031203fc22900fd073e4a180c480ff179c39c8685039e0874116815f12ce0c94199832d04aa208441b8095044a360c44c85210f6e08f439f807f042908f60d98d18843b073c2f3873d11861cc448487b7043a20dc1968cbb15c6057c50a8489113205641f5421d81020a5c03a82bc839f179c39886c1043a057c1168081127e269421e844312e610c41b683a510420e5c4138021039e) (ReplayFast.packedGroup 6 0x8410080cb02aa1262009c167099a1454496819912ce057c398873d0e6606ac109825704b600c438a8699128e11f438f84e70c3a0e841cf855d0aae1b740098067016604ec08b40318a2a13340b3892d02be0664398873d0e66068c0d582130e2a1a644a3811902361c7c1ca813b013a014a00bc00f0002002c01d80050062005c10e403b82ce0782018c00f00020014214801900760074018403b8352049c4cb8a2f134219dc28a86d700660c94073400f8016064c007803b03ba0204639823e8077002c00780010076028c002403b932e049c30e85390aba155c1f28429003226ec091813108ae06d40a987ae801f0004005800f000a012c110803b002d00fe28a8553102a24b445c809103561ccc2f785ed08f603bc133403d82620084452403b8102129a010c7b3018d005e2a98017006200844dd842880631e8400c87f4804304c40304017885200641f982870f4e1d7433b8c570dae1d2c23d847712f61b52007c0010016012c1108519030e10a42a485990ade01d40cf816b010d000600789970096000400280df002d0006025800f001600040108369126100864cb8017806210a2009c9f9146625b422040018096002c007801302ce000404181bd00420c9c06940018096002c009800f132e183449c873d118631ec01e8425007e005c1f28b810c4614e45ec851912721ce4342800b13ae1ccc4a38395085e02bc39887150d820b144cb814f046e01fc04d83bf04f60a5c266871f00762b6c0a2814110fe2e6400088fb0522070c16480d90f5d005e057804d002e1e8a026c3e301360efc05e83e0807f1834214803d92721cf44618c7b02ce0ddc39886c1058a0a1c01b8d3116f608ec33783cd079e17e45814017821209da009c04b019e003c0f4804b001616644cb84250a3224e43998739128e1a14009803100a2043c14d8299073e0e5c00b81ae801f002c22d87b70096002c026803f000a1454098851101b61e9c3ae807b0f3e003c03785150262144401e85390a82154427185b3145e104433b874b00ad01ee3ae87a7011a053c3d080b10f45003e00285150262003c037c7a100c3075428688a4801f1d743d38005016204e422b87af133a003a02bc47f08ae2efc4de86790d061a5437d80570e1212d424b811516f60cc448b4057977e235c0b3847f11861a645908b7b06f21a6c03e811b0232027407e403d896201ec3a8874f11861a643828b2116f60c9411a86ed02ce11fc091808500fa12d408d84890166288401e403f800a036c04485410aa21e9c3ae8521007e01bc05b87a1011a1e7a01fc0610eba1e9c2a885410a72179c398873d0e6607d435f8747033e06b40d28bbf09221c443f580990be2183c3d1803f00ad01be0b3806f11860de459082350d3211fc2f388d716f61ccc39d87470e0a2efc149808500fa12ec08d811908ae027407e8703092d00fe2f387330e8e26f439886c1140a1cf435f82ad034a06b46448491017e00fc35181db065e05a40e4408981121e7c057808708fe0242044c6190bce024445c81ad0e6611ec23b85bb0bda03bc5e140618f3e02bc043405783de02d4117805500ae018414e872e80f711fc30b404d8096002c28c807b0f3e02bc02680878eba1e9c04089b116961e8c10887a080f714642a28619020e22e457681ad0bde17b423d80ee80971e9401ac45b001500ce091819a803b03ec022401380621e7a007c131018d002e0058181001e265c003800500260c440ec848d05fe0084019884d06f600742698428803b05440b14013932e0604310400f8016003c0c080130f6e1164443810b01e6069c090810d013d004e005800f0302050c009888708b209c2009c0f30c95003e00e800b0026001413f800f1145004e00e800b009a004a019c01d001606041c5885b030a1142009c5450a320604013803304aa090442d81850312004c2b88527070e1c8c0e589470e8e22f431a81a90fed00ce013838a8043137c3fb401d8016050c0c0817d0aa9004e0c080f103be07c40d385c90495003e09f808e8017002c00e8007000a008400789570025003e4cb80c10296004c018800e8043001c0028997018218840f481dd0145007600580890032042400e807b1016208407d809512e603fc0ae8021022203c409782430bae019437c8535073a02b417b4021821203244b980af00422d2c04980351a66031402583d8804303ec06b8b4a803b002c044807b006600840b08075003a053410a407583c20012010c0330016022400c807b1016042404089a50042001400e886f0a42106c221813302fe16ba010c0810a92146449c87310e661b044a3802100ea31cc160819f037613bc1cd89188067002c044801900f6202c084805102c2021c081801d0065040e00280d38a32057a043c2c5046e08b203dc00b0112021c2a980d302c2078400281030a2a179c03d8733128e0e52081c41b003a04c410081850869034e005801908520424040886f031e110c2188893073e0e943bb81070406001402c81b8810f033c043804d820e0e3c02640cf82120064028842881131edc04487a101f6033c069879f12e6063c07f8111025e1be445440ff839e2c6a069c7b701121e8406780fb030e223417480050a2204c40ea81eb003a13ec0e285d10d220982067c0fb019e1e7c05782951696032406281cd12b6109c61c8d330096))) (q (q (ReplayFast.packedGroup 6 0x2c0238007000209040ea8231038e01c401785090316008c0d887850fce0dfc39b82d5015a000a004c00b008e001c00080090c1a07e4212862308ae09ac3d78c490a2603d406a4009800e000400580130f6e1e843cf8009016604e4019801111b90026003845700121eba00bc05b002e04a2004c00b008e001c00080090a1e05c40bb899d08aa060a00bc1051891003630480bc800f001c00c80070a32000400e81d70016006c4248191001a1fe40418369032e188c40887070a720dbc2f389eb0e621ccc1cf86c1128e139c00b84cd10820fec0368824801b0074000801b109206443ba883b000e14640eb800b055224e4398873d0e661b0448486bf128e0094412840d05122c040f4800d0c4614e41b7842f127e27ac38680c3073e069427384cd09d60fe44084025832201dc0de836f085e24fc4f584090152010c053846a803b001c00c80070a32002c014801d12721cc439e86bf004900a62628020804b1b04000800b00c6123411184b7170200dc5368ac50c4a203c1db881308a608a45b1401d901612341118b81164a189200cc69f0001005600089390e721a1439889090e2a14642a285eb001613342ba87cf00d62bea003c01500020074005800501b6001c0eb841b0a42006401286ef005200ac0a7822519b600e450b402b8056075a014c0010bd6001c00585150056179c112873302c21d1c0508cdb02bd009600081d70016036c2f580070af214542f3873d0e66230c3a380250056089450b80a119b5009600085790a2a179c39989470e62133421684450016036c40880250ff202bc0528225005220941df872d00ba14e46ad84e6805317ac19d828f00510096408883b0a2a000426685e70e621c5438f8287059900660028521000200740eb800b004a00640468428804b001400a801d0002086c005842d004a02bc12240258002075c00380250057006425140258af2145426685e30a42106c000800b01b620ec3ba87f9016e179c39880730e2a2424412829d016a00ac192828300620ea427c81c105b200940708399036203aa015c0010bd6002c074862d0ae21224020805903a200aa018c8f70782108c1b6402b86aa07ec12940298d922424394813d05c218b407b80f916a500760028273000200542f580bb011e130c29c8571091226443144015800a000400d805f000e1edc003800b04e6106c05d8319086a108c10a400f8a2a1c9a005c0010016003c2cc80970a921a4a005c01d0052002c00a8031104209c44b98459110e178c123401d8052002c00a800f0002166404b8031005620dc2fb833b04e211642f3856b003a221a018c0290016131400a4029802a000400d88490016003c2cc80970a9209c42f38733128e06443778017972a2e7c1e1400b8442002c00b8014804f116c3d340158852061c007c005005200c400080150aa6009c00780350af200ec4b4875111861bbc50b832500ca085a01dc035001e0204071818e806b00c442a8000802b00a400a4031800a009c000801b00be00a60138273000e000420d808f01760fd429487ab086a0db40ba8b95037d009e002800f004e00a422d800b006221dc6058457134a1eba018c27f0002292c3a5870f0ea21a643a289090e2a1b2423f8553099a14544ed871f072a139c0cf839f125e28d43d180b31816148411e87a10676247c027848e80570be40768c768053116c0078015028e1eda00ec731075a0072013c45b001e00c4005401d92121b0419d891f137e02ac068401583ae0002007c429002a003c00e80010036017c0028271080a1af446381a9017614e44ed8028803b10a4007801d000a06a40008a4b0ea21afc517834712620f4c016401d800206a4002802d044200ac28a85e70e7a1ccc35f894713ba081a007c429001e005600089690ea21afc0d4826310560ad2004c049001213fa007c005001e0054003821e802b003c000800500160834110400f800a000400d800f000e212413980270f55003e28a8005000206a400581990a72018c0ec86570c49002e0168000801311bc09440018016116c000800f00120054119831a8027020418d400f8016116c00e80090002002c007847f0f3e2bb4002875d0f4e004c28a80b6801f00740048001001e04b400282410256011c0a483830292011c0b88177023900ce05988db0271008600a80b90635007600e80350f6d00760048001024a265c06e4013826209e40ce400f808e09040094009801e0024005845708b61ebc4ac842d11510026214801d001e00040058009012e0082004c009004322341104009826204b428880090262048c0f2816d04de0672004c00904fe320a00ec00f000200ac0c38004801f00740078001001600840028033044211fc576403380160004007845b0063072c04088f91a0e0b0a010c45b025a008428a84cd0f6e154c23f88a50c2e042c21687450a4210f438a8c0b0bbe06cc5cd8a1311c900860e5802104fa216c0a18171070d00860e58013870a004c1c6401d8002003c005801788b6051a009c1770285003e005800f08520ba4110400f8002002c214845b192e00144cb8125003a09fc3d080690a72082c1268521049e3122000c04b0016003c000816703c2002c00b800f00020014009803d007e0882009c005132e049c01080130a721872010c127132e14840918131006606d4066815700f2) (ReplayFast.packedGroup 3 0x992002c001000e00b40028009031900160058005109200844054005800e00040168005000e000400185150bce1ccc3a38a4a800b000c003847f15da002c002845b0f3e0c6c43b8c0a8007000c000800903ad000e001800d804e001a001c0030013116c0034003800e000c0d080088007000c00580470002002430681f90f42109416f86230f6a09ac624866b01a900260008003099a002c023836b0eba1edc28a80130f3e09042f3801500e61ccc3da87a30272251c004801702e205dc03c86df03f60bb408f83128013090402383e303e618240ff800d044e08ac0db80550e6e0a9436340038012142c02280090a16)) (q (ReplayFast.packedGroup 2 0x6003801f0001000e00280070002002401680070006116c0d04003800e000c22d88a50f6e1d7400780b68013001c000802d000a001c000800b002200240fc87a10eba037422b80e50f5e1ed404b8939026e022a008c0070002000c00487a10f6e1d7422b82870bd602dc3d7890d0a22145421689090202) (ReplayFast.packedGroup 0 0x800d0005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h59 h60 h64 h76 h84 h92 h100 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1227 84),Z2349,Z3382⟩,⟨Z629,Z1531,Z2633,Z3756⟩,⟨(R Z806 u76 76),Z1646,Z2832,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1112,(R u100 Z2055 100),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u1 Z396 1),(R u121 Z1277 121),Z2415,Z3500⟩,⟨Z681,Z1547,(R u100 (R u84 Z2692 84) 100),Z3826⟩,⟨Z869,(R (R Z1734 u36 36) u42 42),(R Z2881 u64 64),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3260⟩,⟨Z472,(R Z1339 u122 122),(R (R Z2483 u108 108) u110 110),Z3572⟩,⟨(R u7 Z723 7),Z1572,(R u50 Z2758 50),Z3867⟩,⟨Z917,(R (R u100 Z1865 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3964⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4096,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u20 20),(R u37 Z2281 37),(R Z3316 u124 124)⟩,⟨Z535,(R Z1470 u30 30),(R u50 Z2548 50),Z3635⟩,⟨Z770,Z1598,Z2795,Z3897⟩,⟨(R u84 Z1008 84),(R u101 Z1899 101),(R u121 Z3040 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z364 71),Z4146,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1242 57),Z2382,Z3412⟩,⟨Z644,Z1535,Z2643,Z3764⟩,⟨(R u1 Z817 1),Z1656,Z2837,Z3926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z421 65),Z1288,Z2427,Z3524⟩,⟨(R Z701 u110 110),Z1555,(R u101 Z2729 101),Z3833⟩,⟨(R u50 Z882 50),Z1765,Z2888,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4077,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u71 Z1169 71),Z2209,Z3292⟩,⟨(R u106 Z484 106),(R (R Z1364 u28 28) u59 59),(R (R Z2487 u108 108) u110 110),Z3589⟩,⟨(R u71 Z739 71),Z1583,(R u50 Z2766 50),Z3875⟩,⟨(R Z940 u20 20),(R u37 Z1875 37),(R u121 Z2938 121),Z3969⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4102,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1212,(R u37 Z2291 37),Z3321⟩,⟨Z547,Z1487,(R (R u50 Z2563 50) u58 58),Z3661⟩,⟨Z775,Z1605,(R Z2802 u114 114),Z3903⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z1907 37),Z3105,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1080,Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),Z2394,Z3439⟩,⟨Z652,Z1539,Z2647,Z3780⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),Z2850,Z3932⟩⟩,⟨⟨⟨Z87,Z4058,Z87,Z87⟩,(R u7 Z1132 7),(R u121 (R u106 Z2100 106) 121),(R Z3237 u59 59)⟩,⟨Z436,(R (R Z1312 u28 28) u58 58),Z2435,Z3546⟩,⟨(R u7 Z707 7),Z1559,(R u101 Z2738 101),Z3858⟩,⟨(R u84 Z891 84),(R u100 Z1845 100),Z2907,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z264,Z4084,Z264,Z264⟩,(R u71 Z1175 71),(R Z2220 u108 108),Z3299⟩,⟨Z493,(R Z1389 u92 92),(R u57 (R u50 Z2497 50) 57),Z3613⟩,⟨(R u71 Z746 71),Z1588,(R u50 Z2770 50),Z3879⟩,⟨(R u84 Z948 84),(R u37 Z1885 37),(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4119,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1219 84),(R u101 Z2320 101),Z3327⟩,⟨(R Z567 u28 28),Z1496,Z2594,Z3670⟩,⟨Z787,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3907⟩,⟨Z1025,(R u37 Z1913 37),(R u57 Z3112 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1104,(R u100 Z2049 100),Z3193⟩,⟨⟨Z387,Z4163,Z387,Z387⟩,(R u121 Z1270 121),Z2409,Z3458⟩,⟨(R Z676 u30 30),Z1543,(R u60 (R u50 Z2658 50) 60),Z3818⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1698 65) 101),Z2859,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),(R u106 Z2152 106),Z3256⟩,⟨Z452,Z1331,Z2450,Z3564⟩,⟨(R u7 Z716 7),Z1565,Z2753,Z3862⟩,⟨(R u84 Z902 84),(R u100 Z1856 100),Z2911,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z292,Z4090,Z292,Z292⟩,Z1191,(R u60 (R u44 Z2233 44) 60),Z3306⟩,⟨Z509,Z1393,(R Z2537 u114 114),Z3619⟩,⟨Z758,Z1592,Z2783,Z3883⟩,⟨Z961,(R u101 Z1892 101),(R u121 Z3036 121),Z3999⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4125,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1223,Z2339,Z3336⟩,⟨Z609,Z1527,(R Z2618 u59 59),Z3746⟩,⟨Z799,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2815,Z3911⟩,⟨(R Z1049 u5 5),(R u101 Z1938 101),Z3129,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1062,(R u37 (R u7 Z1971 7) 37),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,(R Z2351 u42 42),Z3384⟩,⟨Z631,Z1532,Z2639,Z3757⟩,⟨(R Z809 u76 76),(R Z1653 u92 92),Z2833,Z3923⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,(R u100 Z2056 100),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u1 Z398 1),(R u121 Z1279 121),Z2418,Z3501⟩,⟨Z689,Z1550,(R u37 Z2703 37),Z3827⟩,⟨(R u50 Z871 50),(R u106 (R u100 Z1749 100) 106),(R Z2883 u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u71 Z1163 71),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3261⟩,⟨(R u106 Z473 106),(R (R Z1340 u92 92) u122 122),(R (R Z2484 u108 108) u110 110),Z3574⟩,⟨(R u7 Z725 7),Z1580,Z2762,Z3868⟩,⟨Z932,(R (R u100 Z1866 100) u108 108),(R u121 Z2935 121),Z3965⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4099,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1205 u20 20),(R u37 Z2284 37),Z3317⟩,⟨Z538,(R Z1472 u30 30),(R u50 Z2554 50),Z3644⟩,⟨Z771,Z1600,Z2799,Z3898⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1901 101),(R u121 Z3041 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1244 57),Z2385,Z3424⟩,⟨(R Z646 u69 69),Z1536,Z2644,Z3775⟩,⟨(R u1 Z821 1),(R Z1657 u92 92),Z2839,Z3929⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,(R Z2086 u42 42),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z422 65),Z1296,Z2430,Z3530⟩,⟨(R Z702 u110 110),Z1556,(R u101 Z2732 101),Z3835⟩,⟨(R u50 Z883 50),(R Z1787 u36 36),Z2896,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4078,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u71 Z1171 71),(R Z2217 u108 108),Z3293⟩,⟨(R u106 Z485 106),(R (R Z1365 u28 28) u59 59),Z2488,Z3591⟩,⟨(R u71 Z740 71),Z1584,Z2767,Z3876⟩,⟨(R u84 Z944 84),(R u37 Z1876 37),(R u121 Z2939 121),Z3970⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),(R u101 Z2313 101),Z3322⟩,⟨(R u44 Z550 44),Z1490,(R (R u50 Z2565 50) u58 58),Z3663⟩,⟨Z777,Z1606,Z2803,Z3904⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z1908 37),(R u57 Z3106 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4036,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4158,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1253 57),Z2401,Z3445⟩,⟨Z653,Z1540,(R u50 Z2648 50),Z3783⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1677 1) 37),Z2855,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4060,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),(R u121 Z2102 121),Z3244⟩,⟨Z440,(R (R Z1313 u30 30) u58 58),(R u44 Z2440 44),Z3547⟩,⟨(R u7 Z710 7),Z1560,(R u101 Z2742 101),Z3859⟩,⟨(R u84 Z892 84),(R u100 Z1847 100),Z2908,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,Z1177,(R Z2221 u108 108),Z3300⟩,⟨Z496,(R Z1390 u92 92),(R u121 Z2525 121),Z3614⟩,⟨(R u71 Z748 71),Z1589,(R u50 Z2771 50),Z3880⟩,⟨(R u84 Z950 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1220 84),(R u101 Z2322 101),Z3328⟩,⟨Z599,Z1497,Z2601,Z3699⟩,⟨Z788,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2808,Z3908⟩,⟨Z1028,(R u37 Z1914 37),(R u57 Z3116 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,Z2051,Z3199⟩,⟨⟨(R u1 Z389 1),Z4164,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1271 121),Z2411,Z3469⟩,⟨(R Z678 u30 30),Z1544,(R u100 Z2679 100),Z3820⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),Z2863,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4065,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3257⟩,⟨Z454,(R (R Z1336 u92 92) u122 122),(R Z2459 u64 64),Z3566⟩,⟨(R u7 Z719 7),Z1566,(R u50 Z2754 50),Z3863⟩,⟨(R u84 Z904 84),(R u100 Z1857 100),(R u57 Z2923 57),Z3961⟩⟩,⟨⟨⟨Z293,Z4093,Z293,Z293⟩,Z1196,(R u60 (R u44 Z2242 44) 60),Z3310⟩,⟨Z519,Z1447,(R u50 Z2542 50),Z3620⟩,⟨Z761,Z1594,Z2788,Z3886⟩,⟨Z969,(R u101 Z1895 101),(R u121 Z3037 121),Z4000⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,Z1224,Z2343,Z3339⟩,⟨(R Z621 u5 5),Z1528,Z2621,Z3752⟩,⟨Z800,Z1635,Z2824,Z3914⟩,⟨Z1051,(R u101 Z1941 101),(R u121 Z3132 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,(R Z2354 u42 42),Z3385⟩,⟨Z635,Z1533,Z2641,Z3762⟩,⟨Z811,(R Z1654 u92 92),Z2834,Z3924⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4050,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1123,Z2057,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),Z2420,Z3506⟩,⟨Z690,Z1553,(R u37 Z2710 37),Z3829⟩,⟨(R u50 Z873 50),(R u106 (R u100 Z1753 100) 106),(R Z2884 u64 64),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4074,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u71 Z1165 71),Z2170,Z3262⟩,⟨(R u106 Z476 106),Z1341,(R Z2485 u110 110),Z3575⟩,⟨(R u71 Z733 71),Z1581,(R u50 Z2764 50),Z3873⟩,⟨Z935,(R (R u100 Z1869 100) u108 108),(R u121 Z2936 121),Z3966⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1209 84),(R u37 Z2285 37),Z3318⟩,⟨(R Z540 u76 76),Z1474,(R u50 Z2560 50),Z3645⟩,⟨Z772,Z1603,(R Z2800 u114 114),Z3901⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 (R Z1904 u69 69) 101),(R Z3050 u124 124),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨⟨(R u71 Z366 71),Z4149,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1245 57),Z2388,Z3433⟩,⟨(R Z647 u69 69),Z1537,Z2645,Z3776⟩,⟨(R u1 Z823 1),(R Z1658 u92 92),Z2841,Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,(R u121 (R u106 Z2093 106) 121),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u65 Z424 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2432,Z3534⟩,⟨(R Z703 u110 110),Z1557,(R u101 Z2734 101),Z3837⟩,⟨(R u50 Z884 50),(R u100 Z1799 100),Z2901,(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,(R u71 Z1172 71),(R Z2218 u108 108),Z3294⟩,⟨(R u106 Z486 106),(R (R Z1366 u28 28) u59 59),(R u57 (R u50 Z2490 50) 57),Z3593⟩,⟨(R u71 Z742 71),Z1585,Z2768,Z3877⟩,⟨(R u84 Z945 84),(R u37 Z1882 37),(R u121 Z2940 121),Z3972⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4117,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1215 84),(R u101 Z2316 101),Z3324⟩,⟨(R u44 Z553 44),Z1494,(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨Z778,Z1614,(R Z2804 u114 114),Z3905⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z1910 37),(R u57 Z3110 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1100 u30 30),Z2031,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1265 121),Z2404,Z3449⟩,⟨Z656,Z1541,(R u60 (R u50 Z2649 50) 60),Z3784⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),Z2856,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1137 7),(R u121 Z2106 121),Z3245⟩,⟨Z443,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u44 Z2442 44),Z3551⟩,⟨(R u7 Z713 7),Z1562,(R u101 Z2745 101),Z3860⟩,⟨Z895,(R u100 Z1848 100),Z2909,(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,Z1182,Z2222,Z3304⟩,⟨Z499,(R Z1391 u92 92),(R u121 Z2529 121),Z3615⟩,⟨(R u71 Z749 71),Z1590,Z2773,Z3881⟩,⟨(R u84 Z952 84),(R u101 Z1889 101),(R u121 Z2944 121),Z3978⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1221 84),(R Z2325 u110 110),Z3331⟩,⟨Z602,Z1498,(R Z2615 u59 59),Z3706⟩,⟨Z794,(R (R Z1630 u30 30) u64 64),Z2811,Z3909⟩,⟨Z1032,(R u101 Z1934 101),(R u57 Z3117 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1109,Z2053,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u1 Z392 1),Z4167,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1274 121),Z2412,Z3488⟩,⟨Z679,Z1545,(R u84 Z2680 84),Z3821⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),Z2872,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4066,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3258⟩,⟨Z457,(R (R Z1337 u92 92) u122 122),Z2470,Z3568⟩,⟨(R u7 Z720 7),Z1568,Z2755,Z3864⟩,⟨Z907,(R u100 Z1860 100),(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4094,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1197,Z2276,(R Z3311 u124 124)⟩,⟨Z531,(R Z1468 u30 30),(R u50 Z2545 50),Z3632⟩,⟨Z764,Z1595,Z2793,(R Z3895 u76 76)⟩,⟨(R u84 Z997 84),(R u101 Z1896 101),(R u121 Z3038 121),Z4001⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4130,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1225 84),Z2344,Z3351⟩,⟨(R Z625 u5 5),Z1529,Z2626,Z3753⟩,⟨Z804,Z1636,Z2829,Z3918⟩,⟨Z1054,(R Z1957 u110 110),(R u121 Z3136 121),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1239 57),(R Z2355 u42 42),Z3390⟩,⟨Z641,Z1534,Z2642,Z3763⟩,⟨(R u1 Z814 1),(R Z1655 u92 92),Z2836,Z3925⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4051,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1124,(R u57 Z2076 57),Z3211⟩,⟨(R u65 Z418 65),Z1282,Z2424,Z3519⟩,⟨Z699,Z1554,(R u37 Z2716 37),Z3830⟩,⟨Z881,(R u106 Z1756 106),(R Z2885 u64 64),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4075,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1167 71),(R u44 Z2177 44),Z3263⟩,⟨Z483,(R (R Z1363 u28 28) u59 59),(R Z2486 u108 108),Z3579⟩,⟨(R u71 Z736 71),Z1582,(R u50 Z2765 50),Z3874⟩,⟨(R Z938 u20 20),(R (R u100 Z1870 100) u108 108),(R u121 Z2937 121),Z3967⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,(R u37 Z2287 37),Z3319⟩,⟨(R Z541 u76 76),Z1479,(R (R u50 Z2562 50) u58 58),Z3651⟩,⟨Z774,Z1604,(R Z2801 u114 114),Z3902⟩,⟨(R u84 Z1019 84),Z1905,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,(R u101 (R u71 Z2000 71) 101),Z3166⟩,⟨⟨(R u71 Z367 71),Z4151,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2392,Z3437⟩,⟨(R Z651 u69 69),Z1538,Z2646,Z3778⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),Z2843,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u121 (R u106 Z2096 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z427 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2434,Z3545⟩,⟨(R Z704 u110 110),Z1558,(R u101 Z2736 101),Z3854⟩,⟨(R Z885 u20 20),Z1817,Z2906,(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z261,Z4083,Z261,Z261⟩,(R u71 Z1174 71),(R Z2219 u108 108),Z3298⟩,⟨(R Z487 u76 76),(R Z1388 u92 92),(R u57 (R u50 Z2493 50) 57),Z3596⟩,⟨(R u71 Z745 71),Z1586,Z2769,Z3878⟩,⟨(R u84 Z947 84),(R u37 Z1883 37),(R u121 Z2941 121),Z3973⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1217,(R u101 Z2317 101),Z3325⟩,⟨(R u44 Z559 44),Z1495,(R (R u50 Z2567 50) u58 58),Z3666⟩,⟨Z780,(R (R Z1627 u28 28) u30 30),(R Z2805 u114 114),Z3906⟩,⟨Z1023,(R u37 Z1911 37),(R u57 Z3111 57),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R Z1102 u30 30),(R u100 Z2048 100),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u121 Z1268 121),Z2408,Z3452⟩,⟨(R Z673 u30 30),Z1542,(R u60 Z2652 60),Z3787⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),Z2858,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R u121 Z2109 121),Z3247⟩,⟨Z446,Z1320,(R u44 Z2448 44),Z3563⟩,⟨(R u7 Z714 7),Z1563,Z2748,Z3861⟩,⟨(R u84 Z901 84),(R u100 Z1850 100),Z2910,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z290,Z4089,Z290,Z290⟩,Z1184,(R u60 (R u44 Z2229 44) 60),Z3305⟩,⟨Z503,(R Z1392 u92 92),(R u121 Z2532 121),Z3616⟩,⟨(R u71 Z751 71),Z1591,Z2781,Z3882⟩,⟨Z958,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),Z3979⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1222,Z2332,Z3333⟩,⟨Z605,Z1499,(R Z2616 u59 59),Z3745⟩,⟨Z798,(R (R Z1631 u28 28) u64 64),Z2813,Z3910⟩,⟨(R Z1046 u5 5),(R u101 Z1937 101),(R u57 Z3118 57),Z4018⟩⟩⟩,⟨⟨⟨⟨Z61,Z4046,Z61,Z61⟩,Z1111,(R u100 Z2054 100),(R Z3206 u122 122)⟩,⟨(R u1 Z395 1),(R u121 Z1276 121),Z2414,Z3495⟩,⟨Z680,Z1546,(R u100 (R u84 Z2683 84) 100),Z3825⟩,⟨Z864,Z1712,(R Z2880 u64 64),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3259⟩,⟨(R Z462 u42 42),(R (R Z1338 u92 92) u122 122),(R (R Z2482 u108 108) u110 110),Z3570⟩,⟨(R u7 Z722 7),Z1569,Z2757,Z3866⟩,⟨(R Z915 u114 114),(R u100 Z1863 100),(R u57 Z2927 57),Z3963⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4095,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1202,(R u37 Z2278 37),(R Z3315 u124 124)⟩,⟨Z532,(R Z1469 u30 30),(R u50 Z2547 50),Z3633⟩,⟨Z768,Z1597,Z2794,(R Z3896 u76 76)⟩,⟨(R u84 Z1000 84),(R u101 Z1898 101),(R u121 Z3039 121),Z4002⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1226 84),Z2345,Z3352⟩,⟨Z628,Z1530,Z2630,Z3754⟩,⟨(R Z805 u76 76),Z1642,Z2830,Z3919⟩,⟨Z1058,Z1958,(R u121 Z3137 121),Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
