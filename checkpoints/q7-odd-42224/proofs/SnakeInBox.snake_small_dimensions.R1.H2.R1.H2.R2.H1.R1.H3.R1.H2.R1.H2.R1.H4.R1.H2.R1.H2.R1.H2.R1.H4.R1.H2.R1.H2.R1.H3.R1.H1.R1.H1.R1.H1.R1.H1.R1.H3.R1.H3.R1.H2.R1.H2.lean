import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2458378 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055131685) (lf 14832672917) (lf 3178761)) (node (lf 253969) (lf 3557187603) (lf 53332622934096) (lf 3342691)) (node (lf 88521223397525) (lf 140200551866543) (lf 7449960491) (lf 125355869110316)) (node (lf 55528894341157) (lf 8560262138234951729288) (lf 1007699) (lf 15435874383))) (node (node (lf 2483200005) (lf 1062946280693858444) (lf 6241869907) (lf 3244315)) (node (lf 5436088337) (lf 101716973740181) (lf 7181492323) (lf 548871)) (node (lf 6375596059) (lf 1153027620231119008) (lf 8389501029) (lf 105565599039546)) (node (lf 99517413499013) (lf 1794243) (lf 8523833403) (lf 99517413499013))) (node (node (lf 319495) (lf 16040452267) (lf 12839366271999406604316) (lf 3350935)) (node (lf 3556941843) (lf 105565532881064) (lf 59380406452260) (lf 13087506460)) (node (lf 53330676293649) (lf 11953940561512599404548) (lf 130307497500845) (lf 123158187999296)) (node (lf 127005338443943) (lf 14832738501) (lf 2089087) (lf 127005338443943))) (node (node (lf 109960827576452) (lf 4362477609) (lf 9298167940976811278492) (lf 3211601)) (node (lf 262152) (lf 35738356244511) (lf 1071984270166999238) (lf 11274936360)) (node (lf 11476983971) (lf 1035941177416278210) (lf 140203773485287) (lf 15436636262)) (node (lf 8560081976655523119240) (lf 1712209) (lf 141304359002305) (lf 8560081976655523119240)))) (node (node (node (lf 548899) (lf 486415151055323172) (lf 14765555860) (lf 3178765)) (node (lf 647199) (lf 12550840499) (lf 141302345490649) (lf 3285391)) (node (lf 121506572230805) (lf 4362584112) (lf 15906726059) (lf 102266661453876)) (node (lf 95119098552483) (lf 876621) (lf 549504032302579762) (lf 17046683727))) (node (node (lf 9463472261) (lf 4228259887) (lf 14967087323) (lf 3178789)) (node (lf 10805715081) (lf 101167217918100) (lf 15772459235) (lf 1695751)) (node (lf 35736342749213) (lf 1597507) (lf 8389500973) (lf 12482895930)) (node (lf 6641602578041397330052) (lf 1679437) (lf 68727732019293) (lf 6641602578041397330052))) (node (node (lf 2751537157) (lf 35737416622125) (lf 16980353243) (lf 3293509)) (node (lf 3556941829) (lf 549473243359494170) (lf 1062977070778040516) (lf 123155772080156)) (node (lf 123708011454621) (lf 15369576645) (lf 1067481769849749676) (lf 139650862661696)) (node (lf 1035923583082487970) (lf 14832738445) (lf 572024230805094494) (lf 1035923583082487970))) (node (node (lf 42334217805837) (lf 97318524526761) (lf 69825498701855) (lf 3342675)) (node (lf 50031738724379) (lf 69823216705583) (lf 1071983720075411622) (lf 126455112319016)) (node (lf 29139809902627) (lf 44535120437257) (lf 7449976913) (lf 17047249022)) (node (lf 1400875) (lf 6510223433) (lf 141304291885248) (lf 1400875)))) (node (node (node (lf 1597603) (lf 97318390292645) (lf 1827015) (lf 3162383)) (node (lf 1695889) (lf 12550824099) (lf 8302034753247350751392) (lf 3187075)) (node (lf 990879889489084564) (lf 4362469408) (lf 1071986469458690218) (lf 109963242962996)) (node (lf 125905692565667) (lf 876611) (lf 974951) (lf 138553498501216))) (node (node (lf 10000375941) (lf 4228243495) (lf 1810525) (lf 3211559)) (node (lf 14027071633) (lf 1515699) (lf 15772442787) (lf 16912449543)) (node (lf 4362346525) (lf 811075) (lf 59930162339885) (lf 126456320278586)) (node (lf 25841275035683) (lf 5436448781) (lf 68727664902236) (lf 25841275035683))) (node (node (lf 40134926016521) (lf 4362477615) (lf 16980386013) (lf 3342663)) (node (lf 10537312389) (lf 105015911211163) (lf 1062977070777794724) (lf 139648446742556)) (node (lf 1335331) (lf 13758931077) (lf 7449960551) (lf 1695811)) (node (lf 26940786663433) (lf 663631) (lf 572022031244836926) (lf 26940786663433))) (node (node (lf 86321394720901) (lf 97318390276241) (lf 140202833862875) (lf 3277149)) (node (lf 14631010459) (lf 12953575611) (lf 128108474212521) (lf 102266124582956)) (node (lf 55528894275619) (lf 43985364615176) (lf 7382859856) (lf 125357748158536)) (node (lf 102816082665643) (lf 101553310987325458780586000) (lf 3187075) (lf 102816082665643)))) (node (node (node (lf 1409359877) (lf 792728653582860428) (lf 15101272265) (lf 3293455)) (node (lf 1140957193) (lf 3557179412) (lf 1859683) (lf 11543085063)) (node (lf 2214846491) (lf 141300197695649) (lf 7315742765) (lf 125356405981236)) (node (lf 125905692598437) (lf 1794253) (lf 8389615707) (lf 139653278580836))) (node (node (lf 13221666949) (lf 12819243183) (lf 68725987057741) (lf 3195179)) (node (lf 5570207763) (lf 12953526453) (lf 59930162274341) (lf 98966515908636)) (node (lf 53330676293661) (lf 1613893) (lf 130307900350637) (lf 13087801408)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 17181941996) (lf 10847144907794593103878))) (node (node (lf 110510650499205) (lf 35737416605713) (lf 16980353229) (lf 3260747)) (node (lf 2214764553) (lf 104466155389082) (lf 531481387455791142) (lf 105564391079976)) (node (lf 11208532131) (lf 1630279) (lf 7449927727) (lf 15033983072)) (node (lf 26391030841352) (lf 1712335) (lf 140754602934462) (lf 26391030841352))) (node (node (lf 112710479093893) (lf 864788446912512144) (lf 1843297) (lf 3277151)) (node (lf 51129237020685) (lf 17114341567) (lf 1925227) (lf 109962706092076)) (node (lf 29139809902597) (lf 128107668906121) (lf 1007735) (lf 15033172047)) (node (lf 129205167022243) (lf 1008921229322191048) (lf 3285391) (lf 129205167022243))))) (node (node (node (node (lf 548869) (lf 59926403964965) (lf 14765719748) (lf 3211529)) (node (lf 385041) (lf 3959840803) (lf 53332622934048) (lf 3178861)) (node (lf 88521223397517) (lf 17114325167) (lf 4501501009324950700074) (lf 126455380754476)) (node (lf 55528357404677) (lf 647245) (lf 1007667) (lf 15436734566))) (node (node (lf 4630683653) (lf 1433647) (lf 8255152219) (lf 3277083)) (node (lf 5436219409) (lf 99517816152213) (lf 6913024035) (lf 1597447)) (node (lf 6375858207) (lf 1153027620231053472) (lf 7315693645) (lf 12482797626)) (node (lf 125906229502117) (lf 1925315) (lf 8255266875) (lf 125906229502117))) (node (node (lf 581639) (lf 16040452263) (lf 12839492372788972978204) (lf 3178821)) (node (lf 29139004465171) (lf 1531963) (lf 130307497681093) (lf 109961632350236)) (node (lf 87046201075363972919820304) (lf 13758963909) (lf 139104127393965) (lf 125357211287616)) (node (lf 15503532199) (lf 15906480325) (lf 69827243663455) (lf 15503532199))) (node (node (lf 109962438189188) (lf 3288670225) (lf 1826911) (lf 3244369)) (node (lf 2147647496) (lf 69823350956091) (lf 1071984270166999206) (lf 13892911144)) (node (lf 15235113123) (lf 1646665) (lf 140203773452463) (lf 16912449603)) (node (lf 8560118005452542083208) (lf 53331750395977) (lf 141304358772929) (lf 8560118005452542083208)))) (node (node (node (lf 9518817198302440767492) (lf 3984712917445207425036) (lf 120960776175764) (lf 3195149)) (node (lf 647215) (lf 12148170915) (lf 123710025179297) (lf 3309935)) (node (lf 121506840682637) (lf 4362584096) (lf 16040943843) (lf 105565196386356)) (node (lf 99517145063587) (lf 745551) (lf 1859763) (lf 17047347326))) (node (node (lf 10000343173) (lf 7449485359) (lf 14832853147) (lf 3195173)) (node (lf 11879456905) (lf 828761849185206420) (lf 15369789603) (lf 15033171975)) (node (lf 4362346527) (lf 565315) (lf 7315497005) (lf 13893058618)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 68727664902236) (lf 8412490009117514285188))) (node (node (lf 4899020805) (lf 3288719405) (lf 14832853149) (lf 3342661)) (node (lf 29139004465157) (lf 549473243359428634) (lf 1062977070778040484) (lf 125354795368476)) (node (lf 123708011454609) (lf 13490495621) (lf 1135037413930401964) (lf 13422362691)) (node (lf 1384489) (lf 15906480269) (lf 572024230805094462) (lf 1384489))) (node (node (lf 9887797112474236461060) (lf 106114751783085) (lf 12913153249393756454942) (lf 3178845)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 128108608659657) (lf 138549740404776)) (node (lf 55528088969251) (lf 43985364631620) (lf 7449976881) (lf 13422420040)) (node (lf 58827831877675) (lf 53331750363153) (lf 141304291655872) (lf 58827831877675)))) (node (node (node (lf 13020446852) (lf 130304007577771) (lf 14899937478) (lf 3211535)) (node (lf 1695919) (lf 1482805) (lf 9445746397716005126304) (lf 3219847)) (node (lf 990879889489084556) (lf 106115691389105) (lf 1941613) (lf 12080242740)) (node (lf 125906229436579) (lf 12175328519692063703106) (lf 8523800679) (lf 139653010145376))) (node (node (lf 11074117765) (lf 7449468967) (lf 68725987057755) (lf 3227943)) (node (lf 7674638256168252833928) (lf 1564857) (lf 8634112179769926238370) (lf 17046683655)) (node (lf 6509830173) (lf 1614019) (lf 68726792233005) (lf 138550948364346)) (node (lf 56627600613411) (lf 6241755205) (lf 8389492828) (lf 56627600613411))) (node (node (lf 4899282953) (lf 35737416605737) (lf 15101304989) (lf 3162443)) (node (lf 12147990677) (lf 102816351084699) (lf 1892455) (lf 94569274638376)) (node (lf 2617548835) (lf 125907840311429) (lf 8523735147) (lf 1597519)) (node (lf 26940786647049) (lf 647239) (lf 141304358887647) (lf 26940786647049))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 17114603743) (lf 3293533)) (node (lf 14631256219) (lf 106115691405487) (lf 128108541542600) (lf 105564659515436)) (node (lf 29140078370853) (lf 114912455614661) (lf 7382859824) (lf 126457259802696)) (node (lf 102815948431523) (lf 123709085556937) (lf 3195139) (lf 102815948431523)))) (node (node (node (lf 2483101701) (lf 1062946280693907620) (lf 15101272265) (lf 3326223)) (node (lf 2214731785) (lf 29140413874196) (lf 6913040483) (lf 12080021511)) (node (lf 4228128799) (lf 141300197630113) (lf 68726792478821) (lf 126455917625396)) (node (lf 99517145063557) (lf 1925325) (lf 8389615675) (lf 138553901154406))) (node (node (lf 13221798021) (lf 16040468655) (lf 53332555702301) (lf 3309867)) (node (lf 369322658980069395) (lf 12416622761) (lf 59380406698052) (lf 102265050841116)) (node (lf 4362346513) (lf 55530505183301) (lf 139104127639725) (lf 109964048269376)) (node (lf 11342766243) (lf 3984911095072614285324) (lf 17181941980) (lf 11342766243))) (node (node (lf 110512261111941) (lf 4362477613) (lf 14832738461) (lf 3293515)) (node (lf 2147647496) (lf 102816283967642) (lf 531485236082032678) (lf 11274838056)) (node (lf 11476967587) (lf 12027628456416746422278) (lf 8523735087) (lf 15301640259)) (node (lf 26391030824968) (lf 1695943) (lf 1153061708313116862) (lf 26391030824968))) (node (node (lf 112711552966797) (lf 1466419) (lf 53332690051105) (lf 3318163)) (node (lf 414348759850500116) (lf 140200686117039) (lf 7449976939) (lf 11543371820)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 974947) (lf 15034081376)) (node (lf 1053937981860438178) (lf 941365585509941392) (lf 3293443) (lf 1053937981860438178))))) (node (node (node (node (lf 286739) (lf 26941055082509) (lf 14765719700) (lf 3227913)) (node (lf 647185) (lf 3959840787) (lf 53332622835744) (lf 3244397)) (node (lf 121506840682651) (lf 1581121) (lf 16040960235) (lf 138550008840236)) (node (lf 55528894275589) (lf 630851) (lf 811091) (lf 16912449615))) (node (node (lf 4630814725) (lf 3288719403) (lf 6241869851) (lf 3326235)) (node (lf 2951695242168969035784) (lf 101716973625493) (lf 106993846205060452603936802) (lf 13422362631)) (node (lf 1318945) (lf 9445602264933327044768) (lf 7315693613) (lf 13087752250)) (node (lf 125905692565637) (lf 1925339) (lf 8255135803) (lf 125905692565637))) (node (node (lf 1122313) (lf 16040583343) (lf 15101305051) (lf 3195205)) (node (lf 1946329093) (lf 279255615845777434) (lf 130307766132933) (lf 10469629980)) (node (lf 106113677893777) (lf 125907840344261) (lf 1135037413930598604) (lf 126456722931776)) (node (lf 11745419427) (lf 13758931085) (lf 69827243532351) (lf 11745419427))) (node (node (lf 109962438246537) (lf 4362477585) (lf 69825498701915) (lf 3227987)) (node (lf 1269787) (lf 69823350956079) (lf 1044962122311188646) (lf 123156577386536)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 1076488969238724782) (lf 16913031292)) (node (lf 8560118009301034123400) (lf 5436448841) (lf 141304224555201) (lf 8560118009301034123400)))) (node (node (node (lf 1335429) (lf 486415151055323148) (lf 1827033) (lf 3244301)) (node (lf 9961593105864873607174) (lf 1532083) (lf 141302345441441) (lf 3342703)) (node (lf 720662262378037388) (lf 35738289045536) (lf 16040943787) (lf 12080144436)) (node (lf 125905424130211) (lf 876623) (lf 1851570) (lf 125359358771296))) (node (node (lf 11074084997) (lf 4228243499) (lf 14967070875) (lf 3227941)) (node (lf 14026940553) (lf 99517749035156) (lf 15772475619) (lf 15301640199)) (node (lf 6509830175) (lf 581699) (lf 68726792429645) (lf 123157785346106)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 8389607532) (lf 8412526040113556504708))) (node (node (lf 2751602697) (lf 35737416622121) (lf 139103053766813) (lf 3211591)) (node (lf 10182836931262867980292) (lf 549471593488007194) (lf 1044961022799544484) (lf 126454307012636)) (node (lf 123156108116112) (lf 125907571875973) (lf 1135037413527748780) (lf 13423370312)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 572024230804963390) (lf 26940786663461))) (node (node (lf 9887797121270329483268) (lf 106114751783081) (lf 12913288357382577569822) (lf 3195229)) (node (lf 120409073885339) (lf 11732417495893935505438) (lf 128108608659625) (lf 139649252048936)) (node (lf 29140078338083) (lf 40136872591368) (lf 7449747505) (lf 13893173320)) (node (lf 10994736874783114616866) (lf 5436416017) (lf 141304157438144) (lf 10994736874783114616866)))) (node (node (node (lf 1089541) (lf 95119232770189) (lf 1843417) (lf 3244303)) (node (lf 13825851536) (lf 29140480991253) (lf 9445746397715736690848) (lf 10469212167)) (node (lf 990878240020267148) (lf 141300197744801) (lf 7315742821) (lf 13893009460)) (node (lf 99517413531813) (lf 1695949) (lf 8523849851) (lf 126459138850916))) (node (node (lf 13221601413) (lf 7449600047) (lf 53332555816989) (lf 3309863)) (node (lf 1812111379) (lf 1466535) (lf 1876069) (lf 92369446043676)) (node (lf 35736342732817) (lf 1630403) (lf 110016824868412175078228012) (lf 139650460008506)) (node (lf 56628003282983) (lf 7315497029) (lf 141304224653533) (lf 56628003282983))) (node (node (lf 79791760605864921497911300) (lf 26941055115281) (lf 139103322218701) (lf 3195211)) (node (lf 12147925125) (lf 104466155454634) (lf 531485236082262086) (lf 98967321215016)) (node (lf 2885984291) (lf 15369543813) (lf 7449960495) (lf 1695939)) (node (lf 26391030841380) (lf 778319) (lf 140754603065566) (lf 26391030841380))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 17114587355) (lf 3342685)) (node (lf 1286173) (lf 140200686117051) (lf 128108541313192) (lf 11543273516)) (node (lf 24741763391493) (lf 119310502125765) (lf 7382630448) (lf 138551887888456)) (node (lf 129204227498147) (lf 114912724066449) (lf 3227907) (lf 129204227498147)))) (node (node (node (lf 4630585349) (lf 1062946280693907596) (lf 1794139) (lf 3227925)) (node (lf 3288473609) (lf 29140413874196) (lf 7181475939) (lf 12482723847)) (node (lf 6375612447) (lf 869299194036617376) (lf 59930565189677) (lf 138550545711156)) (node (lf 125906229469349) (lf 1794255) (lf 8523833451) (lf 139653412798566))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 68725987057693) (lf 3178801)) (node (lf 1220629) (lf 12953526441) (lf 59380406698020) (lf 105563585773596)) (node (lf 6509830161) (lf 55530236715013) (lf 139104127590605) (lf 12885549120)) (node (lf 127004935774371) (lf 14832771277) (lf 16980476124) (lf 127004935774371))) (node (node (lf 110512261177481) (lf 3288702993) (lf 16980353181) (lf 3342667)) (node (lf 262164) (lf 1564735) (lf 131407277777123) (lf 13087604776)) (node (lf 12013838499) (lf 12027736546106338197510) (lf 69826438291503) (lf 15302418532)) (node (lf 6789194545579406164104) (lf 1827023) (lf 140203706269886) (lf 6789194545579406164104))) (node (node (lf 918820095555379332) (lf 3959857203) (lf 53332689952801) (lf 3342687)) (node (lf 414348759850500108) (lf 12819325103) (lf 7315742819) (lf 13892943916)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 974899) (lf 15301640271)) (node (lf 1053944579064422562) (lf 1522266157645053970) (lf 3326211) (lf 1053944579064422562))))) (node (node (node (node (lf 548883) (lf 59926672416805) (lf 14497120404) (lf 3326217)) (node (lf 385055) (lf 1482931) (lf 53332488618016) (lf 3211631)) (node (lf 86322065875085) (lf 35738356162593) (lf 15906726115) (lf 139649520484396)) (node (lf 88255274378863047984037892) (lf 745549) (lf 811059) (lf 16913129596))) (node (node (lf 2508919334607006007301) (lf 3288719399) (lf 6376087579) (lf 3178785)) (node (lf 10805715085) (lf 101167217918116) (lf 15504023779) (lf 647175)) (node (lf 2214846493) (lf 1153027619828400288) (lf 8389501005) (lf 109963645616186)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 2072701) (lf 125906229436549))) (node (node (lf 22541129293829) (lf 1450033) (lf 139103322218715) (lf 3227973)) (node (lf 3557007381) (lf 549473243359494186) (lf 130307497435301) (lf 13892812828)) (node (lf 123705863938193) (lf 112713432342661) (lf 1135037413930598572) (lf 138551351017536)) (node (lf 15503515811) (lf 15906611405) (lf 69826438225983) (lf 15503515811))) (node (node (lf 24740957888517) (lf 91880723694654925561987088) (lf 53332690034719) (lf 3277139)) (node (lf 32437539397651) (lf 69823350956063) (lf 1071984270166769830) (lf 125355600674856)) (node (lf 1351717) (lf 40136939708425) (lf 1144045712696787118) (lf 17046683715)) (node (lf 8560118009301034107016) (lf 6510223437) (lf 141304291885280) (lf 8560118009301034107016)))) (node (node (node (lf 1597573) (lf 486415151055273996) (lf 1777863) (lf 3326221)) (node (lf 1433745) (lf 1466531) (lf 9445746397716005191888) (lf 3252619)) (node (lf 8117288054694580748428) (lf 35738289045536) (lf 15772442795) (lf 13087703092)) (node (lf 99517413499043) (lf 745539) (lf 1040503) (lf 126458870415456))) (node (node (lf 13221568645) (lf 7449468971) (lf 122060556427418) (lf 3309861)) (node (lf 11879587985) (lf 101167217803412) (lf 15504007331) (lf 15435874311)) (node (lf 53330676293663) (lf 680003) (lf 68726792429613) (lf 125356808634426)) (node (lf 1368103) (lf 7315529805) (lf 8389607516) (lf 1368103))) (node (node (lf 4899086345) (lf 3288719401) (lf 15101305037) (lf 3227975)) (node (lf 99516339626117) (lf 4501284809600976371738) (lf 1062975421309026468) (lf 138548935098396)) (node (lf 123158188531856) (lf 15369609413) (lf 1957999) (lf 647235)) (node (lf 22542605918217) (lf 1695823) (lf 572024230268092478) (lf 22542605918217))) (node (node (lf 9887797121271134789636) (lf 106114751766697) (lf 15101321435) (lf 3244381)) (node (lf 12483526811) (lf 11732696719070832476190) (lf 128108608430249) (lf 98967589650476)) (node (lf 55528357404707) (lf 43985364631560) (lf 7315529777) (lf 123158724870216)) (node (lf 96218878664867) (lf 6510223377) (lf 3162371) (lf 96218878664867)))) (node (node (node (lf 872488965) (lf 130303739125925) (lf 1777865) (lf 3260687)) (node (lf 1187857) (lf 3557179428) (lf 9445746396616225063072) (lf 11274616839)) (node (lf 990879889489035404) (lf 106115288670369) (lf 8389501035) (lf 123157382692916)) (node (lf 95119098552453) (lf 1679555) (lf 8389615723) (lf 138553766936676))) (node (node (lf 11074183301) (lf 11879702695) (lf 68725718605853) (lf 3326247)) (node (lf 3422724115) (lf 104465954128038) (lf 59930162520101) (lf 94568469331996)) (node (lf 53328528777233) (lf 1859779) (lf 139104127639781) (lf 12885450816)) (node (lf 10846892702916925472774) (lf 5167947789) (lf 140754468831452) (lf 10846892702916925472774))) (node (node (lf 92918464454789) (lf 3288703017) (lf 139103322218653) (lf 3244363)) (node (lf 98966516703364) (lf 104466155454618) (lf 531485236082262054) (lf 102265856147496)) (node (lf 6644080675) (lf 8412634141899923931268) (lf 8523735143) (lf 15033172035)) (node (lf 22542538801160) (lf 909391) (lf 140754603065534) (lf 22542538801160))) (node (node (lf 95118293049477) (lf 797232803100295312) (lf 1144037465621479630) (lf 3244383)) (node (lf 51129237069837) (lf 12953575599) (lf 128108407095464) (lf 13087637548)) (node (lf 55528357437477) (lf 128107668906181) (lf 7248412720) (lf 139651399532616)) (node (lf 129205167038635) (lf 123709085524113) (lf 3252619) (lf 129205167038635)))) (node (node (node (lf 1409392645) (lf 1062944631225090188) (lf 6376104027) (lf 3195163)) (node (lf 5435957257) (lf 3557064724) (lf 6778806307) (lf 12885426183)) (node (lf 4228112411) (lf 1153027620231119024) (lf 68726792478765) (lf 139650057355316)) (node (lf 125905424130181) (lf 1925327) (lf 8523833435) (lf 139654889193596))) (node (node (lf 73735) (lf 12819226795) (lf 68725718491165) (lf 3277119)) (node (lf 1946329107) (lf 106115288703145) (lf 55531914428452) (lf 10469531676)) (node (lf 6510092321) (lf 11953832472922519257092) (lf 139104127590573) (lf 13893107776)) (node (lf 11745435815) (lf 15906513101) (lf 140754468831452) (lf 11745435815))) (node (node (lf 92368641532036) (lf 35737416572945) (lf 139103053652125) (lf 3178833)) (node (lf 163848) (lf 35738356244527) (lf 131407143526567) (lf 109962437656616)) (node (lf 15235063971) (lf 15503794375) (lf 110621361574202983892762670) (lf 15435874371)) (node (lf 8560118009301034123428) (lf 1958095) (lf 141304359002337) (lf 8560118009301034123428))) (node (node (lf 918828891648401540) (lf 3557187619) (lf 53332555735073) (lf 3309923)) (node (lf 414348759850450956) (lf 17114325179) (lf 7315742763) (lf 123156845821996)) (node (lf 29140078338053) (lf 8560226109437932765320) (lf 1007715) (lf 15302516836)) (node (lf 1417261) (lf 14564237461) (lf 3350935) (lf 1417261))))))
set_option maxRecDepth 524288 in
private def p2458378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a1d0c3a100250cd619a801286530ca40094397872e004a199c33300250cde19b80128bfb19042fe46378c8218da312c6410c49183e320860e8c0f190430343938cf60e4a046c67b0119002e33d800a8c9319ec32446678cf619ca1fec68f07f918ce34786328c5b1a3c316461d8d1e1872327c68f0c9d195634986548be71a4c2f946658d2619b2322c6930c89182e349860a8c231a4430844a58cfe129232dc68109490ff633283fc8c3319a41fe46158cce0ff21c9c65b0725023630c808c8c23184404645fb8c2a0232005c5fb001517f62fe800a9253129c2c64827851a209a3d8c6c10f6122be19888ae8c0300fc30048518a76214240fc28d103d20261458808837301040dc41b7808206da1fec32f07f9129619884a48abf0f5c2af446d87aa11b2235c3d508d50d061958340867f0cac19f4055807e01521aec04306b90d6e021835a87e30f441f8492785fe177211dc3df047524961ee80ae90070a2c40143fb87b20fea1fcc3d907f115961ef856488ef0f7423b435786660d5a2b3c3df0acd12ce19b84b286c30cd41b048d984822362421c1091085248e2ab89218936135a48fc35f09c1185e30b808c923b0a0413f81790bed18fe2e58573049e17242b9812304c60bb631f82ec8be717cc005491b80ae07720fac1f5043524662558164922f161c25e45ef8016061c2f786910c51245625e89138b0e0a6a488c1f305a918860fa81648beb03ac00585f50c41243e21485d8921b0f1c1e4821c921710c42d7490988621ff2483c28d03ee0b52482c5950b55240e21485dc920309a447fc271012923f607882d68c4f189c04648fb894e13a2313c6110d22189a344c5610bad18ae349862a8c7f18fc04646178d12185a47cc5130b5523de0bd8700885710ac16b48f585ea0c8a479c51309a123c621888dc91df0f7c1ed84e691db153c2e548eb8852104a433c58f10cd0bde17b809491d306040b986e691cf09d413648e58a5216ca471c275012923861f4857691bf20a43e348dd8b2a16ba46dc8290531236628681fa91af06240f9821891ab07cc0b248d380ba0792468c5950b99233e34885ef0015191e34786468c0b1a3c30248cd895e1632465c26f063d232622e8408918f166c462c43d0b5d230e15f82ae9183031c071465d8cba0e4a45fc289055922f60bd81da9177144c2de48b9882e205245bc417080922d6224842e9167114c20d840a91630fac1b748af8942128c3d748ad80a622ae1f48370915305ec3cc48a7863a18f6139826b0129099e133863d0119229605e8854914709f4450c0bd0531184e309808c913f02f406e489d84b6222244dc49b09a9226606982a8912f094c18848958e92224e13087d490b3150c42c48918262223e12d8310911b0aec445c1c3056d222609c831090f7065443d47a78ed21e9a443c2b9054d22160ce82bf054d220e0ce887a9103068c156487f87d2121a32bc657072521f6098830a90f70aec1534879893612ea43bc1af03a921d609f80dc90e7126c29284bc90e30984188486f82660372436c13310d7014c071486983021eca433c5910f39219627684ca90c7095c430c05303b5217e092831090bb06ec15b485b869e133a338c17503b5196633885f9872617e432c485980f6088242bc13101b9215602980de8b6316c4429c57f097921460fb821e909f09f43e34835894e13b441a484d87d20dba425c4a706be13ac2724849897a15fc2d6484788921022422c28d05e20b5a421c42b01e1210614482a685df0234177863f8c2e1a2431f483f8a4216b2057c0af012920f61a784029077129c1a484eb099920e60cf8355099920de2378412906b063426546538952132211dc0af047602522f8c5f10ca60e4a419c49b097920c6132882f87de15da416c2d7085a17722e8c5950b59173e2e885790b9d20ae2d082c69053160c2d74827812a207e0f8881e904b0d2426448238aae15c2410c5e10b71195632a8392903f0bf416a481d833a0aaa40dc4730bb120661af871a902f07cc16d481588ba1012409c2f30129203616b880d05b5204616e830c8f631b2436786d10d6e177c3d8480f83e6086a406c23f0129202e25384c89013063c15648078a7e132a402c59106be1ba2401c18f054d20061e183c10b6d1ffe2ca852f0b591ff62cd85ae8ff70d2426647f9893612fa3fbc2f90bad09b613680948feb062c15347f385ea0b5a3f8c28b054d1fbe1af84e48c3f1a4c30f47ed8a7e16e231cc6930c711c9639280128fd7177c3a047e9850e0a9a3f3c28705591f96258858c8fc715642a887e1811a0e4c30986930ca91f7e19c84068fbb114c20247b18b7216ec29d87b08fb711742dd47d988a210123d3c7a7054d1f5e25384ed09c51f5609883108fa711742de47d18a2616b23e7c04501c1180604680550c221a4430047cd81a60ab23e5c0750441186e32885ff811a17fc30d47c9887a120a3e3c173052d1f160c082968f87051404a47c1829602523dfc0bd05511ef60bd82968f7709f414c47b9844208740ad81fc8f6f04fc18547b5801602342f986930c2517de00585f58bee17d23d9c27d052d1ec62248459074d1ebe00583930bea1a3c32b47ad8b3616b231ec6110d2218f23d5c2d104391ea60a483228f4f062c0cd801287470e8c00947a587ce10ec24347a38692100a3d0c25b0611) (q (ReplayFast.packedGroup 6 0x16642d74abf8b5e16b41dc84330cad2a4612f8a90957b02f4218840495770a7c14b80c912552ae630985fb0be624ac0608298956f245c14b4a818a422a0254fca9f09752ad628d86569567148425e4ab185ca0b9c3f04aaf86721022556c5590ae92aa628b8aa89557094449b87e11553165c2d64aa78ab6154c3f04aa587d2208a551c19700ee088410c850903f91f2609987c8923b0a6448e829e953b2a743784aa18b26155c44d4a9f8afe16aa54ec191034a1c9254dc3e909092a6622e88ba952f06541534a8d8b3a2a3254ac2e504a20c3a4d5c51513552a4e1ae836a952305041884a8f8aae25bc2e7859d12d12a362cf87e095170cec1b54a89895a1632543c44908092a162cf85c892bb0fbc4ae4a83818e21b2540c17b106529fe1f4857494fb14942b94a7b889216ea53cc0c7053d29de09f830e94eb014c070426d94ea0bdc136831e94eb051413a832694e7060414f4a71882e1e8a534c5b90b7614ec5344a6f80720cda534c72b089229a2536c191034a0e8a535c4a709c929a622c895494cf105c2034a658812131c2de4a63855a162c14584cf14c30d54199401f884e03f407d801f00d9297e097830a94bb19341ad4a57847a295a52dc1850535296636e89118522244252bc16103f529560ca88408c37135c26a81b50c360d6a529c403080a294601c83569487012406280e28a3b14745214a4f851e0cca526c33f0c8a180a525c349080d29262bf84ba948f14842d94a458a5216b250ec1a714391f8e2bb857307de0f9c3f14a298ef228a23e5c2730f95290e24e8986948301d408b4a3f86ba0dba08cc2e102320c2a3b0c41f11a10a0e1418760947b08cc11581d4823304641644a3b893a12ea2aac24f0aa928e632b849f0bed28de34a86bf0fc128d6129898a849b0934519c2e5061128c632b864f06b528be25781c709c5282e505831c945b07bc10d4a2b859a0b1c08f80ea94531aac3ab87e0944f04ec18846598cb21102512c5270b55288e15c828714430a9c50fc1a7034628760c9867a94370f441ea848094330f441eb857082d7127c0b54a178df61a6437a87e0942b1df43ad86ad0fc1284e0c9867e94230be440d4a0f84b61b4a506c2e30615282e3e582f68ce301243384a0985720aba503c13b0bf528162558336940712ac26749f3809a27ca500c04902fa076a4ffc1db02a607624fec1d301c127ee0dc81d893f3054436e45558aaa15ca4fbc0dd017a27424fac6870abd27ce09d80e093e31e1c008800f0db927be063829893db1bbc2a1853b12c127ae12b82610de527a60bd891482d705ac25e49e785720c72443c287110d04de09b848692e715dc4b983ef0c25279609c830a93c70b8c4f0c2610611277e0ea801b03b1277640481a10025276e06c81da93b3014c0eb49d7807e03824eac1930d01274e03b868093a30a1c15c82a888cf119c24149cf8bc217943c947eb8fd61d224e6c3d107ae15d24e5c13f138d272619b858c938f0f441ea8484938b093c02983e903b208cc2ba49c38f12178439e49c18c6206e24dfc13f10e126f609582e1061526ee12682df061126e62d0862701b926de02689b5827a0382052c13d014926ce29f85bc8c4f046c08e85cc8287189c0a149b187ae0f542e449af865e0cc42c440a5809a098c1f780a4933b1684234899c92e715dc2b983e712e526b62d082e90ab6172a4d3c6e3134d26ae291865693530b8c2e649a7801e004433f49a585c625f24d1c7050342063c36e49a18aae164c2e4499f8a2a127425e499d85d617324cdc34509d613224ccc04501c5265e29b85bc932b0b8c43e4993825a0372087c0f3021d257e39f895e932313a43c14953801e254a47bc17311ed263e01f80de931b0b9417385fa931704fc18849898a7a14dc4b0c71512c1261e0bb84bc930b14142b24983827e04c4364498188ee104a4bfc193034e1b024bec5a112dd25ee05e887492f3138427282430acd25de19c84be92eb0fac1f1896892e7154c32a497186b20daa4b7c5930aae172a4b6c49b09b125ae0af858c92ab003c4aa496988ca11a43f04967809a259609e80e292c701240eb495b801e256a4b0c011001e1a8a4afc011001e1b024aec3e70fc1002e005863b03d9256e008867a92b30984187495784a60c224aac0110e49254e008869092a3014c426494f893216224a6c67908d5252e0bb88329293095c2bb494787a6186c1ae494582ee21ca4a1c25b0aed25060bb81da927f1584270493d8dc21b6c3da493b8f1a05c449cc7570ef21aac3da493784a2145c3f049358bfe19f2288c561095a1442499c35500761514110493189521632497c291074124b60768844925709fc14085f68f630f1c1e184088ed3163c43381c70d0101961aa84d1007a01941bc84068ecb0a3417f82d48ec3127c2c4475d8b6616b421b843f0b2e195a3acc6b502f61b2a3aac2910ea70ccc204474d83e207cc33680948e7300d403e470f919e17dc31486570a5a061a37bc73f03ee003c0f986c0874f1b1c3d8436187b60d821aec3d306b90d6e1e9835a86bb0cb41ae435b865a0d6a008c011074d003e00783a680271d6400946dd8eca004a360c73900251a8e38780128d271d8400946918d82004a347c75d00251a063b480128cff1b74009467b8dee004a339c74d002519b63aa80128cd31d4c00946418d46) (ReplayFast.packedGroup 6 0x2f760d281910cd9210e1448093073e0b5416b81fb1086056c1564bdb87b60f7420a841297b3068c45f4bd7828217fa5bec19716f92f560cb803104412f4e0ca88c297a31aa41e782ec979f032414f4bcd81a6274258ac58f162a1e2a5e3c3dd07be2f1a5e5c1a1031e19b2574cae90cad2f261ce839f07ba0e541ef859b0b2a2ee44aa4bc785f2176a52ac2bb14a92f1612c87e09787176c3c54bc186920dea5dfc2bb0fd12ef61438bb1057e0a9c0cd866c977703c44224bb9924e1e2a5dbc5e50292115c2494bb585ea17842ed4bb38bc22c525d8c2bf0fe92ebe16e891097531e540bd871a84730a444668238974f116c08b48d5837a235211cc2391221205e10e82190a26059c25e423997522e9c11c800d102e07cc5d78bb1043a0864289816717652ec611c800d102e07cc5d48baf174e0a445d182470c7a16340af821f0a262ed45d84239975208e446b4bb585ba2ed418486d8976b0b745da871d0e362cb417f871e976b05ec4f0874297670bc45d8c2dd05fe2ec45d9879710661e6a5d9cbb313c21d125d9cb2d13c21d225d8c6e70dd62c6c3744baf83222e8410f4bad84c21b5242dc1910a82216a5d5c2610dc92e8629c8ba0975301d44134ba7801a205c22e85bd174b150c29d80109747063c3e64ba18a820042084c4030212101a5cfc52109812e761a1845b08052e6e1a580d1080d2e6601d8332972f16e41e385ba972b0144458407f82220454053807e97270a241544b91819624aa40bc0ed125e205a5c7c263049e25a25c6c59f08ca17242b484809717014c43081d7106613040b5824f067a2e262f989c0970f0bd416a42f385e60b625c2c35508112e0e2fb8abe970300d42044b7f83461f32101c27d059a0a5c10185ac96fb01dc1104b7b8b9a08d42e44b7983e208625bbc0ed05ad2dd628482d496e705ec3874b718a5a2dbe21c85b296db05e40b485f691ab0a44257818911a92dae076811496d303b42174a31889216da499c351126515361968a308a8f151c1cd854c8c7f26c431f4aab84ca2aaa108c3d104211f8e4e687e2926700d44994b4986562d224bac3d512e92a9e1eb8aa692bb0f444ae496987aa25a23f7c2bd0fdd28c61ea8a3091c70af4471426d857a09b2578c32b15e12a8e0068aa2946f1b1451b493d8d2e24f2586c4ed16192ab61278aac96b309f44f741f58a7207d24e7c27116b10dfe278837e83cf13c40f3499b894e266a4a3c043128d1fae4e787ea927f12b449f495b8dfa256a4aac72b12a91ce61e2873883eb06440fa4b6793a6045a5b2c30906220b7c0a085fa88231e2c007841096c705840e440ad83360aaa02fc0ad00bd2d8629d85b896bf0fa41b54b13867a061425f44118f16004434042118ade2c4a016c073007600b4108821705ae02cc1e6810501e10df6208840d06f92d7629f8220923709d448d4b5b851e2332592c2f116492d660cb891a964b0a3415b47ef91ce070c2778b250fdd28c62328a3096af0a3c3514b258b16070c2778b2496ab13c42644653869213c43294b5381a223225a8c355099e16f4254844908b2003a535c4ed14d5078e29b85b8815702ac03081e285fb0a340df82fd056d2d3e06886a294df100c537840490e706044394b4d8336004a5a5cb01157d0fae1f5837096930cec19e87ae968f16542e44b458d96033c347450385fe175a0f5c55103d6140a5a1c02f03b92d060c5819b0db92cfe41c8355164212a422d844b001d0f06203840507820d5a59ec2dd16652cee1f48b39826610f42434b3782ce0aaa59ac1df005a0792599c28f10b92c86068840886ff016c1a6837e962f2c5c5904b318a521742592c2b703ca017417b48e3851a0bc415b81bf11c62c92597c59305ca15742e541e780b6067c0f34b2d8b2a25ba3fac28b0fe92cae29085d096531d1412d8702964f1d0c12d8700964b1f0c18e4b23851e1b02590c2b7051e1b7258fc35f07012c76178831e963714844194b1988d21732491c59312452c5e0dd86dc962b0f7c1ee85d4962725742b685028f6b050418382c702aa08943da4b118192012c07147d9882a1f62587c28f066902ae0ef80ab03c523fe07882da847308e447f48c58b2a2312586c4a7033e063419a84e496170a2416b49538d8e254a584c45114a52b4e2778ad2960f064c3f84b05801e035a581c17b0502030414d4b018b2e146c2d64aff886a11942414afd87d2120251cc49d147129a6534872d15f3031c4374ab5887a031c46d4a698d3a1c8c3948a690e662be40b88185156a0a6406185f70eba14b428d865715f710dc5604ab58b0620a44958ab495f30a7c14b80c30196160c13f88290bee2ad62d68437087e2ad257bc1810a5e2bd614b8af38b0616b2534cae30e421794063829f030229a437849138806101419c80bd122612fa578c8cf0c860cfa577c56305f6175a576c09d05dd2bae31985fa95d3030c2fb4ae7813a0dc2572c22b044e135a571c0c710ad2b862c387bc95bf05c40c2892b0be62b76061829895b70a5c2c384be95b305c42fb4ad782f6130256aca4f0b192b4e1af84e6813f027404f857684770be4190823b063d292652485ac95a3054c14b4acf8b2e147c2d6493784ca149c49b4acd886610e432a4acb88622aba55ec299157a16ba564c49909752b1e06987dc958b148425d40db817a036a561c4331583))) (q (q (ReplayFast.packedGroup 6 0x1e1c3b682770efe298c2dd85bd1366144c37e825b0ae615dc1f4877b0bbe1e2c2ab899094c705843c3843108ba114457486c684ef1db4014873f02c21e1c13b851314c61b1c2de843108a22ba63bd813910fd0dfe44182dd00520dfc39f4a6382c21e1c22e8be28b8f11442de4277896a1db40b08787072a298c36385c7161200a439f876d11060b741ee83df04ed171e014873f11060b741ee83df082a09de3bd813907d22a6c2b885c704ed298e0b0878711060b740148bdb0fb623be5f385ea910700a439f830b027e2f6c3bd481784ca289a336c6e307be070c569414182820f6e1328310873b0b741bfc2e317ce1e2a014c02906fe0be43c5413787de04da1bfc02905ba05843c386e307b60e741ef837f0e2a205c395897d0f0603cc0e184e9095e19b45ac86c708ba1f6c06883150221205e1788028876f00ec1ab437f977a1b8a014cbe70f161b8c15e83b70f06155c01481af09ae126415ac2b50b1900a65f3878b0dc60af41db87830aae2ccc1ed8093073e0f6459282b703fa0a1c336871500521dfc1bf819f0eda05843c38817048e15cc2ba851307d216e42f2877a902f1b8c15e81dd063a011409280e080531b8c24d88730dfa09bc0cb8817005207721dbc6e307b60f7c0e182b70b1613a20b0ca6302c223bc3c58883076e1cfa531ca630ef623bc3c588830e7e1b1c46383b682c3298c3bd88830e7e1b8c3a886a9079e024c1cf82c30b362aa42d7883f0b5a10e4219877f0a2614a432e86fd04de066410d816103fa1c540a887bb018203242fe4a6391de1e2c441873f0bc623bc3c58883178e1cfa477c5c10b4e23bc5ed85e694ab1b8c1ed83d909e22f02477c8830e7e1b8c15e8b2b0efe1654441873f07b60f745ed84130ef6105c3b683e911de1e0c2ab896f0aea0b74123831e94130aec157493794aa1b8e03586e291e30b2418481190b5e1094555488391e224dc3bf828700d6220c3714937979220fa478c8f10e56166c49b883f0efd24de49b89918f0623be03588ef0dc524de4c888f10e56166c1ee83df0b5a16bc49b89e785ba177249bc71511e21cac13e859b02321d4435483cf05920c2421289369327166c41f499191e21cac4d2878a91e32c6c3c5899305ce0b943c589910f0617443c585270a2e23c42ca87510d520f3c4d083110b5e107c49b48f18f160c143a886a9079e0494478877b02821f8421988dc93272c6c3c5859512de1e0c4c8c06b0dc60f6c0e18a6b16561dfa477c1c309da23ba478c78b0b4e0f641ee85e911e2124a3a6c52716dd05860698a6280d701ac39f8161073a0e7c1ca874d12aa0a344f082dd05ad1d36035873f07ba0f7c4f089e305ba09da035c06b179205843a68715108a1cac13e816100d61d4435483cf073a0e7c1ca85ad0a4e145c3dd82970ffa02f40b48179086226444a9811102921dec0608b82932301ac3a886a9079e2bec574474d80d6072c4e88887006e2f2c5f089908a8b149c21f85b2876f0e7c1ce839512aa0f741ef82f50bb909e6116800a84ef17743c54161873a058407941c982aa002a0b0c27700d607240b08b1b0f15072629486fd0a422f743bf416180d616542e085290dfa058413c878303922ebc4b741c983961c54289806b0a421dfc29486fd076e024c0e485950f0625bc4d081230aae163c161829905ba072c13d858709ae08c415b82c1060a037c0268bd0876f0e74048839f072a02f406389530cda01dc032427980d614843bf84a709a61e2c2ca858f07b60e7c1ef84e912f206bc275876d00a60764131824f0ad615bc2e585c906de048c4a3427780d60f741ef85d1177105860b0839d01e209e414482d50396024c04883b71412033c080874d04ee279a1dbc093073e0eda13cc28905aa024c1cf8279076f056c5e581fa84f31cfc13080910396024c13c81e900d6169c3a883cf073a03c407a83b70dfa14a4567820d0aee16cc2d6898b0762166432c43b781220e7c1ca874d00ee033c1108bd90a89058616e82f113c21cfa035c78717ca1cfc5d9878b073a0e7c1ca806b0e2a274405e816112a621bc3bd85e5041711442dd416197ca2f3439f406b80d61cac2c789ad17ca1cfc3c3839d073e0f641ee839516b209f442789530dfa2edc3bd899d08ba1d4435483cf13661dfc0bd8b03053603245f18ad702d62e2c57885f7076e02942fd406b97ca1cfc3c387510d520f3c1ce8093073e0f641ee83df05862ed4178828d0f160b5c16a81e917d21c545f786fd03f6095c0b9815103aa076c07880f5176e11743bd804d00d605843c18557036a15cc2958a8e80d705cc12b81d50462076c5f287870ea21aa4338804d17a2264c234812d018212142fb83e70c1a01ac2de851304152fbe5f2873f17d21c54178828d05ae0e74078878708ba1e1c2de89b30a261dfc5f6c17b17d72b8425e4be985e20a3416a809301220e7c44389d102b600dc3a681fa97cb1e1c4f0839f073a0e5416e8be70f160b9c5f2826107b20f744f988930622254c092845717d212420b0c3db07be058c0b084e897232e4414f4be98d520f3c20d85bd0eda144c029857303b227fc2ab855b15d72bac0dc4be787ba0f7c2ee4be584c2262c3bd4be38a2614842de878696370f741ef89269323059c1ed83df0efe06ac58d815902be26424e0c5f30ab627025f0c193034e19b25efc173053d) (ReplayFast.packedGroup 6 0x1f1c06386b6915316441498baf0f1e29c422488a8975f16445d78af90d992ebe1a4857d094e20ec2758167104a0a6c29b853d017a031c4238952974b164407a8ba10f221e6c17c84a7167e16343ba828f0dba0fa41aa80d1081210c404985610bba118c2404ba18bc21f6a52ac7bd0f31271602985910af20fa44e2895106e20d7419c864d0c8a295405e80c908120d0421883b50b5529564b38a5510d520162c78793100a1e7c55a86d110ce1d443cc84a70b1a0a3414787350d022e2e3fe835501a22d4621884088ea315ec3a848058b1e2d443cc817b10ce01ac3bb87670d660e7c06380c1100a1b425a8c58f10ce129c2c6828d0e6a213c5ac87070da2260622e89b280d701ac20b835f0b1a2604147844900721a0237ec34f0a8213421cac40b06960cca08cc6fd02320e5420a8b8311ee1baa37ec119072a2d4423985910e8a1054209835906be1cec0298855017a031c35e84530dfa0db25c1c5df04152d462c8857d04c227344f08311053227cc14b811b01b205a40ec804104622baa13bc1f70ec904662bc827716a21bac3728119107e1b9a08cc5910dd21b6409f86970db61b842bc857d094e2c5436b8311023216bc21c843315552d462be8b5117061ef43a14b8396a215f44df87bd0f192dbe2be87bd0f2d2d4e20b88f696a3164413b85790afa2d443a0878f094e2c5439682990192030408c89f313760a5c0b4893896a316442be89bf0e7a1cdc34f87470e8a129c58a87210ffa1eec14b8439086603045b68aa90cad2cfe1a484eb082e0d7c1c0837b1736017a590c0110ce52c7e361828f0ce62c6e1aa8b20962b0a342c64b0d94e22c26203893d886202f446d42b58af213ac25387d1104909de15a82770db21b9436f813f16121b9c09f8b11153604fc2be831105320c2c14b814104a20304091817112792c262c886e90afa129c2c6828f0cfe0d5443f8b0588622ba614c8ab3817a102213bc2770b221d144df878e84ef0ad413b8ab30f1a1d043b7817b17562182559c2b504ee26fc3a1873b02f61a7c39b839f018e030435e880595322e2a13bc4a7100a1d043b780530b1a0a3c009835504ee2d4c3644805894e26fc2c6828d051e1c84360835516b22d4c35e42b5872a0a4c15a86d90dca1644402813f0dd2105c2098475115225da15ac293082e164415a87450f1e2acc3ca8ba90c7a0e7c55ec45d018e1b32559c13f082e0d2444f8406856b0e5420b82930afa0d7c209847511520ad4559878d02f618f422e86c9018e0a6a15ac74302f618f422c895f0ac212b415a84e8956704fc4bbc57b01ba02f40638815080e1b2c3ac897691530d7c20b834914e213ac203845908ba24fc40843958b1e1bb42c78ab3082a0e5447b879e872b163c20a886708a21f642018039017a293c2c68395094e22a2559c58f0e921e4c09f8ab3082e2af2559c58f0e921e4c09f8ab3157b29d43bb4ab38b1e219c1af8413130210a43d18799152f05ec31e4a638af220fa11dc23b0fed0f3e0bd83ce94ab04b44a34a51801e004a505c79308ae1b424c8c8a71571243605e8339121924de253819909992436218840a920305ec3ac87db0f2d23de2bc857d157923be3b986cd018e21aa473c8e911ee1b4a471c46315352306243841f08d9229e0918a9a8473114c5384029805208e23f7c0290fdd220e0148ba4908700a45d048278052282a057c029015d204e0148b50902300a4582480d8052238a400c029167d09b6014826c8f8700a43e147c18052229a007c029001d1ee60148900802300a400842f780520bda3c5c0290f811e1e014880c8f0700a4413477f8052204a04ac02901291dee2bd85b90fda144c3cc817b09790d1e02d8347163d1db629d84108ea305ec559473f80f608644868037022d0d4e2a081a506a6134238ac02908561c52395c0d107411c5600789c88dfb0ce420546e3805e0d5a055c4ed015500e6201803908091b1e01488e68d53100c202880114a102ae2538b0d107202aa336c7bb0dad18f62be84050b8b02f414d43df818217f21eec17304ae076a1e7c57d052d0e7e2be839d82f60a6a1cac57d05350dfe1a6880a861b00a431e427782622302108c3a50892024a0b0c58d0806101401c8a4e81271b3c22d844b13e1024622e844908b2254a035c4af06be105c2098981085229ba014c02902c21e1c58a858f0f1617845f385df0e7e0b743db877a805301ac38a802902c21e1c371839f072a0aec1438a970b7a0a9c0ce8548805301ac38a802902c21e1c39f845d08a21b1c3bd813904ee0844371809301220e7c1ca872b061a091c12d86fd032a1ee410d807d001a07f213bc1610f0e1174363873f08a21dec2da82770e5627941ee83df05ba0b8c5e1430d873a0c3213bc1610f0e1174363873f08a21dec09c8211926e1bf4421825b102101ae014873f02c21e1c3a886a907ba0f7c44182dd06fe1cac13b806b0862117422886c70ef604e4188825b04a21bf41e785b50a7e176c3bf878b05ce0a3433682d5090e120c57f878303d2171424d8210879f05843c388ef0b7101ae0b087870b7a144c035888300520f3a1ecc13f111d0f3e16e81610f0e23bc2dd406b84ee220c014873f02c21e1c03586a9079e0f641ee841b14aa123c3bf85df0f160b9433687831066155c0b889210ae606dc1328633131909de014873f02c2)) (q (ReplayFast.packedGroup 6 0x4645084161816a0582181c56306061772531c04115d528fe092887e932314e426748f78a5601a410748cb88ea1772453c355034a133a433c3e106e1201e0cc8806902b0d5436047b5801e0044347477b83ee1442387c6ff0a7623ba354c53f099d15f60e384e480e3067c038803c847324c41a74161825e1ed208cc4ed107101ae0b0806b10ce16445c1879b0232298c3ca411982c201ac433847302320a4c20a841306c20d2411c84f114e2101c227844501ae2044254883882c30584354806b0afa0a6420a80bd018e1f7436746a980d6105447b416180d605842c58451082a163433cc4af14dd0ad62f0823a835b031c06e406b80d615e415a81ad0b221aa43ca8679107e1e6a33cc5910cf11aa60d6859100d60ad43c786790f36229c3b987810ebe15e42be83e9053202f42d78aa908621dec55f46798afa2e844f786cc8af714dc26741ad856a01ac08c82930af6070c33c82bd015606b435487908af70ad4035857b0d5304642bc857d03860be415e82b70d8e0a6414b85af017a059c21881dd081200bc527457b823201ac15a857b09a60a4c2be81c305f219e415e8b330d8e06b43b186b10dba1dd43cb801507d20a64060829702ce05c40ee85fd008a194451f41ad857a070c17c86c7166619e42f08ba111962ecc2ec8325029a11d420680a90d52077422c800f035918f62c581c309ca2cd4587457b89da129c41c81c305f20af450882b6856b01ac08c81cb0af615e42be8591056a18f439e87370d3e1d043a286790e7629443a18af716260a6414b85ad0b5e2c04060817108661c3a31ec2b50b2218f43c7813f0b221e043af86af0af220fc3ca88a7102a1dca453c41706922c3240ac87f062210e42198aab114e0c2a31ec11900d6070c15a85790c7a20fc3c68a6b081e23da31ec1190cf2072c2c785790afa04fc31e8299062202f4064830b0b5e10c458f46798386105c1af84ef0826139449f84750b1612bc4e48347001d0dd6202837508110ad615a81190b221d143a38a510e861d0434f87370afa0a6405e80c9018e030435e845d102a0a5c204841702e20ce439d85fd07d2194454942b58b2204640e5858f056a1e6c3c7813f13221dcc06e887f062202f40648431165219e420449918b2215f420b8299017a031c40a86cc856b04642bd857d13221e4414c80bd018e1b2422e88c906720ad43c68b3f917612ea15ac1c309da129c535880105692c2622c88ee8cf326cc19c86790615264609f806b0afa18f45848299062202f406480c706160a5c4eb8b3f045204fc4e387630f2e1dd4132817113212cfe09f8b3f0862117424383e90d852cfe08c81cb0b1e2c7e20483390cf308a409f89c713ae099458f81230c2e19e4236841f01c221fc3004b1f8af62a6c24287710ade12ea584c1190386105c1af84ef09ca24fc2578a6f01ba031c3b44a5189da129c41c8a50952f1da42044a518b1a28460e18b0f14d51da6048809280d7163c035811910ce070c15e87ef0af21da43cf80ab107e1e623b4c58f10ce046403587ef03860af40558799164a1cd42bd8b590da211742de851309760ce446480d116b61a02035c58f0ed21e642bc883f00d5271620b8b9c80d7163c3cf858f0f261d2409f886700d61ddc2f585bb086221fa4bbc45910371124208476990ce18f62538119038629ac2768839056b2c3c2c641198b1e046415a86ed05f218f415a87691036298c373481b856a164437484a70dca1da455a86b5167e2c5436b8769056a1b7c37285910db61b842be83e9053202f43fe8aa9086210e421986570ef71024327833915251da615a858f0dda046417c85910dd21bac2f08bb30bb211d44d3837f8bc22e5a15ac11906fe0be408c82b506fe18f62f1881a86ff0dfc15a858f0f3218f422989770da118f620a8a9687bb10541a7840286ff046415a89c506fe0ad42c78867094e10542c6828f0d020d54584803886ff0ad408c89c502320ad41bf858f0f3e1e640bd8451082a18f21bfc9c50b1e1e7c2f2837f0eee014c3bd83dd0e0d0dfe43384a709d6212c1af89790ed214dc1bf416188a210540b049c58bc62842477c00f0022004a454c17310c51d4619984cc879f1b241cfcb590e5906a600781a8873b2ad436642b5873a0ad41cf8579079e2ad43a886ca873f0ad41ce8579073e0f3e41f878c873f0ad41ce8591073e1d443ca439f873a0ad43a8839f138a1dc21cfc751082e2e6c5ad868e856b0e742c883cf056a1e3c36484a7018e2c543dd872c856b164455a86cd094e0ad41cf43cf873a16441e7878f094e163458a828f0e5a2e2c009434f86aa0d3c402c01106650f3e1ce84b50b220f3c4e28b530ee50f3e1ce80f5094e2cfc1cfc4b5138a163458a8b1f12121c9a1cec80511522dbc08c857d17420e7c364878d018e0e721cfc119174223bc1e780c7073e21b43b843cf879e1b2a477c1191742164447787950d9a25de063839e92030044007869291df105c1af841308ea04645d085e112ee04cc5da89010d96116448948a9900a04642be8ba5115227bc36748a98b22046452888a911dd29462f08baf0f1e129c17c87f70b1a17642b0828f08ea2942477c8ef02312ebe22c853d0b6d23be2f08591175e11642248bb70d9a04cc4774bb7894e2ed4063886d16b22c543934bb592a62ece2b087f6975f15f42db853f0532) (ReplayFast.packedGroup 6 0x14bc42442b38e861bcc0bb86d8821f034c14382a90566043a530c08f03f90ace15982870b7a305c53085070b1929861438a6114dd305e15985bd01a61ec2530c2870f9a034c65f8846821f0a1c0878a6109561632530c10f0566034c50bca610811043e65882bb05662f340698409080a105c1e28c17197600345d183570732332450b8ccb1992285c1298311024a043a65dc2b301a610241438cc500761f3250bc7050da632ec6618a1699971b9c36b8cc70dd533263a386f30e421d0c663c52f0f59331615980d30ea5305e15980d30812318c58a803b182d330e5808acf0e01285e37f87050de226f44f98439086626ec50b4cbb99761e4465e870499830a1c4e440ad850e0aec0564cbf92d62e6265eca350dd532ee2d7859b0de21cbc64dc52f0b650ace143845b0f9a25ac225845d086229bc2c6850f05661d9436e87fd0e490ace143889908b6112c229845d179a003c2c6850b0566326a65cc83b0326069c19a48f18b3623c265bc15902ba0ada65ac28705720ada659c11b01c132c620a8ac6995f02e42c44ca1994205fc55d4bf58b3629125b5c44b16d524ce03b803d126607dc10c48018a722fd23a8c19910020cdc3a84cad833215ea551c08f04e22a8a655ca11055532a6196832b16be1d2a653c45b089623ba652c6570b322afa650c92b1941328e1d6865899430a640608bd895b3061456c4c9f8de221ec36b4be1851a2f8264ec6b510f61ada64dc5ed0bad029e08a80a7022132662c1883e992f0bfc146890e992b0bfc15b47a7850e0aec3d34c93886216f24fcc4790bd524d64fc85f288db24d4236490f8bae16ec4878b970b721414537450d8a1a09042b24c9182ee0752647c8710dc9323608d80dc99172b3c5e28a270fc1322621680f0990f153c4934c85905a03c2067c0cf0d01058e0b1858c9907143452b4c818a42212263fc9b10b2a1e1263eca39097d31ee03b821e98f3045403a878698ef0a345bb4c7582fe0a7a5eccbd90bed31ce2c78c1e95bf30bc56f4c71961216ea637c039080620161a1880498db00a43494c6b8aae3062634c5eb0fb5319e28482da98cb05ec3d94c6385121f321eec41d07b931862198c5c96ff0a1c5bf4c5f8ba2237456783b90cb13176299851f0cb9316e14682bb1131316606a801298af128426a4c559576314e5b680c1123931460d78922989f034408b4c4d808600fc1b74c4b81a2004a624c3d10909311e1e2840a988b035436e4c4381aa1a42620c40300720cca61fc289113130f62968ab098770944503425f84be04d2441c8830b7930e6021804109b118de31b868c941f04c44498a0f062130161958331097e1d6a5f0c2bb054e0aa43fa8c04978f143c0b184b296cf161c25d480789da201a016c3990059009e06280268407166c10141eb8a3207aa19ecbe1178d009e19e802680fb0e6c03e4a39866228e22e1c02916cd07ae2d181ea8af315e42e1407180ae01c21a3c4ef068d21462538850926f13b449b4bb9889a26ca42dc4ab10b52c262288b0897470a2c5d143c5878a2ee261bc5830531201e253880697af2f5c5fc8700986b0a0414c4c33807e010434b826103b130c62b98575075e0fc2617c265026b04d41884c2d827609941874c1f8b2a172c60f85ac9857150429c89609853141c2594c0d82563032586c309061609941288b0c984f18cc0db4c258a7a256a590c00f1641308e28985d09843068445f4a078256281a4fdc9ff13f5307e2b58308983b302460388be98370cac19884ba80cf014c0ec402780ce060c02580269833096c53e4c1782be0cda60ac32d0662135247ec3a511f9304e35a819b0d21284e0ce8a1298133024608c1950316066c33d4c098da606846044bc584922f12607c2bb1081303609d861298170aec3754c09831e19fa5fcc45f17f1277637f828713ba0ab2603c6b50da600a4067867e980b00dc4e44c03850e0aec154487b850e21ea4a0c2531281300615d87f497ff08c426b4bfd886216ea5fdc54312bd2fe629e85bc97ef01dc3604bc5959e2f121fec92b07fa1622235c67d08d52fd625484ca97e7117c5f8c5430b792fbe04e801b15712fa62cf84650b992f9e1d983b909812f960b388f2974b0c4456e8ba4961b04a456f457b895215ea428c4ed099901f629d81f710a2086c138807c95bf184c2fd8adf16192f8e29283e912852f861eb83d50b9d2f760cb81e097b709a45bc4bd9925605b414b4bd792b6265c3804bd1895e2f2e148858c869b0d342684bc9834a1b025e3caa7151a172a5e1c5cf0b9a167c553480f831e203a5e0c193034e1a4a584c449161104be0978bd6977b0d3c2044bb9806a0d5a5dbc28916b60ab424c8167097d2d6e144858c9427069c50943c1878200ec2034acd959a184a594c7bb0e6a00a45ef870682c31eec0b087b2849b093456ecadd165109361268b5306162d6c1884bb5876a2bc25d2c25f0bf52e764398706973706fc0ee4b4d83162d325c8c5f30c6206da0b0c02104fa0b8c2d082c9141a058418445c38afe170c26b49a98b4226a25c5c78d1707069c0c9801296c70a3416a823d856e08f45b14b6f94d21cba5adc25f13192d4e09481350bf52ca65b68b0c95bb0a0456e4b1f85ce297a586cb91052d2bae2248459151229be2c6800f00220cda535c5eb0b7515f6257857c942303544e441198b16)))) (q (q (q (ReplayFast.packedGroup 6 0x22ec5fc8acb120201fc42380e501da0d24398877304fa16841f48297192a08042bb4d119a2234543984d1199ae344437485bd0a7a2b2c42e86929a2b2f045ac871a9a2334443668d1513661c0a68acbc10e36344e0b98a789a232f0438d8cd7132e26cc381884f0e622fe44808acb01da01fa687c10105e53436193832104e61dfa685c4ab1a130a3c2c64cd797821c6c66b8ce791461cc266bc0bd17821c6c66b870319ce1e6c683c52919d32bcc14c4ce799ae1c0c05e83d90e8a16f444f81330d9a034434982910a262f0438d82f1125a21745ba89010dd214f40b989150f29217614882f110b9335e63686cd10df02f44374c6d81a231b2669c02908b6112c349890100ee334a651c7c305e607c4081821c992b09f416643fd80d60ff2066cca1019931d60648c7480670e645b580ed006601fa303c6070d19322e2cc84330b5525262948948970f0a245c34c618a26241262fc53b12012216144888497c30354157423d850e0b545f0823c982f1b1c1934bc1982e03543498bc1183f0ae44b5c28712d60a9a60bc9d117832f043a28287021e1b3444986e90576307c15580bd10ad2f063a28bc1017a034c42b86cc9783305c3c78bc10fb21e6a62dc51317ef0ce42604bc18e8a1e743c0875f0d5e336c3988bc10d9a04c446e831106162bec2e883b904520b9c645870317ee22fa5e0cc6318b62f043744c178e8a317c3a28c17050e0aec44c86cd192a0354349818b1082318264ac287057622643668b9318c3335c3984c17982e1e7262fc13f10e21ba260bc745182e1ba408786cd189f04e44384c3b9976279260fc18b03361a4a60bc2bb0e8a043c3668139050e227c15580ad0b1a062c19b4bc197ee1c0c5208bc10f292fde0d0818f0d252fbe0148693179f01dc6274bc98bca16fa42ec2bd10b92bb617981129597265c1aa8847001d2aee2948aa90b5a16cc2bb859908fe328a421c8431405299e2d78c610b5929060bb8c1691e309f42cd85ad0a4e23c24bfc13f0f1e04ac61a86cd00d61e043af86af12fe281c55d8ad90f2a0f74177859b0f761ff413e85ad19ea0ee40ab8c7b0cb125fe22982df0e6200a43c18a4101a21a4a21fc7810ebe1abc0638131086e21f414c8311191a09f41148aed01c510de09880c710fa0a6418882e705ca09fc14f8bef01c50f763c0875f0d5e0f74366813110fa0b9c46e8311087e10dc55543dd80d6307c171873105ba114c07a84790f021d7c46e85d107722cc455487030cb2241c1ee48b395b22aea40ac98d061630ec18446f78516062c3e6461981a6300a159c13d009a121c05181da84ab095438580d305661bcc5d18ce70fcd13f61a48a6685671d1c0e582550e16034c15980d312fe1f9a159c1ff0e860acc29785b11596130212ac8b304aa2fdc3a184fd00522f240148cbf0c322054204461988b6112c67786f689fb1d043a3872119d209f42cd87fd02f205a42d68439086601ac34f873d0e6e30d42fe87af0c3213f42c448b384aa1d1c379874102e61a7c39e873711be10e42198297053e2b3c13f828101921eba12ac76104aa05e45e7476182d209fc14b425588f22fdc3a1874701ea341c379817319d20a7c05e876104aa1cea3b0c349116509560b9829704f6072c14982c100d61a7c39e873700a621840eb8255044e06bc55c8c9519661d2446e876118bd341e3ee80bd197e1eec01487208fbb10543ee4d0382e62bd213cc7fd0b3609f45548c350b5a149c32c8425059a09e41644c35818230d257ac52915e92fde0bd874715ee33a43798029197e340c5fb84311a0b14842d84d0395ee1bcc01486c1024a05ec29084bd0afe16ac0bd801516061a7c5f3852102d6130453a8af097ef00a45fb81169483051c5204d018b3609f403587fd160216b41dc8659096e31ee21085888def00a437b8c7b0d8121962538864869b13c41a64cff80d609f42d08588905703b408a8c7900ee24ba280cccb004220ac16485cb0a02055405a800a99fb11cc16a850d0bb904d65548afb0a8a1f845558134900b0d2c4024cfb81e20b62563cac70fb133e638087f90e052fee5fd86f298df12c46374ac7817a114420d84790f46082c3f585df0f3233e438f8ac70da204c444983110dda21ec12d870699f3100c19c87bb12261cd40bd81810dda1c1c2de85130976126c3ce88d5188133de008800f0c930ccc201463583720cfc324863499eb008455c4cf38ab206d426d4cf184c60762677c5410a72257a676c17303a926d602789b499d7144c5be4bfb8a762fea674c7b30e41339e0d086c099cb05ec0eb4ce384c6093c3f04ce18b2e146c2d54cdf8c8e198a66ec2d50a1a175a66dc2e318e533662c6828b1881335e17189e482430bac16481210b99081e103857499ab2b3c2d984390cad315e2a88c5699a707dc186821c85e71f0c0f882f299a3064c14582ac903b0a1c15d881c999f117453841f983f20b52666c0c708ba1af2665c2e9058e08bc2e542a3854602f40b3829f0e150a8e01b82a312d61b02662c399074a1522661c86b0e75324612b8c90951b17242e78229151932fe06886c0819b2b3c55f40b781ba038400c80cd017202dc2c4446d827e120c09189c713ae11b265dc13f087a23744c5822913ae231c3e48487138e048c05182ee996302fc0714c3d9812221a12fc59504be2bec61e85ac982f) (ReplayFast.packedGroup 6 0x8f2432c4d3178d1436269850c80ff219403f497989a6337249fccb900fd24de2698cf89253134c4c246798cf201fa48fc4d318512236446807e9117222c03f4807900e01fa428c85100fd24065e8807e91f7134c5b148d995d601fa46aca8900fd1f5e3eb807e8233046403f477b8ef601fa31ec63d00fd0c0e181807e8d131a2403f48cd976601fa425ca5100fd20ee49b807e8afb15f403f4347868e01fa055c0ab00fd1fbe3f7807e906b235403f480b95a601fa3eecaef00fd1f6648f807e8f3b25e403f479b901601fa3cac99b00fd1e3e517807e8a23144403f478b927e01fa3c0c92900fd1d7e47d807e8e8b233403f4731906a01fa38dc83b00fd1c0e425807e8383070403f41bd837a01fa0e3c1c700fd0d7e1af807e8ac7158c03f45618ac201fa257c4af00fd070e0e1807e89db13b403f44ef89de01fa275c4eb00fd1596269856489d313a403f44e789ce01fa271c4e300fd1396272807e89c3138403f44dd89ba01fa26fc4df00fd12ce26984b2895b12b403f44a7894e01fa279c4d309e50d86269836089eb134c27a46e9834612a44c846cd9066009425d46af8192296a31bc13d090d015e02b8bdc8a0318dc2af443f95f62aa456f43dd8bae176410588d919120b62105c29119120b5a03fc07f0f1e2f0438d806b0ebe1abc374874507ba1e6c10585df0f3a1404398843f0d9a0f743cd86e90e8a01fc3c78451051a26cc5fc89970e0624043d082dd16ed1cc61ee879b00fe1e3c5e08795087e1b3438d829d0e062b9c67387d8887f2f04374843f0e890f7603f878f17821c6c3ee8bc10dd21c6c14c8583107e1e543dd87310b4e0f72374c78b0f020af4374478b8f161ba43c0cbc10e3601fc3c787810ebe1abc4bf879b08a229cc3a282610416177c3ce824d13c61b343988ae70e062a4e0b9889713b60a7a539c07f0f1e17942dd497f97821c6c3c0875f0d5e340c554870314e61cc44bf874515261b3457d8adf8a8a2b7432b4a9380fe1e3c0a4845317dd25fe5e0871b1a061c0c554826113c2224c4f9897f06211e2e5e0871b0f021d7c3578a930f361e2c3ca8c810a4206140b885ad0afe16642cb8c35097616cc1d987ae8f172b7c398878b15260f763a28bc10e3601fc3c7879b07ba1e7414682ff19f92b7e549879b0b362914549879b14e72f0438d827d0b3629cc06380c900fe01ac3c0875f0d5e1ecc2d685af1552149c32c84210b12055c13c4a938f161d145e0871b00fe1e3c035875f0d5e082c2ef879d15261406398827d0f761ecc17185a10f421402549c78b0e8a082c03f878f0bbe1e742288bc10e361e043af86af15261c0c4d9879515ce1b340988b0d152a0b9c56f4ae780fe1e3c22885bd0a8614ec4808c6d10552a4e3c5874503fe096c3d0831105ba04c414686cd0fa62dd416a89f594ae0ada48bc2e30f41082e03f820b0f1d1e2e5e0871b00fe1e3c3c587dd817a031c3ee86cc8f172f0438d8299122e2f0438d827d0e620bc41908bc10e3609f4398807f0f1e0bf43c5491797821c6c03f878f0bca178c3cd879d0b2a245c36680c714e627d4522870293eb2f0438d827d0e6201fc3c7826f13ea207c3c54a7397820a6438d49f597821c6c13e873105e20c7248bc07f0f1e17943cd85e30f3a2cac3ca8595029216b428985290e06066413788268f8b1684280429d8f8a0604292891680ff0a744fa807f08f21d1453985ec853b01fc5738a93053a1e6a573c07f08622f0438d8299053a09f43cd873108ba211436680e5026603ea560c2c1157b0bc414682d4955f0fbc131857695272f0455e871a94e7117454986cc93eb29cc36689f50e8a2a4e5e0843f887e1c6a4fac07f13ea1e6c22c844912022f0438d8a730d9a031c14c827b04fa1cc42dc82f116e929ce4fa879b08ba01fa4fac07f08620a743a2813f0f6e205c18888dd0ee70944560846c853b2f0438d807f08622ad436687fd0b661cc4289852919a61c0a03fc07f14e62a4c3cd407f80fe1e5466b829d155e130214eca730f362f0438d806b00fe0a74366879519ae1e043af86af02ce06045d487030dd230dc1828ba104de1e7442c87d30a76240420e884710560ce439889f5135a26741f3877312e62b9c1334c3797821c6c03f879502e206145d487810ebe1abc3a28831027e1edc4c58c35045217cc55c86031966048c54d805494e701fc5e0871b0f2a148464587810ebe1abc539818502e22aa42d98439186a1eba539c07f17821c6c3ca8a730a42322c3c086af173e16c425e80230872030451c4a7380fe1e545398bc10e362a6661b883e94e72f0438d807f053a1b343ca8cd70f361eec53987310e0620ac2de8bf318bd2a4e14e8a990d9927d65e0871b00d61e043af86af15ae130451d84bb030215fc3b983e906e215dc2b8809d045625a454d85cd0c4e0c1c133477391721dca1cec19717b50a765e08af90e3501fe5e0871b00fe1e6c1ce8cd7053a1a4e1a48408853b01fc3cd84b517821c6c66b87810ebe1dcc1f489f50e061a4c398827d0ffa166c21c8aa9157e191c3278a930682008c012829c93eb14a42bb85710496322c55485d10b6610e432a89f48d2700a45c28692959b0b8416f8acd0ff93446128830710fe2a6c21981230fc11aa60cc86a880ff01fc4d9874507b21c0a03fccd717821c6c4d987031a221b345d0879d132e)) (q (ReplayFast.packedGroup 6 0x2ec3728b4d0dfe03d45b9875d0e8102ee08487170516054406586ff0a521de43ab86ab00a6095c430816702ee05d43c681d9129206bc1f2891903d21f1c36488e515f616b4554820d0f5e160c2c080f701f202ea3e3c0cb0dfe042438b82570a5221840b387918f22032a105c1090e2e032c37f820b17062d343c68a410dc9082e105879b8d92032c08487170dfe14a43c8c5ad0b36318c396420b84161e443c64165838e05923c8c0f502121c5c06586ff16e61d0452086e50ebb0afc3f8420b8dfe032c07a81090e2e14a43ae84f109d617442d687930b361cb4507820b0e811d7625587fa84170bd41058b870e6314342ee470f95e61f1a1d6c4310b65042606586ff0ef21d5c35585291a061b94650875d159e16b42d987ad0d9216643968657101a0eb44a187408197032c38b81090e822744084874101961c5c13bcc1f18b1042608486e504ee032c38b80d30c33224c364427781961c5c4ee82770c32260c08488970dc91866065810f0e2d09de08486e5060a1e446348983112d04260658717021221ec37f410982121d0413b8b728b8b153c0e1880a84ef032c30c8716841f004c5a68be08213032c38b8b4d110d032e3c880cb041e042422485bd04ee1b941d285c507320e942a48299017a211c371c3550bd7130c56a45c58e8209ec13e872d057a0bc44fa8abc84ef1bfc12b817308920e941cc82770b8a15242de45c58692211c2dac0bd17bd042610780cb02121e4213bc8610edd042637f874102121b9413b86c908ba2034396827d10d20a643c680bd132e2ef213bc0f516b22eec396410982120a3413b410984ae1d040b988610ede213c3968845082e03c4084858d0fa6141c4024277909e1cb2126c5370ca5083e3c880cb04ee2c243a0824d0dca26cc3c685bb0fd6083c36482bd16b21cb4288c28d05e20e7e4458c51056d083e3c880cb0e82083c13b8b09049a1b94137885911de2ee43e9878d0a260e7c25d8339108e100c6258379857a06ec0ee81df06f213cc1e7c4af1a110e7e3c880cb04ee1d0412686e504de083c42c88ef17721e34584849909360af40e18d0903ba077c6258c4106f21b8c2044375817a211a107c79101961d04126820f0dc909de3a083030a761f4c1e7424d849a09dc3e986c9073e0c0e0fb8abc84ef2c242de424d8a2614fc29d85430f1a23bc109c17b15ae12f419c85870b8a211a065c79101961b945d582770dfe1aac3ab877913c20c4416e811b04260a5c0b3817b0f1a14fc181857b10021f4c1a486c909ea0934458879313761dec3964303961226ca109c27b0b0e09f43968911120e0b5458485bd1366144c109878d14e612f213bc1730f42225c3e38a51053e076c118811b04fe0a0404d80191271083e0cb81890025032e3c8820f01961b2413b83030dfe0a74517878c86071e443e9845d106a2fcc29d8c4b105623ba13bc20f01961b2422e83050e5a09f414b87bb02ce02f40e182770f1a0a7437f85110a2614ec2a1830311de13bc423837506722b2427245118e5a083c13e829702ce070c13b878d053a2e9437f430388ba14ec2a188ef108e29ac1e28357022a2a8c2168303012909de403807f0fae1bfc2898ad28197083c13b872d0196201c37f827d185e1e8409482970f760b7c0bf816d15bd032e13e86ab0eae1de43c687bb161a030c0658c2f025224ec14b4277841e0c1413b85eb0e1e2c242da87310ef614443c686ff03d2096c292818104111cc629b84ed00fe1e6c3988b988e1f16f435587570ef228bc3c6829d161a1bfc16e8543106a1c3c1d0828d162a20b426e858d105a0b5426f85630426015c04a4a2f89da129c41c8a2f0b1909de07a85b915d62ea2107c1cb041e09dc2dc4ba98dfe2dce12d8983062109de0e5820f060a17ac5b982770dfd04a61708129061509de2de8b09174a09dc3964ba58b7a2c243e986c9185e1aac3ab87790f761ecc01080c302ce2e943c68b0d05c224ee16f893a974b32b44098a4f12612dce12d831102621f4c3644b638d561d5c3bc8ab895bf030c49c420f860a1aac3ab87790a262b7c2f58b630dfe0a7412d87a10f1a0c442b98577023614dc29e8551046a0284477841d0fc20ec4106820f02aa05fc55c4b638a2607fc29f85430f1a1c3c24d84bb0672211c05e87bb0e5a2bbe3b28ae790ca2c5256fc51315ce2b7a575c53b18e12b9e06387db0d912b7e03586ab0ef21eec39682990b06161c13f8c970f26155c59784d70ae606dc132863310292b4e2a7825b0ae52a263bf82d68cc319846184a7382ce05ec3c6853f1366088452dc3c90e29294612b8cec945f0a440094a278ab22ffa458cba515ba2d4a3d5c04f116108de1908237015d151e0f9802911fd00be0688355007600bc2a3830d126509261248259144d080e2cd85ad0ffa080c2128c5c849309f414b816d053226f467a82df04920c221dec3bd078e01dc082830d0e7e08843d581f105a600b404a462788d2189c241499b882e104a4c2c98509a61b724c2ca2f0d46266c3a98909130928be51787fd130928be2188753017a26424f1cb01186a2bdc41485af0b660a5c357859902e22dca269ccc109a5266e05e80d310ae1a424c2c3a3072e0e844c2895489a71a8c2d384d3132326143dd8724930b0cdc58a497f84ae15ca269c3a3017a031c3b48752819b1654066423d89a6) (ReplayFast.packedGroup 6 0x21450a86670afa069c0c983a08afb0e34042808b07060e2c0448a15068e1dac2e38713110e15f439e4667871a021404583830716022450a84a7068e1dac2e387130cce1b84276819d099a01fc1e185370831199e1a386670ed515f62be89cc8f0f163c2e4457d84c2096c37088070df50d1e3bc873d0afa0d1c389457d8ef21cf41eb83d10afa13bc39686e08afb1de439e8787082e17041af84130f1603542be89848f172a1c202847708a11e1e3c387888cf319e466c4787882e0d7c2be828708261e2c6208a110852201420347798ef21a9e35385b88ef711442dd47798bca1db63b688bb14311dce2d08cca824316840904033889600ca3a0c041172117b615e8c168bcf112c5b4447988f2179a0a6c4790299053e23c814e88c311e4230449588f217b21fcc47907f111de23c84768027125400944918922004a249c4930025123e2478012892f125c009414b8296004a237c46f0025111e2238012888b1114009448b8916004a20ac41500251236246801287ef0fdc009447188e2004a239c4730025113e227801288ab115400943f387e6004a229c4530025051e0a3801288af115c00944898912004a228c4510025177e2ef80128bc7178c00941498292004a2f2c5e50025106e20d8012868f0d1c3a086e08ebb05ec3ae476f8a6e20923b6c43114351d762db851317d51d5e29e8794883300440078668868f18a42e3876b0fde0d1c00989cb0e790d1e31485c70ed613bc0358757136216840e18729051a0d7c20c84e5106e15f42568669068e29ba272c35f09c91d5e2e38ac70ed5171e2e386a78a2628622e3c5c70e7a1a9c00986670dc218a450c875d0efa1d3c37d85290ead1d7629087578f0a11445e445c78d4e004c33386e10c5228644e6851304b61bec3a7877d0a42171c3c2474f833201fa353c06b0d4e1c5e1ea83d11432144c63f8c9309011a9e1e983d10d4e0ce41b546a78cce1b8431486a70efa13b42538839099a063433446a787aa0f5c1e88a9b090215c421885130a421e142db87d3138604e436246858a261eb2333c3d307a2014c1b7462f8a4215c2314c3d307a21c5c2c38629002618bc3b5836b06720f541e88b05090118be38b849b0efa12641eb83d1069215d42b8851316aa133c37082570df606940c886688c5311e438b849b094615fc2c383d707a21d5c39e87410aea15c412d874f071a0e2c1c186a7052e0a6401081870c5218bc31688cf0cce1a1406184410b5e14d23abc7570f121c5c2c383d707a2178c17c8575048e1ea44f786c48eaf01ac38b857f13611c5e03587168e830f5c1e8872d84c215d238bc3d307ae135237fc13f062218142d9856f090d1b9609f87b715221dcc1884605828210cc21c813f138e275c18887b710ea32946888aab01921814364c05519651aae29d877a8c331f4c5f9876c8b0300a4620443f972e16ec29d881a873b082c3cf427985221b0213bcc8d1631083e0638874819723742198439163e2f12009c39d0e82004c38b80cb13a104262c583550812133c21888f88197004c38b839d04ee1d0205dc0d5184100be1868bcf194600bc2044013873a1d0400986e501961de43ab86ab04f21cb4105878d01760422105c52102f62122084c43f0d9102ee05d820b00ee0694084820e84f3032c00986e5017607fc3bc87570d561eec3d9802102d210fc13c439d873a1cb400986e50b02186438b89e105c20b7c3dd87b3004205a44f98b628c33032c0878cdb0f2516060098983191d0e760098bab0dca0e74065801317561b9405d879311261b24105831111ba04942188bce873b186417f80bb120e1e0c0148ca700ea312c42f8116841f02ec1058bcf00ee05d465341098f860c345bc40f78936315c4b684d50cae08cc61340138196004c36481090e5a166c07b8741107e1e345ac8717057e2c1c1074109802604240a680f70e8202ec15e826f05e20c7c146888b120e004c047839d0f261fcc1f2c56519090e7606585a70b82179a084c0f70e8202ec13783f101ee0bc43a0401381ee1d04084872d07ca02ec01487c305e6040c1ce801287cb02ec014874104de004c0cb8077179e08640fb8ca6821303dc3a0826d07ca042438b43e581ee1d044518581062a0f922c0c0cb0f5a02ec07b874104de0fc405d80f70e8209bc2898b7d0f86004c0c48a2c87e30af418e43e5819602ec1f2807505ed0f964848116814f029c3c342ab851a0bfc4bc421f9a021eca105c0bb0052004a07bc0f70f1a032c05d87790eae1aac1058363041a21ec38b420d8a4232042d6818502e215fc25d8c3513c60ecc578420b81ee1e3406587790d561dbc0848717190230d4554883f02e215fc2cc8b491589042643d80ba81ef03dc05d819902122dfc38b41098176042439680291896004c03b835502ea329c204417583ee14e410f41098196205c3bc87570d56166c3dd88f1137a1ecc3fe810905be33d42128155192904260658aa9102e1de43ab86ab11e226f43d682df0a4e28a207bc6c901ee1c5c063898301b903de4c180bb032a227c50440bb82121c5c05d8b4d0dca032c0848717017603dc37f40f987560cfc66f83f081ef29045c540bb8dfe1e6c07b80f50176042438b8c5905560ae45b9874081ef042414387168177032c08487170dfe14a4105876f01761b945a680f70f221b2207bc1090e2e))) (q (q (ReplayFast.packedGroup 6 0x24dc06983c0926f105c50a80d302ce1f7e52587df126d1fce20587f305a9285606980330512271446a895a940f2c0c50384bd098205ac57885870d5d283e5cc8408940f1484581816b15ae267c645866893eb035433d49e38a6e30924eec1cd0ae5274e2248402939b0c7418f847910bd2046278841b0dfa20043f88811149523f6178828d11f9272e20a867891a700ec5a146c7857a0bdc36388d2938f177c2dd401f886a007c241449388e2111c24949c382ce2fda165c5870afe0b22112c225058b0b142c182ca8e630bfc14682d505ae322439849b184d22e6a4d5cb9d0e3d266e2c8855712de15fc26b4963991a0bba4a6c451108e1dec1ab848d179d239619c8b6686eb0dd414f48b186c2202e20a88b08e7f1054205473985fe2dda12ac2550d79170e32783d689cf1b5c61f86b4877f035456540a18906028424043bd8a9e139a181c0d5072d05d6401817485e716842c785cd08ca172c2a7899d0d2a1afc4b781c3135a154c19e894712ba202c54586c282970af42f2814b11c908562fc894c82eb1a440d08be0821b0af40e18b24819f2c1c0678681034e0aba039c27300e60882017c1f70a7212a40ba821b099e09cc39c402b86060434186802f1a1e00ac20880ed15da01d403b892f151100ae014807b0d0200dc39f802b044207c41df80b3012900be086830d0052170c1798ca301da1a042088543005d043608683c7125a1042086c10d061a258a086c2f1077a0b6410a810c877b03b41de8410821b0c34651810c877b00a41de8680821b00a408680370d01258e01489d3044110fe21f85b88dd305f44b141a3834614fc40985bd12ee1ba420088090d0126660268cf0818714846408171030a16b42c1857f0b2e166414c84bb0b66030c1d9866915e126364bb89b2930713c43fd49798fda26cc4fc845092e726640ee496d804a008c14f4949851e1a02023c263008e076a49fc261062226ec18487b305c205e40b4813b0ca9196e32d858892772b6438983db07a90b1e13e82c706120c2c3d987bb186a08940aa8713004217da49cc78d061124a623183e1091d23e60a380948e0706bc38148f18efe0b52477c4550b6d0c96363832482970bdc0a585ec81cf039c074876a91cb1b1c18f43698a4a05dc12b81db098215dc04f801d06d203e2467c2e114bd22c623984128fc31f8425e48af86be13da44bc35f11d5217e0a580948cd7110c2f8866a9093177c3bd48378a5e20ca41ac2f5105b11cc2ec405d80ba0782412c06b15b212dc140858901720a6240dc06b07ae247449584a587261dac2528cae902b02a404a425f9602097a053c0ed014d1fce0ad8b988fe311143d147e189321f5e143858c8f8f118c38b47af867e1ea632383d68f37293402a478d8622046c29485730f1a08d409a47958c8a0cfa00bc017076201b2270c54f09c102160428ca48197021406540f7810a03da10fc085043d0836042820c8f2702145334437810a10da3c8c0851029080e0428202819b02140664249810a09223c6c08515751e2e0428acc8f1302145314785810a33523bec08513551de60428ce28edb02145464135810a04d212fc08504bd1dae04287ae8e7b021463e472d810a2ac2394c08518191c4e0428a068df7021451c412f810a04ba176c08505d9058604281608dc302145a94267810a099a362c08516c91a9e0428b4a8cd302145a4465d810a2aaa32cc085151d195e0428abe8cab021455c461b810a186a317c08512e5050e04281428c5302144c64617810a1f82309c0850cb10e4e04283928be302142f845f9810a17e2308c0850ca91806042865c8bff02142ff45fb810a185a2e3c0850c250236042808c8833021430843d7810a195a1eac0850bf50f4e04288ae85df021417743d1810a18021c6c1c30fad0e2e0a582f68707257c1c0c011001e26120d4c0f501ad064e00881a882bb0c34193408b8ab2092c2ba401387ee052c0094085810a0f5c3be4085810a1c4c04586290f01022e2e3876b0c521c6c0ae86690b8e1dac1a486290e36064c3c2819f034a00dc37086fb081210c446f40858116064c3c2808507aa0f442408431087a1b141bdc0d30811022e1e983d106720d241b5876a810b021404584730f12064c63f408b8b1e11cc3c4405f89d6106c49f83490e360e041bd819d034e017a044c4eb094e2092042c7290e2610541c6838b0706022c044808508261a9c1b083d7142a29c41a4844f088a101c20c80d50cd20a2c49843d783261e141eb83d10c5d1a9e3948713082a0d7c3b5872d06721a9a396c4070806035422784450cd2106414588d48e53171c314876b0e2f0d7c4cd46a787a60f441b546678bbe11cc2ec85d5048a24a41a3c4510b6d064e0c987790e7a1db4314871308a2105462089cd04c23004370423b8336221a0c9c1930f120d1c3b585c70e260e341c583830116022404283d5050e08ec087858d0e8a28dc2538a11055a0f0420a8131189115f613088608477064c3c483470ed6171c389873d13860ae411d4193868e1dac0c985c7050e1c4a0c9c3470ed6163c0c985c70e260ab44d885a10e520d1c3b585c70e262404508419585ee0c7a0c9c3470ed6064c2e3871307ae0f442be86e1032a1bec29285708afb0f5c1e8857d0e5a1cf22bec58f0e2e17943534193868e1dac2e38713071a0e2c1c1808b0112) (ReplayFast.packedGroup 6 0x1bc413e829b017a102456585ea806b026c3838701006a239c3d986f1051a076c2de8513097a0dfe24c858c83b70a3416a84590892256c287858c806b00cc15e870116660e7c146867b0de22d6435b845d01a21f4c20487b1006a152408a83a501e5026e04d803305f2076c378827d06fe1c145d089ef0d6d0dfe2cd827d00660af459985ad0532148405e87010ffa10c450b41db80660be4146880d081a1adc3828ab50bc620b204dc09b00660be437a86990da6076c378828d081a1c141bf895b125a1adc330c545043d10362f0890e86ff026c0ed86f1051a00cc49888e70e021b4c540852115ae341446683b30b4a178a0edc6d303b60e941bf870513261c0407c823986aa293c11c437f84fa00cc17c85e10fee1a242858505052e059c473857b09960d2427a41db84fa00cc4ad81db0bc2112451885490dc62ba20edc41d04fa01ac37a86990e0a166c10582990b5a1c04293851701f20f5c3d9835516da293c05c894f0b19026e01981db081a1bc41bf87050cc2203404d466180660dfc38281db07520e6c1cc86f50d321b4c10f86b708b616941a78a710812229437c45a58da61a6438088e70a42281a206c39b073200cc20686d30b4a1c142f08459175e1d7438045a58f66239c1a780f8881b00cc17c82bd16662d6435b8ba108b61c142cd87bb107e02f450b8700843f2bec56e8aa907ad076e01985e305f220b207cc7bb0ffa02f45a8409b956a1ada019c0330de603e44f586f50d3221c44f0811b013607640ed89ff046205e44f9865481371bcc01980f913c221c437a86990136087c31480d91239087e07c80330de621c404d89e1023627ac37a8699043e0bbc118823503aa277c0b48c35137e014c2f98660843f1bcc01980f910e203643dd40f980661a64206870101f21be410f8705160230d441f8c810a4215fc2cc81710cd212ea12fc1af1242070a10fc033081a1c0437980f90df2087c14685a50fa611743ed851304be1c1c4fc86cd06cb126c2ab8aa109760d942b846cd91aa1524364c3c30cbb1054201425f909204fc54d83e908c6321c2b840f9843e0a3401986f304be1c142d287d301f21c1c17f87390cb903e6019825f0e0a087c379840d0e0216943ed87d306c6144c3648c2d0b8227e420d88d10936155c25d86cd01f215c2364c28d05ba2ddc32ecb75138a256a2facc35156e205c49d818502e204ac2f9830b0c061b222d2cae30d6d097e1b1840d0e02097c01944d9846a08ac184423389aa136411981b68a0714dc3e9440d881a087c14686d30066212c2c686f300d6155c37a84990956135c33d80150af20944519440d80661b4c10f870710962c5424c828d12620e5417f86f50cf600542d28927081a140a038c0d100e110364658473081a003c24a845900711696035854f0aca135c1118579986a1d0413f8ad0872b12ac58a4265852e2b6c55b827f050225b45da421f80661bc413e86f30dea1a6410f8225853203044de87b302e204ec16f893a827726f413e82990182032443e82c70b4a0c2c184813b0caa17d4112421f843e099437880330de61c041ca86f104fa1bd434c8299018e032406089bd0f6617bc0aa82c706160c2416285a501d6187c09d82510b8d0e5616e82e30e0e177c1a385d908e2278a132c21f0b4e00cc378827d0de61bd434c813f02c20a641888707017a031c06086b7137a0c2c3d9845d05ba0b7c132893b0b8e1c0433286930df221fc1f48a9b08c6107c2ee84430a9e0ee42b8421f80661bcc10f870484bf1bd434c820c843f1bc42cd87b304fa0a6406386f50d320b1c17085af0862030406480bd04be087c38085ef170a054433d425f8b5e16b41dc86f50d32262c219865c80671bbc01987df0da500ce1ca86f90af21c1437988990b8224dc377803300a61bd434c88d904be1adc631816710c20c1c07048d98e02286c37786b7143a318a019c87d0d6e00cc63148998e0e1bcc377810f0d6e04c41ca86f90fbe22622bcc6ef050e16343798395142a1c1c37c857911fe23642558a1d143123fe14380bd01a6284435b815f0262265443586f1181e1b4a46cc6ef050e23640af82ac91b3219437986ef050e247c25983a50b7a117435b899511fe1bc22bcc2870b1a12641e78781142223643808409067212fc5db81670de226542bc4a158df2043c35b8131113e043c35b8a151812043c35b8a1b826229d250ac1311412226653a86d2872b1bbc50a83950a37057c3eb43958dde1bcc28d8899142a0a943ef86d31436114420d8394943727ac4c586f2943328443f34a158de61bbc143857902621f7c43886d28af31f3435b455d8aba06d41728b2f0af2173a44cc2870fbe22643694975882e102a44cc89911261ada3f9c4ab1305146e377851b0fbf0aec3fa89f51805146e379851b0d6e224c369451b8dde0a1c08780d30f9a059c49b803305ba1fcc06984170fbe146a3f9c45308361fca49bc7050e0e1bcc66d86f091a30f3c31b88d10d6e1164224895b095a23543eb828d0dde2d6437848d1879e00e433d463788ba310228dc417080a112c1e0c35f08ee104a019ca1d078224dc37c80d300660a240b38701082a043c383851b11aa256c3d8845b081216f419c8b9f0e09146e2c786f50d321fe4419833906761024218845d0e0a165446885cb0a36189c232855d0c2e25d431b43c1943a)) (q (ReplayFast.packedGroup 6 0xca3c2c5290ae51db64ae857083d712840f541198232222a3aec4310d6d1ce61148a270ae613ac47944b98a4614542c783e900a60dc425c88610ad62e3c1318a9b0b9e046c3b6471588662e3464547078b2a163c2ad85cb045215d2382c43914490dce1b9848e81432dec05085c68157070c05547018a42238237cc5950b5615c42e4843112511bde2f585728c9f2d3c35c44f38c1e1802179c87b0065077e0e587f503bd042e365810b13261b3a085c10b0d95077e6098be10d210626277805c822b16ec5b080908217072c08586b91762304c443410b857a21a4019826f056a052c3688189063a077c085811483bf0af40e18b330d2205340cb891a83130b7417b809705e5045649181af03be2cd40c48690821713cc278827d02960de42c985a1135e267415e830512fa26b416e8115006609bc4d9810b063a10c451f86c2822b09f40ff87bb052e03240b681150d2a1b0c4da865489e7052c1bc8593133a0af418284f30d5a1b2c2ab897d135a0b74599868f0c9e1bd60ff81148c9f0c140e58033043e09bc67544f389e60d8c13e814b06f2164c2d089af060a072c4348593093630e44ce8557135a2a84364821f06b6193c3be46f396b22dba1bcc6f1057a0ad439a87a70e3e0de4368827d13de1c7a1bcc2bd056a1e9c37a87990de6126c15e82b50de21cd437a87a70e3e09f414b816706f11bd6182811502170af413781990a7e26cc5ae810b104d0de615e82b50f3209bc22e87d30a2612ec30c83390806211c1bc80d10d011bc615e828d05e22af415b86f50de2295c2548b148deb2af4573810c8de726ac3cc46f193660a341788845101a10ac07846ef86561ea41a046e3882a104a31ac635090d1b262328a848c6b107c24245e788ae26ca262c7850b5a2f642c1817f052d0f2e4b784d7046215e208ac45d01e600cc262873b07960dec4cb8bf90e22045405e80d10ce600443dd892d0e4d0f2e3b883cb179a1c421e5cba10eee0604292883307961b7c434880d0e4d13164e284c51171152e12e882e898b333c06887d30a92141c68483a2891306343f9440f92961b521e5c2570a4a0da40f0cc91117a05ac56b857303c215da1dfc3e70c6907862ad83e7003a18d20dec2570a4a15da079c1e101e62e841e58033037a1f4c289837b0e3e0fa42bb8aa50ae2095c2a7838d0da90dee3e9845d17f2034c1df88c9098e1f341458752837b06f45e6871906331b540e0c17710c506f61f48ba106c611741bd871f0e32163c2928aa50ae215dc2a7855b048e097413681bd06720f141b884c106d612ec02281670afe070408b80bd04ee251a0e0c7c3063207020dec45d037a2d3c20441bd895e06f4274840f08050dee2a5837a81e7078424480f30fa507060e081dc81e711743d880f3022b2b2c685875281e7331422e8549081214241b1845d078a045455e80f28913034405e899103c22e841e5803311461f4c28983e90aee095c1478489154a1d12244c6ed10ba1cd20f0c03309121c2c0f080bd197e179c3a181810fa6144c48a41e189121c2c1e5845d0066232419c87d30a260f0c1f483710aee011412382570db21b245938acb14ca13140f081bb0d811b260c084c089131174069840901a60d8c3f3803b0fa60f0c2638356879711741b18033073e1f4c3ed83cb132e1d0c244870b01a60dec1e28117091a1012244c513030212f4260858706722acc14d43cb8fa6117436487db0cf61d241e5870b0fa6144c22e80330a92257c2448a870c6e02f42f3c4ab0f762f2c39044898b1e1cdc34f84890bce10bc39080e50b4209f409089ad052e0a6464a802102da080432a83ed87da15da1e5c7db0fa6117406983cb0a9229943f343cb87860f2c205848d022d07e614881f88da704cc43f46cd8696035420346c78a42292235bc41508091a6620d87f08d130cfc011801d01c519ee22b89c68cd315c4115826688cf04b4233454b81a61bdc5cc88c2876f10243d883b705591386253854b099d130e28984c5098613842b845eb897628ec24d855e8b2f165c11bc59907ad087e2b9821f0ae1026e65a8035846e0c7a019c033006a1bbc04d8cb5006a1bbc01989d1110e05644fa409b806a1bbc01982f90e0e0bc437885a10b1e0b742e5854f13a21f7c44389f5143a057c0ac896f0f1e22bc2744035813600d4383803305ba0bc4378827d00d61bd434c87b30f8a1eea2d2c1c309de1b1a1e0c4170781143e1da83af06e1073e62987b2806b026c383803300d600d438281cf0e0214843d689050de210c4287810d0da6239c25e8ad717ce161c19c829b017a102c2d284148a1f165401983050d32076e59685571342048c28741cf813600d438281db039d143e31f85730ae208a410fc0a304cd076e382827b051e0a3433d86f106aa2c143fe41cf80d61c1c3c08557039e06bc1bf84d6839f155c01983050dea1a6415b82bd0da6073c293821f0d6e342c498867b06aa034407c84090de2116c38a41cf8b2a01ac3d6863e806b026c01a80330e0e0e7c0ed81671a1619ec1aa81cf0b160a3426786f113c62d6442380d10d6d073e685806b006619ec00a86f50d3216343c084990aae135c0d78153056e0af436981cf036a03844db812d0ca910362f285ba873f17943bd41db80660e7c35b87b30de2076c2dd8af90bc90e7e25a803308ba1f4c5fc8bd7125a) (ReplayFast.packedGroup 6 0x4bc61a8ad881df11442ef8ae90b6e0d4429d80ef12a611c445a43a7877e1ad40b386bd02ca1ae432286cb030a05c432f86cf0d7e1a5446a858d012212642de895b0a26254c25d8339108e2ba405e892b102e21d43c883a68cbf1afc34a8521107e2c0436385b30b320ecc61a876a8c8b129c276874f100e200441c86fd0a261b3c4a987ad01321aea1dfc6bd02ce059435c81cb0eb2098438d86c30d7e1a5402981d910aa03044f0887116da08c4389413b8d7a059435c89010d761ecc3dd802102a21afc34a89bd102e04ec16f8654854b168417182c682cb284435e8165054a1aec322828914320ab415d86b5077e1e040d543bf84b6059c0ea8015034e1b2c60c8525037a0da45f18a3d02d60efc260438984b61afc34a8938854b0e24152464585161d120b2ca1102ca0a9615d86b482cb1af4508865f0176191405d8289054a28643ef81f302c9197e35e83890d75191640486908abf163c4d6438984c21a54438830913760b8c170898b13e61ca4389808d08321914319868b0cbe27ec02980490d8630c402f855f0d960e2427d833f0bd528460ba86bd03be284435a4a1981aa2612508c25312ae0b7414382b7035e071c0ea8a11166d1e364ab82530f19285651186b890a3178c42f830d11e91e7636883dd85ea178c1ee418d928e254202bc3a10f72015c04a4119831a13b4253885100fe0ce429b879d06b20d7c5af86c2815704640554a07825a185a4ffc6f10d69196615f884083a316442ab892309421b240da85751046098c0e885150a461964659861693eb06940c88690921b0a6c56b890d0b5506360c6819f0d21055e0ab86fb0bdd27be5f4846516f60bb21ffc3ff0cb9210e0c8884293d702f406880d30e3e2ca434043ff8d6e02f41ff80d318822ca438f486780521cd224bc4150cba125c19c886693ab069c4ea488181aa229c2c5888093c703544018680819f0ae406749df817e03724e7c3390cb9271e5ac86f10e6913162628acf17b2188432b49c5853e1eec0b9802b0e6926ce05e86b69363114c35b40318062035a353cc350d4d22ce4578b7707011a9e45985978d4e2dc42cb49ab89fe325205cc0b90c2926461a5841b08a2100a4c6c287079e1f8450881671411186e50f853f099d0f1e0d089848787063c5cc423d87860f1c2014033847a00ca1d8c3b1006507fe0ff861a930330ac019497983fe3312079c1ff01e513860ff84e092db26c401945e78bce00ca408c8110065045608a8032805700ac019495b97e200ca0bac175006500be0178032929f263401948a7914e00ca21fc43f006525364a6803280e701cc019494b92f200ca0d1c1a300651aae3558032926f2bac01940bb817600ca2a3c5470065186630c80328f731ee4019415d82ba00ca0c9c1ff03251d3e3a78032907720ec019405780ae00ca499c981006524a65e78032924f3434019485990b200ca354c6a900650f760ff83dc905720ac019492199de00ca441c88300650f7e1ef8032923f07fc664491d926600ca48dcbdb00651d463a8803290032004019491598f200ca488cb7f0065243e5be8032920f07fc6414807900e00ca47fcbf3006501f603e80328dfb1bf40194029805200ca479cbd300652206440803291db2f54019435386a600ca473cba3006507d60fa803291b32444019402d805a00ca46bc9cf0065216e42d8032904f209c01948d194da00ca466ca5900651f063e080328f971f2c01948c183fe27aa186c30d006522e646b8032915f241c019481f903e00ca404c80900651e0e3c1803280eb01d401941ef83de00ca135c26b006509a6134803283ef07dc019453b8a7600ca29cc5390065085e10b80328a9307fc2a4407780ee00ca0f9c1f3006509be1378032835707fc0d541fb83fe07ea10ec21d006501ee03d80328a83150401945438a8600ca10dc21b0065088611080328a7f14fc0194197832e00ca0c7c18f006506860d08032834b0694019427184e200ca139c273006500d617880351649029e22680a6901f23b427447ed857e2e4a310c53317b2165a258c80f00650916122856487bf12c4310420384fa080a03cc0d100f22e9a101c2970f76080c0b6817f07bd1a0e3f6803283e307c40194219843200ca29ac5f10d0614d22c0c5810065228e3678c8b087228da2c0c4530b01210e4218032913729c43ba489991821212417c5130a7e20bc2b9488b851216ec5cb85b908562dd43da487b94960d82417c257006501461f48b9504c601442bb420792ba081c3b6479384ae29f211ec2f1110e0ae411e8b5b03421f7a362c5c1078101760b3805c825f050446786c504a20f5208cc5a50231032e416859501961e4c0978310905b0b9463947a388361e8a406c4a70fad200e40180328fef174459685270a2e0b94173813509e7268446e841f0c25109e4d98032876311442bf8bf10a2614ec1c184bb01f70ce44e94099925e163200bc13301c603fc07d8483090e026400b83b1084e13ca30dc2f50bc20f72151c2a705460aa22bfc4510b7908ae2bb822b0ae113562c8889a8943155c1f483e70d9212842e4857f0b3a13543088a5c8943155c1f483ef07ce11a430d84a112d2153467947f381a21a3a028c35d128e1934028850f0c211fc60d386808323064401943358022003c19a47df895e0cda3c5c06b0b3626bc3c541998332))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f407780b90d721aec2cd85af0862272a05cc0b90d7503be2f183dd0fba214205cc099005e02763dd87fd017a1d7204cc06b0b22203435c402f896a01f4077812f0d86074c05c802f03b21ad444286b9054215044a98389013a20ec253835501310e2609786c301de0a8428983e90ae2153c0e9807d017200bc2a0895305ea232a150c0ef00fa02e40ec86b5110a1ae413781d3025e1b0c2d384b5052a1d3c110821b0542143404e82f5142e0f244818460813b0fa435f86950da2165441187151342155c38387050a2e15d44b483d7027a02743238b11068222aa150c07d01de076435a826f03a602e414a88ed0d21076605c81d301de01f4150829503b21ae462188be854304bc36180ef00fa02e428982a1154a1b4417a83be854302e40a9c4a7162902e635d859b0fa203bc03e80b903b2285205cc0ef096a01f435a874f01721ae415f817481731aec2cd86bf0d2a1eec3d987ad0ffa09f4561802107720a841e985ef0b12054c26b80b909f617e2150c0210f5a166c00280b5030e26ac316865683b304bc36180ef096a1afc34a81d90d761eec2cd87b30f5a09f4561876100421c1428b83e907261dac252863b016a2ab40f68c94852b07cc14888f104e6086a0ecc29303a604bc36180ef00a601f401781cb052a06bc0ec82470442086c01881f300ca1a4214ac28d00fa00bc0e588a500ca1a440f9891880cb0a34178800d06aa01cc2048a5b00c9074e07789f4825f29c421887fd09fa02f421880ef025e1aec0e986d10b2a189c4fa812f01120d2403e83050d2a133c268849909e21ad4596855712ce1ce417641d380fa0bd446c8c430d2200c401b8141861a0882097c513075a29c2077c529159e17442d986d1086229c4361807d0f5a1aec17a85a707d22384115857104ba153c45185dd025a238a05bcc3518ea131203ec6bd00fa1b2c09786d1016e31ac077413b87a20382097c0b700fa1b2c29286bd00fa1b2c05b812f01de2f8c361849b09760ce420b897b080d04be09780b700fa1b2c0778c9b03a504be097813b0281074e33386ce82830504218807d0d9603bc24d89cf0975050605b807d0d9603bc24d86bd0d7e2f8c25e84bb03060ecc19f87af0c8e19bc5678442827702dc03e85250d9504be09786cf00fa1b2c35e80ef016e1084211841d0862126c2c8858904f616343338be30d86105c6378c40825f1af41c480b681af12f425d818302de2bc205bc12f0d9e01f4365852101ae1af409786cf00fa1b2c07788330f5a059c35d88bf143207cc05b87650da102de09786cf00fa1b2c077849b09760ce405b85950b5610c432e412f827602de06b80b7025e1af450c8175054232740a087e50ed1050635e80d7025e02f409f80e3143202dc367807d0d9603bc35f8695110616f420e85131066074c4ac8c8d0fc504be35e80b7027e035c077807d0d961afc34a8287193a0ab40b388330ff20ed419c840908621da424182b309f2118c09786d10b1a142c4f38958825f15744b440b78d7e04bc03e86cb0d7a035c0a085a90b2e187414980ef0936164409f80b682831af406b80ef00fa1b2c41985ad02ce166c35d88bf1432236416e87b6825f01f407788dd0b5e1b442cd8aef0d75035e35c812f01ae1a5435f807d0d4e1b2a06bc07d0d961ae40978b01028203bc24d86bf01ae0a5425d85b30766184a14ac12f00fa148436540d781ae01f436580ef093616442cc85af086210842c48295074e1fe2097c6cf025e04ee08a8849027504be367807d01de04bc08a8aef13f104be35e86b900fa1b2c35f86950d761eec3d9812f004205c461a85f6828301f407780bd0f761aec06b86cf022a2bbc09dc07d0d9603bc24d89f9082a0ec206bc07d15321b2a03ec13b00fa02f406b85130a7e1b3c0a08ce90d71050609d80d70a7e1b3c289807d0d7a28643d683950d75035e03e80bd02761af406b84a90956286435c8691028200e443a8414828310c446d876881af229c3eb80d680fb04ec03e86b9143e1f9a03ec6bd00fa1ad435f8695028224fc35d41418d2a1af4077807d0d6a164416183e510e2124c08d85c1162a126451382ef0282105443d880a87cb1af403e89e10d690efe457828d103e0f9416b407d903a1ae409d819903961af407786bf077e1aec249807d15521bfc40888b0892704ec35e80ef0d7e1a54368894b0d9e2aa42e88595105a237459685270fee268421981230282185a1dfc3bf103a1ae409d84930952102407c87688927066435484cf0d0a1b3a1dfc3551a161a4203ec1990d9e14fc213881300fa1da21a8c25b1271094e1298a9282771af407786bf0d2a096c3d083111272049408d86cf027615fc1ec86bc82cb177c1a3413b8d7e1a5428985370a7a15cc2bb89530aae15642a883e1083a1b444ae85df092503be0b286b9027603bc1a8817303021ad436584ed094e20e434843518d720d4414e86ca86a30d4435c43a786721cfa077c3a70d96059435c80ef0f661aec1df86cf022a191414d80bd0cbe114404886ab13f1197e2de8c5b0811191613d858711aa12f43b488ba877f0e9c36580ef19010e9e0b286b901de0d46253829704f61632077c3bf0d6a059c0b286b9074e09ec07786cf0532191401086cb02e2197a077c3a704f60efc35a813b0d7a059435c86bf0d2a201c365828d0d761a4415286d101de) (ReplayFast.packedGroup 6 0x4264a68a868057033c38f87670d661e7c0848777186a2aa4015879919021b1c41f8ad9067608da015c10b005e12d400f80cf0e3e04243bb811b00560a7a08dc02f08a626ca015c4530f3e033c38f8c350ece1acc14c87bb0b0609fc39a85ad0a5200ac2f785e91622012c092849682171e7c067871f02122aa43bb87670d66031c57d854505320f5c495804b01bd042600f80cf0e3e1e7c376836302121e64278810b005e031c14c8583069216b45f2829e82171e7c1b181090f32114c3d14109819e1c7c3b386b30419029e229802e813b031c017401f819e1c7c00f802f013a029c0b981090f32042c57a879e8217033c38f810b109e1cd2085c28d0a061f4c29e838116ee0b744ab4109813a007c03e80a7819e1c7c01781090f320e74067871f18ca27ac39a828d014e1862084c02f021226fc1ff410992661e7c21886e508a503be0e281ef1231027600f802f0e9202743cf87490dea033c38f802b0e6a09f44998a54813b00bc067871f138a072c03587670d6630d40648d0304162aa401587990e6a09f42cd87ad0f66073c3fe852702d2195c1eb85fd013a108432d401f819e1c7c00f879902f629e200fc0cf0e3e1d9c3598add003e1d244f0887102120b7437089bb04621cd452888ae803f033c38f8d1302161d9c067871f0d662b7408d83d701de1e7c34184270bca10c430681370266007a08dc0ef0f3e13e40848749129e033c38f884f04ae05cc28c8735041207a455e410981de1e7c067871f0ece1acc56e8c4f13c221c416e86e1137608c439a8a51051a109c21581090821042e067871f0ece1acc56e83870236042c3cc411b82f62b843be84bc821703bc3cf80cf0e3e042c4a7853f0952229c4a489308217095c0b988f681df033c38f87670d661982067c7a70dda033c44a811b0f3e03bc15c810b17ea1cd44208b070fe1033e01787a70dda046c3cf80ef0ece1acc06787490f1a2442067c0cf01dd046e08d87a70dda05042f280ef096a068c1bd8257005e19c409987a502921ddc029887f07d229fc45584350aee13ec377414981de0d240a4897713aa15ea0a4ca7101dd0506077874903460dec448802e823703bc2dd81e312ed03be07787770f321e9c37681c10f4e1bb4077877700a6046c0a08749087e17944558339029200bc06988c8829321b409980bd16a221fa0a0c0ef0eee1e9c376857d02ce1f9c08ec0bd01a621ac098802e82371e7c08d87490f4e1bb407787770f3214842be88930f5a059c0178c630e69046e3cc811d021503be3cc80ef023604763d3807d0dd9046e085874882330524017410b8572278c4e840ef81de1e62084c45512b503be3d386ed00fa1e9c37680ef0f3e148444987ad005e1cd447380bb130903be182843f13f2106c22885bd12b6144c29d841113a6310405cc33910f20f3a03ec2570a4a05dc419857300cb14940bb8c91147a14740b58501037101461868322805f02e435c807d00ca00bc365852501721ae402886b519220da44a28793037a261c0d7854f07d21264274835f0d8502e601786cb053a01f408486cf021603bc05c86d082170e7c03e40b98b8200bc05c87590d6a1b2c35f869503a2042c36184f713b225441f484b9035e0d641de85708217105c38b83c10852244a084c02f01721d6435a86cb0d7e1a545408521173e34140b584bd0766161c14d8023160617cc578863113b2218412781b881df178408a40b980fa00bc08586bb05e201f4017810b0d761b2c086828d057a1bc443982b704de06fc39889cc812300dc0d5405180a201f2032c2b902e9014615f81de80630ce44b884c2805f019435d802f0d9e0144048803100fa1afc34a839f0b7616f42f085130a7a1b444a9858f133a26b420e80ef0172095c31740ef8aae07ac3b640b990961ad2032c02f0d9e01f44ff8051005e1b3c048807d0b7a14f44a98513006207fc368839f04ae25fc2bb855707d21e04361892f0e3600dc5654051806200bc367807d00a21b0c12686b500ca1ae442788fd0d75014602886bb01de019435c4051805e1b3c01884f90a6e02e403e80990d7e07fc4cb86d10862156c2ab887f15fa047423281190d6a01440c640ef805e1b3c01884f90a6e02e403e884f04fa1ad414b816700fe155c41086d0817301f404c86bf0d2a0fa42b885750a56097412585b90bc21b442c786c912d228dc54d811b0b9d02662f2834680cb01f415c89d1160e310a018c07d061a00bc367853f084e1da425488a703ea1a42017c0ef01720264017807d0d7e288c35c8065013a00c435d409d955203e43d987ad0ffa0d240b385270c2613d420e8801069d0196077807d14461ae404c802f00ca027435d406580fa03bc1378199155202e404c802f0d7e04242898527043607c442f80650da2165427940658bc623d2018c0650212144c05c80ef0b4e01f415582f1006101960848513017203bc04c802f0b4e01f42f186d1165a0b74018c1d913ea01f4457814100fa0a545118691006201920ecc19904de0af410d81f11399042616180b901de0264017807d060a1a5408485e30da216540ed41098172026401781090da2155c0e9c4150df1042604c802f106a01f2077c5290f5a1aec04c802f00fa17443ce40b981de1b442ca84a7017216341458c430d22069c08440b98d72054c05c412f889e1972077c099005e)) (q (ReplayFast.packedGroup 6 0xb1a058c27d000a02743b186b10449020e00f80830162001404e86b10ec60a92058cae3005e020c04e80a908a6001439980290dba24a440f88f88153007c0178305027e0c44123830b141a0b74016845d041d00b601783050e6621d4457828d017a024c459891500f6045c0a780b1015200b416a4083803e2b8c01786ad0eb6020c09f816106221cbc123800500521e5c11985d10dce144c487868e81071d6c356801f15c600bc22980050f2e08cc373826d0e5e00a434780771252043c47c40818262031c1888817086e21f414c825104fa258a015cb150e5d0016040802b089216f40848081010600ac22485bd06160c4412881650a7e21c440b86ad0eb6170420e88750192031c01782d10e5e26f43d980050bfe168c33e895d1131059604184490b7a144c61a8ab7183605ec185831113ae094449d812302122a6c2fa41098bbe24da041c13f026219ec0174081805611242de853f0a260e6400f8165156e306c0b88185072202044eb898f026202f4084802e810330d456c87910106020449d4391827e20c458f8a9513ae19520b2c02b08920c140b2820f93f216ea0b2c01f005611242de853f0732059408487f3041e0b44397420f803e1684171896f079d059629f86ad0eb60e42015c02b07ae0f6c1c08543005e083c0b283dc87b70f5c015802f07b60f7600f8b590e461a7421b43db8a7600ac017820f02c90f5e01582d3070214ec1eb857e85ff0bfc00f43d7805e04e40fb830b05ba33ea169c45912b500ae3e988ff00550426543841b02110b46014872b105502be2ef801e805b00a41e086dd00ee2dac0fb82d305a227c401680ae87a701dc10c80af03e220521e4c57d0ee90f0606886dc81370ae404d43bf8946135a1dec58f13510ece23a801e811b106404686430d161a2437b42ff85fe22ba1d8c831027e098453b85770ae6238417082df07ce10642ff86430d1a1a242f543af85fe007a1c8c437005d08ce41689f318aa1c4c314830a830f0eac1d784c08013002400186a1013a205c119802f0262031c449887d0622223c14f8c8d0452061c31585c6846701ac1c8809d0eb60e3c1c2833100120cb407a83b10a52340c2d986db088219bc425863304650ec61c8839d0e4610542c0439d80d6166c13e89ae872302743ad87b7197604fc017881710e20f6436d83910e4600a43a884f119510e461c886a104fa1e2a04ec39d013a04fc4eb86a6813b02741cec32b0d8d027664c8299073a02721d6c03f0082075a1cec06b160203d414b839d0b3214842d9861307661b1a1cecb010b5e16b429684b718f6184a163c453005216044c28929091a122c2ec4067958608341c78ac30b3220fc03385ad0a5230d414c829f131e09fc2f7801b8036037a033c817039609844f0887118663154331871309b208c40338c30856b0ad43d980f50b361ab43ad82c7000a09f40648298858f1ab43ad8202800b00142f780c10f75001616f82e104fa00140aa82cd01d6188c30f85fb0e520f6a15ac59b0d5a1d6c163426d8d5a1d6c152801e84771dc415e86f1056a1cbc379801f047609f4017839d0536059c1d68513154a0f3c3f9826c875b09bc15e8827121e1f2c3e183a780c225b211dc77104760e7437886f3005e02f4136c45d04da0af42048339078a22ac08b8045062a1f0c5998b9912d90e7611d830501e61eec1d3423b8e3208ec1ce43a78de21cba1cec71917621a3a079c0c701e600ba1c9cb77005d0e2608b802e870f2f34017437b8a72229a161c0d503550aae226802e8543112c0174269889e20f2126c20d053108de24783f319ed083605e80c703ff029c35b41ef8e3a264c38441df986a0a7c0648bd883b711cc00f41d9925a00ba0e7c40f0e3107163dc81970431068e12a86d8821f065c48d40d381a600ba065c6eb021e032c15c82870db230ec0c6c7cd005d032e604801f0d2e1b6c065818c821f1bac0c68c3b021d063615c86d882eb202c00f414986921a64421414192121ada087c10f005d046e2dd844717f616e2067c4ff001502be068891c805714ec1c0401f819e1c7c08d8749015e1e7c015801f0ece04fc3db881706222b0c114846d1552181208dc0af0f3e00ac00f86ed019e1c7c23c8ab5021709b401740af803e1bb4067871f028202bc3cc811b0de20af439a810b038613bc2d28869056e09bc31e4141819e1c7c0578799003e1bb40a481410de20af439a886904de1bcc017801f0dda070c30c83cf0d02234c0688846828302bc3cc8777028200aa0a4c0af0f321ddc015810b02831d244fc8be3087d02be057810b02371d2401589f9019e1c7c3ed809d10e9042e00f83790dd902be00f884b0dd902ae15e80aa8057007c057802b0dda033c38f810b02361d2413686f1005e2d6439a411b868e14fc44781310281042e01580af019e1c7c3f5810b1292046c571802e8237033c38f87670d66179c12487a10e6a0b742818b7717f20e02085c02b015e046c085802e8237114458d40af8f3202bc08d4141941616ea08dc0cf0e3e00ac55b85130afd02be067871f0f32060400f802b0dda042c0178a0b015e106c3e986190a2610144e988e51141042e067871f003e00ac37680c7138e215c3a440af8f32033c38f8181015e02f406887bb10ce134a057c799019e1c7c0c0845102ce042c03d8859022e09a4057410b8c32) (ReplayFast.packedGroup 6 0xd341db85bc84f309e4172c0d3180509e644882f2823b037c08e827907b20bca13cc2791802286213cc4510836101208ec0df04f215fc2898451083604742028a190172100a13cc0df04f20a2620b8679112e1b1213cc11d027e081620b889f04090476373811d027e0c144ac82f905ba0b8c445872e823b1b9c20d84510afe144c13085730aae19e206fc11d0eea037c375879704f20a22102c7e7080e059c10242db81a6060a144c41b06d2098416d8131132a0c3c39982dd05110b6e06980a708090a2605d88cc84f31edc17187330eea1d8c35884170d9a07443ef8b14840b0ce43fc411d81be1bac08e80df0dd61e5c029894113461f9a06fc0df06220c2417187330262081206fc0df060e223c179425981a61ada102c0d303960a2460582a88307029c45b40ff90660c2c188816f03060b941738259040a0f5407e80ff016a17da014c0290db109561b081748023003c19a8011066e13a2126c24d012908fe11282b483ff089415240698a6210ec034833b077507ee386869b06a2096c448871d0ae60d3445d4163860a1a0c21382f908a1037e3db887d013b034c0ff402f80ea00ba03cc34b04f20b6c16b823f18ce01e40b181fa80f309e41cc402980521d0c0bd80790d3e099203cc0290e8605ec39b869f052e014c3b08587050222f44ec8b13044e2e22014c09d04aa022439d80530052037c03c872081bf129c45380df017a031c053875507b509562898bed0e86027439b869f005214fc49087470ba21eb401684450cc21c84076842e805300a404ec09d0a2609545f6874284ab02741ff82550a7e23040b9886103aa1c0c39d43ff813a2ad43a38d130a7d027604e874301121cec541825507ef0d342de409d82f60a7c0638255013a16f2011c023003222aa1f9c02d02990f9606886c087bb0ebc15243db87a61b021ebc3af0782143416a43d383e602b407682da87830ebc00f404b8dde185c025802312c908f611e8a5281f7144c5fd80fb15ad0b1e2a78463058d044e17d8112852b153c14a439985b607cc3604391875e23ea155c1db058d091623182b480b703b43dc80ad0d82016c03b810f012a051c1fb80b2844301ec110414d858e091415a41138556257a07ac0f5029903c607a80f0805f044c0174111822200ba0a3c147005d0dee22b802e80eb01d4017407780ee00ba068c0d1005d0406080802e828b0514017434d88ba00ba03dc07b005d0c0622d802e85f7117c01740ed81da00ba082c105005d041e083802e8207040c01742f98b8227e217ac5c108f10bbe2e085e885c3170423b42d18b82159a00fc5dd003d0b1e2ea801e856b176400f42a58bae007a14ac5db003d09b62f1801e84a7158400f42518602007a126c2fb003d09262b1801e84670bd400f422585f2007a107c5d3003d08362f0801e82cb05ec48640a18c4e02820b0c5930941055e19881568257164426b411783220a52084c32b0f5d007600e879a81df16542e540b1832203ba01ac2b9006902b61488546815312a43b7409d80123332041c4a906f5020606a80ac80e3067c1a64067850e2232015c5750ae60fa42948774805308345ef40098056019c040807104c2224c438802f0012179c5ef817313b50026033808100e2224c017845310e204940e58c3300121d8c49f825300521cca040c067001221f43d0830b005e0014092845300521ccc03cc27d049900a601483c112521d4a038c067041a00ac03582dd00e204c4040808300f231d40958817131e0a643dd858704fe1c8c36b8655144e212a041c02f0a062fe463b8380810301e40338071026200bc00486b10ec609243998081078226c2040c395005501e60338071026200bc229812505ba002400280790e6624a4466407980120014358806700e204ac40b87bb05be01e2038c009111e0014375888f01020014188825113ae019c40b800900e21eec03cc0c900f101c6004802b111e00143b189d705ba1ccc041801f086e00bc466878306aa01c2041c88f01020c4412889d7102e17041774081800a0b74033800905c20b9c6468733003e031c163802e80f31d8c1ea892b0499019e43a87b705ba262c128813f13ae0f6440b800900560c1405e80c7005e02a4499849500ce10c4349877507d22a6c31a84630246176c2e3854f0cca15c41dc844280cf120c23185d880130024033813f0f6e2b0c4c589d70452205c55489bf0e9a1cb4302846c80cf01e40048067049a2aa42c188290b5a149c30940798012031c4c78080805b11c400f402b805a0a7401683d9082a00b412d80790eb61ab4571802f005624e43cb402b88a618dc2de823d12f2294c637802a80f31d6c3568249005b2b8c0178083000a00b4356875b0f2e01e461a809d0e5e166c13e89bd0f7624fc3d987fd0f5a03242f783b902aa0b34212844101d6189433a409d88a600a4084868e80f300140168ae3005e04fc188824710ea02f4058872f005202743478079032e26fc373407980ee086411085090f6a0f4c03c40b1800a00b43cb86ad0eb62b0c571802f127e0ad204ec44b00522dac5c0868e805b020c57180b1000a0274358876310ea032409f8311061608a461a85c1005a233c3d9817115b2195433b80a3113100b609f831106160b741238005013a00b2058c09d01060014571802f08a602c439980290dba042649488f90602))) (q (q (ReplayFast.packedGroup 6 0x2b43bf4209806a1c640048208864f0c9c1c442098e86046402887430232082439780a7006a1c6413e82f700ea22841c4423b81ca0b22104c7430232029c056877f00a102b603a802f071203b406880ad0d1d07a63a181e5806a002438c410b806a1c6408581cd80121d0a085c1cd006a042c2f28af90e31073601a83050e3207340f286f10e5e0e2c3dd41e5806a1c640e686e711d2095c427872f157a07a41a688bb04110736085820d078a1cbc1a681cd0dce09bc15e823b078e0c740928145012a06fc06e80e1017a0114204840506ee07920e6c10b006a1c642f2820d078a1cbc2af806b133a09f43ad86ad07a20a6c4b385ff0ca221541ed855702c20d6c2ba81cd09b50f6e085820d0bca0f4442a877107a70d3445b86c501a20f3c1d043d1869a042c2f280bd0812101419c88ad082e1dc21e3c2dd12fa169211dc10b0bca00d411d8718878b0a3455e881f03b20f4c0fb8095061a1a3c3da82fb80ea051417d81c5006e0e221c5c0350e3202f41e242918a0e14143ec422185220f4a0e2c5430441042e01a8719038a2be4085838a878b03cc1a688b70ee10eee11281ff047e0af42f683790492249418f41fd96b21cba0e2c14b0715003600681fd03890e2e01a87190dce0e2c689815a8763153c0ff438b8b7214ec2a18a7b0f6909ae0ed823e83771cbc13e803505321c620c5c02d047d00d60dd8743006a1e5c0c5839e82bb05741c5826a831706ec3a183b103161b9c4e882b9110e02f45a2880302ce05640a8825712ce07541dd8b25196e1cbc112855f0b1e26743c443bb84ae06ec3a180350f2e0eec1dec20d01350eee3ad86ad0aae0ede0b08574876306ec3a1834b826627da01ac1bb0e860ae401a42a7812a0514191428b860201ec1c4403583761d0c01a82a704da274414580370d1e2cc40c7432780ee1a3a15bc5570f090a9e0dd8743110e06ec3a182a7006e0adc1128cb70d1d0ade01a85a705e90a9e0dd89d10e8500d615b80348137089404d4035854e06ec3a180350e5e231c0cac15d028a0c340ca4321828a0252153c1bb0e860adc135815d03760e2c3a1426b863e0c84135885e85170abc15380d505161a3a15bc1bb0e8614a401a87ad0e5d06ee15b8131111e06ea16ac2dd05690ade0dd82b707b2029a15bc1bb03161b9c0698a350d6d062e0698a090336062c3474245875e0f0416a8907056d06ee1228c110376034c00a82ac8377091460882bb141202f450c81bb02621ee44b94245850e0914128c0d310120f1c156424591261b9a06dc251064d0206099848280d30b74004871d0576020458b404f87c601a200ac287009e00542dd801500120a34384804f086211441a6813f10fa265424182dd048900561478009076e0a34384804f0d361c341d8813110fa2654617812905be02bc18885c70f4a182c351801500da036c21884590892121c07e800f0ade15b407484f90ed9036e004828f051a1c241d8887d0d46005416f869b185e04a42ff867d009e2654057889302620ee41b1834b07a2036c20443b98e220fa444c43b1851e002418283b7051a1c2402785a70d360d3421385bd0e32028c289853b015e0ec436a86a300ee0e640a78a6103890ede14680090e12013c12d83d906121f54228828f05ba0b8c4c280af01a20a941a38b850a0a1ec42a4404f80122d5c14680090e3a0edc34d870d0e120b7c4de87ad0b3616bc21883b90776231c56180d1170a102438c833906962c043888617009e0faa1ddc0090e3a1c242cd85af0862105401c43b790fa0c2c3db80d1024a029c5c280390812106c1e28388875701d4112828d115e0f4c36e839981a21da41c44073834a1504039405980b20fd4059432783e20b520c2caf90e3904863fa8c4481bf1e5c05186b101be09943a3818104de048413e8733057a2c9458e82f1037e0c7417a885e82431d1c14c80c7057a04820b8c07500ee1dfc4664121830201ac14c80bd04de1d8c358817105ea029c08c8389063a01d409041718ec61ac4193831f028a048616e877f0f8a1cca06fc0a30e8e037c0b88121052d05c613e83988243037c3b186b10f2e06141b18c3502e217f4328835d01461d1c14c80bd018e0c1c3d5812107330434399412180d61dcc0908654860f029c20a8119188e0e2206fc06b0f2e126c58981cb01461d1c3b180df0e6609f43b985791245037e15e85108147037c05180090e39028e0518307069a0c140ad85bd05f20d5e20a823c860f0c14448830705f211441698398860f0c14183415b869a16ea051c0df014600240ad830508a2106c38c83570b7a0edc16985130706274c19c84bb09322c521abc36918d630642e286d482b7056c00489170e11056e0ad80050e11056e1de89a50f8d028e06f800901461c6208eca0d0e11028e004869b0e1a0c14051811c81ff0eac08440a3827e0c140ad843108b211241a684870d8a0e0c57f888913ca03fc27c80a30a621cb20adc89f116d047617c830681bf037c08e815b06ae1edc069834d0ef6102420283c5091a0e221abc15b06ae27843d08995193d0ede29d857e87331054529435782b6047406f83050f4202ec1698357060e0be4228865c860f0b4c2dc8a7b0a760e0a0adc11d01be09e41838131113e0c1c16e8399050e0b5458582ad02b62e6442380f087330c1c171872714361b5a183c0d3050e) (ReplayFast.packedGroup 6 0x1254179870d0f5a1c2408780db0f720f7417f810b0aca1c440f481c309de0172085c3e915360b1c2b840e385420e0a05dc07d05e6027424a802f0e8e01f4385806b156a038c085873b05fe0f74146881f0176153c087856504be09c40c441378cd215da085c09d005e14841f481cd0ae103de179870a81c71d1c39b869f0e42166c0ef87b2807b01dc0cb88d3007901f604e802f021601f407186d900121b5444e8525069a034c4a183e9116e1b7a071c07d0db2027400486d5021604fc36d802f02d20b4c3d280e30b7a10c4224887f026e269c27c82ff0dae21f44de801705be031409d40e38db2002436a8015027e1b6c2898175106210743f0837f0b1a059c25d87e7017a28640718151095e00741b3859101ed05d62a1817480fb00bc03e809d137e0274017810b03fa04cc1018205086216f42898bfb0766084c24d88330976059c19c87e713a602f420b8cc284271c5c104ca750e750816099808110fe118c39d82050e2d080e57c870a83fb0d342de851317f6084c38580d30812270c3f341e594321f9a0b4c34d02d107261d783928217027408586d90dd6002400a86d501960aa461d80d28217042c3a389bf0139042e0e4809d087a042a0e4c1e5013a00540178a4104a204fc4eb8a4100120b0438681fd0e1227cc5618b0116e226f40e441fd802a00240878391075e0bfc16b80e101da011402983810e220fd41a1837d0e2d07de068898481ff322c2438ce101fe2a7a0f4cc8b0b62130425e8439093a1ea434441e5813a068c46387c90e42118c1d784950569077e2cb88250f59059612482a4828f29a4384409d819e027208dc30d02320c8a061c2530549027601d80c3013a002408d82790e39046e0178a470d8e10c44e7410f81b60252061c09d005e043c08d80af0185046e08d816508a20d1c4bc81db082a0aac0a3823c81871d1c06181cf850e0aec15140c38d3e030c385410f821e05963a3802f0236027457b870b050e0aec48f81db0489051e28282368237051c3a380af0235051e04e82f3005e1a7c38580c3005e14843d687210442029c40f809500ea051c36080d1071102ee11081970d81027604e81650176027436c86970db60d4205dc09d02ca027436c802f00121b5405d89930dad05d629d89a6813b05d4449809c81770ebc05d88d9130907362a783dc839326ec30b417583921d1c057834708a2076c0ba84150cba0dcc11e41c9805e1484085843103b61adc32e80bd0672215439d88790e2d06ee1d788d88217291c017409d82161b64004809d0da9059601d86ea8217042c017816503760b6c004802f0a4a30640e780648377029c0bb8259001215f43884165821600ec0b28009014e1c7406984050fce106c0b383c882cb00bc08580a702ca05a6069840907861f9a0b2c0150416029c29087ad0e12036c04a8075028e0e2406880348217042c087c0af06f616ea085c10b0e8d04060808094821700bc085870b014e034c20487e70672059c5cf410b841600ba082c587082a059201dc0af0ef500d611086a2805f042c3cb802f007600d455a87188077042c3cb81050b2a00ec0f4810f148a055615e82f1078a0bf442f410f805e00d40fe8718820b07943a180cf84da09aa01dc75b006a1c640858797005e1b9c3568660805f042c3cb803b166200ba01dc02f02161e5c01a87190eb61ab401d81e9044a0af4101872f00a30bf404a814504ea0c7201dc03b006a1c640858797005e1d6c35686e711d2237c21c81df159e021201dc0350e3200ec0e6826d0232089415e8324807700bc0858797006a1c6468186e6805f00d438c800900a200ec017810b05e902b60fb8abc80a300ec3a1802f006a1c6408587970eb61ab4028872f04fa0a5c14c88dd158603040648439032a0af4373816915521daa028c74300a2051404a830d006a1dfc0f8831f05b2040c560810f11721a3a028c10b0f2e00ec2ca80350e3201ac3ad86ad00a21cbc13e829711ba0a6421880bd018203243b985d10222039406782cc80a300ec3a1810b0f2e249c02880ad0efe0c4c21882a106021ed403a81f718c2087201dc743007600bc01a871902161e5c3ad86ad03760c5418d8145012a0404397827d0b361eec3d98705158630d455480c90ed618040aa86251455040646c81f105b20414081810108122e6410c41bb806a1c6410481bb0e8608cc46c823b0391082601780350e32042c3cb875b0d5a02f40e4872f04fa166c14b80c1019216bc5618431087204440728aa9059a05543b541c98e860a2c11988d9064e0a8445787b480771d0c0e48145012a0c340858797006a1c6401d872f04fa0a5c0b387ad0a26086c12081fe8393042c3cb80350e3200ec397859b04fa1d6c35682970b5e0a640108431017a030408880e50f5a0b24166822d019f0554067403b8e8608cc46c8051028a0c3404a81f105b2041408181010d1e102401d821880a301443a1402f806a1c640048209006a1c643a1811904da029c017872f04fa0ddc174838b03910f1613783f0839300d438c810b0f2e09f42ca875b0d5a0a642e880c10192145c16681c9052d0dde01a871902161e5c13e837707170394450811086ef1654164402f805e029c3a1811911b20c9e193823b81a21a3a017c0a702161e5c104874304da165408c80350e320b74056872f04fa0bdc11d802e815b)) (q (ReplayFast.packedGroup 6 0x121416e81250639015e017805706d2009436a800d01461c2c38e814b00af00340178057128a016438e871107a61b1420b8449150e01de01c81a880b300bc006894504ae14940f04057805e015c14e871080af015c006858f005e1494012869b0daa1c743788709133a26b42a583d50c6601640b781b712461fba02cc02f0a4a20cc3f74057801a028c012870a809f0d5c2df403d8fb20a44272824305a1009e32686510c2217fc2ce84691341007600687ff005d005e17583d4801b027400680270696027400b802f003a003401380d30a42322c11282b9196a16cc15781af0872059c3748b9f133e27640844017801a005c013801d0b4e027401e8c090fd100f615f80ca804f00bc00e809d007a10f409980271486148443f80fe804f007404e803d087a009c006802f0daa013c3fe8146809f0a34086884507ae10b4078403d813a0074013802f002e0034290803d19162abc02788ad07d21c044a8833b045615c402b812d14e9015e386869b0ef215444a3404f8d361c34388804f0e120a340e482ff021e258401a827300ea051402c404f8a42322c2cd87050b5610c4027812d03d2015c51d833901ba02f44ba405782fa021c30881090d0e27f437b404f8a42166c2d58705155e322c0b5805702fa01dc027824f0aaa15cc3b5822f046a0a1416780b501b901de09e847f0456013e30b85c70f2a28ea01ec00d002e009c36a826f044a0af402783c5024a051404a81bf01ba038401e86a280bb04b409e847f026d015e2908c8b03d2015c4cf813d0456185a02ac5fb0c29009e013802f003a005c00680550416089402e828d021e05143e0405d93261b5c1e28c81024a05140b380950f9e25b202ac01d005e082c00e802f001a005c4c9805d062e0af402a86d680cb040c16c405d803a00bc006801713260af436b8221051a072417f89a70cfe0344145405584660514080401d801a027400e82b9050e0e1c09987bf01b9013e1128b32803b007402a802f003a1c7400b800d013a01dc0e5817b160601f4357829b017a0234027805d06c6276445684f7035e0ce40328a9680bb05ec035899f05361abc58187630d6226dc02e81d503ae0364047807b093e05ac25f856f0c6a0422047c3e717ce121a03dc17b133e2bc43b58ad70ade18d202ec7750ec61ac40d7808f036217dc03d839b00b9023e4cf8b89093e05ac25f852302120cfc321841908ce108c63d404f817a0894061804f13b22184113806714e9013e11280c30ed202f43ba8165009e127c25f833912e9013e3b186b10be617dc318807b0372013c0ea407b8ed21d8c1278a3d0aea15cc1f085130efa107440289f100f60f32046c71d00d601f43578b0302f61d8c35888330ff20ed44cf808d15e217cc3b589d910c20fa40da82630c6a04b42e3408d83660efc2b581d480fb09ec13e8733021e05141d54077803a005c00686eb04de089415e8b33078a04940a28095037e037407086dd007b02f4022803c80cf1da43b186b1024a04f409683890b8e01dc49a4065895a094c271405d8e2e0d7c10783b309d212b44f8401d802e003404e820d0b760454218801c80ab1c74013caf90139007611f84630101005e00e8017001a009c1128cb513a2221c0e382c2804f003400b801d044a019a00ec025005e003400e802714821c72013c20d0a4a0ec44bf401d804a005c006802f0daa007408681ee803b009400e870d0d36003404e802f041a149409987a50a96042c06e80e1018a02fc02a80d70c06127c2f9401d804a005c017801d0e3a0174297802680bb009400e871d001a1b545fa80510e11015e2d8847f03d1013e12382a6803b009400b800d005e0074292802780ca25fa00ec20d07761b5200bc02f128a00bc02e8057001a027403e80170a4a1ac43b186eb0266007415f883307d2009c0b3816f009e210454d86350a9615c42bb822b0e66154410080e70c2e048c162407d813a00bc006805700ba023441b8cc702ce01f406584e6811b1494375883302ce01f606988c280bb015c1de800c80af003404e802f00ae21cc38e8837002e331c0bb87090daa014611982bd00a1015e0178945001a00bc02b83790da9015e2c8849b060a060414f8c3901e6099200ec49b0a4a04cc25d87a50a96035c00e8cb0802f14bc21e85b2801b005c006870b039e01f2006c00d004b0a74017401780fa09e404e802f001a01f40e58525053a096c34d813f12860fa41f783e7061e306411a808d1966323400e80190dee181c02a400d801a017403e809d005e023c179800502721e9400a870d0d360b4c02b814713ca04a41888c2f04520f542e385ff0c8e182c33e80170a2a28ec4cf8025067e0d8c1dc40178c0210d4074801701fa03140364057875e0bfc46c881f05ae0e0c216858d07820f5c26e84df00ad023e006809d00ba00bc1a682d30b7a005409f85130a7629bc1bf84bb0672227c423400d80fa003404782f30e161bcc0dd82ff09662c52047c02f001a126c02e807d069a16f42898bfb106612ec0b38339108e0344591858d10ca023c1d9842e811f041c3dc8218801b027402e807d001a04cc17981ad0e1500362d3834d0b7a2fec29d83b3116a03b41e786c100ee0e64006808f029d017604e805d0176002438e807d182204fc0e58c0b1412286459e830a80bb02ec04e802f027e0054004807d0a42) (ReplayFast.packedGroup 6 0x1e00680a30e8d000e0088331065600bc001834d167d000e008832b005e1d8c1c3870d0006001c36d817b0ff1001e008801d070e1c34012839d0e45000e00883870e1a00bc1c7838506620cac00380030d420cbc0068cff0e46043436d817b0e790046005800d005e0e1c008805b03a200bc1c38049001a163c005801100b6009c4ce803302d6157c557804d0bfe1e2432886e90be62c0c005800d06ba25441e987108067009c01783870022016c01785150a4600342c7800b0abe26742d0801d009a18e430886c9171a15ac210842514020a0c2f981ed050a0b32013c011005e012400e834d006605ec45d8064802300342c7802f0016012400e85a7060a009c2d0855f133a004424d855709aa268461c86c9043e148c28a854d12d219ac09e887e802300342c7800b00920074013899d0abe0c14047851300221a5c0ba821f083a0f4c2a9862f0dbe099c04f80968023012400e8027011e14ec2a18513001a163c005899d0abe0c140e18091128e004401f83d3109a1a92008c00b003a003410f82670a9e18bc20e8010812304f404f80e0811f0fdc0244045801600342c782dd05ee2fa4047402780920d34022800d0b1e002c2ab86c9005e126c61c812b09aa16f42898aa5104615cc1ad83e707de089c0134045809200741fb853b0a86144c048800d00160f4c04e83e90ae215dc0328553048e059c05c86d712aa0af40e1841d03ba011404b409d8e4e1bc436f406781a6193a032cab7005d01560b088228093002c006802f011a1ac404e81d1001600bc04e808d070e1c74006817b00920acc358858f060a019402a859f08ca1b242338b7b090227bc06285850ad212f2032c02f0016061c24084630e2e1dd4029833b06e10156005802f013a023400e83870e3a00340bd804905662c0c358858f0142189c03384f9093a024c25e851309f6172c032873319fe0ba402a40a1805e160c3de40678c22002c00682b30d62163c31380a10c2e118c51e85cb0e2e08a44308774809302341c3871d013a003400586b10092167c23289a100cd0126017800d001605ec5f38b03088619ac337849d0b3a12f427d878708f601241fe4067805e0034005808d003a0e1c38e809d02f62f9c2188b030d62163c2cf846517d210845bd82dd018a1ccc45780650a2605ac4f48ad7017a03245788067153503160178b03001600344ce827d05061abc2f9804c80cb05c40328389061a02d40f9821c813b0034005808d003a027205fc00b08c611ec53a87170e21012602480e0817714840174025857a0bc40124095805e1bec57884ba80cb0514186877f012a07c4032821c812f002c1f4802f06de22ac1ae833b0b8502460488097193d02e617886f1115e076418681c5134d027617a86eb057a065204bc097180e304432c40978fda3072019c091110e00cc0c781a10e49024638482f1103e22bc46c81d9012a0c3435182fb12c1013631885c7009a098c4fd408f812e0cf2043c37b081901e62c1827f050225bc118874080b700fc0208ce50d35016645286b6801700bc047800b001a028c3a3805b0e16105401780590016007407d857e80b71054005800d01461d1c2288059080a035436085bd079e144c017800d0aae20cc4ee8922808f098c1f6400b811a002c00e8091002f0ae4443815d0bca268a005c00b00b200bc006859502f6148408284bc801700bc02c817b003a00345818c05133e016c20d8047073e029c08c86b100f21ccc2d0827d0abe0a6c35780bd0816044419c80e5097e1fe424f8b89001617dc4cc8017059d01e61cf8183044202d2023c363005e01640068b0302f6163c18280c70f660e7c14d86b10b06161c13f84bd097e148c57880471402093c2b585cb0b92048c176405b805e01640bd805b053e02f4183405b80b2031c42a839f0ee90166006802f00b2016c05d86d880b70164006801d00b6021c375405b8bca114453d81750b7d0166017808f001a016400e80a301ee027402c800d01461d1c228802f08360074149805b0de616f42898bfb150e274c05c83e480b7114420d85bd17f62a1c4e9899100f206a402d4059811a016204ec00d005e027405dcb2b0145027604680590e8e11441ab85bc80b3007404e8091073e016205ac0d10db90276006814b01bd024638e85e508a229ec4f685be811f2cac006408d801a021e2ca883f005d01f608e870a80f72864360405991e60afc090405791d60b84209404f88c61e1a012c2fd06420f1200ec01d005e01640e0802500ae013c3758b41110d013e02b805906c601ec2f28451009d01ee02b805906c60094017852507d201ec2b8854f00fa13dc44389d10f1e024203ec02f0a4a0164012898d00f70034017852506c90166017807b06d2016203dc02500b201ec017800d02ee072c2c785250572221c4e88037017a06ac4298cb705ba06f42e6847d01b901ee02c802f001a251401280a305121cea02cc025001a163c017852500ae016436f82b9110e27440b380370cfe057c0ac883310a632dc1af82dd101d01660178525110e066c0b38bb110661fbc3394057804a003405181cf0db100960178057004a0c6400680a300ae0094385871d00b2052a03bc0770d6d0166386869b001a163c017852507d22a942a581bd045615dc2b886d5048e154c08682bd0e12267402c833b128e0daa02cc9691786)))) (q (q (q (ReplayFast.packedGroup 6 0x40018111007a011c3eb85130b1e1a6c06d8257083a2c5438489ad133a18ba023c19702221f5c36a403d8006065c044811103221b5438880c50672218c0b380908007065c0be802f0012000c04c8028800700bc0cb811102fa022401e816502fa112422c834d00062a0c0488183164100f60be80890dbe059421886d3069900be1e7811102fa05d408a86a28003002c0888001166200bc01e8774805f00243a3802711521baa000c00b001200040358111005e1ac43a380270dd6016428980ab01ae27c4222813b162a1dd4399804716b226b435b80bd10d626e40a1405980121d1c01386eb01121dd402c80cd818e215202cc0890eea009c37580a700b100be0058009000201ac0178029028205dc2a782ef0a26074a017cc23004e04440ba810d005e031c5ac898f0cc21b5c08b89c8805f04440128175021a009c05386b7017a1eec066811702d61c9c36b8091005e0ce41ac80b6819b009c33f803190aa19ca000c00b004a002400087470d3e1cec55a807f0346061c01840018016009401380d100021bac021c8a90ee9000606685d10086000434b86a50a3e14cc561814b016d0346013800b004a034437587751506048428980d7012622b41f48951067215c41ac84090a9e02d40e3811c82431dd401386eb022205d44568339012205ac36e40d1804e002c0128ab5034a144c48284310872027c00585130f5a322c2ca800900d606a41478120813f027c06884088243144c3d68c8b01ae16540a880b1038e056409082d10dae25441ac811c8353190433f87530c7e2abc05e8277154d00be0888091066602c40e3802e834b002c0bcc111024f05d4086858c82431a9436f87270f662aa40bc8126821b293c146809101be059c3d940a985260134086810b024202a40b38375032500c61f48030831708340b8411582fa05d40d2818a806304540888030834f0e7c38541a582fa16f419984011011031636a88ad0e2102de029836c80ff2b0c05b403180fe00c4062400b8322002a0c6c2610eea218444881670319068637587471126004203dc0d500f5067e0f286d8807b0224086803c800708e40014073940a000a025c0730005001e003804a82c7058c001419d84d2000a041c0830005045e08b8002806300c4001419b99a2000a0ccc8810005065e425800283232034001418f89fa000a0a4c1490005062e30d8002816302c40014189834a000a0c3c1990005060e4688002830320bc001417d8a7e000a0bdca1f000505de3a7800282eb229c00141718d06000a0b7c0070a6905ae0c8800282d3226c0014165884e000a0afca2100050576685800282b30e54001415389c2000a0a7c4890005022604480028297001c377414783c6000a0a0c38d000504ee34c8002826f260c0014129800e17ba093c007103502a6054800282431d5c001411d8ebe000a08ac4ed000501fe03f80028223129c001410d89d6000a085c71b000504264218002820f2484001407180e2000a082ca030005040e4008002820315ec00140ff869e000a07dca71000503de1a9800281eb194c00140f183ea000a076cb55000503a6409800281cf1fec00140e583ce000a06fca9d000503764cb800281b7262400140d99262000a06bc5390005032e29b8002818b133400140bf833e000a05dc1a7000502e600383408157150400140a38a7a000a050c4c70005027e1aa8002812f132400140958996000a048c4cf0005023e2688002811b12ac00140658952000a02fc19d0005016e1a28002809b0d24001404989e2000a022c8871426000a005c00b0067000c38580150f01002e005871c805f0f7c16884e88017000c253800b17ea2c54384400b800600bc11280270daa1a6c2538b150e1200cc136800b01861c4401f8961069e216c0a089810752133c05e864f02ce21ac3d68afb10c2049c28b8778807f09b40c540338006129c46380330e2222b419c803f114a102201fc00305420c044c0896111a2133a019c0030692022438d898103220a840338408805f00cc5fa802f0e1100ce01386d50066002c388802f0e12242402c4033800e163c2ca80270daa1a6c38a8705004a1c4445683e9005e1c244ce89ad0096154c28b8570805f054c00140278156000a012c003094e0224275803c803b30ec099843d10fe1cea008c003143e0092006c003094e1c6c275816710ee138a005c0030d32022402f8980800f12d4001c011000e007439b80270e1a0cc4197802f0006002c0068ab50ec633fc39186f10db605ec60240278572274406a880306510046005800d000630ec0514007800e000c57c800a800f002c00e800d000e02343a382f90b7229ec5fd4007803a001c00580030266003401789d70022009c44389d10572200c0d080bd06060e8c1d0886d03a21b145904027801600bc00680030266290c57f89d70f4a0744013816b00662a6c05f887e8067002c001813313ae277c04a4027805e003400580030266275c0e8851309721c44005800d1032105c02b85bc8023002c00e8003026600340178aff13ae001c2c78c3d0daa1bc40a387a5133a157c02283c50022155c10f85130a2a16f44ae8431090d004615e8003001600740e18b330d46235c07a4007811a007438e89a3110d000e001800b001a001c1a682f90b75001e0018011001a1744003402581a61f9a008c0030176) (ReplayFast.packedGroup 6 0x12c023803700020fa40458c4d195201545fa827d0f760a5c61a802302da17dc36e89b5013e0f54218812d10fd015603f8732806f0fa415e82250006061c137831d024a05141908037090d011e025803f00060af400382250eea0104393818704de1ff418e8431028a0c8404f83a6807f000c15e8007044a1c7438883e91672012c3848bf5030e09bc18e8125028a0c8443f803792da10c404f8060802f2a0c00b402987d22a6c02e8480803f0004001871107d21a6c3868529011600a42b8854b191608cc2a78551003e118c54d8481025a10e430b4031825a0382015c86b12ce281a010cab50ee9005e55a86ea8027000411382291335001e00380030042004c02380010aae144c0c08aa50dbd004e0008003000e0084386869b0e221b542ab88ad002e13d40c0833902ca025c169801280430004010802b154a144c023402b8002164c0108557182a072c001809d0d4a2d6401b800a80430004001871107d2057441185130d4602fc07440078056000c003802115f200fa010c0010b26155c3648003182a13d401086b10eea1bac02a80531506144c2878089006205bc27c80928043000417a8003118a065459682dd0b2a1c14158830d064604941908223016201c4552887f0a2610c4018802080e300042c98557168e11a43648c150d4a1b7c02a89b70a2e185a003c0010b261c3434d871d0e221b54062859507d21c544d084690e0a01545568517000d00fe015803f08620c04150808113e21bac4278733051a036201fc02b02ba02342da803e8063000c04f803f017a00c2010c6eb00420234218830105421ff403840218db61a5c0a881170dae1eec3d98021018204a2046c09f0cfd019e03383010542258404183a2811302340b5809480cf019c01fc09f0ea500ae0008003057a164c2ab82f5182a1b24044803f032a010401583e9154a092c12e8c4d0a5214ac28c89690cd62bf2044c00100061c7438883e9154a2ce4294819480831dd43a586a500fd005e00085570081000e00b839f000501ce00085570b2204cc60a89d7076d016e0be8115033201ca00bc003002e015e02b820d026608fc231820d17fa120a02cc89f031d015e106815a8083058412b8574806f00042c985570d9209f44ce855f03d6081c14b40178006013407d818f082e112422c805700b60cd42c68101006e2c3a009c44900b5000e044800300b2000400180130112013420d80910dd6155c00b840704ae035436e851b020a144c2b940038112033c009871d01120104026813b16b21ccc00186eb1a260bc445789f1089e03ea001c0010e3a155c06385910ec6072c024800305320a7c2c1858702fe0f2a001c003030e023a048c2bf0121004e04480130b2a242c07d4013883609b40ed8013049a0ad2048c05f029e02442c58caa8123017c09b4089808201ae437818e80b309b404d404180820146026841b014e100a025c051057a0bf419082f50bd9009e0c380490156009a020c38706c6012c020871d0dd60164427873305e2063c05a81f90ed205a202cc04d06c6016408482a102d10106020808900d6020421880fa80ab0154000408980d614a401482f103b207e44b0830101f501ae0268109054203ea020c04100d5020646f88db0b6616bc36d8697018203243104071934e02b436b406b80ce063a02dc58b00ca29ba025c14f0096016605a818e8097012c026805901f2016c02887230d3a01fa02dc14f009a17442898071066e03b202cc14f00ce22dc21883010542258407a851300522414028404b857a053c024826f030e039419b80e6808303ec49e818e804b00942dd400f81ee003a01ac28d03b20bfc0878961009600d201fc8c5030900f605188ee807717942dc85bb088e036a019c5e502e100be431867280531eb4384402780b6023a012c147022500362de80dd014629ba005c34d02c9000e05580d713e10006000800300160024014800d001200a4106877a801b0004001800b032e0444112820d03160a9415a854f08c6003428980a3004a25fc03540258002000c10682250186062c0058293032e042c53d8192801b0fdc2db84310101002e0008003007600040018111006600bc0cb8191041a1b540ff82570a9e29fc0c080890e21000e005876303221c340048737004e1b6c00180890a261c3c00581910e1a002439b80270db6000c085802502920624194400b80160024014803d00160a4c0008225004e003401f826d018603fc097819302a50036013803d00160104375817300b202242898257001a153c4bf405990c61dd2020c07f00821a5c0b988df13b210c407d86a4807b002c004803d0053065c014403d801600041128027004a00fc13680c301fe04240d280ab134e003c4f886410cc2046a012c027004a05e428980ab01ae00f402c877513e22a0c456821106720f3c05a840880b32ad43d68111079e163414689550e4a0a8404f403d809a042c0b58189007a03e436e403d842e2af406f402582221bac09385130f5a2c5436b400386560cb401e40018002000c0048737004e1b6c195832d004a00f605b874a800700040c8870c80030004001803d0012065c01480590a26044461a80a900d605cc3b083ad053e032452889c112fd01ae00486df01e62c5433640598132011e57c83f6807b0004088803d008e00ce3eb8032808f0c140c881a6807b)) (q (ReplayFast.packedGroup 5 0x4c2ab80310002000c59880230aae1b640c085bd0b720be41bd402f805e00ce02f8bbe805f00042ab8013005e00c600481fa805f000c5988023069a072c39b870b186a007c00380f3053e05fc14c80010aae164c2c1858704fe25bc0958a270e81007e001814f07ca22da009c0110002002c0118013003e000c00085930aae30540d1800918662eb41db86d48027000400580230026007e02883610002155c2ca801e8027000c0098009027e00ba009c0030002002c01185570b2a1e1c23481cb0d3e00c400383e90aea26d400982668063000c0a783e5031d00be03e815900cd00ae00187370d3e01fc385402380061c740048746800f000c38880090e75000e00382870572057c0018045110e25ac0b380bb005d005e00083a507e5003e16e8294800f003c00380ce801f000400b81cb000e000c015855709ea003c12b85730a260264021871c801f000c019871d0eea033401980230b421ccc0ec822105e222bc00786dc8047000401189a0805700042ca89a108c6000c00383610dc5008600085950aae164407789a115f62aa42a28020802f00042ab80170b22001c0158031018e0a642c1858712de04ac5138c15053e05fc2bc4031810e00c459886ea8063021c20a80a7080a00e405e864916621eec42e87328057001c019802b006a00c437540358056001c0198017006a2d640aa8732806b001c018c595082a16bc21880768057000400380330aae00ac37585950f0e008e2318119000610540538023033a124413983fa8057000c137802380020d8420a80a7033a00e432480f119ee11bc37140218246085200fc415009e104a00bc01f000e00ec34d80170e39007e000800700661c742ca800306c2268423186e2802f00042948595056e25bc4d0890504960974091841f0bfe11aa003c00700ae00dc001801f0046005c01040238e3a2cec388401f8002000c654803709ea001c00f803100460fa462688a900fe1baa011c031000632a401a803f04fa008c456833900560a5c57481670206024a011c3e9189a1bac2cd87bb0f661d345548ac3186a0214011815707f900fe0018ca90dae1ccc015c8ad07d231343a6802a806b0894001828d03b2207c45788d9021e003c190830d00ea018c1cb83f9016500c60018ca90eea1a9436f804100621c9c3dd874d15522b0c61a876101921daa018c2250006076445788d9001e19ca00fc001000600dc003869b0e3a1c4436a80c5003e0fa455680350e12166c382803f00a602e432586470c1e01bc052803107a900fe0118854805700041f48aad15522b0c0158023029500de01f8037156a061201bc03f0006001c11282bd1666) (ReplayFast.packedGroup 4 0x560288254801b000c0068133002a1b6402c8208802b000c57c80330e150036001800d0346002c1a6801501a61f9c0cd8a0e802b000c00086d900261c2c160884f07221c82006c013002a0b94001870b0056008c1a6801f0e7603cc14c87bb04f61c840e4800c802b0bcc0008003002a1cec1f4800b0e8e12540e585910d3e1cdc009870b004200742318a9b090200a4096813d086610e428b86010c2e30d431282230ab203ac2b2857507ba08a457282cb0e41008606b808300ca043406c401d8002004c0a640158006061c026801f0092023c15081068027004c00a889100060054009801d0db22cc4460874700e600042ab81810afd007600a80130066224400180010aae1cdc38580c70532161c0958bdf053e05fc03c40158006008400e805b034200040018013002a04c400e817b00421654596831105c616b412382610dae144c258819e80430bcc00ec0010026005409880090e1a1a6c54a8163004604d41738b2c802b004c00a800300b61d1c39b8021000601ac00e401580060054011817d02e20be42bf401580061c2c0098737156a0082009c013005e00c4012801504b600dc01a8cbd0dd60b6c0c640258002000c36c8557118200d43a3802505f20dec0c085bc806f034c1a682ad0b7a02842044035856e0002018c001005e))) (q (q (ReplayFast.packedGroup 3 0x5e006813910fe10c40b2400b809a002a00ac00d1876000a005c049011d000e0008013002a00340048003137e1b52001c003001a04fc00584950026005c0038a9b08c60b543db40178006061c0068027029e01240fb810301c622da006c0030036003400980170e8e14a42d9843101f60954000401b8002006c006801f80260954001804d0836052403d84068037000c00f800d0e16031c00d8d070e8e005e00180130fd600f42bf80cb002e0e0a00dc0030e16007c006869f0e6e004c01287470cc2006a012c7eb004305f41a3401b8006007c38580c70d3e1cdc14c827f05020a7c00d8128803f003400ec0130002) (ReplayFast.packedGroup 2 0x15cc016800e80170034004800d00061c3434d8350800f000c002c3d90019000e00980050006008c0578020800700340018005001204c4386869b062221f457d8229102e2aa42a281350be232cc646811f0c12006405e806d0eba03f2002c003001a0054011817d000a005c003800b11261b52005c1870015)) (q (ReplayFast.packedGroup 1 0x16002800d113a000c02d8005001a30ec09c800d10e20c2c03486ea800b001400880038016001c001800d0026008c00480af068e096c28980db0612) (ReplayFast.packedGroup 0 0x1a001c4488001000a007c0014007803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458378 : (runProg 6 (evenMask 217) (s2458378,get4 s2458378 0) p2458378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h94 h106 h107 h122 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458378 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1077,(R u106 Z2161 106),Z3351⟩,⟨(R u7 Z304 7),(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z679,Z1594,(R u37 Z2716 37),Z4011⟩,⟨Z882,Z1868,(R u57 Z2924 57),Z4122⟩⟩,⟨⟨(R u1 Z43 1),(R Z1128 u94 94),(R u37 Z2281 37),Z3445⟩,⟨(R u7 Z343 7),Z1317,(R u57 Z2499 57),Z3911⟩,⟨(R u7 Z720 7),(R Z1655 u94 94),(R u56 Z2764 56),Z4050⟩,⟨Z907,(R u101 Z1898 101),(R u57 Z3118 57),Z907⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1171 71),(R Z2351 u42 42),Z3613⟩,⟨(R u12 Z443 12),(R (R Z1446 u76 76) u124 124),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3967⟩,⟨Z778,(R Z1737 u42 42),Z2798,Z4072⟩,⟨Z950,(R u101 Z1936 101),Z3211,Z950⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u56 Z1200 56),Z2379,Z3690⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),Z1556,(R Z2641 u123 123),Z3988⟩,⟨(R u65 Z849 65),(R Z1814 u67 67),Z2843,Z4094⟩,⟨Z1019,Z2011,Z3294,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1098 u30 30) u150 150),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3372⟩,⟨(R u7 Z315 7),(R u121 Z1268 121),Z2467,Z3823⟩,⟨Z685,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2736 101),Z4018⟩,⟨Z891,(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4130⟩⟩,⟨⟨(R u65 Z62 65),(R u7 Z1137 7),(R u101 Z2304 101),Z3488⟩,⟨(R u71 Z365 71),(R (R Z1337 u94 94) u122 122),(R u121 Z2519 121),Z3918⟩,⟨Z761,Z1659,(R u56 Z2768 56),Z4054⟩,⟨Z911,Z1905,Z3166,Z911⟩⟩,⟨⟨(R u12 Z155 12),Z1184,(R u106 Z2361 106),Z3639⟩,⟨(R u12 Z454 12),(R (R Z1470 u30 30) u157 157),(R Z2588 u122 122),Z3973⟩,⟨Z800,(R u106 Z1752 106),(R Z2802 u120 120),Z4078⟩,⟨(R Z966 u67 67),(R u101 Z1940 101),(R (R Z3232 u64 64) u191 191),(R Z966 u67 67)⟩⟩,⟨⟨Z267,Z1209,Z2392,Z3706⟩,⟨Z609,Z1568,(R Z2646 u123 123),Z3994⟩,⟨Z866,Z1831,(R u56 Z2862 56),Z4102⟩,⟨Z1023,(R u56 Z2028 56),(R (R Z3312 u120 120) u124 124),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1103,(R u107 (R u75 Z2214 75) 107),Z3382⟩,⟨(R u71 Z322 71),(R u121 Z1279 121),Z2483,Z3866⟩,⟨(R Z701 u94 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2748 u125 125),Z4022⟩,⟨Z897,(R u37 Z1883 37),(R u60 (R u57 Z3001 57) 60),Z4151⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1146 7),Z2329,Z3500⟩,⟨(R u71 Z369 71),(R u91 (R u75 Z1370 75) 91),(R u121 Z2532 121),Z3935⟩,⟨(R u12 Z770 12),(R u37 (R u1 Z1678 1) 37),Z2772,Z4060⟩,⟨Z918,(R u37 Z1909 37),(R (R (R Z3183 u30 30) u58 58) u190 190),Z918⟩⟩,⟨⟨Z160,(R u56 Z1191 56),(R u106 Z2367 106),Z3651⟩,⟨(R u106 Z484 106),Z1487,(R Z2593 u122 122),Z3979⟩,⟨Z811,(R u106 Z1756 106),(R u56 Z2807 56),Z4082⟩,⟨Z976,(R u37 (R u7 Z1962 7) 37),(R (R Z3236 u64 64) u191 191),Z976⟩⟩,⟨⟨Z284,Z1220,Z2411,Z3746⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 Z1580 91),Z2689,Z4001⟩,⟨Z873,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4108⟩,⟨Z1051,Z2033,Z3318,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1123 u94 94),(R u107 Z2254 107),Z3388⟩,⟨(R u7 Z335 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2488,Z3901⟩,⟨(R u7 Z707 7),Z1651,(R u56 Z2757 56),Z4028⟩,⟨Z903,(R u101 Z1891 101),(R u57 Z3111 57),Z4157⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1163 71),Z2343,Z3519⟩,⟨(R u1 Z396 1),(R u91 Z1421 91),Z2560,Z3962⟩,⟨Z774,Z1712,Z2786,Z4066⟩,⟨(R Z943 u27 27),(R u37 Z1913 37),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z943 u27 27)⟩⟩,⟨⟨Z180,Z1196,(R u106 Z2372 106),Z3666⟩,⟨(R u12 Z557 12),(R (R Z1497 u94 94) u125 125),(R (R Z2618 u52 52) u179 179),Z3984⟩,⟨(R u65 Z840 65),Z1765,(R u56 Z2813 56),Z4090⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u123 123) u125 125),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z291,(R Z1233 u120 120),Z2435,Z3754⟩,⟨Z670,(R u91 Z1586 91),Z2700,Z4005⟩,⟨Z878,Z1864,(R u57 Z2919 57),Z4118⟩,⟨Z1067,(R Z2058 u120 120),Z3324,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1083,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3352⟩,⟨(R u7 Z305 7),(R u57 Z1253 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z680,(R u91 Z1597 91),(R Z2722 u181 181),Z4012⟩,⟨Z883,(R u37 Z1873 37),(R u57 Z2925 57),Z4123⟩⟩,⟨⟨(R u1 Z44 1),Z1129,(R u37 Z2284 37),Z3446⟩,⟨(R u7 Z344 7),Z1322,(R u57 Z2503 57),Z3912⟩,⟨(R u7 Z725 7),(R Z1656 u94 94),(R u56 Z2765 56),Z4051⟩,⟨Z908,(R u101 Z1899 101),(R u57 Z3123 57),Z908⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1174 71),(R Z2354 u42 42),Z3632⟩,⟨Z446,Z1447,Z2573,Z3968⟩,⟨Z782,(R u106 Z1749 106),Z2799,Z4073⟩,⟨(R u91 Z952 91),(R u101 Z1937 101),Z3225,(R u91 Z952 91)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u56 Z1201 56),Z2382,Z3691⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),Z1557,(R Z2642 u123 123),Z3989⟩,⟨(R u65 Z856 65),Z1818,Z2850,Z4099⟩,⟨Z1020,Z2022,Z3300,Z1020⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1099 u150 150),(R (R u106 Z2169 106) u122 122),Z3373⟩,⟨(R u7 Z316 7),(R u121 Z1270 121),Z2468,Z3824⟩,⟨Z693,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2738 101),Z4019⟩,⟨Z892,(R u37 Z1879 37),(R u121 Z2943 121),Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),(R u101 Z2311 101),Z3489⟩,⟨(R u71 Z366 71),(R Z1338 u122 122),(R u121 Z2523 121),Z3925⟩,⟨(R u12 Z764 12),(R u37 (R u1 Z1666 1) 37),(R u56 Z2769 56),Z4055⟩,⟨Z913,(R u37 Z1906 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z913⟩⟩,⟨⟨(R u12 Z156 12),(R u56 Z1186 56),(R u106 Z2362 106),Z3641⟩,⟨Z457,(R (R Z1471 u30 30) u157 157),(R Z2589 u122 122),Z3974⟩,⟨Z804,(R u106 Z1753 106),(R Z2803 u120 120),Z4079⟩,⟨Z970,(R u101 Z1941 101),(R (R Z3233 u64 64) u191 191),Z970⟩⟩,⟨⟨(R Z269 u5 5),Z1210,(R Z2404 u43 43),Z3742⟩,⟨(R Z621 u5 5),Z1569,Z2676,Z3997⟩,⟨Z868,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2863 56),Z4103⟩,⟨Z1032,Z2029,(R (R Z3315 u120 120) u124 124),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1106,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3384⟩,⟨(R u71 Z332 71),Z1288,Z2485,Z3868⟩,⟨(R Z702 u94 94),Z1637,Z2753,Z4023⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57),Z4152⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1148 7),Z2332,Z3501⟩,⟨Z386,(R u91 (R u75 Z1373 75) 91),Z2537,Z3937⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1692 65) 101),Z2773,Z4063⟩,⟨Z921,(R u37 Z1910 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z921⟩⟩,⟨⟨(R u12 Z161 12),Z1193,(R u106 Z2368 106),Z3661⟩,⟨(R u106 Z485 106),Z1490,Z2594,Z3980⟩,⟨(R u1 Z814 1),Z1757,(R u56 Z2808 56),Z4083⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),Z3245,Z982⟩⟩,⟨⟨Z285,Z1222,(R u107 Z2414 107),Z3747⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1581,(R (R Z2694 u120 120) u124 124),Z4002⟩,⟨Z875,Z1845,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4109⟩,⟨Z1054,Z2048,Z3319,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1124 u94 94),(R u106 Z2260 106),Z3390⟩,⟨(R u7 Z339 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3903⟩,⟨(R u7 Z713 7),Z1652,Z2758,Z4029⟩,⟨Z904,(R u101 Z1892 101),(R u57 Z3112 57),Z4160⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1165 71),Z2344,Z3524⟩,⟨(R (R Z410 u11 11) u137 137),(R u91 Z1422 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3964⟩,⟨(R u12 Z775 12),Z1724,Z2788,Z4067⟩,⟨(R u91 Z945 91),(R Z1931 u166 166),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u91 Z945 91)⟩⟩,⟨⟨Z183,(R u56 Z1197 56),(R u106 Z2373 106),Z3668⟩,⟨(R (R (R u12 (R Z567 u11 11) 12) u28 28) u140 140),(R (R Z1498 u94 94) u125 125),(R (R Z2619 u52 52) u179 179),Z3985⟩,⟨(R u65 Z843 65),(R Z1787 u43 43),(R u56 Z2815 56),Z4091⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R Z3262 u123 123),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z293,Z1235,Z2439,Z3756⟩,⟨(R (R Z675 u30 30) u142 142),Z1588,(R u37 Z2703 37),Z4006⟩,⟨Z879,Z1865,(R u57 Z2920 57),Z4119⟩,⟨(R Z1072 u69 69),(R Z2060 u120 120),Z3325,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1088,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3353⟩,⟨(R u7 Z306 7),(R u57 Z1254 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩,⟨Z682,Z1606,(R u101 Z2729 101),Z4015⟩,⟨Z884,(R u37 Z1874 37),(R u57 Z2926 57),Z4128⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1132 7),(R u37 Z2285 37),Z3449⟩,⟨(R Z360 u136 136),Z1328,Z2511,Z3915⟩,⟨Z758,Z1657,(R u56 Z2766 56),Z4052⟩,⟨Z909,(R u101 Z1901 101),(R u57 Z3124 57),Z909⟩⟩,⟨⟨Z141,(R u71 Z1175 71),(R u106 Z2356 106),Z3633⟩,⟨(R u12 Z451 12),(R (R Z1468 u30 30) u157 157),Z2579,Z3969⟩,⟨Z798,Z1750,(R Z2800 u120 120),Z4074⟩,⟨(R u91 Z954 91),(R u101 Z1938 101),Z3227,(R u91 Z954 91)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u56 Z1202 56),Z2385,Z3701⟩,⟨Z599,Z1562,(R Z2644 u123 123),Z3992⟩,⟨Z859,Z1819,(R Z2855 u120 120),Z4100⟩,⟨Z1021,(R u56 Z2023 56),Z3306,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1100 u30 30) u150 150),(R u107 (R u75 Z2203 75) 107),Z3375⟩,⟨(R u7 (R Z317 u5 5) 7),(R u121 (R u91 Z1274 91) 121),Z2480,Z3825⟩,⟨(R Z699 u94 94),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u101 Z2742 101),Z4020⟩,⟨Z894,(R u37 Z1880 37),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4147⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1143 7),(R u101 Z2317 101),Z3491⟩,⟨(R u71 Z367 71),(R (R Z1339 u94 94) u122 122),(R u121 Z2525 121),Z3927⟩,⟨(R u12 Z765 12),(R u37 (R u1 Z1672 1) 37),Z2770,Z4058⟩,⟨Z915,(R u37 Z1907 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z915⟩⟩,⟨⟨(R u12 Z158 12),Z1187,Z2365,Z3644⟩,⟨(R Z465 u42 42),(R (R Z1472 u30 30) u157 157),(R Z2591 u122 122),Z3975⟩,⟨(R (R Z806 u76 76) u79 79),Z1754,(R Z2805 u120 120),Z4080⟩,⟨Z971,Z1957,(R (R Z3234 u64 64) u191 191),Z971⟩⟩,⟨⟨(R Z270 u5 5),Z1213,(R Z2408 u43 43),Z3743⟩,⟨Z635,(R Z1574 u27 27),Z2677,Z3998⟩,⟨Z869,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2869 56),Z4104⟩,⟨(R Z1046 u5 5),(R u56 Z2030 56),(R (R Z3316 u120 120) u124 124),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨Z35,Z1108,(R u107 (R u106 Z2250 106) 107),Z3385⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1296,Z2486,Z3897⟩,⟨(R Z703 u94 94),Z1642,(R u56 Z2754 56),Z4024⟩,⟨Z901,(R u101 Z1889 101),(R u57 Z3106 57),Z4153⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1149 7),Z2333,Z3505⟩,⟨(R u1 Z392 1),(R u91 (R u75 Z1381 75) 91),Z2541,Z3960⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z2778,Z4064⟩,⟨Z924,(R u37 Z1911 37),Z3198,Z924⟩⟩,⟨⟨Z164,Z1194,Z2369,Z3663⟩,⟨(R u106 Z486 106),(R (R Z1495 u94 94) u125 125),(R (R Z2615 u52 52) u179 179),Z3981⟩,⟨(R u1 Z817 1),(R u106 Z1758 106),(R u56 Z2810 56),Z4084⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u123 123) u125 125),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z287,Z1225,(R u107 Z2420 107),Z3749⟩,⟨Z652,Z1583,(R (R Z2698 u120 120) u124 124),Z4003⟩,⟨Z876,Z1846,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4112⟩,⟨Z1056,Z2050,Z3321,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1126 u94 94),Z2276,Z3415⟩,⟨(R u7 Z340 7),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2493 57),Z3907⟩,⟨(R u7 Z714 7),(R Z1653 u94 94),Z2760,Z4032⟩,⟨Z905,(R u101 Z1895 101),(R u57 Z3116 57),Z4161⟩⟩,⟨⟨Z87,(R u71 Z1167 71),Z2345,Z3545⟩,⟨Z440,(R u91 Z1425 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3965⟩,⟨(R u12 Z776 12),Z1728,Z2796,Z4068⟩,⟨Z947,(R u101 Z1933 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z947⟩⟩,⟨⟨Z186,(R u56 Z1198 56),(R u106 Z2374 106),Z3670⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),Z1553,Z2621,Z3986⟩,⟨(R u65 Z845 65),(R Z1791 u43 43),Z2824,Z4092⟩,⟨Z1017,(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125),Z1017⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1242 57),Z2444,Z3757⟩,⟨(R (R Z676 u30 30) u142 142),(R u91 Z1590 91),(R u37 Z2706 37),Z4007⟩,⟨Z880,Z1866,(R u57 Z2922 57),Z4120⟩,⟨(R Z1075 u69 69),(R (R Z2086 u42 42) u43 43),Z3327,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1089,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3359⟩,⟨(R u7 Z314 7),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z683,Z1614,(R u101 Z2732 101),Z4016⟩,⟨Z887,(R u37 Z1875 37),(R u57 Z2927 57),Z4129⟩⟩,⟨⟨(R Z61 u130 130),(R u7 Z1135 7),(R u37 Z2291 37),Z3469⟩,⟨(R u71 Z362 71),(R (R Z1336 u94 94) u122 122),(R u121 Z2516 121),Z3917⟩,⟨(R u12 Z759 12),(R Z1658 u94 94),(R u56 Z2767 56),Z4053⟩,⟨Z910,(R u101 (R Z1904 u69 69) 101),Z3158,Z910⟩⟩,⟨⟨Z153,Z1182,Z2358,Z3635⟩,⟨(R u12 Z452 12),(R (R Z1469 u30 30) u157 157),Z2586,Z3970⟩,⟨Z799,Z1751,(R Z2801 u120 120),Z4077⟩,⟨(R u91 Z958 91),(R u101 Z1939 101),Z3231,(R u91 Z958 91)⟩⟩,⟨⟨Z264,Z1203,Z2386,Z3703⟩,⟨Z605,Z1563,(R Z2645 u123 123),Z3993⟩,⟨Z864,Z1822,(R Z2856 u120 120),Z4101⟩,⟨Z1022,(R u56 Z2025 56),(R (R Z3311 u120 120) u124 124),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1102 u30 30) u150 150),(R u107 (R u75 Z2205 75) 107),Z3380⟩,⟨(R u71 Z321 71),(R u121 (R u91 Z1276 91) 121),Z2482,Z3854⟩,⟨Z700,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2745 101),Z4021⟩,⟨Z895,(R u37 Z1882 37),(R u60 (R u57 Z3000 57) 60),Z4148⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1145 7),(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨(R u71 Z368 71),(R (R Z1340 u94 94) u122 122),(R u121 Z2529 121),Z3929⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),Z2771,Z4059⟩,⟨Z917,(R u37 Z1908 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z917⟩⟩,⟨⟨(R u12 Z159 12),(R u56 Z1189 56),(R u106 Z2366 106),Z3645⟩,⟨Z483,(R Z1473 u157 157),(R Z2592 u122 122),Z3978⟩,⟨(R (R Z809 u76 76) u79 79),(R u106 Z1755 106),Z2806,Z4081⟩,⟨Z973,Z1958,(R (R Z3235 u64 64) u191 191),Z973⟩⟩,⟨⟨(R Z272 u5 5),Z1219,(R u107 Z2409 107),Z3745⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z1579 u27 27),Z2683,Z3999⟩,⟨Z871,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2875 56),Z4107⟩,⟨Z1050,(R u56 Z2031 56),Z3317,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1109,(R u107 (R u106 Z2251 106) 107),Z3386⟩,⟨Z334,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2487,Z3899⟩,⟨(R Z704 u94 94),Z1649,(R u56 Z2755 56),Z4027⟩,⟨Z902,(R u101 Z1890 101),(R u57 Z3110 57),Z4156⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1161 71),Z2339,Z3506⟩,⟨(R u1 Z395 1),(R (R u91 Z1389 91) u123 123),Z2548,Z3961⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),Z2784,Z4065⟩,⟨(R Z938 u27 27),(R u37 Z1912 37),(R (R Z3205 u122 122) u125 125),(R Z938 u27 27)⟩⟩,⟨⟨Z179,(R u56 Z1195 56),Z2371,Z3665⟩,⟨(R (R Z487 u73 73) u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z2616 u52 52) u179 179),Z3983⟩,⟨(R u1 Z821 1),Z1761,(R u56 Z2811 56),Z4089⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u123 123) u125 125),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z290,(R Z1231 u120 120),(R Z2432 u79 79),Z3753⟩,⟨Z661,(R u91 Z1584 91),(R (R Z2699 u120 120) u124 124),Z4004⟩,⟨Z877,Z1858,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4113⟩,⟨Z1058,Z2055,Z3322,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1127 u94 94),(R u37 Z2278 37),Z3443⟩,⟨(R u7 Z341 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2497 57),Z3909⟩,⟨(R u7 Z719 7),(R Z1654 u94 94),Z2762,Z4033⟩,⟨Z906,(R u101 Z1896 101),(R u57 Z3117 57),Z4167⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1169 71),Z2349,Z3610⟩,⟨(R u12 Z441 12),Z1431,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3966⟩,⟨(R u12 Z777 12),(R Z1734 u42 42),Z2797,Z4069⟩,⟨(R u91 Z948 91),(R u101 Z1934 101),(R (R Z3210 u94 94) u122 122),(R u91 Z948 91)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1199,Z2375,Z3689⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),Z1555,Z2633,Z3987⟩,⟨(R u65 Z847 65),(R u107 Z1799 107),Z2832,Z4093⟩,⟨Z1018,(R u101 (R u71 Z2000 71) 101),Z3293,Z1018⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1244 57),Z2450,Z3773⟩,⟨(R (R Z678 u30 30) u142 142),(R u91 Z1592 91),(R u37 Z2710 37),Z4010⟩,⟨Z881,Z1867,(R u57 Z2923 57),Z4121⟩,⟨Z1076,(R u106 Z2158 106),Z3328,Z1076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458378 ok2458378)
