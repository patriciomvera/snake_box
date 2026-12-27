import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2440995 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 1468229559387799623) (lf 68726792478821)) (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082649251) (lf 5436416017) (lf 16577781975)) (node (lf 5838659603) (lf 797232803100295312) (lf 696345) (lf 3227913)) (node (lf 14966595743) (lf 11658617006051033448476) (lf 13060772241828668530722) (lf 3277149))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 3154452519) (lf 8560226109437932765320) (lf 139104127590573)) (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 130303739125901) (lf 14430150867) (lf 17114816699)) (node (lf 101165808427158) (lf 1482805) (lf 16846119067) (lf 3195163)) (node (lf 123705863954585) (lf 17114325151) (lf 130307497435301) (lf 3219847))) (node (node (node (lf 1368199) (lf 13893009460) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 1925339) (lf 131407411994799)) (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 14295908548) (lf 17181941996)) (node (lf 102815008776339) (lf 34088216215574) (lf 69825498701911) (lf 3326251)) (node (lf 3615787041520735256611) (lf 140750240481440) (lf 9076870068535266394310) (lf 16912539772))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 15906480269) (lf 811091)) (node (lf 29139004465171) (lf 8781505959783715651750) (lf 1108007568553951382) (lf 17249067233)) (node (lf 10537353356) (lf 138001260044443) (lf 1843297) (lf 3342661)) (node (lf 24741763391493) (lf 117111747322053) (lf 7449960491) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 8486466157489704943750) (lf 7315693645)) (node (node (lf 385041) (lf 139651399532616) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 123709085556881) (lf 8389615707)) (node (lf 118207768879251) (lf 3557187619) (lf 598041) (lf 3162383)) (node (lf 12819095703) (lf 4228341807) (lf 15772475619) (lf 3318163))) (node (node (node (lf 4630683653) (lf 13892943916) (lf 4630683653) (lf 4630683653)) (lf 6912598055) (lf 745551) (lf 1135037413930598572)) (node (node (lf 5435957261) (lf 123159530176596) (lf 5435957261) (lf 5435957261)) (lf 130303739076749) (lf 14430134419) (lf 68727732019261)) (node (lf 1269787) (lf 32988906012692) (lf 68725718605909) (lf 3178789)) (node (lf 10805813393) (lf 12819308721) (lf 1044961022799544484) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 125356405981236) (lf 22541666164741) (lf 22541666164741)) (lf 26391030824968) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 6376054867) (lf 69827176546366)) (node (lf 981886983952621714) (lf 12416524441) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 11476983971) (lf 1630403) (lf 9076870068535266164902) (lf 94568200896536))) (node (node (node (lf 7379454313395251101828) (lf 1597519) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32438613270563) (lf 647239) (lf 2023651)) (node (lf 29138736029701) (lf 3288719401) (lf 6510272597) (lf 3187075)) (node (lf 4228128799) (lf 1126004372998013082) (lf 140752589668560) (lf 3162443)) (node (lf 55528088969221) (lf 117111478853765) (lf 15906726115) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 4899528713) (lf 7315497005)) (node (node (lf 1216014783430770704) (lf 14362992726) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 59927477723173) (lf 1008921229322190992) (lf 8523833403)) (node (lf 963857191877664902) (lf 417811) (lf 6241869851) (lf 3293455)) (node (lf 53328528793625) (lf 69823216705567) (lf 59930162520101) (lf 3309923))) (node (node (node (lf 11074084997) (lf 125355869110316) (lf 11074084997) (lf 11074084997)) (lf 127005338427555) (lf 1695949) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 139652204838996) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693907596) (lf 51132995624981) (lf 68727664771132)) (node (lf 50031738707987) (lf 12349513906) (lf 68725987057741) (lf 3211559)) (node (lf 123705863905425) (lf 17248542881) (lf 61029808136231) (lf 13422878792))) (node (node (node (lf 40134926082057) (lf 13087752250) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 5167947789) (lf 7382859856)) (node (lf 5570256915) (lf 12819243183) (lf 47834326425623) (lf 141304358887647)) (node (lf 51131384569883) (lf 4501284810151336230954) (lf 123710025162911) (lf 3244351)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 128108608430249) (lf 109961363914776))) (node (node (node (lf 9887797112474236461060) (lf 15033983072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318609451) (lf 1695943) (lf 2056403)) (node (lf 46732801122309) (lf 11215841098488869093392) (lf 6510272537) (lf 3252619)) (node (lf 6375596059) (lf 68723570860085) (lf 1153045214564843680) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 16846282987) (lf 10469629980)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 110514274869385) (lf 139104127639781)) (node (node (lf 1695889) (lf 15302516836) (lf 1695889) (lf 1695889)) (lf 3984766962290204639244) (lf 6107603027) (lf 16980599003)) (node (lf 144128933447761928) (lf 12148170899) (lf 14967070931) (lf 3211543)) (node (lf 88521357631641) (lf 12819325103) (lf 59380406452260) (lf 3285391))) (node (node (node (lf 13221798021) (lf 102266661453876) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 1794255) (lf 7449927727)) (node (node (lf 10805715081) (lf 138552827412566) (lf 10805715081) (lf 10805715081)) (lf 3288719403) (lf 51132995510293) (lf 140754468946156)) (node (lf 120407194837147) (lf 4161159206) (lf 68725718491165) (lf 3195179)) (node (lf 2617548835) (lf 17248428193) (lf 60480052314150) (lf 14362402902))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 15906513101) (lf 7248412720)) (node (lf 12013756563) (lf 16040452267) (lf 122609976533143) (lf 9445881521099197104318)) (node (lf 88521223397517) (lf 4501284809600976371738) (lf 140202699579551) (lf 3178821)) (node (lf 55528088969251) (lf 55531042021381) (lf 128108407095464) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (lf 129204361732267) (lf 5436448841) (lf 1728691)) (node (lf 1677910035) (lf 11879686313) (lf 6510256201) (lf 3326211)) (node (lf 3468267126628559306774) (lf 33538661785629) (lf 7181475939) (lf 3260753)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 1941613) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 94569274638376) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 127008023060679) (lf 59930565189677)) (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167055019) (lf 6510223377) (lf 2056315)) (node (lf 5838725143) (lf 1466419) (lf 794697) (lf 3326217)) (node (lf 10671579287) (lf 11658900734477227950124) (lf 15504023779) (lf 3211615))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (lf 6912548903) (lf 1044945627757707400) (lf 130307497500845)) (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 97318390243469) (lf 14698586323) (lf 16846250171)) (node (lf 101165338640520) (lf 33538661834773) (lf 1126021967331868826) (lf 3244315)) (node (lf 15100813471) (lf 140200551866543) (lf 1062977070778040516) (lf 10201653272))) (node (node (node (lf 1630343) (lf 116560312827956) (lf 1630343) (lf 1630343)) (lf 26391030841380) (lf 1053962173398220994) (lf 140203773485231)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 14295908548) (lf 2089087)) (node (lf 120409073868947) (lf 12416622761) (lf 69825498701855) (lf 3178801)) (node (lf 11208532131) (lf 1153025970560958624) (lf 9076870068535266394278) (lf 17046757502))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 1062963875027648652) (lf 811059)) (node (lf 46732801122323) (lf 1450033) (lf 1108003719927611542) (lf 17249050849)) (node (lf 10738704524) (lf 855786745484361882) (lf 436900847076114464) (lf 3211591)) (node (lf 55528357437477) (lf 125907840344261) (lf 7181459499) (lf 139648178307096)))) (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1646665) (lf 7315693613)) (node (node (lf 647185) (lf 14227767375) (lf 647185) (lf 647185)) (lf 1417261) (lf 123709085524113) (lf 8389615675)) (node (lf 118208171548823) (lf 3557187603) (lf 1794139) (lf 3211535)) (node (lf 14966579351) (lf 4228341791) (lf 15504007331) (lf 3342687))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (lf 10847144907794660253730) (lf 876623) (lf 1067481769849749676)) (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 14698569875) (lf 68726792364093)) (node (lf 32437673631771) (lf 29140413874196) (lf 68725718605853) (lf 3195173)) (node (lf 123705863938193) (lf 12819308705) (lf 1062975421309026468) (lf 12080701492))) (node (node (node (lf 40134925950981) (lf 126455917625396) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 7315529805) (lf 1144045712696787118)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 6376054807) (lf 69827176415294)) (node (lf 1286173) (lf 101716906541208) (lf 123710025195735) (lf 3244349)) (node (lf 12013854883) (lf 1728707) (lf 9076870067985174806694) (lf 98966247473176))) (node (node (node (lf 1155085) (lf 1695939) (lf 1155085) (lf 1155085)) (lf 58827831877675) (lf 778319) (lf 2023635)) (node (lf 46732801155093) (lf 3288703017) (lf 712789) (lf 3195139)) (node (lf 6375612447) (lf 1126002723126591642) (lf 123709957996704) (lf 3195211)) (node (lf 29140078338053) (lf 125907571875973) (lf 16846266603) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 44535120437257) (lf 68726792429645)) (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 3984766962290204688420) (lf 1008921229322158224) (lf 8255266875)) (node (lf 963857191810515078) (lf 3959840803) (lf 6376087635) (lf 3326223)) (node (lf 18143888220177) (lf 8523341871) (lf 59380406698052) (lf 3342691))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (lf 783718705347707014) (lf 1679555) (lf 7449960551)) (node (node (lf 10805715085) (lf 123159664394326) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 46734814781461) (lf 563017030879117372)) (node (lf 10404368998033204142098) (lf 101167217918116) (lf 68725987057693) (lf 3227943)) (node (lf 15100813465) (lf 12416589985) (lf 60480052543558) (lf 1105999))) (node (node (node (lf 9740205143287027277828) (lf 109963645616186) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716168335497) (lf 7315628109) (lf 7382859824)) (node (lf 3025491222364862709779) (lf 16040468655) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 33537319477269) (lf 4501284810151336230938) (lf 140202833862815) (lf 3277119)) (node (lf 1351717) (lf 55531042054213) (lf 128108474212521) (lf 10201194520))) (node (node (node (lf 9887797121271134789636) (lf 15302418532) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10994736881380318601250) (lf 1827023) (lf 2056371)) (node (lf 83418980732527781374738436) (lf 97318524526761) (lf 712777) (lf 3260675)) (node (lf 4228112407) (lf 33539064438813) (lf 140752589553824) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 16040943787) (lf 13892812828)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 114912455598217) (lf 130307900350637)) (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 5704933395) (lf 16980598971)) (node (lf 101715094462601) (lf 12550824099) (lf 16846151899) (lf 3227927)) (node (lf 10805829789) (lf 12819325087) (lf 130307766132933) (lf 3309935))) (node (node (node (lf 882795696314450053) (lf 13087703092) (lf 882795696314450053) (lf 882795696314450053)) (lf 1384489) (lf 1925327) (lf 8523735087)) (node (node (lf 11879456905) (lf 139652339056726) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 414377900465750036) (lf 140754468946156)) (node (lf 102814874558611) (lf 4161159190) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 2885984291) (lf 104465954111648) (lf 135805726957799) (lf 15033491552))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 14027432077) (lf 1007715)) (node (lf 14161240211) (lf 12819226791) (lf 135804116066455) (lf 9445881518900173848766)) (node (lf 87971467575436) (lf 105015911276699) (lf 8265145767599913156766) (lf 3195205)) (node (lf 29140078338083) (lf 11953868503918762827780) (lf 1925227) (lf 123155503644696))) (node (node (node (lf 95118293049477) (lf 13422420040) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 6510223437) (lf 1126035161941164210)) (node (lf 2080579607) (lf 97318390276241) (lf 794709) (lf 3350935)) (node (lf 10805829787) (lf 68723570810925) (lf 6778806307) (lf 3342673)) (node (lf 125905424130211) (lf 1630279) (lf 7315742821) (lf 125354795368476))))) (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 95119098552453) (lf 7896134315035445444742) (lf 68726792478765)) (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 8523849851)) (node (lf 10256777031044749778962) (lf 434227) (lf 6510157849) (lf 3178765)) (node (lf 12819095707) (lf 11658900734477227884572) (lf 15772459235) (lf 3244383))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (lf 3154436131) (lf 1044949476249747592) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 14295916691) (lf 16846119099)) (node (lf 828750302635278472) (lf 33538661720085) (lf 53332555817045) (lf 3326235)) (node (lf 88521223381137) (lf 140200551866527) (lf 1062977070778040484) (lf 10470088732))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 22542538801160) (lf 1679437) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 1745092) (lf 69826438225983)) (node (lf 837756402579759250) (lf 12416622745) (lf 69825364451415) (lf 3244337)) (node (lf 11476967587) (lf 140749837828256) (lf 8781695141208057757862) (lf 85772107743256))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 1695823) (lf 67076786634802)) (node (lf 29139004497941) (lf 26941189365801) (lf 1108007568553853078) (lf 141304291885280)) (node (lf 1302559) (lf 1126004372998078634) (lf 141302345490641) (lf 3227975)) (node (lf 29139809902597) (lf 112713432342661) (lf 4501501009324950700074) (lf 92369446043676)))) (node (node (node (node (lf 1335429) (lf 11274936360) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 40136939708425) (lf 8389501005)) (node (node (lf 647199) (lf 14228774996) (lf 647199) (lf 647199)) (lf 59926403964965) (lf 1008921229322191048) (lf 8523833451)) (node (lf 711652314142883974) (lf 483379) (lf 6376104027) (lf 3244303)) (node (lf 14966841503) (lf 8523341883) (lf 15772442787) (lf 3195235))) (node (node (node (lf 2508919334607006007301) (lf 117659287601196) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127004935774371) (lf 876635) (lf 1135037413930401964)) (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 8043744303020015894674) (lf 68727664902236)) (node (lf 32437539397651) (lf 32988905898004) (lf 68725987057749) (lf 3227941)) (node (lf 15100813469) (lf 17248542905) (lf 1062977070777794724) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 6241755205) (lf 7449976881)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 5839052823) (lf 69826371108926)) (node (lf 33537051025429) (lf 1531963) (lf 140202833862875) (lf 3277117)) (node (lf 15235080355) (lf 1859779) (lf 128108608659657) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 10994520702001000833058) (lf 909391) (lf 2023603)) (node (lf 29139004465157) (lf 3288702993) (lf 5839167513) (lf 3219847)) (node (lf 2080595991) (lf 33539064504365) (lf 140752589668512) (lf 3244363)) (node (lf 55528894341157) (lf 125908377247941) (lf 15906726059) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 4899512329) (lf 68726792429613)) (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 3984712917445207425036) (lf 1728595) (lf 17114833147)) (node (lf 1253401) (lf 12550840499) (lf 6376087579) (lf 3178773)) (node (lf 53328528744465) (lf 8523341855) (lf 59380406698020) (lf 3211631))) (node (node (node (lf 11074117765) (lf 138550008840236) (lf 11074117765) (lf 11074117765)) (lf 1035920284480454790) (lf 1794253) (lf 8523735147)) (node (node (lf 11879456909) (lf 125358687682646) (lf 11879456909) (lf 11879456909)) (lf 1062946280693858444) (lf 6241820741) (lf 68726725247036)) (node (lf 87421711769747) (lf 12148162724) (lf 68725718556749) (lf 3309863)) (node (lf 15100813457) (lf 17248493745) (lf 60480052543526) (lf 1695879))) (node (node (node (lf 84122371432581) (lf 12482895930) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 6241755149) (lf 60480387940400)) (node (lf 10403111059) (lf 11745452199) (lf 423386199232135190) (lf 9445881521099734106302)) (node (lf 51131384602653) (lf 4501284810151336165402) (lf 140202699612375) (lf 3326271)) (node (lf 24741763391523) (lf 55530236715013) (lf 128108541542600) (lf 13892780056))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 96218878664867) (lf 1958095) (lf 1859795)) (node (lf 83418980840616371656237060) (lf 11879702701) (lf 5839069209) (lf 3285391)) (node (lf 6375596055) (lf 68723570860077) (lf 1859683) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 7822338331541218279556) (lf 15772442795) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1044949476249747652) (lf 139104127639725)) (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 6107586579) (lf 17114816747)) (node (lf 828750302635278472) (lf 12550824083) (lf 14967070875) (lf 3277079)) (node (lf 123705863954589) (lf 17114325179) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 14295908548) (lf 17181942010)) (node (lf 120407060603027) (lf 3355754518) (lf 1826911) (lf 3260715)) (node (lf 6644080675) (lf 140750240546992) (lf 131407277777095) (lf 15301927012))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 15906480325) (lf 1007699)) (node (lf 945853788618670227) (lf 16040452263) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 10738704538) (lf 138001528610971) (lf 9371954918371161129118) (lf 3227973)) (node (lf 55528894275619) (lf 11953940561512800755716) (lf 7315742819) (lf 125354526933016))) (node (node (node (lf 112710479093893) (lf 13893173320) (lf 112710479093893) (lf 112710479093893)) (lf 129204227498147) (lf 5436448785) (lf 17114783975)) (node (lf 5838675991) (lf 11879686289) (lf 6510256153) (lf 3178761)) (node (lf 10805829783) (lf 68723570810909) (lf 7181492323) (lf 3195219)) (node (lf 99517413499043) (lf 56630687899719) (lf 8389501035) (lf 126454307012636))))) (node (node (node (node (node (lf 141839281831940) (lf 102265856147496) (lf 141839281831940) (lf 141839281831940)) (lf 125905692598437) (lf 8486430125394151096454) (lf 8389501029)) (node (node (lf 253969) (lf 138551887888456) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 123709085556937) (lf 8389615723)) (node (lf 87421443301523) (lf 3959857203) (lf 794649) (lf 3244301)) (node (lf 14966579355) (lf 1564735) (lf 15369789603) (lf 3277151))) (node (node (node (lf 2483200005) (lf 11543371820) (lf 2483200005) (lf 2483200005)) (lf 6912532515) (lf 647245) (lf 1135037413930598604)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 130304007577741) (lf 14698602707) (lf 2072701)) (node (lf 101165808427144) (lf 32988906012708) (lf 68725987057755) (lf 3244321)) (node (lf 10805813401) (lf 1144019321196232862) (lf 8707908163813707907236) (lf 11275395112))) (node (node (node (lf 22541129293829) (lf 123157382692916) (lf 22541129293829) (lf 22541129293829)) (lf 26391030841352) (lf 5436448837) (lf 1144045712696983758)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 1761367) (lf 69827176546398)) (node (lf 981871590655615122) (lf 101716973658265) (lf 69825364451359) (lf 3326257)) (node (lf 12013838499) (lf 1614019) (lf 9076843046387410583718) (lf 92369177608216))) (node (node (node (lf 7379382255801213173892) (lf 13423370312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747504683) (lf 663631) (lf 2056439)) (node (lf 46731190542357) (lf 3288719405) (lf 9076798001593970114710) (lf 3162371)) (node (lf 2214846487) (lf 1126004372998078618) (lf 141302345490593) (lf 3342663)) (node (lf 55528894308389) (lf 125908377215173) (lf 16040960235) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 13892911144) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 44535120453641) (lf 8389500973)) (node (node (lf 647215) (lf 14362001487) (lf 647215) (lf 647215)) (lf 33538393350181) (lf 941365585509941392) (lf 8523833435)) (node (lf 963853893275631750) (lf 417827) (lf 6241869907) (lf 3260687)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 1876069) (lf 3228003))) (node (node (node (lf 9463472261) (lf 123156845821996) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 1486246157188972620) (lf 1135037413527748780)) (node (node (lf 5436219409) (lf 138552693194836) (lf 5436219409) (lf 5436219409)) (lf 8707655931444491223180) (lf 1744981) (lf 68727664902204)) (node (lf 50031738724379) (lf 101167217918116) (lf 53332555767837) (lf 3326245)) (node (lf 10805780625) (lf 17248542897) (lf 1892455) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 139650057355316) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 7315497029) (lf 7449747505)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 52232641470487) (lf 572024230268092478)) (node (lf 51129237069845) (lf 34638710399019) (lf 140202833862871) (lf 3309885)) (node (lf 15235113123) (lf 1613893) (lf 128108608659625) (lf 13087473688))) (node (node (node (lf 24740957888517) (lf 14362894422) (lf 24740957888517) (lf 24740957888517)) (lf 10994736874783114616866) (lf 1712335) (lf 2056419)) (node (lf 46732801187861) (lf 3288670225) (lf 794711) (lf 3227907)) (node (lf 4228112411) (lf 33539064504349) (lf 1153045214564843680) (lf 3260747)) (node (lf 55528894275589) (lf 117111747289221) (lf 16040943843) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 360328107062231048) (lf 68726792233005)) (node (node (lf 1433745) (lf 15301640271) (lf 1433745) (lf 1433745)) (lf 3984766962290204688396) (lf 5839167571) (lf 16980599019)) (node (lf 13745439023113) (lf 12148170915) (lf 4501428942933745877018) (lf 3227925)) (node (lf 10625756950164884652056) (lf 11732696719070832476190) (lf 55531914428452) (lf 3244399))) (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487942) (lf 1925325) (lf 8523735143)) (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 6241820693) (lf 141304224768237)) (node (lf 102815008792731) (lf 12349513892) (lf 68725718556701) (lf 3326247)) (node (lf 1335331) (lf 17248493729) (lf 56631426072614) (lf 14228185172))) (node (node (node (lf 92918464454789) (lf 13893058618) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289417) (lf 14027432133) (lf 7382630448)) (node (lf 12013723795) (lf 12819226795) (lf 122609976631495) (lf 9445881521099733975230)) (node (lf 51131384569877) (lf 4501275802401721630746) (lf 140202699612319) (lf 3350935)) (node (lf 29139809902627) (lf 55531042086981) (lf 128108541313192) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 1712209) (lf 1859763)) (node (lf 1237015) (lf 11879702697) (lf 712729) (lf 3293443)) (node (lf 6375858207) (lf 68723570860061) (lf 6913040483) (lf 3244369)) (node (lf 95119098552483) (lf 8412634141899923931268) (lf 9224444023324234498218) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 98967589650476) (lf 1409359877) (lf 1409359877)) (lf 2751782947) (lf 936859236700815496) (lf 139104127590605)) (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 12470404365078758055954) (lf 17114816731)) (node (lf 87971199107208) (lf 837768498751226002) (lf 14698569883) (lf 3326231)) (node (lf 10805829785) (lf 17114325167) (lf 128108474179749) (lf 3187075))) (node (node (node (lf 1237127) (lf 12080242740) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 1925315) (lf 140203773485287)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1745106) (lf 16980590828)) (node (lf 120409073885339) (lf 4161060886) (lf 69825498701915) (lf 3309867)) (node (lf 2886000675) (lf 140750240546976) (lf 128108608413863) (lf 15436144742))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 13758931085) (lf 1007667)) (node (lf 29138736029715) (lf 16040583343) (lf 999917328870719638) (lf 17249067261)) (node (lf 87971467575436) (lf 102816351084699) (lf 9371950412022486253726) (lf 3293509)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 7315742763) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 6510223433) (lf 17114783959)) (node (lf 2080563219) (lf 11879653521) (lf 696393) (lf 3211529)) (node (lf 12819112095) (lf 68723570745373) (lf 6913024035) (lf 3277139)) (node (lf 125905692565667) (lf 1468220762757857351) (lf 7315742765) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p2440995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2abe34084030b061704272891d8c6224724b1c3bf078a06244b14aad88ea11cc407889d0db20e1c4fb4aab83da077c40b4aa9860a240a553c6710da52a961e383c908392a8e0ef8a5c95430bfc4b146db80be031236cc6db0cce1b62128c25107752a7e23f865891cf239c08e49e180ba278254ec60f0d692a6e34286b08f5b1eb40524a9981ee14f42704a978be60a1a54ac1f704f60aaa549c27b03a12a460fb820500362a3e09d815c951b26ec1944a8b8d0a1b2a544c077034a058a543c79f0dce001a3aec79d0eb92a1615d8652950701941304a8188fe195a380c79d0e0129fe3458a7d8a661ac253dc343066d29e63b9842e94ef0c5419a4a7583ce0922539c5f90d7d29c6182833c94df19ac25e4a6d88321302535c37112f529a626086790669299e33a85ca94cb0ccc531c67909812986032842294bf15f42bf88e494bb0c144f44a5b81f603e44764a5983ce25b247ac37111e9295e07e833a94ab0e6c09b836294a706a44b44a5187fa16da527c2fd05ea02923a1c2f10e8602424ccc695114a21e435b88b1133219c44ed4a4d86de0ca2525c70b012129262bb85b2948f19c42614a458d2a229443c86b711622664521c6710d82290622e84c2947f061c0a44a3d8c4a282251cc34306611ade35b869514720d1451dc5010fc528e651586b6946f11643604a3585d627ba519c345145528c63398975841625d2517c211066928b622f85aa945719cc1984a298ce60cd2511c76d085d287e1e98598943308741214a0381aa280a4a4c5770c16165235bc695109e21e445289990d3621943378a19143e1adc51481d3144625244644a29860e0c9c195836d01d620dc3f18a2780fe28960d381629447074c0f681e7106e207403f8a2185f20ad235bc69b0d2a21941838879114a1adc4cc4a0b8cde174c2d246b78d6e187c3128a0b119223fc41b4a1f8d2a13fc4444a1d8b9e169250dc07f02c5286634a884f0d362194183880106de285e0778328942b03ac1954a1384ca0d5a508c387141f0b8c1dd4a0d834e1b04230816294170db441b86250d811e060f082488edf1e0437ac42f0dea1dba504c07f05690e2611083890671281e3388768940b0b540e482889407060c0a44a0187d616a2359c6b30cb616524ffc36d13fb0c1c48149d18b06173c4e849fb93ae083412f85a50b52117401983f493f3160c34084030b9a171a4fbc223067127d62e7825a93e71a144d049f18b2a196c35749ef8446090a4f6c36506c61a940c1814693d7088c12249e986f60c9a4f3c34513cb0c5419747538e1e1e643a949e38c0e1aba4f0c20d04bd277e00380f30dce1e7c38a49dd842607fc00d49db87da12f24ecc58307ce17342d449d7841a0fcc2d449d583a60c9a4e9c4a3097927460fd85a4939f16142d149cd80b60fa4211476987c212f205fc0bf05a60292374c6e90ed210ba4e5c5770b2927263d086ea938f120c32c49c58d0a1aba4e1c5e70c960b7c16c836493831a441a849bf8cbe1b2a4d3c2f9134d26f61c6833a92ef06cc4bb49bb8cbe1ac24d4c277135126e617b83bb05b609824dbc3e70b4526d631b8650936719bc35f492d8dbe24b24d8c40309cd26be3b5842e935b04dc0c749ab87460e9405249a9826e02924d3c1f704b1269613d836a9347128425f46fb8df61dca4b4c39912d126862a086ca933f05ec4c6c36706d605fc4c6428186360a041b2499d8cea12fa4cdc1a70239266634b86990885265e36f83bf132b0e7c1d080a4932709840e18262932309ec156498f863a0c6c00d498d85ae02924c5c4a10cfe138a4c4c5830b45261e0fe8334930b18842d2498383fa0cba4c0c4030d02138a4bfc6850c2a1aba4bec4a5098125ee34586b092f3199c1b349778dc60f124bac343065d25ce1f385a892e3006c4b7c3c70792108a4b6c305065525ae15582ad08c202024b4c39b0149259e299837f0c2a1ad24b2c3e712a616a24b1c2f701492586305865892bf07e4197495d873a0d9a4adc5770b2d256618b832e92af128c25f43f9884a108c22b83f892ab06cc08f49538cea13024a8c7190e431e84390494f8c1616624a6c26f0e721cc24a5c6210d751ce63d0873892930f8c2d549478ce61afa4a2c203106121b6436801a9287129406e494190a21eb400d493f836622f239ec7990e7924f60d981249277174c1a3820b04bd24e60c38146926f0e3436549358c7218cc499c091085e1c2c498c7a10ed524be1e784c0925b1a5435d492b8942138a494c3190661249e0948352924b1a6c33d49238b06173c2e1492183060354086491f8c6e194a48ec53d0d8d246e25084e09233088c2da491789ee220248ac4a109b9244e2fc86ae9223129425f490f8a6e1ac2486c13706cd242e2da86630679242603b82b4920f0d1c19b49058ece1c4e04886fb0e25240e0ef832692030dec47fc1ed064d23f60e4823891f7068c0da80a491f3079c19348f7892e199247ac307065123ce1a183bc91e312ac33d48ef8016005410c48ed800e024437587a10e1523ae00386f18de21bba474c3050651239e07b833a91cb001c21786ef11c71e743b648e18d161aba3a1c7090f3e1d0a46fc43f00351bb638586ed0dd6087c00348dd845218e42da48d791ae236e27788d98a06220246bc8b309e6220a46ac4ef0a0e1f62469c8a709de22a2468c3e70979) (ReplayFast.packedGroup 6 0x2b143708aeb962e1fe2564c30515d52a9619c89f7043e2c4237dc30b0612079447546ef8a521bea21fc78f0dde0cac0f281d703ce001c2c0849b0cc900b60168af5087d1c8e07e833c887f10fc0168722952308bc17049318a9210bc498878291ef03f442d46eb8dd6001a391c50115921f3221fc8f7005a0c8421f83c107761b841a58305047600b421f828b0e4621a43e7887901d60a7c0b1815d12da01dc09b81d3014a0adc13b82ad0bf22a44318863705c208bc43a4a918ca619444eec0af0e8523de0168ad290a329ac4498b3c8edb17e43b5472395221c8a21fc72912d100b6016846f08e615ac21f46fb8a6a10ba21fc4fb1129046e31b86c8805b00b41e083bb06921db4370811b087e2b2427584ff10a2201c429885b151223dc4b68b4f02c6057403f807b0df60ab44ee80d501b6047c4c0804513d621824d4c637123123de42881d303ce0ad450482ad10be01ec0ae86fb968a23dc052443f8bf210fc5a98850887f17e4275843f16a61bec25b8b208df70c142fc8855100e216c4b68b2103ce14a429a885f053e2cbc2a5856b08ee19641748b2a887f2d4c432429f872a0cec0ba8a8a82370c8437d829f079610fc00780191512057409b80a504ee0ab410d84ff09d6219c43789a91302173408d896e935308d432382e08ee709c457e46fb951213fc2fc86a7060a1dcc219843f10d221e440488670c4e1a1459085290a6a12dc4b681d313520a841b18137014a0adc37d8395165611dc2b58aa50a7a1734363863710e92cae32886590c6a0bbc499476d82961db45954b45827204d4221801b13ba09f613e82ac91ef09e413a8443027a006a3b6c02d11ee1db414f48f78ee61db627d88708ed714b435646fb86721b2410e863105c100b61c38b51005a0c1c34583710e1500b65a28a89132a1bec0168387022a219440383050d0a0ce419d89f7158e1b2410f81750c6a1dac4b680f101c62d3c003858f0df21bac3ab87a10f261c642c088f702091dae0e982ad05ae2d32385c92702b900b62b086fb151226545a283870bf22d4c4328855100e0c14342816300d62c84294853506720cec4fb8ac70d92088410f81750c6a10bc3b6876b0f3a1e84377878f0e161e0c048854905de125c08086590cca001c056858101e20f640f2802c96a71a2c1b886ae96a32d140a58b2b89f6224c2f1885c8df72a244ca8b45070e0d2437d8b2b02ba04a40c283a705ae0ab40e9820716a22d3e432885f0c0e2c8425c859896572d14544899506921bec5a682d716560ab237dc163070e17e415486fb02ba04a40c283a705b6096c12c8065169e2d46183868b06e20d4a5a7c86510a61a1436489c50c6e0c944308a1f0b9e217a37dc6fb169b02940c2815c9697087439bc30506711bee11d8387056e23d44328855060a25b419c86850d922c840dc86350c6e14a429a822b085e1bec39b4b498d4e1b925a3c5610dc92d165448968849f093c08e4b438a5a1ac25a0c371167a2a6a59fc6630b291c8e39187738ee6058a394c07702c51b9e00381f30dce1e7c3944b3d8a6a14a41b88307065203c407184b106e21a2c18386650d5e0c9c0de85dd11c92c2629b8b0896731654596c6630655263e182837d06511dce03f8b388e470ab450482b504f609fc03d801b0886263c09d86a506cd178e1b8868b060a0ca453584b10cca23d407180f1060a0dc419381bd000e1bbc3ce87230df21d5c3b9868b0a5214d4596842f0716178c0998356967703dc59ac21d06792b2647a84b714d52af613d8364853f2cd45448ac900fe01ec14f8abc95932b240af4b3980f60a8455ec98f06c60d9409f8abc9353057c4d482aa966b0ad403b8b34966f1a8c1b24b35856a0ab4504807b04ee09ec13f898f014a006c2218137020e12ac06e4b3384fa0742598c52d14d52cbe311861b08852cb61b8868b060a0cec1a8835311ea0c9c0dd80cf02da03c4378c133000e1bc43914b2b83a625b2594c4eb0a021f623d6c8570f592c9e0328126964b19d433885f696471a8c13f836496431a143564b1f860e2c761b88b1b81d60ca258cc05902392c5e1be8b1581de23a2589c4ff10492c4600386f90eae1dcc3c9842f0b0212643324b0d8d46179c2f68b0d0da907360e681cb0cf52c3e1be83710fd52c36336836496170e7436c4b0981de2a32583cae106751bb63768090960b161c2d54b038c621942580c5830d02172a57fc4ff09f6220a57ec21f03812bee28087c895f30c142808ae90f892bde04b8095074d2bd628087d495e718fc36a4af18dc22b12577c4eb10592b9e3fb85510fca1fdc0858ae709bd2bb627588908ae311cc237857095d72004574c37d142d2b9e1fd84030ffa2b9611186370b711396275885a89bf137c33584e48e5707cc39887a10e552b8e340840309c92b8607b812095bf03dc56ec045023d2b6e07b811e95b3087411189f910652b5e2e685a295ab0ba41778753872e1d4c048470f8f321c3a1b4c4fb10b90d8e1b4867306c52b4e27d8ad18a021f6a567c1e710612b3618289f6959713ec27588b2959326a41584ac7870e2a2c3e1896910c92b161ce83c095870d241e24ac1860a23e255fc995014a0bd41e04abd8d46110a259c6610966165a55dc10909c12ae610385830b51169e10385830b4d2ade10e825a956b03dc08e4ab38c621b22558c1890149)) (q (ReplayFast.packedGroup 6 0x170a5eac20f066d2f4e3048a2297a3003c00c80170f212f3e1c383ba979b0a9c0b14bcb8a7a2f2631b86c6978f17ec2bc8594978b18d42fd865297870e443654ad787c62b5a5e0c1290a7a148a5dfc595048615d410e85c2977b1a5c5ddc6190d7d20ee007883a9773172c44e4b73801e2dca567c1df159d2ede30f8619172721045c94bb583c616525d9c5e70c912ec634889a0975f1a4408d4bad84220cba5d5c5c10b8e0b743254ba9879e165a5d3c4030b0627e42e082dd0c9608cc2f381c30b492e96175860b153d2e8e3188652974318d43bf4b9f844615dc2db4b75801e2dd25cec53f0a8624ca5cdc0510491299e53384e6973301241224b83911a2dbe5c18b6e9703003c5c04b97809a0bbc1244b9585d609225c9c019002e003c3d34b9184420ce25bbc85716ed2e3e3058a1e96ef2e0c5bb4b7b97062dea5c6c0f713052e2e23d8932971314f41fd84de970f17845c2c0070e7e09ba5c1c6bd0d821a5c34c8625001d2e0600b80190f1d2546067813312a204125bfc67509b92df60e9833496e30e341868b7113052dee35e86c10d2e1a643128b798032005c3d44b778d7a1b0434b86990c4a2dd600c801712812dce00c80170f392dc65b5833896df1af436086970d32189441dc01910752dae1108b6a96db1e1c2a448ed8a2a1bc2133c26711d92dae10f8a5a96d30bac32c490588d224142004b678b52169422e83f496cb02541804b638cfa18fc2e04b61830603540894b5f8ce212fa5aec89311d9094e10e833d01ee047c129812096b70be41a483ba96b30fcc01c862705692d5e13d8b3700312d5618e8b23002d2d4644a85070fa92cf659e8894969f1ea427b87a0969b235445984f70fb52d163528522967b13bc4484b2f8fc62c462848888922f2c4448b87d0962313cc28487d896132bf43ed850911052bf62838acb8a061f42557c4df09c21a042034a978b0a19ea4fdc31d063610f24f9c309061623aa4d7ca41056225e622f84c292df1a94433836692bb1a841b248fd8d42257243cc2f505fa21c243bc66d12f1127e29f854114f21bd424f86f90af6199243ac31d128521ce303881690e325a4052813706c521be35a86af0a5614e43438a2290db0c6c1b5486b8fca079c3fd4869860a0cea2e2c5c50cd21722433c143087920ee00b87a490470e1c1ce89f31149202633c831b0fdb0f1c26147cf84ee09ec3c480a48f6f00dc04047b3813625ba00dc7bb00351eae3e088088f531e8c3e747a78f561fb23d2c7b710d91e863dc87a08f3f1efc3cf479d8f4a1e723ccc7bd0f311e4e3e187928f231e9c3c8478f8f521e3a3c6c7b10f19110e3da84428eaf1ecc3ab43c980860f223d7c04111f910262388408880b11c4202440788e2101a3c4c7b50f111006234840087ff11a41ff44438f5e110a00cc0190885003e0078442802f005c221401b90e2006a404c87700351f3e3e7801a8fdb20ec00d47a190de006a3cfc87500351e763f6801a8f3321cc00d479390f2006a3c8c80900351e3e411801a8f1b219c00d478990d6006a3abc869003510f621e801a87930f2400d43cb8796006a219c43300350f1e1e3801a879b0f3400d46f98eae1be23aac7570ea91d1e3ab87468e831d5c3a0472f8eae1cba392c7570e491c7e3ab871e8e071d5c381442f8f1210ba048c7890121001e3c480068ebf1e243af46f38f321bca3bcc7990ef11df63ce877c8e671e74399472d8f3a1cb238dc79d0e351c5e3ce87168ecb1e743b247118f421c42386c7a10e191dfe3d089ae8dd71e84375475b8f421d6a3a4c7a10e911c263cf87088b031e442c0477d8f1e16023b8c7930b011c463c68580893f1dfc24f470d8efa127a217c771085d024638880908e131c2404846f78e1a0242003c6f7000d1bce37980068df31be400349c38b9a2aba4b1c03f12c526f600789fa933f11d44e1496f8142267a1fcc96f07f1169e2e785a6930f0c5c4c34983861a26f249dc065127518f6236863c8a9311ac2a4448588ce121205fc475017d248618b898287eb0f1c1fa4069807a01a2033c03d00cd123e237848e892711bc249449188de1242246c46f0919044e01f8112821b00fc0864111807e044247ec2d511f908de02082368c9311d43244233808208ca11cc0410471234e56588d28abb11cc2ae44ad879612b21fbc3c707ed191e23a86468c9711d4325455f88e6157a2adc4730ab510261e48408880b0f242024235808208d2203c3c9080d043e01f810e8bc70b6454b429f807e2482016c02d053e178a57cc63715cf15dc2da4ac989ce2242552c6e10785298637088e38a9e15b22f1cb0f16121fc42f187ea853f00b414f8b170fe50a7e14f802d15f11bbe34084030b810a7e016829f159110fe2018a60853f13ac27d84ff0d0a04541828ae90fe21fbc3fc87f7053e2c443f28ae7087e03c407184b70d5a1ac430685fd0c0e0c9455287fb07262bf410e822313f21ff221fc685060a2ba414f87ed12da0ca40e9843f0d5a17e415a82ad04ee09fc052848b00f215ac2a58442887f0c143f886850a5214d435586ef07262cac23b88e30c6a18dc21f48e38d8e14f42b546ef860a1a1436489f70c6a10fe21f88e30ddd2c46182834907760e1c4b4833b00be2ad257ec33d0486091408280ab0e3a1c3e38780909393041400389c90e312b2601684fb1592) (ReplayFast.packedGroup 6 0x33060f68820997f149c65ec6890d6132ee35886af08a6149c5114cb981921baa65bc045024d32d632d859299672cfc1934cb18c0e320a657cca10b2532b63008a22965b0f4c5964cab83ce090a654c5fd0d0e1aba653c63b0c6a24ca37dc32d0df60ca2652c47f1369292631b8a48994708446314ca18cb61ab264fc3cf0b25327635f866f0b492e765ce86c69937046c32d85b29933077c12443fd87fa16e264bc203065d3256384870500e132363468c8c97a717ec5e94c9387aa27ca648c4a10979323e31b811b0d9a1a345ce4c8d8d1e24ca645c0f709bd322626080330245321e34786c6990b0fa42604b8b89062e2a641c1e7139532061828b1a98ff182c3294c7d8d321af263dcb77104131e60d48c7785fe0f1263ac2eb173531ce312861d16e92cb60758b2c98e307fc10988de98df215c30c861f16e9318e1998a6506320c5c6314c6d8b06171a635c0f70a7a2aba634c679097d319e1058a7a98cb0cd433b8319062e16ac631c3f3078d318619e83390de605cc38e81048ec71bac3b183fe98b70b5462d4c5f83de0caa55ec31b1579317618e813b06cd316e0e4828698af080c4f24b2d83ce2cb462b4c5987fe1d945114c5783ce165a62ac0d70225072e33686770b82172c2e881cb0465314e2a6856c949b03945264c2d8cbe1b22301c603185931460f18a34882b1054011850709f6014c1ed875b0dfd313e33884dc989b190c36a4c4b85ba08ca624c353019e0d441a985df02661c9453c4c478c1e1aba622c331066e0c6418b8211188708543c749358cb2194c241847b126931061c68bb0987f0c341c689f6895712ac18c867a987b020c0b14c379106100c459490985fa24221a7c34f186d30b62bc8bb491c70efc1e282fd13290d3e172868b069e30b43eb8ad311c615b43f1853d126d30b61a782e50a02141c27b88a9114e15b4530853d18590afe16482bf0485243e3458377121d30ee2bc859287130c341c44c39944615ec475434f869e30de3e6850110b130c62968b20982f15e45e2863505d209b42f24b4180f6058a1a7c2e5069e1f5c3e98c170f9629ac29687db16821b843f14c178d16305c35786b10c1e181c29b87c90fba30c43e24c1786ea0ddc3e487c5182e181c3ee8c31842230c261ac38d023530c60b1833500f60c6418b87a8982f305c1bb87c506ea1f243458c270fa61ab429685290fb629e437087410fc62f6c618826f02ba04a4619c30d185d30c60db81d90fba058c108807b066a0c643d44c178d1617f4356852d0fb61b8460b87e2869f0b941a785011116210c6188371060e1a2c4ff88f5064e29ac35780df01d2075c229800711d61cfc511851106ae0d4c161826e98630dc434585fd0d5d30be1c6835882df0d5c1a8816f02650d3e172868b0a020d3c35785f90c1e181c41588ab04220cdc19a83b50cee0c6418b82b50b5600dc3d24c2d91620e345454c2b85c6194a1a7c34f11560c3428388a90dc222c44c1838d01fa2ebc19c88a7115a08744fc8b7b8a1221fa3b7c6350d910d3e1bb888b0d16181c28388a90dc222c4590834f071a1b2c29e850d0ad614ec23b844d0cb216641778b7a8a771dbc29d434f8af218d42f2834f0d9130a60b68352984f14d4612c60d0d59045e08b8244984705cc0b6835898430e3419c4c1f88ce11b432841d98af6076260ec5830b9a169260dc89712650b961728c19902214043e34c178c6a30561c686c893631a044d84c138c6616ca3c0c1d511d60126024878083ab075410f824298230ce45b5833a980b0c3419d42e585ca300e3f08bfd8a0222ba5ecc0fb061a0e2c19d4bcd978e2f64304877e96df228400c800f002e1eaa172c2e510b21f5c5fe8b6e96e303941944b6f8d821f5c6078b6f10860c1c4ff882b0c4222ac0f3832706de1fd45e68c0496df1a4436085f91116223435e8b6f0ce61a5c34c882b10760bac2228a370c3e22ac0f18b71115215bc29e8bdb04922e6c2cc86cb009201341ed83911805303e52286bc96e32f6c348888b16fa2dc45e382ef173a24da5b8c88b049201240268b7098071d7437b4bfd8dc6141c4544b7b911607a45b8483b911a20ea172cbfd0a021f3460186c10faa1af45bd87c916f2111430f87dd05d6078c5e282e496f31a6434b87d5001e2de2172c7d516f61f2417286bd0d2e1b042fc86910fa60bac315865904920e3451b80ad0d9614f45ce856f0fb5238e56988e316510b96348838f05ca1b241648242981b1af434b86991725302e17183c098130c1c58d4c07903e189430e8b92980b0d2c1e24c038d6e1af2600c3950726292a5ffc5010f991cee0f38b3883b307642ca427391d61cec1394b798faa1a5c34c8b7897fb1b8c5694ba18cb22e842418a4a97f707f450480188043090c010824697f320bc10888bc97ef0c6419a4bf58dbe1b8c4614bf388ce11b432b4bf187960f3433d4bef800e1d3a5f6c6df11452fae45e82eb042220ba5f4c38d06a52e9e34085cd174d2f9e171824297c3188435f4195832a2f82292c4990a4a14fc28b4be58a2a2f925e1c69102ea2f0a0b5c16902d61b2a5f2c0cf0de12f8e236846b0d8d2f8602682ef090602c25eec31317b92f7e348854317852f760ec857b096619925d0c6590ca611ec5d04bdb8d220e3c31d86c897b32f1c2cc83d70efd26ce4d985aa97a3203c5e84bd78c62))) (q (q (ReplayFast.packedGroup 6 0x366e06386f89b3314b465085951b2f074c19b4d9586ea1aba4aec39d12b9364e1cc83629b23115c2624d8f87e6298a6c6c8eb1975362e183837b06ae0c9c14686ae90db0a144364d8984020cd26c3c39905060d92436c6a310d9361613b82aa9b071a9409f8366966f17b459b4d81835201d40b14d7f862e0cc2558c03d078a0efc16880bb15612aee2548aba9afb184c6bdc5310d6935e60f281d711d52a4e18d858b03ee2a4a5ebc21d17ad35de09f81609aeb04fc5a24d738692017c08e4b5987de2d624b7c01112dd35c6350869d0d3e2dd26b7c47108ea1712317c52d153518a631484370c5d2cae60f8b2a926b2fcc49a4b59806e2d62653c46d194d2e2e2338b8a98b311ac62c4b578fe224ca4f0c31b16ad26f64f089bc9a27173c6894a7f86ee29fa66dc37519b533762e68cdc949b0c1c5264809863a202213ec61b04f925be352896e8a4b1a3c2924ad78b062b5a3d9c0950f652d8e2c48b62970320a45c04b7590ae2dd22dfc0410b7d34463518d10998f0c5466347b788be1eda204c0430811101e021840684fb07fc13e4d6d8cce19a416b82df0bed35ae0b1815d00f635a609d87929abb22940078d5c9827126424d86f90ece29e41ff8c129acf19a45b34d6584120cca05cc0b900d1358e13f836a9ac3187435d4d5f822604926aec8a50032005c3c94d5b8cd612fa6acc457091d348e1cc836b038a0a1a4b7c143063a0054005844112de348c1b54d578cd2169261bc2ff186d355631082b49aa70b8c32c4c598a8214fc62c49e18ba627826a8c5d30b45273e1f385d3139d31b62e78c6c880b010c2024d4f8cf2137202bc2ff00ae098a6a6c3bd077e0bdc66f4d4b8b1608b42e14d4982760582528c57714a1351e67a8cba87ab0f441ea88e49a8b1a14363426b8c6609ac2f24d43878a0ef41cf8cde9a83182c0f689ca9a7f01d40ad4d3d894a34ec33c83329a7707e410483ca9a730c641994d37840a098a699cd33109a34d61b688349a670dc41ba881e9a63183c4e24d2f841a098a696c685023534ae0fc82090f2534a63d0895f862e257a693c403084534961c68bae9a470b5c1434d218c0e272a68fcc011496150c3654d1d8c0e2c8268dc6070ed513c623a84730da513a62748d1b115213c44534d1b89fa13b445944e98fae1f6c27487d8986f018c13145bf8b7e101a596cc370fb622a440a8b2d1179346600580150435345e07780e50fad34563428a7c9a27160c10681fb0792171a5b9c7f316e5172634085d108061722688c69b0d4a2dba687c86506ee2002686c62112592a9e238847308ea19fc55384e6945b1184516495984022562685c3191a130d141984d0786e60d4a18fc019063d34161828326863f005c0078443063e2fc2681c3e914d134060f3830b01be0caa67ac6870c021aba639c61506f607b465942b9860a2b044b6838501c603c43a5874d11d61cf45e3821f0af6070412182b904e130e618286b986f223fa1b4c21d04b10c8e1b4832310b10da635c836886470c8c1bc882119ea218c25f88570ce2128c63986be96ef15e461c43238d72217419185070f990c8e191834919ea218c35c885d0b1e0c1419381d303da208417c8b770dbe219468085af0aee18dc2da821d04b6096403285d49a032184680806519fd340613185d119ff140c4294cf58d722174679c53319e30df4660c6070d692a36299837d01ca2a3265ec68513c52e7633e8cf08d73215435c886306fa2ea40ee81ef173a0ca407088eb10de184c3008a23195b14ac65e4b9d86fa197c4dd89f317392ea61be832d064e0384076865f061226ec4758b9d8d5e14ac29c8cac8d731b8c35c87cd01ca33cc5bb8cc106591ae6371832312ee20841bc81ed064e0cb433180ef0b2a21642fc8b5f0d7125de1a482f912ed0c8e40381e70646214c27f8859173a218c1be8ce917512e761918853173a33d46794b9d8646214c5ce8cf58dc6140c42e4b9d99d2079c2ca852f8bf21b0224fc303064d0c8e67a885d03ce33ec43183230a5e216425f8671093e1d665398594893f079c3318ce902ae0caa191c1e719ea217467d8863081613ec1918cf319d20cb419385950b2e03840768309089f113c67e432383ce33d442e84fb10b20c8c2cc83cf0982128424ac4ef10b50c8e0f38cf510ba33ec4318609081633fc5e386df10ca215442c83230656197c33183090616165c67e802304920bbc174864d17390c8e070814d01da0c8c24a865b0cc215ec24f88eb0a2e288a24ac597079e0f6c2608759092a1ba4347866499ff079c674832d064e16542cb80ef01c203b4184860919fb2a1c3ac83da99f714cc67b4cf599ea1b8c370886310ca181c67cc37d138933de1be89bb064d33d60f38cf510c60df43038ce90b2933d60f38cf319d233d4077885917532ea42624cf583ce0cb2679c37918f533c6322839f0da933be093817d024533b61e784c499d703844754401882e13cc2004ce98cc623e2673c0e10651339619386630b2d338e0ee88ea99c3079c2cc4cdf8352066c0524cdd8b0627e462586ee99b70dec633883899b302ac056865899af069c5614b71860a2dc266ac9f719a7088c33185b499a31a1c30286ae999f0c1452b4097812e019a376c2210dd933360c5810c99970cf42db8cc981ee0fec2714cc7862e0c644a04cc58ce21b5a661cb4b0b8d) (ReplayFast.packedGroup 6 0x119421c843b0862288c65d8cad112a2dcc0d6815c9b9b0ae46b8860f1052181c44c860d1952031c23288570d161ac470a8841060e387419385111c0135c615c8237087210ec21886af138a1a2c4528b75063a23f23e7c60d0a721ad211bc2370f9e21040508439028e342c6e64823887610e42188b7508e611d46b8839d0db91f3e0508439028e031c218843b16e60ae4232837d195232b418283271af221bc3068a22846f10ec21c84311c322dd46e682b90f6a11c4237847308ea387c42083051c1e20a411b8387159a1cdc4348ddf113a087444881a7073a208c45288950d0a1b2c26786650aea172c6ad888d005a0ebc2b74237887610e42188e1916ea387c4208e0f105204ec6e681a7046e35c455e8e04846f22946e681a705721a9c2378473046e0b8c1e0856b0dc908de6e681a71c3e2104182843b087210c470c8b75027608dc32c8e0508e2119423981b7157a19c43338bb9067a0084123833901ee02b42738e22846f387c4208305087610e42188e1916ea0ae409d8dcd04761ed423884650146028404c84730bf2181c44c8df11c421f3c3c481b706362af42c381d10ce2199c5dc8237067a00841238339183a03dc43e84e7009e388e4488c0102021baa710c1a71681387e6e6843b087210c470c84f116e938666e68129087202841a68149018e386470ec2b90d160c1c1b88d8b11ea0d5c1a98ca9064e009c0dd8e1b85862e1270ccd0b1081385e1b88375108228bc4144e1584222fda6e6c7d508e211cc27b829f1b99384e376833c9c2313dc4484e0f95460ae26f1c2b903a6377441482eb0c1e090c329821d0c6e378c44e4e0b814610ec0e28ddd050d2d46691836694cf11c4239847514cd13c618a8d08882b11cc23a8387071a372445242b991420ae4420846f08e6105444a86e30ad110562b08df516a219b468442b9914210e421d843109e22dd434d82b9082a2f84414441591420ae470586e308ea11c417581df04860874111889d16022cf215cc8a11c161b8c44a8899057220a4175860b14ea338432c848308f6105215cc899114211d4239843b087210c42788b751b9622946f082b9113937861118af88573228444c828b0572223470586e31bc10ae62788a5903ce03bc15c4e0d83aa19641248a8708fe120c37e80529c17228421d8439086213c46da8b749c130de44814de19bc22cf2556c0ef14b113c618284f1114a0e3434889831bbe1b2c265889089e30c14450823b0dbe1a542788aac9c0f069c1dd41c988e211d40e781c90b95368e6d1832c9c0b2d043c44e038d361afa700cd79144537fe10082151bfb12941e541c18af607026fdc471014611d433b831b0466172a6fcc1c9046537de1bf8a9a9beb22542388473167a13ec48a888c9be71f3c1b54df1842607fc3c44def80a61c0437b4ded842229da6f5cb7f0b9534561be8d149bd31ed405080990f121f3c0fb82ac9bcf0d0c4948a7b12be08243c44de5840629ea5dcc6670cde11c423a821d04462ee26f1c47108ea19bc33385ca9bc311c423986811229377e238847308ea27dc19c833b113a087407b8a669bbb07f410787889bb70aec1224dd989ee2cf46ebc7d50ae306cc2b84dd583ce0912675cceb1445374e064833c9ba30f9c20e4dcd89be2242585c47308ea2c2a6e3c31101f20cf2278c67d09e1299e3408a669b7710e421d84310366069c44a853316e530861868c20934b22744d28dbb1b8d269613d81f705f2269415686211131371e414847508e6372c452846f1ba227744208dcd0d3629cc6e34dd18dc6373e0d6856e9b9b20a46a088989b970e746e4c6df0db12a4e54988991b761a6c4f088a50d7e1af42fc86210dc620a46e3c89503f618dc232831b0ca6194417182ed05ce11ec23f8c8f10fa0e1c2e983650392096a6ddc3491b6a36ce3718b509a9b14044464a9393ba21044d28d411051278636f84f093bb0d0c4af49a58aee119434d831b051609ec0fb8abd05f225741c382ad114a17e431b898710820c1419d88dd0d9a194c328817513b9191e63c89691a9913a627489a5086e004c13d8a93063625743238dbb04f62a4c00988790556070c1708cdf02c52696009800d134a2a4c6dd89e097df14a44724b2d918a079c4254a5583d20f646d445058bb2171a274ca9302c6004c00689a504f621e45298a93055607f46d989af063629544ae8bef035a069c66f855d07322af433886670d0613a42638505108e2cb426e4505856217e4282876b0fad14163b5850510fe100c26e4dc58fb603ac52c4dc38cc60ce26e0c6a30d42192a54cca990d9536fe169864a9b7b038c3754db9823a33a607b886897df26bc009800d134a09ec5498db3069a06dc0a58879152a0ac415581fd1b5e0aac0e982b10bf20a2c457884d118e206c6dc8ce10cc633a41ec832b070a038c5f74dbb92d236c60d481629527004c00689a500fe36c44f04a53845a2a4a4d7c27b14a62af4009800d134a26bc4f04db985620aac2fc8db783a616524d7c67110f226ba529cdb102c6004c5294db58d361af26d9c1ff056636b630d8dac9b63004c03b89689b5f189430e80189b5b188c00c4dab8236212a6d4c6070b31251e4a383349b4f05740b080b30105369618a83309b4703b44f94da18c421a6435f49a5827e1a944fd89a49b3f0edc1a74d9d8c6e046c508ca110ca5)) (q (ReplayFast.packedGroup 6 0x1e240d38b1890470ae44118891111a35bc2e884f310f9223604c88a10572034421c80a3014210ec4148287002a26940a348298132228415c89771be9208e04c88a10572034423884390146028421d847309ce299c254889d028e2a4c0d38b5b050d072615c8099114210c468880d10872028c050843b10462d8406a8147034e2d6c4148365050e07244d2482988e211cc6a74823813210c46888471014211cc1b3867909ba3152407c0990512215c2188d110142203c14f810d01ae0d9a407c7d506aa38423f9c099086234443dac6bd11410d56238847309bd0a261288099114211c42398475061a105414487d514ae0cec44880f709ce299c338889d0dba2ebc45242898132228420a82510512210443480f705720d2404c88a1082a11c423a83550f6a0efc1dd86df04ae22942e28baf11391ed60d98df488fb069c5ad435585720d24091428985720d241444251843a0944237885685132774685878904120cda128c28904a213c44208305043a11c4239833d01ee137c1aa4251813210c468882b9069211c421c80a3014211d41b183650cee0c6c18e8239028e17040d3825086ab026445082b90876316c4bb8b3c8513087404c82b9087610c43ea846f10ae3444144889101fa0cf4181830506ca210462d8343192d0a26144835488df0264450830d082a0ce21aac09908e2028423984311a220d9c33c831d021a139a144c47108e60a7c26f409981320ae4237868b0512203c3ea89e30d5e069c44c85f90c1e20a417c820716b60ab40ae838704ca04a41aa446f88fa2294411866b08de12fc446446587e6130204ccaa7112a11f445282b90fe6026453f87d510ae208c546866d10820d0c4f289291c162572144caa7112a11bc44682b90f6a1194051843b069a1a2c4078ca90d62278c35785310a4e22642fc860f14f220a417c8207055a31941448841036e23d4510c0df01d21be2407c2b906e2203a04ccaa7112a11bc446847d114a0ae404c87f30a6629fc42b88230cd613c4420837d1a0a1ad40e985f90c1e130c41487b714412a9e23e88a50dc2375c23e88a51616215c186847308ea1b641c38a570676224407b8aa688df11f4452846f08fa229433f8aec88df208c34582b9121e1fcc23786ad14d6183c4208de510512b26101833688df11f4452846f08e614b444a86e11b9d11f6353846f08e61b0c23e86e5159206cc2b54ac98faa353457a8d2310fa13cc5644d23857211c423785d31ba12bd636186a708fa1b9415c843b08622264313860715ea21044e2837b06fa0dc441487f310ae0be40d6816300f62a3c6f44bb985f200b257acde7057111f615c8af5108211f45dc88951a46319c44c4d238d0a346a5dccbb908de11cc6e74ceb8c1e2c825dcc47d15ea21043f9853705720d0c54d8b2106ee0dfc3038857105222645d6c31517592bd6182847d15d21fcc5dc8af50fa92ee623e8685057211bc23981a70ade22543b5860f10520be466b4af58a0211f6446847d1593268c448480f9bce210223ec4c71bb10ae6068880e846f183435a40d195ea08dc21d847d1082034418a88fd114a0ae45648e0b1bc6348c1b14ac981a211f453b884085732bd423e88411bba29dc068caf508fa210415c885701a20dd44148ddd086210e421d837716e608dc56484cf80f60582068c85705721a2c23e884115ea1abc303860f113220a46f884cf01a20074564c789062e0cd2267c2b90c1e20a457a8607113237c42fc8857061a11f442080a3087611cc23a81b7043e0a246108339055a22941c386d9076a3112068c2b90d161abc307882915ea181c44c8df10c1a17e43588ca908fa21043da846518ca22342948a2311d60ae434586af0c1e181c3068ca907120c342328a79085e1d04137835701a2033c332833d0446160223ec2b908fa215c3458cea88fb0c1415c8af5046e1ed423880a1013211d4707882917722b241c3839d13ee0ce46ef8869114a227444881030d0a1b2c36481010a8a133c31a86650aea11f410e85cb003a19b46f9447d843e0ae423288eb0df21bb451182ef0ee2184c23e865895930d3415c8237047611c4239836710ee19e46fd8823113a229411186370d0a0cf436385b901ee134c5644bb9860a08dc11d8471014611cc23a866f0ce2199c3418bb90d420cf439b88a501ee0e1c2738363112237e42e5889d0c6e2f2426985b899d70dc418382370572119421c843b08621abc30685fd11ea0c9c53581d703ca33ac5b9815d1b7606b43ea889501be3632675c2b908ca32b46754af5887610e421882b91ae2373411b837d16e63804446815d034e2bd2700c43b087210c415c8d711b9a0dc45ba831d046e250c07b830510d20cf41c38bb906cd37366e68841063235c411b82b9087210ec2188e0116e60ddc1bf8b75105237b447e88991a3a2292700cdcd10820c646b882b91c0222646dbc6070d5a196c6db83349c030c6400a800b046e0ae421c80a3013210ec2188e17145e2dd4198828701060d8c1d5815a9b9b210418c8d710572002c11b8439087610c43558dcd16e6369c0ae8a2f11323804446852d035a2252700c319094a0cd426181d3079e16626e6c2b90a6e24444464d71857235c4303860f113220a46e6831d1c0228bc4204e01857235c43068dcd046e0c7447e88a50d0a38040638d791a09380615c8ca9046e) (q (ReplayFast.packedGroup 6 0xd3e11d834e967b160c59e43e58ba20f92747c1e713dd3a3634d83669573173c55c4e8b835e35ca720c5611c812bce33e8af295eb19f457a4e89868a0cda6fac45f1be937e616a8df8930b160c4c24e219c42394c4184e878ff62f843f34e8581c63a0e18583289d03194c32b844b09092b261a38ac89cff14d430986ac9cfb188c30d8b929cf7014c7288484931b005c007898c9cf31a5c34c8b729cef07a44754e75841e29da739c1bf045539c602882469cdf1e2c2a44e0b9c161a8c00b4e6d80b6049a735c9291cb939a608581249ccf017c0934e6583f21eaa731c5290d6139863f282090f3937661058dd89cbf15dc5da4e5d9cba080c0fc82090f1d3976401820f03fa1e425ebcc2117ae1b2272dc03707e9396630588bc9caf0c643c74c7b8d7a1a6c63d4e5583f208243d442c7858e16d2729c61f0d7d3946381877a9c9f1d741ed4e4d8c3a09fc1564e4b8b0a1692724c5790bc9391e31286be9c8b27cc1934e438d1e14fc3654de9889a37a2720c50715a61f5a71fc6711bf71a943518dfa9c7b25643c98e3b842a0cda695c9291a560cda6ffc3e71bfe276271cc3e714d237fe6ff84c09c6f074c53b4e35809e1bb2719c6770665326e31b8c9a9c6307dc116825c956316145584d6583da34123f6cd6512221fb2717c2db06c938b61bb89e29c5703c462f4e29868e389e4948dcb066d3896236846b0d99388e1798d849b5f36bc19b4a99953221a2635cc6b0d9521f643e86790ce2128c25283cb06ca0fbc13f800e9c1f0d94707836a9c432e045de88309c3f11743154e1d8b16386618d8924867f2604201833e9c2f196c2cb4e1587d616b26ebc6371bad32366538c8d0d91126e24b849b0209384602d803a9c1f06140a348f1863a23c26d1c21f1b45382e18e813b1ac6005a645c2230b72242c1fd8c8a95cf088c5734c2d985a0ce24c8c1fd1321381604a808287f30fe401c84229c030084029433f81ee0cfa6f5c201042a1e7a19fc681067e0cec10e865f137e1b2429e86311bd5353e3368d4e9bfb19c434c8dfb93c2130a6fac03707ed353618e81091a9937ce3428c27194d37c618e8d4c9bd3114c2cc4de7827e05720e1c5c70b82070c6254de3862a24926efc6211891377610783349bb3085410087909a9b12a46a64d6580b200f419981f91bfa12fa3f6c1230666359401f81f91a761fb26ebc5b50cb62f226e8c06507ce174c2114d918cbe0c9a256c51f0959339e6738d909b9f344428d4dcd83f2082400d4dcb83f208243d24dc987961fb26ddc05f034a04726d9c2150402006a5bdc03d16f536be107801a9b5b0c8c42f4da38192277a6c8cd791b21339e1858ce69b23368c1934d8d80f61e926b8c6990d2e35be0078d5f80fa058a624c69b0d7530a66148c489a9b04ec06e4c65801e0064632405580aa069408f4af38d3a2bca6a1c89d024d349e3508c5c9a470fcc689c2130b55337e0d7819f014933360308126930b081c4c24c65802e1ea25fdc121024e042c02f80a49713003c00b80190f312d560308b5496f701840524b55834a049a59ec5cf137929860d68a60961714045bd4af58c7e16242e54aed91720dc442d4ac7915e0dc442c4abf81ee2e22558c6190b551da62508768954f36442b94aa186de1ffa549c00f002e00643d04a8d802e003c00c801a94cf077c63a4a4f86e20c9a22cc00f042d10864fc8041080617342c184a709520f2c41d83eb15ae11642d48031084127861f983ed088626be00b8019078d26ae00b8019001e1e7a4d2c6df0d79265e2c3867a932b0fa4262498d80321e324bbc5e7088508ce0e1823292d32aac567880292c70fcc3ce48fb863a006a471cccd09b922962fc85a491431adc5af88b08c8f128446840998132191a274c09909d1227604c8ab0913302645504895813236ba448c0991b59223604c8d4290fb02644d7431f81320c7a43cc09919bd21c604c88e290af02645fd400f8132003a00bc099002d210604c8b54905302645274823813221e2407c09910e1006604c80188fe7026455f47d5813226aa3dac09913291e2604c89628ae302645634541813223ea28dc099131911d604c899688e702644b440a5813202921f2c05d07ca349a238c83708df0dec46743ef87de131221dcd1313e910e62c18bbd175510c605e80c304c11056539859286ab0b6432542b98a3619ea144c37113c5094601b8a2d07e907261f384c481a322d4310882c814302b432b409981a2028445283870132228423a84731b96215c186869513c219fc4488a570faa094459e40a181a21b0c0e48891014221041c3847108e6322c43440a386f223a2050c2b9014602841a18da5074d072604c88a10142034436180a3074e072437187f284a3026412888a08393131c59e40d1813222840e480d11b66199c04c87b481a30a2406888a485130264450847308ea3722068c1c9013222840688857082a11bc3488983175e087436580f7113a299c4488541112a0946371857081a30ae41a486670cda026445080d10872028c050843b06ca0d9c1288c5b050e00540a381a7134a0eec6b7868104ae357a128c2b90132228421c80a116b625dc0d3814701aa0d5459e41c98132028c21d843104a20a2442b8d11101e07243c4836706c60c6c41482868f130ae41a480990862344421c80a110460d9418d831d028e) (ReplayFast.packedGroup 6 0x1d3c0d68db5078a1af436082d10d321a5c34a83a713560614230815e9e671d3c79988331e7a0dd46d288609e7b18546f586ae9cd30dfc4f14deb8d161a14430839d1199239e3ef8d0b0e9e0e1c6f588bf036639a419b833100620c0c4734deb9a161efc27d8deb11593cee18a89749e7314dc68e4f3786fe2712515cf3310651d3e51588ad0e9e14043ef4eb389f622b23a7c74f145622b40d98eb29e6b19fc36a4e699afe1e7a6f5c337066219e418b8e3509811d3e3a78a2b9afe24a43df8337066238d4531474f8e9e24364628337125237aa3a7c8ad077e0eec79b88cb14561d3c29b890f10c20c541b28eef10660a6c4f2477580ca39a23a7c8ad077e0eec79b88cb14561ff445687bf09f622fc37088cd0d0a1d3c40c82f9113220cc4f1837510c20c54486474f8c0e22b427d82e3113632f459085350a5229540ec8bc50cb2239421786e9018e1d3c3ba8f3910c20d3c1ba8f351d113ce611d8321069a0c541b28381059a0a2c0f18b8f0602029c2424f378dc63aca143c29b059a0a1a716c68b1c593cd6419820f03fa1e7a799c92912422f543cf4f31835a13a45a08a8f0f3d3cbe0ba833a9e5b364c0af45dd8bf227121b0c6a71e5a17741b888611c7e22b41be87fd06f620cc1b888610d4a1a8c4d5807f0f7e0d840d68eb389f622fa1b0c02d02be0d8441145dd8d4e3cb4341889b0d5e1ac422985dd064e0cb4183830910c238fc45680f10bfa3aca2eec6a71e5a1a0c35785f9047619bc0e985a50b56177443086a50d4626ac1f185d68bbb19bc3538f2d0d061abc2fc81d30b5616940eb81e50476226c25888ad07ce175a258c8f5060e1ac42298eb309621772796c8cb1e5a231430388ca9e5b23141908b2d0d0619c43568da90b2a0f3c331832b0972130c4564f2b977a0fcc4e9800e9e5322445824ecd83c63b32793c6070b253c960e98d048bbb17743324f2383ca03a44b64e1b94d61a2c1838ca91d061abc306853b0a220d5c70d83529d07037c7414eb39d0a3aca790c60719413c7e03285d104bd3c76183837116361a2c1838a6b19ea1abc229853b0b223c6e2878664943b160c50e4cd199a209c47318a229c2b174c70a4f19925224845ea843c947f147451f470f85d20bbc3874f17895204242714f158a663bba719c3f3042a38cc2d54267878a0ef40d7847282571a441a989c1025604b41334dcf827e05846e7807b13f5041619e833902e604125c3c2c5004e2e1a789c2c5004e0e345c3c9831842270436480c903722e1a788c02b1c9d3c3e33c816a935f0fa41f089ae989b1a746264f0d9d22174c6e889d703f60f22550cf0d161e2a82786c84d06ee1fa2785c83112b620ca784c1ed0b313c1e37186bc9e0b1584781cbf5181d3c062218019001e005c6e44eff8cd605aa77ec6710d321a5c2618a41001e0fda77dc04f1df30bbc1234c6b871a31aa60ac69118293bde0ef82429c270c345ec8e129deb0e344344ef3870e1cda74cc6a31d313bc617782e912653bbe3078eed86fe1ad274bc6870c021ab265cc75d0eed325635083651d6a1b52228c4e900fe01dc03d84731b9220241c8cd83108105c61c8835302e21b2a14accd101531ad42988a22812318cc74b407192da00a4182832706f201c417682e7012208ac39b833d19723002048c7310e6a1bac04880c9072a21a2038c2950ca61964228863b015201c464a8707072a1ccc1158dc29dd70c1c0f68ee986da0c9a773c473166d3b9613f88230561364e43c82771b253b8e30f8c649dc3254c2d54d3586e234d276fc28506c90e3e3038d90858b0e3c1a882c50d913b76311861b002d3b6e32689ee9b2336443574ed9886a11043154ed78c6e3b561118ed39da2375c55f85b89da318dc111890a9d9f1a6c34c81488a0b19f42824ecd8c2a27c2764c2151d9938160ae81631d9200d47024ecd84020f2a765c17b02913b2625284a302913b1e1c58ec582ea21a219fc4a1067d3b0e06686649d8303f445c4ebf80f600ec5ac827f0555392e30d8e4a9d7b181c4554ebb94461a2465d49f393e60ca406f8ea699c707bc67140b382c202cc0ae4ca19942165275cc5190abd3ade4ac8cdc9d6b17cc16c864882d7110c00b816a9d67398c4724eb1911e24ca49cc51d12713abe0e285e28527085419a42718a6a09c2012c297052600940384ead8be6316a138c6170d69070613881c0846f14d411b4e638d12398a189cbe30d0a227a134c31304d227026b1c6a31ac5373e0b0815d00fe01dc6e74d499a9201fc7054e5b88be396a755cea701e23aa60f5832c9d4f23ac4f981db13d13a96425840310893a8e00880090f51387619c833b0452089c52d49658ba6082c4b249259c3a2492750c30d14ad3a7e27a87f6924b249474ec31d07913a6e30b860514f12a5e3518a969d331a944f04e978afa16ca386c5490e1a1e0a74acd7901be1bea749c5110a7531ae3488c6b13053a462e989649ccb0fcc2624e3580720f1a616c04b1c69225644a86be9827082473244ad81b612b20b5c00f00322fc20b3c16702d6197c19d49bf8c760884616416d82e205b44df833a930b173c4c24497892e304a6dec0f11b79108625084209b171a2c6c5426b8bfe09aa21fc5d1087d367e34a89a491431a544504c8d9c4a32326b5c23b1b3d2e461c98b908fdb0d1c3f6469389d235aa135c69304d5))))) (q (q (q (ReplayFast.packedGroup 6 0x24c655c8252887f10fc12948fd967a094a1f2c3e504a5239e5718252887710ec12944398872094a466c9b104a5232e2d78daa918b294c12945c98b92094a45fcc6d04a522de5ce8252915b330c12946ef8dde094a44ecbab04a5226e4c4825290c3337412941cb8396094a425cad704a520ce60e825290332efc12947fd96c6094a3efcba704a51f0e54882528f832c0412945a78b4e094a3dfc9c304a51ef64e882528f77276412947b993ea094a3d8c9f904a51ebe4c08252846308c4129422f845e094a116c22d04a5100e20182528c8b1914129463f8c7e094a320c64104a5162e2c582528b7b16f4129467d8cfa094a340c68104a5173e2e782528ba3174412945cd8b9a094a3d6c5af0f5d19262d78648847316bc11c45cb8b96094a2e2c5c504a5170e2e182528b8f171c12945c18b82094a2ddc5bb04a516262c482528b07160c12944098b5e102211ac5af046917562d785d4880f16bc20345d78b5e175a3d1c39d0d423cd23cfc31511f91d3e1e083bf05f20d2a264c36f1629110e36c867d1d69105622d848e87ef1d341c0403d91d600f204ec3ad06c9026e12180ab0489024e1718a9e808738dc49a40418686369201fc0e918bd00f63a583808027181c3284011879e0fdc2c985d10aee094a004c01300120044049803d003613bc4d187b8807b024c02087c10086004c004803f002200f47518b4f0a12128449584df0f62260433f853d04a61f0c3428bc8807b00f401f8954812700f40098009007e00440494041807a004c004803f00220104049c7a509f614043dd89550f450106021803f0e9e01043d884f30f7224ac3338f0680831d3c04980410f79024e021803d07ce234420f84a3090e2ef422140418e9e3c140098009002210543dc80930f7e01047018941126e132c4c140418bf2026c1e783e10b2615d425f8043008219ac25189770b95026e0218041007a29bc25e841f0cea11dc58185ca812710543dc8f05013a026c0498043007a15dc26487ad1c0617e42c983cf083e11dc4da44c9861a1a4449b84c90cc91056021803f094224ac64889810cce0f3c20a82528e9f010c0098009007e004400d84ef0a061ee43d884a11256260433382531922191c1e787bd082b15dc20a472b86fa0c9a2a0c37711c10d8644e812084a722dc45f82530dc61f7c1b088ad0e9e15044258db511ce21843fe8307142d0d8645b88bf04a61b8c15bcb5f0d79094e465879f1bd6226c456854110961d3c45b88bf0fbe06cc18288e9064e074c013825310322a8c5968833056e1cac4668361097e0eb42508eb90ad91cae44d88ad116e22fc3ef81b30dc2314c55389ab1c9607242eb43619066150442583050e9e3c4c1b08860856f150442588b7117e1f7c0d9812101ee2f3c434425383a615044258305116e22fc3ef81b30f7e08ec1a4825304b228ac090805f0c1e181c07b80a5067a0adc0dc872b04551e7e2a0884b11961d3c45b88bf0fbe06cc7b388cd0d0a1e7c4308307118a0e3447a8b87064d23163cf8861119622dc45f87df03663d9c466868512611e7e45b88bf0fbe06cc7b388cd11961d3c1cd83611a6220ca1b0c89b115a232c3a788b7117e1f7c0d9854110962d6c40c8f5306c2231455e879e9137232c2a0884b1136218455288331e622c5c3fe4aa5916e22fc3ef81b3154a37ac7b388cd0e9e34c27b3c6e10aa615b26f5c54110961efc44c882910322a8c4194aa5916e22fc3ef81b30a82212c3df802d1066183c5518819069228ae3a788b7117e1f7c0d986af138a37ac55288cc91371a2c515854110960c1c3a788b7117e1f7c0d9889b0f7e2ee440c8f619ece0794193474f8e9e3d84465474f916e22fc371874e9ec31504425837b06fa0dc44198f610ff93da61a48267077e0bfc2394f4b9d0a3d2a7b3c68b149e1abc0eb84b09ecb0ca407880e31e953d766568ca91eb93d8e35086d50dae3d8c2f1836506c60c7449c4f63802a0c6c49c83668f3f3994488879e9ec33cc44304f5f8d1624c27aec7cf19ce288a798c8b71e6222fa7adc37b1a613c4e3488f129eb31a445c34b0d8dbe0e74586892c9eaf1a245114f5589060bbc32c4f538c0e3d4a473ca0d11cd3d4e2c78541109620645968d909ea3069c7a7c349164d3ace1028e22916f22dc7594f478dee3d1c49948b7934613bc45b4f4d9e5604fc6d34da1977a36845f089e1148d3d2e7538cd09e9301941a482629e8f338c5e34169870e2d6a0b3c16902cd3d161e283bf05fa11ca3a7c54110961af46da86c10e9e2184312836d10653d0e29e8936949f0c1c5274e8d88e6029409b8e8c9e830d241334d2f80b234ba79fc8791b2609dc0ac82b09d530c1c1ab49f393e603a47544f3d819227226bbc4351aee04fc01a8da69e6719c41b24e378d12149c3564c479c6e090a5b4c60f16d126fe1c989be926f1a4449b4a3786ea0d4a515c83312630dd4623490d862a25722a0c541068a1f7e3ef84f70a0222dc4d188ac8a8324342a08a2a91cf1af43a7c6990d2e26aa2a0c8e70a0e369479988bf1e7a1ff446586e311ce1d3c1c3889b0f7e21841868373146e15041cf88cd0d221af433986990d2e0cbc4d581d3088a2f6452b83530d962f1c0978930946f3ccc45f88cb0dc61d3c1e282d1146e1a547834a37917e0e9c0c686e30d7a15bc34c8697146e26aa79ec8cb0dc6) (ReplayFast.packedGroup 6 0x1a5c41787490d7d23f630c89ce8e9318643a4403b905e291c01d8a8d098619e41a488fd06f20db435e86bf0ff221745fa8bcf034e316c07b8dba91fb0c1468288ff03a62ac445e403b905e291c2618675094a2a1447e843300b234140e981ed007628b445e4a8586f21afc3fc8461144923f63a4861f03f62c123a4cd651179117e460824d0e92205447e8a850ce21a64546862509860be422f82b503ee24445d54a8591fa1afc3128957151928f61c9863b150a1cda47ec61d11f927d618389bd86de1dd44d9cf1306511dd6183836f064d1d263a4877511fb1a5c35f477584760c8470186bf0d82217434c8307151a1dd4193836f0ff237f403f816302c20ee40cd8a3d1a323b3a3bac6bf0d32074c0f388bd13c226ca3a4c5f90c42187431288bd151a33841e789d288f323ec4338366821b04340c4817d078111d62398366849b23f43a488c10fb611e440a87751132067c004885d05fe0d2423a824c8eeb0d244548cd70ff21dd458a424d91863494126477586de099c42e47298bf2312223cc7491152230423c81e703be22f44178d0d1bbe230c4de885c88f31f6c3a488a9118211e4461877510ba0c1c4ff832b105e03bc3fc81a7141a1ca4546815d151204e43f9472993ea1ca43da49f5878225dc17189ee8eeb25b407787f9034e28346f38b0d151911e64548479137a22a23a4c8a911822fd43ba8749137b27fc4178bdb0d22230461f8c21182a0e3449b821f0c6a3b1c476896d14b2074c45e862110662bfa476c30701e203bc0718b8511da0d623a4c8c117ea1dd436f88a911fa26f423cc96d01de038c0788893060a341423c83850e961d24475821f0672026c600447991260bac469824903aa087411186eb0dfe13ac45989f50dda3004029886902ea1b2c346868f11ca184423c865893eb0bac02780ad110619643d88e58937b08ec0f388bd09d622cc57f8ed70fbd23f628088a891a70bac77b4775902a1dd4148cad311510a3e148828f0ca51dd64608bf511520d241268637182a217434d88fd137a0ee444c88d30eea2bfa4dec349137a017c02c847311f60eec1b281a7169e1fe413b8b1506f220ba47ec637182a2174182821d0f5a2be419c88bd070e23f41b249bd869209640e9896d01de1fe40d383bb134f04744cdc38719d123f633c866d060618dc60a885d06360c7400d88fd043a375c19e85b90a7a134c07b83fb09ce22ca47ec20d00b20d2412c83b9024d09361a488a911fa19dc336899b0b9e09344de89230c6230544d3424d8b9e19dc1a4821d045e2d3c4fa8065049a01645b349f586062ad419e499b86060d244cd821d045e0ce419e8b4f070e03dc12783ba933722f4336867706922bfc03285d1133609842e1882f05c618c463f49a790ba23ee18d88fa93370be41a48259134e074c102896d003603bc06b899b0ff123f61a488fd117a27d410e822f169e308439b885d070e1a6c1dd836716b6226409b882f18721fe24fac3491152318c4fa8afe98c70d240e9896d01de1fe40d38ae118b7260c434885d070e1a6c1dd8367169704dc44c48fd869222a42c189850b9e2d2c62d88fd16ce074c0fd801b105e25b468280ef06da1fe442e813b1a9a1a6c1b584050bc6171262dc985069208741178b4f18421cdc42e83870d360eec1b2824b18b6186450b4b4b930a20bc2e7834900ca352c1b6837910ba1fe40d389b918c60bfc1dd8261070e2d2a6a5cb151ea21fe269ec6210d8134ee07e898299bf11dc5b44cdd845e0292055c223060a0cf4566817313de375415e80ab1bdd330e6358267033e20a236dc2ff0db5328e00a827b09d2383a64ac28b0c5131c625086810cf531b65318d81179d00260048f6898d700247a24c6380123a3262fc0091e81314e0048f3e983b00247964bfb80123b925f8c0091e312f5e0048ec8979f00247734bbf8012373a5dcc0091b2511460048450935f00244d74bb3801231aa5d5c0091c69099e0048266974f00245dc487d801221f24c4c00913112e760048e38970f002469e4b63801237225a7c00919bd2cf60048bfa8133002404c489980122262446c00911192cb60048d3a960700246514879801221e2580c00918e121c6004887095eb00246314af380122fc2433c00910cd27ee00489fa905300244144809801220221e3c009078d0f3600483cc887b002421e4971801225c246fc00911bd0f2e00483ca904700244114433801210ca407c009101d2abe0048aae805b002401647f380121fca3eac0090fa91ed600487b4817f002405f451b8012146a23ac00908e911ce0048472814b00240524af180120fcc01c80330c5220a475f4ae3835a2bc256bca5d11d221bc0f580e11d4d2ae629986b482570dcc0954aa783c6287a552c22d0b892a461b6868b0d5e29ac6c585111d351b3e3338673065e0d0c1a287910d9e1ea2529c2eb0ca528ae072898e91c7238c2714a1d86860f12367c0090d220e3418683cb079a0f24610898313ee295c10e80f70b961e8427386310a7a1b3a2d7c4bd0f490cfe2d78eb484a70cfc1294a17943a094a4fcc5af19291416282825293eb3c7c12949d98b5e3c2a4e8c5af1765270e75b8252924b249412949b197ae094a4d5cd4b04a526164c28252931337fc12949819c62094a0e1c1c304a5248e491825288431084129497795e6094a4aacaf504a5)) (q (ReplayFast.packedGroup 6 0xec45486c30d4e1b94148885d004a330c569439198d6066c43c882907320ef2148c291108e00ec42888a885f70dc41838f608523002c40a803b0d1622a4012828b1126309c148834517aa0cdc0e981fd17f22f1c00d860714aa031c0ec8bef0d590bce01284e900f601dc00d84730721053e17d82f30149002e01d870b0ff2002c42e83770d1608ec012828b11261abc303860d0bfa1ac46568a230e5a21d41bb868b149e23d4076814f0b6207ca479c2f911e51ede0a783528017009400588470686315a005ca39004a0be45418c5f033e2d3c0d783b104ee0d8c0128277060a00ec38587f906fa0be458a83271152074c711896b0f6e002c0a3851f09852a0e01d870b15061fe251cc0250e161fe417c803b1472317c541ca2b0fb528e601d870b0ff20df40128b4916b62dc43ed470b8e16217451c802509d221e45dc813b02b23acc00d4a39804a13a45478b41003520be1b8868b0d5e0ca430685fd01d603a45278a6b1c3620bc29d4883861a0ce41a8821d04ca0b82385c0250e1621d66f288468e1700ec5a9803b06e21a2c38587db004a052c17c88930bf2220c0758875117a081c15682651d521ac430685fd1d25220e47a803a90eb181c01d470b804a0be40d38ac908fa335c4238b4910ba0c1c01d83710d160e1c385451b804a13a447d801b027602ce059851b02b920be28885b183763aa2012c025108e2a0c2d88dcd063228e22d8c82f007620542d8837f10ea1fe22d8c03b004a211c2d887db1506074c41782eb1736220c54b88a91d9a22f46d983e712f921d601d8025108e16c43ed88151506074c41782eb17362a5c4498049048609245b4804d16d62b446d488bd1b66031c43a8e1310b92b4622383db1972121243ac8150b621f6c41782eb1506074c124804d0486088c110821d03aa01245cd8883152e22a406388ef02762d743d8887502ca044254bc5b115a12a0e01d8025108e20bc3078a83062a2174543c68b1b292a0e0128335108d27ce31885ca92ff0bac5be8b9a91671abc32d85930b2a1ad43e7886f005614dc72747fd8ba62802382c1af1ccd197606a81208bd70b3c11945b1804a211c1a285b1007620bc307803b0d5e1a2c6d2885c8b630094423882f00760dd4278885c84e31a141868375071a243c4c189c51cc609c461444d786f625fa26ac28511bd11561bd8f6485830f9c6e88c910811009616087db007620bc3078025070e0c141bd889318e622f452e8b1b1d0627cc0e981eb03b622a437c875108aa1abc4e28a910cb61974343868911ca237435a8449072e19440b98177067a16c426a88b30c8e2c2222ac03b105e31cc45e8aa3102a183c1bd86a71126160c2e787bb142e275c2d4845d0c5a271454885e70bd6230c42e867d0ffa23ec54b86dd09ae1012160c03b105e2a8c40a860f004a0e1c1bd889306921abc56b868b0ff221740d383bb16960572012c305007620bc449833b0e6e2d3401282c103d61cdc113830506760dec30786af06522b5c3438689019223947a586b50892277c32c82ed1c390b0601d8a5d105d0a5e1a48a82804b00ec52e803b04760c141bd81eb03b60ca401d860f06f6224c0648007150e1cd4382822b01120b9c1608ad7052e009422a86b4969b00ec4178aa310292d2601d839d16912a362c1867a950b1fe423980771b6123064118829053a04dc60e477786fa14dc35a470185a60c021ecccc509c1094e18b8319003509364c3801a8077094c454824d117a2b4c01d8847068a342c4ac8e3b0035093601d8847049a205412988a907b220bc38089210eee342c6d7477784a60a42380c8a9068a2b4a1ecc1e30c1616641eb82eb0cb2078c50f82490b3233641ec84850eee1c0428080528eb30d146b54253849a2304129869b10ba1a5c34c8a8d0d2a230c34186670ce219bc3ac8dfd09860f841c685d913611d6646082530d2a093440a869b10ba30fc4614253918200ec423824d102a2a145fa8253044630fc42e8315066a074c57c8beb0485094e460803b108e094c19a81d3169a15d42c1875911792d361298bbb18e22d3222fc5e30b95094e5dd87db049a23045428bf50076211c33b83030cda0c5418b831910ba006c348838d08be26c452b85d904a622ca5ddc03b108e2bfe1a28d0b1a120cdc544c679062e2eac2604a858d7a230244dc4031e2d117e460803b108e08541f989d315622a34261861f0cea16aa126c03b108e0d0c4948dcd066d00ee1268957007509ce21a8f4c80e30f9c4e9403b88be20bc12688c1007601c440a81df1512226c2c482eb04e622f430c8a850b9a26da542c7db1736220a139c273105d273e1bc8aa8913701c440a81df151a226c13988bc91371f6c30f884b18ea220a038caff17ea01c45468273117a0fb4262427399da253a038c23b060a1f6c44985db139e2a1444d88bd03da253c3058eeb007e0cac51e859501be15ec1398070913718642e7889a939f1a5c6a089ce95ff2bfc586c6970d792bfe5468aff117a3bac6da885c95ff187c3604add86f22dc201dc45f105e2304126803b102a077c182890306f21fe417589a3034e05745b08add04912a2622f882f0e93088c469403b905e00ec1e7874913c2253c45e4a858d2e0f3c4a789cf977622f24a7c1ed129d1d2601d882f0e920de43fc89a3034e058c0ae8bbd1bea2d84032811e8e93) (q (ReplayFast.packedGroup 6 0x15ba20ec40308391036234887a811f13ac447408d841634e2045c013111613ec0b484668027211c2068013085610a4213808f011a022c2778c911d61103600983e70819004e0b4801308cf1b84189426d83660482009c169113e09b4009889684db20bc136883f10aa223c233834509ee1f4a233c4671606209a233c169113e11b4233860f0ca10bce44f854f05e6228a42ac80d0a9e228a417c82f101a228a417c82f108e223c136883f10aa2624279887a90ab211c136883f02d2227c23684670ca22fcc2fc860f05c6209c10882ad056a0cfc36c87b5036a02dc2b74847908e225a136cc1f08d221ec1368169113e10ac2148427011e023404585f90c0e306c428c5cd0b0626da417c169105e19fc189c313114520be250842b0852109c047808d011624544178407108e234460d484782d2227c009c46d08ce004a417c40310f614243e98815836615b2406c16906251fe620184dc818315b406085688fe3082453d452f935e13020b4c52f02d220fc2158429084e023c046808b0dc6141c27784fb0fa63ac44458d09068a342c3edc4a1066e13040e38baa8eaf13ec3714705836615ca297c46d08ce14bc32844b186e212c2372c60711650b1634882c482e31a440b842898d160a222b8c7b50ae109ce6d082728db70d24382456b835e1b6a2b0c34d1541124e2b0849289231584248448d8ac212322aec5610ab9156e2b0855a801715ac005456f8ade002a2b6c56d001515a62b4800a8ae715cc00541b18362002a0dac1b5001506760ce800a8343068400541a38346002a2a5c54b001506ce0d9800a89131224005448b8916002a2a8c5510015159e2b3800a8acb159400545538aa6002a2a6c54d0015153e2a7800a890f121c00541ab8356002a370c6e1001506b60d6800a8dc71b8c005446b813e0254407416982d211ac23686830d2a1b1c45141698d7a05a44068429084e023c046846717da29cc595416988d221ec13681690dca2ef4228875700e2222a3abc26d08d221ec0b486e5177a114434c874589f61c2e783800a8dcb187c42544518032005c007875682d3225c234887b04da1b9442a81690fa61144283800a82d31744236846717e61944171860b18be0a5c4138bed045e38945a781688dcb1144005889704da11a443d85d11dd6209c17c850709de1f4c44780651e921a0421f889b13022eaa228cf0508d221ec22880650dc60d240d9893d001203dc77a885488a31f4c28084f708a116c634084030b8d146e1038a1688d313cc27f8451911e268c44542f388d611b46a2426d85e6002c136840d8a0621ea136c26d11160bcc27d800a84db09b42bb88970aea11b4234846707ce16e432885f91aa2088c40642f388d211b420687d30b720bcc45186e104da15dc44b857f0cc6088c22888270a3623a458d80e511161fc453081c9122d146e1bd836d113e36d442a4451901a225c047808b08da119c14582f91a1a227c32b82f10e8a1cb4228837d06e21fc4571885488a323a4193802703e510362368469081a0d24228440d83660bcc45186e1081a0e841df4451901a088c2dc440d84da198c1df838713ee203444c83c485e709b432d8be284db11a423685b2815333d4054425390fa12fa126c38d136100ee01d895a81570f9c4a9403b93d610345cf402583ce2ea200dc1e712b625b401480aa801709b4012828b0076002c4238987049a074c1078bf91b52006c1e7897c849b00ec005884704da0094126885d0d161a9c19a833704a60c646c788bd13c60ddc3fc8a631682133c0cd83b3029211045ac424d804a002c4238e7505e6002c423824d00490bce005884704da0094145803b14ee12940e98bf909860aa61e78da8801709b4005802500761a9c19082a906fa0dc43fc885d09d21144542847911f6086c00d82f30dca2a3a23cc8c11682066c43c8c5315e209dc5318f3309850aa600588150076224c23c885d0df622f428d88c3055216c237dc60703ce364228dc03b00162054449851b0b633d743fc451b84da11e442e80250b6200ea228c26d004a114471f81630a36084c37245b1938a17e446084510e150aa601286a10a3601ec10986e5055111e600588150076224c7ae800b102a00ec52781d703a623d4013826d0d160c1c4f188bd095e009414588930ff21abc2fc882f0fb6277c0d380c713462d0400d8b0507ce235a154c0250d422d0428d42918df635e40788e4484db0a4442e826d11861a84454800b102a009401d8893073a2af415487f90a6e214400d8479018e210422285b1108e37b445e860703b2295474b86ad11d63d5a428c8a9004a21445698875868a2f52428c8470b6300ec4548aeb05530a4442e802504da230c350839d157a349c00d807b05521b942d8482390460aaa372c19b10f220a46c242a98522217413688c30d4200941ce8abd1a4e006c454800b102a083c1098847117a1b9415481a71b891b9601286e500f61c2e62981628dcb0a6c41142f3804a01fc17945b196820092154c0250552058a136c8a900760a4442e80250b621b943fc826d108e230438581a700591c2e005834a84db0094148885d0dca00ec34288a900162054613828b11260c8418a8a2f117a26fc30389e3164207641c085290e9a1cf437a826d0c6a3922372c03b11520a4442e80250a6e2a6c590837d0c0e211c6f688bc8b63) (ReplayFast.packedGroup 6 0xd8c13b829b1393068c0da80a4853726c411a8051062a0d8c1e0829b066908d6028879f070e14f454588b080a314f44d889c91162014434283870d9501460c3851d0aba014411a80a4936322bc34d89b0846b20a40da83c080a322c429e831504ee0d943418a7700a218c43634051862a09dc1b28671030e14742af81d3041e07f410187a501aa20444148d0b05c21f5c10e82350f5e0914028887e9393061c18a882912ba2b1413b8b4f014a39040da49b18d7a22ba4ccc315068a24a414989590f4913561c3838d10b2360c62e836509aa20ea4a3c1ad07810b5e16b80a4928b19fc2a786d6927b31ac1de81b508e503366718591061619940668328926710bc42a85811d8502ce2748315016635246ee87a491f71a143648635151626fc4558ebd1642143422488f7014e11ca224c44d089237a42c98659047a370a47bc1d90dd210ac0ba833b0cc60c4473b859491db13dc45340b38d4a04fc05948e58d461a9441d48d7838a2eaa461c345024122f628e855c916702ec5de8e53002d22a6186838d146d1fe634084a10ff1228e1ed889f8eba10aa054c95b0cf9004e00980a8912f004c75d40258026009200dc01300350bee00982fa8dcb004c3724271802609c222ac01308a912c600984b09127004c548488f80263d1a445c01315ad0a5600982948e1f004c38748838026334243dc01317a521be0098ef090bb004c78e412b802604aa42bc0131d35215600988e49097004c70e4847802630b241fc01316ed1d0e0098742905f004c6a343d580260f52413c013175120360098d1e8fa7004c647477f802632ea376c0130dd91d4e00987528e27004c5d047098026304237bc013180114ee009853a8deb004c5e646e9802624ca217c013085d167600986e88a4b004c37a44f980261dfa24bc01314f1124e009871288db004c525446980261c22215c01314450c4e00986f685e7004c43742e580262b5210bc01314b502ee4cc86990d2e1a6c2348493017630fc5ba40bb892611a418980bb1332167410b81d30d3625b422880eb187e1f3210bc0130b3a10ac06e84451332124c234823b06260b9405d81d30d361a0c182832b08da069c36781631abe04a403f82f30a4a085c27c80e301e2297c0db840b092e1992236cc3f08d91b3e0d3815c8b3b2664249846905ca1a6c61f8838892711a411d831305ca02ec0e989990d321a5c34d8683092620ec5ba8b93081a0c1c145838d172225b46108983182a24dc10f8bc30c6a23b2249c2e508560c4c06e84930a4313ec42144938856212c06e846906260b9405d81d313321a6c34186670cde13e442c8d0506da0dbc41587f5049a01fc2cf816308c606a424944f98026037434d8305088a08ec0e9832b01d6038c078852108da1f340d384f91ae2057403f8217025220840db852505d6239431a8a8110a514865ef85199842260c620821f139111a623485188a3f173c1264519885602ec4cc86990d2e1a6c337801700322dd45e88bab0b4634942e7446985ca11a405d820703a60c4c34d85191086216441583071dd1146621584fb01b913e62368a250f9911a617288050176074c18988110d36201c1838469060e1dd419387e506da069c50d880288d328543e342e588d213fc23482e50176082c4cc869b0d0613e4403880b186a173227cc0bb13321a6c10082150a32342c4a084f90f19146628087cd09f21f42234c2e50176082c18989990d362164408846910fe13e661f85cc88d302ec10583131022085410087a51a161f5c108882b03a631d2172c0bb0402082c21583130d3619cc33786a70b462eac68586c105ca0edc198442b8176167434a86670d321a5c30f8017001e00641e4843913321a6c6928c6e81770c4c21580bb10861a6434b8b930cde2edc2d583e307e313fc41e40dd8dc61b0205dc3130d2a1a5c34d866f0d4e02ec06e861f145a16ac2d283e30d821b8c1f8846906da20ac27c882488d3216427c885287e3199c33782b505660be441483b9076a36fc50285d705ca172c202810b0241037634c86970d3619bc00b8019001e2dd41e3836d0b5618845c040bb93321a6434b869b0cde02ec00b8019001e2dd41e385a90b5618845c08d250b9e27fc5e840bb8cde187c2d583e306261a6c05d8329060e216427f885281770c14337861f0b560fc41f18a2d0626266434a86990d3602ec50b840701ba1b040b0816303361b8c50183b703520ee40d3855d09be019c12c821d08d1037634186710ce619bc2368983071a308407b835306a20874094826503a2037421940bb8cde187c2d583f107c628b418989990d361a0c35386c10dc60c9c01380bb0a320b940b1811508da05c47898983071a09a45d88f3c8a330ec47208b4f034e11b41c68c150c62220a236c85901de1faa234cc21067a23dc3e644678fea2c6c3e240bb87720ed417284670176049a233c069024d116604f8b6488a3349442c442b8856187c4a3442b93321a6434b869b002e006400786cf16e9103600c845886271a5c6fe42f390b230fc40842b98a320ae213ec51f0a4219ea0b4c27d10ad023e10589448117004c3c287830eca1dfc1ff80908027004c44584fb0026222c047816905e610340458169084e10ac3da83128857022c40688a30cfe1b5c34e869f08a2121c2b4442980ca06cc09283c302162262213c48b036a)))) (q (q (ReplayFast.packedGroup 6 0x2a863ff8a9799da36a2548c6e3056d2a0e5418a8589d61fd2541c1c914f313cc3f74a61868a381a52fc2f7169d296e2c185cf13ae2a9421e4a3994722794525c34506861f1a51cca7b100d1ff610687fc946f160c2d24a2d90861f2c402883d1ba221224f5c92113d5289e0d188990779288e1a6834e94371a1454586c9067618d40ba8a038a4a2db24f5c92917aa1e724d8c3cf07a6131445848979b2218041938ce51926225a238c6a706e20df4238886508f220024ccc63d0ca925de1eb8854904721a407b8e8a8d272d3c09344fd86fa341223cc4e908f210dc2208e0b0f2609fc03d882317f62eac63686931162069c0d684fd0fc511e646084e90d26069c5dc81ad18a621e43f1813b027e0e643c98d5d0c4a11e427e88b092bf07a45cc493592522f544908792809b013477c4909860a375456f833c8eef069c2b941ef8c0e209c0ee81ef06fa1abc32f865b0d0e1a2419485930d6a1ddc070844d07aa33f247dc5d312e523de41f8592911b0d0c695479b805600a419647718c0e32ba046c3470119115e7428eaa8847109422b84228667090c10e85c2808f0bbc023824880d71dc4332405180d601443f988ae80a301ac028882b06662044105834313ca1e6a14dc53d05350cce028882b05d6183c1998a870446311c42c433380d60ccc43f888d18ce2042446c05100d61fcc457882b0c1e2a1c42c8315133225fc3eb484b8c1e194a199c05100d61fcc457882b0c1e0ccc40882eb17460144415806b0fe622bc2e685830dde229c7af8859133213dc3eb41ab83560292406c60f1e6d1fce05d86bc8f67183c1758a9e8f373d7c42c43338686082c47b83328ebf0d143adc959125238ec3d2463b88e60d92143c0a7109501ae455806b10b218ec020881082f70d0c18a83bd077e22643d9817b0d460d8c4f2895f050d18ee028882b0ad3118c15fcc5105d6078c30582350cb2194c12482bf0c06166423f847b004618f41ed875f0f35118e17581e30c1608d44df865904922ed42cc847f08f6120c011865b07b61d6c406406b80d6118a267c3a10f6a22640da83c488c720441ecc3431c4d01ae455806b07b1110e096812f10a90f660288235105509461a183bd077e068c44c42358c16078c17582490b32196466c802308262b42035ce41069a01441a2806b0d8608d43fa81a71d120f141df82d115ee0c043c48255023908d64558051105638a440882eb06e61a44305830d071a2e440b88353025e1c4a035c05110563d7c4588d9f115d014603585f900a21b04457417f880a17020b4c2111065014611a817f00a22164186806b0bf23af430385fd0c1a29ec4088c3f044622c44fb8389067a0e1c1c580f704a2142c16b87f5066e24247448bf70fae03f445383d907660ad40b48d8c87b319fc3f9855907b10b5e1bb8cac84a30a2c190886f092e1ba4121824700421cbc02681f50fae06dc2b4423580d6084475e41958b0620cc12885aa82ff01ac2fc8ebd042220cc58587d7068a2232035c443115e014442c868b046a1abc1bb87f500d62044101834311e60be463c82ad02fe0f12035c05110b2110c457868b0d5e0ddc3fa86ad046a0b5c1c48463099e06b40d38e370a621f5c5ec87f5034e1f5c0d6887900d60ad4158820f03fa09e43d28161027a20ea035c7f500d601ec0ca86e90c760ab413a8bf70f4918ee0e98211178e22aa267c3c5068a0d3a231c2f510f20d3c74482a314490b5e22188af00a22164345863b05ae116c23b8235088622bc222805110b228943eb8bd90cb20b8c50481d30422080c455881102c62f1c0d68e3710dd0b5e11a8443115e014416b87f500fe118c51383cf099e282417a82f910f20d3c40844cf83a608446d488aa85af110c45780510a8221620bfc17f05ad110e3608235846a22bc312861d18fa20ea11ac2350c46186c41d821100a22164345830d14f6204435783770fea110c19b8bf7069e0ecc1d58a2f130e19b433987a5099e01ec094851d05561b5c1328c2f116123de33b8319062e1ff43d2488d92b215a643a82d59a161e9211ac23505aa1f5c1a28871169e0e7c17a83bc85ab08d445586a70166014442c868b022a0b540e98203054a204479089cb13c60d3c1bb87f5111a21e40d6819b075638dc2988569043a090c5ec8bc710dd0b5602888590d160b5431dc7f506ee1aba16ac115046a014442c8bd905aa21c4446819b10510b5602888590d161ab411a88ab0d4e02cc1a18811069e21e40d683b303360eac71b85310c7625dc2b4862705aa1184155463b95ce24d4319886e8ad319f445b86450cde1b642e185cb0ab6100c2ec42359156014442c88b1046a0ddc3fa84430fae2c842b48337068620441a78507035915a660a8635126e14340e98de90a0e14ea221c3451d12069c15283c4846b32f445840b3886a1104313405180a202cc3fa40519bda0142043c6371915014604387d713623af40284087868a330a028c235116226c40288b210a7214cc2958087070e23cc4088395137e2cac14dc4770ad1021e11a88b1115626c4590852b0a6614e43428a8b0d9218ec31a85250f0e0a6c479881111ee021c27b8548853726c411a88b1073620a449e88fb0686204211ac051062a0e740c0c6a10dae110c1b2405180a20c543cf89b1046a0d9c352829b0aba060463583451c810a6e02889b1046a) (ReplayFast.packedGroup 6 0x156c009862990622e7440f40138c0e15dc69086b51c6e164c2988f110025156e314844d103e367c41a867d0dae2144418860713c6156c345851d0f3e2082314cd9f039218a22adc55b030e1e7c470882095e319fc250867b0d1332145f74601939215b42b9855315e111363008837089a367c41a444d8e120c1419381d3089a1ad42fc860710620f9c770444d99520c141948327004e1c2420581c91062278c3728a9703ba1a243f3844d10aa2d5406f87c884671a0411946018c022f8c41a4ad989de2a42300c3050c0220c44e285f9064e074c77083e70e132f4c41246138dd61c22300c3050b231a144e286010c260c9c54d80cd0b223c6c2154acf89421a0454c4a978c0e32d43574a699906076452c863d1b7a1e5239cc631185507061828a710e6e05cc23683130e721bac67181c09277380412348ef81f605b42a181788f7f0874111893b1005113e0fd844e89670e1c66743e99056071c259883512ae2b8c35f84c5097e11741f484a51b4e3b2c70244b39056207c5ce883103a62a5a0e3c81f062a12cc53b40a98152043619a8a69062e0c641f4878e81532e741c38b550f92071c054834307520eb4410880311de0c3408689f714ae20b42b8c4a10f5d0a0640f81ad050220ac2628c69097e0f8419a8e05096702a41c388d68503140461687c8811713fc415400d96aa20ac0458281001a1b8c3708835106e1a1459084eb0c0e20b44188ad914e203dc60f87be801b0a04045823b16aa20ac0d385730ada11dc243848b0a7a12cc41a8a6b0ae213ac4a3882d05c6153c0b186590cae20dc04186070c6e0034430883089670c145aa882b034e1fcc360815d10622b3c2fc812914b238ac2598ce10b2a038c1eb865b0a2e20fa140cb5509f620aa045c40b16aa20ac0d38c351062022c29688350fe602ec36f8e21106e379c1408b8d1041022e5aa882b186a20c42058c410dc61b8441a88370a6a14a434284b709d630a4416839515b22b4c0454c4196aa20ac61a8831034e15cc3f9856d08ee122c41a853d05f615c425b88e9128e1aac6a94c3583ce12dc4b64b55895e2d541a483451006207c61a8bd3098a2d7c41283cf07ce20c4567830b0b3217e435586bf106930d65aa8345103e0d244018bd3098a2d7c41283cf07ce20c456785990bf21afc790883496ab069c5e984c5104a0fa41f08b55187930b60d3881f1d120d140e3c9290662058c0e380350f1d30a627584ff105a20947a8880314b220c456c87368503306c40f81a70502047a60fc6371da5307629e8c8a850320940d3815d09de20b43618281159a239c45ec18711790a0602d8387071a208434d8d4d026e1e3c1408b7a9837069c1a28d0b1d1204741988031038e1e3a0d8c68b06e206c2608c9dd068629ec4948baa98031ccc18943d587aa3c9a5fdc37d0fcd2fe62c3831b0cf52fce2c1862d0b552fbe18b8e5697db225c2b94be397c620c44d1882d0fe613bc3714beb8b2630ec2bb863c97c7163c4d1882d09de1b8c35e86c10ce21a5c70f84bc97a713cc4d1882c979f3c4c5274bcd8d0e1a24215401f803e009c1224bbb8622374a5dcc345188900f6186830f007926b62a989ac9733194c5cc8650811720b441287bf1792022c2a4425f8ba601945a48b3b04bd023e0478e888e131bdc3844bb1811e285a5d4c6c70d920e542a44ba389c6129c2ae4ba18a5a3c82119c4a104652e7e74a8a4e9737194c32882bd173302bc3a14b7f86fa1f3c5bb479b8d161abc2fc879a96ef0df46568ce7195210aa592c6950d791e6e52781d31dc1113e106878e86170c9c6728cb306120c2c3cd844e95c719c434b86990a5d2ace25f8ae3098926861008c4291f7174457045058b0e23ea119c4030f5e08f448a40a98152080410a89110f1d02a60548825062a074c41884bf0cea19c425284a1165a397420289a1106e00ec2828df91c5e08ca4d0c82d106213141e78df5134227660d681628153074c5928b9d14de20c41e789d901522aca592cb2503a62e7441884c5079e256a592cb77156720dc6bb81d3131220c425f84c5094a0f3c5d589af038a16642cb85f90cb62acc59249a19c2e268246bc4bf16be131425288d706c92dde18a86a116ee0e7436a8eaf06c92dde5bb8d270d420c545bb8365038a2eac2624b77875a369211ec18b0ab904ae1118a7080df08f4329406d80de01b4186812a943b1b8c50e4b6d8b1217da5b5c27d0a452d96331865b06a52d7602c8d36969b06cc093412b84d204aa5a5c0511a82210a5a4c06502490da602f8368965722ec57c88b49613221457c8888912f13146ac8095017a047c48889a3022506c635885310d5e180444b80cd0efd06860d881a10149220e25283ca88af115c4414af189160292575c1b1091615ba571c4a507d20f2a570c58b045a16c256fcb7f15af16c44738ad5843a2b4e07b8a7095a3016c08f428d851a13dc3e24ac98ff637b43f34a85868a2a0e49487e513ba398453d428d851a1fa4277834503662a0c570898295070a343f484f10fd5208e62287fa851b13bc54187e5150a1ffc14681b315920dec3f38b5b070e208c2394ac9869206cc14689c50c1e1f9c17c83bb13831b6c239428d860a1fac587838d149e23d45a989c1051a3d62542ca830fca13bc0d986e30ada002429e89370fd52a0e2778a83150a1fec11d886b1522)) (q (ReplayFast.packedGroup 6 0x2a440f837d06de20d44108e1900b900563f3803d002600544108377056e20d200acb5f0fce00f402b881f1a12005423a844d036a122c2b94057807a004c1be8db5106900562508c8500ae00543c7892906862e7410c810c802b00f421488370942342414f87af002a24e421384df08e60fec12885f080af3424226403d802600f402b88370dbe20d427d882b094202743f3837706fa208440f890d0f3e1a846428af10bea073c433852e813b00f402b88370dbe20d427d882b0026071c1b88821073a021e25080871b0632143b48b810d4631741b282850f1d021e18d805d863a32143c74057807a021c02b809d103e11347448d0b00b9027602b8803010e1b0c01e8b471dae1a0420187df106225a45e38adf14b2100c4df86c30a7a22f449b88210d36027410e85c50b6217bc325867707320d9a04eccab1776007c17781c080bb200c1a289a1106237843408403038619dc198405780ae2084692805710421a440438681049a260c33a856480af021c361803d168e1a6c06d8681080608cc02e843900ad01762018681095225bc3d7823d09b9015e01e805715c2100c340878f11c60f9402e86750cf210941fc85b10dde1244756809d186d015e57084030d0210fc44d806506921e3c5d58423084a015c24840db81aa18dc361803d168e1a6c11d8395072629cc5cc4087807a131c20580870476174c2e888310c6e15dc46e80d514920e541ff8b990eca17ec304887b18b21a3c5e440d58c6e046c32f8c9b06762afc36640878d8600f45a386a7098e102c0098803010e036c06a8355926e260c29e80f711cd035636184030d0200f441080d5075a0e6c1aa886901ee2e8c47343559042369440f40db987e2b341c1874b0eca0ffc572408790061b0c01e8b47070e0e34410869b01aa036c1b388bd010d036e3368679062a207c0958cc915c9035601e8b470d361a0420180d50cee19e418a831b1a9e1ebc40f88bd01ee29c41b1821d08bd03561b28367117a11242f98354807b131c37186e1106a20dc34280db083a1a0420185d10b9a200c41886071642113c318803d126e2a2c41083870892136c2e585750cde19d433b859506ce1ebc4b480d5050224e226dc21d1bf2136c1818679067a159607b87ae89b70d8c1b286710f5e03dc06a89ed14e20a02224c68109ba353c33a86710b9637e41b2403d898e1a143038b21089e100c34080130a7a143436288e7122a112407b882b143621a429b8a55062200f2227c6c70d92194c0bb850d0e1e1e1c5d4441d8c6e3b5431b88030ba620c43038d2d072a0e4c5cc40db8dc220dc06d8637083a159438083fb0aea16ca20ec0db0dc620d43708837089e107426f80f71da203dc333866d0c6e200c6968387071a20844858367043a060c14f8899052d113e336863700260fec26d8ae5100634b41c68395072620845cc8a490bf220c46ab8975089e207c6f88bfa8e03036c37188350dc220dc2b283fb15ca200c31b86851a5a0e541c98b99149216cc36385f91062198c29e89b7105614043e481b315761c04227825e8e030d242f8cae51005159606d86e1106e107426e891509be353c33884a7105614043e4810b0aca121c2458b81014a361c69288208acb20ac28087c90366002a20ec6e1106e1b8c41a86851795036e37188350dc2004c34084030aca207c14087e706ee208418a841d0b621bbc44e8ead0be211041b58e0f01b603543d7441d88061a04371841d1069159637186e108061a0441b88350d0a1c0420ec5750cea160c26e88310aca181c64f841c8e031bbc48e8ad6811f122c03184248027023c40f801311d11466117829680271c0441a808f103e004c4158b170fce14043e484ff104a1464006c00d10051c06047881f060a004c41584ff09f6209437188e9064e14643f989688a33023c40f8013105603bc07587e71ea21f22214c54f128a109c3da408f802620ac27f84fb104a140427587c9105a0d140d9808f106e1b842a784270f6a10a41e187010db1023e28c88350d86004c41584eb105a14043e484ff104a23bc2fc86071062259431b87bf011e375c60e880292cb2ec43ef48ef8a32271441a4519802620ac2808518832306441ca88ee925b0c341c6869106a62f0449b46898ce61af2314c501105518065be8b3e8a331f24009882b16260d141988bef00b62d34009882b0f9218042fc8d0b1d1239744d0883103a616541a2833117de00741818da5104214646cf88368a330e344c1817116ca033c28c4601868a0cc433c86730cda36944108b13125a1aec41b86e30d220e34277811b105a100c5c684e28027004c384455b8dc62c321f4c4a50942044a0e3c81f015212bc1f483348027071c009844d8a0e1f22119c9570465004e0098a911069004e226881f038e1f2400988370d0a1abc30385fd0c1a20c44c489651536046c5e4880307260e542868223009a1ba20e3c44d103e0d1419880a98cf21a22009c01301522082009c0130dbe20d4205844d103e071c3f386e5173a20c2054c0130dbe20d4226868b0ab5004e6cf883500260e743da88210d161804226881f14fa1f9c0d480a88c03004c1cf86008027367c41a80130d0611342adc9e30c51004e226881f002619fc2508f3515e21b5c2f785550a5d004e009855b0c02356c626455b92ae26bc2624013889a367c41a840b095e) (q (ReplayFast.packedGroup 6 0x379a0b4c169001907fe0ff800c8a5f00640078017079114562c583cc8a0b088c4af804d0c0e076410b82e90c72194a26dc207001908e64c9823889ab3d7c426449197161942135c57d04d5118e0d986e10785117e2988c2488a313dc42285011346210a227cd130019113623b856e88931a841ce86d485371a14328829b0d8d07c60dd81f088872fac329443f8eca0c4a21cc3c70b510f7e1a483df169e0e7c17b83bc88530efc1e28af703120b440524425892e06dc37c4423868a06cc37183be837f1fec0df87ff0c0e1a2c21185610d5d108e34586070d5e0dd400a441d868608ec54144139ebe00320dfc1bf0ff50f7e1df83c5074222620dfc1bf04e7367c40041bf837e0a343fb838d061a24dc5d78c150a7a18c413987c5067208742e482c78a121fba14ac4a1176509ce3718814837f0e341468691061a08ec28387c5150a1fa469289830e6e24dc5ef8bdb182a3bac29f863512a20d640df894d1ce509a65268dac8397227c1ef41ab8a7e321a086c8131346204206dc2cb058d030e1b986911a0e09a422140b9852a1abc753865f03d60c9a04ec19d0355022e09080b90245016e0e5810d001a030c6cf88890116016c05d80db177a394c41e809d1e5627846d382730252214c1b683e5860e1a445f4408b8dc6022a02dc8851b3e22241f2883d00b6118c40543e58c163c241e784c3094213bc44040c38396030c54843d985da271a114c1fb0a09030e0e5822901860f9c04e40c3801a072c1ec8d9f045213bc4d181c7116a030c3058d410ba23bac7848495079e1a6c35f84c314c618ac33584a5133e31b44d58af287b3072c00680db1346367c02d80c3818613bc45a846310250e6e15f881c847b13bc3ec422983960f8426241cb821a00340e580510fe6210c45581ed0c1608a411e823b073625b451e8eeb0b32165442c80290af602641a487d701be1bac67e8731088e08ac32c873705da1bda1cdc7f3115600343058051108622c4522867d116e21e47758859073a1b54167c739078108f600687f31156204415f88ab08c60032114c7f3169622aa0e5c1cb1156182c11489cb1a82397c0e9884314f62042114c6df116221fc1148463102108a611e85d10dbe22c4371860b03da3c242ca83cf0aea198c2bd832b005213bc51e88a70dde16c421f8631043a1f5c328865314e202bc10b41cb90fe072c1ec82290ba61b7c37184ef114e1a04201843884531b7c45886370176394c371887f108613bc22882cf04520e0c64d85b3070e15d462e87fd0f4a0c6c26a43838c6e0ffc3b38765070626d432980af08f6124c1ca87d2870717fc3088c59190e10aa167c6371bae1cdc2da85b90a7e150c1c9857d17163164308865083971b7c45886e3039618c431b85cd0b061bbc133c4ef114d072e40882eb0ca602ec539410d801a04340e58267039e1fca133c8111156099c5d286e2850b0bac4b042679022014413388428503078c20582eb0c1635042ec8a751e12206431884130ca9099e0e789ff1b6a21620e5c1cb047b0f6442141cb8396073e28186e28397072c1a485090fad072e04c88590fe63bac45540cf8d220db4182898306a609a43658bdf064e033c28a81eb0de1071e2778844821b140c54840db81761afc5de8e531e5602746d389e10b4204f419a831716c5030e40e82bf1191016e608805a817f13bc409409d9e562ef44e984c3116600641e5408b8fe61b0477e86bc810f1a6c05d885e80c31a44126405b8986298c2528b2d0669015e2408658807b3bac00640138d460c6c76f400d801a20940458709001b015c415803d106a0034416801309ee1f245aa8c690fce34241be881e807b00f44158057801a2bba01ec00d15b220b200ac23b068639ac53d400d802600f400a882b00ae20d427d85010f92016c04e883700c21a04201889b0f5e13742a580bf01860df43f3808706920032061cb81106a20ac27d80db10421a8c28087c90366207c1408345062a24e41338475018615ca06dc01306ee0dc414087e6817f00f400a882b09f614043e481b30153121c2b9409d802a20ac27d85010f9206cc01e854f08521a7434f856f090e2e02030c68509f614043e481b3179615b202dc0151056015c41a84fb0a021f240d9803d002619e433884a700b61f9c1408d350ada15cc4108551090e122c0528d871701016e28087c9162e342440f4057802a20ac57d80570fce004c030882106de207c6858e891cba0d1401e805b078a0ef45a781af0f6a0b6c16f8837187e1a04201809d0b95016e02b87e700260184410836f103e342c7448e5d04760d14186805b007a11644fb8681080602742f585cb017e0b4c5bd8126813b19bc35e4061807a36d202ecc5f14be002202dc03d0d7a31ec1c68a4480af00f43f980571db21b0202bc01510562bec01e8057034e283408f806100b630f202bc1a7007a005402e881f00ae1fcc41880f7010e0d244018a0d170221a41c383c10d760b8c1c385e90bce3a3c79a8681080620dc2e5838d059e20840e58b36810f069c6a1405d8c521f241a281a71a86306a02bc6710cce1a0c34d8a4510420e3454c881f146618a43e44015807a005435e86970d321da45c04015802600540e383211a6620840438013002a071c1908d33104220d41c3839d106e1a1400a81c71a5a2b3a00ac4a100261f9c00a86770cda) (ReplayFast.packedGroup 6 0x4142db84d10cc901a608a830d067a03dc11d838b0dc21c0c0d98573098a047c20d80bd006601a2122c115070e3084458824509a720043b1884f071723d452781e503ae1da2122c68b06ee278c7af87cf119200345bb8245109d0136209830d04460cf46108001009a1f8c45880fd11761414464864716210136111830d067a27dc1c5838707121a2c31882230c663d7c006804d0fae134c1bb82d70f9e278c37487dd1df607243e8404d9ebe003402684d306ee0b5c3e786e888270c344fb838704460cf461080010c62243c2098f5f001a28ec269c6e10db2153c2a98829128e11a63e280fd0fed104e18689f7070e0004318808b08d206cc37082530825126624c849b0e3e125a234c1b30dc21b642a9843f0d4e00344ff84d4887f20a41e0408b921e0c344fb838704463084400876305f6213a000ccd309a6022c000856708d210fc111833d01ee230a000cc8b0001134e21f8469068a022c0d9822319aa0e1c1e182e3048e011409280f7121511a6234843f011606cc1fe800109a6103c42744d39dae0002234c3fd011600043708ed7109d118e182873903ae0c9a1fec43f0116000426381150446234c0068ae71dae2464645857f0a9e1ce423883fd08231b8c46743fd83660ff4467840f8a9e15b21feca451a7a23244a2867f10e2153c3da839f07521b4c2b780b7067e27441584253868a21c2000c22304a600041234253811610fc08a8223000216e40508657081e24ec7288e80800310fc04581b300022b9c17580d105c633541c3822307820eec37186e1068a233c4268ae50256134c6eb40d1917222d406882418176007e37186ba8003088c2dc800108223354111890b02e602842dc843f022a022c12982e908d21bf4249876704820b8c0d9838700a60ffc00f84d312da375c1e083bb0dc20d1442742538142194c32b860d081e1214728893a81430bbc0504245868a2c0a000c43f011606cc111811519aa242c0b989190afe198c1c38ae70d4e091412382e305d60bbc38782e9001a0c4c38e872d07fa041400080c903ea23a40168aed06fa229c12987f687fb088c2dc824705d23354485817305de0c4c175800d05c609140e989190cb615d41c38ae7011610fc1fe810109a635e436384eb10061f9c3e484631111200e42488c908c70d1423147e78fce1d7c42147e787ce01c42d58edd0f7e39f239cc305064e23a40f287388fbf01a401989531a451f2642283fd10791c0e0288842811713ec111891915ce16e4485865b07f603dc3e48c8b0a7a1b1c04588ab13162322045c4fb0446242c07b87c9087e08ec381808b0ebd1c0e48c865b0f92322c29e86c70446242c2778663087e045428185b907fe1d9c38f8105019233540b980f707f615d427d87df0e06210a3efc92b0cfe191c44447d39e5200323e4c223121613bc48c8663087e045428185b907fe1d9c38f81050192031c66a81730aea2b9c27d88b5114e22041f387bf108a1c0e4b681d30e051efe1a28a6517ae1302045c4a108ca23441a2808a8f3f22e44438647115d1e3e45589a311691c0e11d8703057a0bbc249876707fe102c23f85d7114a1942381ca810cae0ffc24187670e0624ea3c3c3450ebe342c4ac8e3316c51d8e7448a6103a62f9a266c4a10cfe24ac4688406887f133421f822301fa242a21fc4cd0a12088c0268dc7123216e4485857f0ec60ffc07d82e9087d1d8e73880210ec51dee00f87699776277a3a3c48509261dea39ccbbb18c11cc618b8d88899b2b9c3ee84cd0a06235472086470fa11336111890b0b7213343ec8ed71916153c3f14701842a1ea211ec23d049a1afc39887dd0c323b8a11ec24d007a367c39887e30fba08f425387010f9a0c546f18975151a15d44d487c68e0300f411e87e308821a441c687010236160c2e6840311391cc66cf87e30e621c02126c6670499133e37084ce8e63102c39886c3007a08f41198e408e63378401e870989de0bc62bb8637149223740d583ff07061d9c3b2874710f61944329848305e11c06565803c8de300f43788acb007a1b0c11e84a1071a1a4454c82330f9630fc34ac6950f8d1bc6720803c8d2b0d0c4948e5514f5093605d87dd049a003434d87cd0d2a1f8c1c68b79088a00f43058bdb17be390c64682ed0e25093634d87cd0d2a1f8c1c68b790d0619c401e8625049a1f1c17c823d0de21f14504820315321f2a378c6950f8e1f8c145869b0f9a0c343398701192e1bc2380c30d14961bc64de87ca849b1bc412687d08de300f411e86950fc61a6c3e686830cde1b361c68c3f08061b1661086c9043a27ca126c0bb0d2a1f8c34d87cd0d0619bc3628c3f04991b16205823b0bb11a3e37f805308da376c53a44cf899e094232fc4eb0fb100f63718c0f0dc600f415b87d6807b1b8c3f987dd09d61f6401e86bd1b6a1b0433786670f9a17e46108c15143e272c10e86310fa2100c2e54655861a199201ec6e3007a074c3448334807b00f43e546399392302a244c4890ae500f601e86c08c530bb402b403d8fe61af46da87dd16f21f34312803c8c2317e430785ab0423084400645ff842a173450045f5924200322f8cbc91536143429d45ef97c200322f5c9fb0cf5172636f8db48b670a2c257805b038e0de427787f6840f174c1038f488b171dac46085f918a600b22bec4e9168235243cc4565835a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a463387e4851f1b7c6928800812302443f28db50dbe13444004091938e3cec3f489c70176163c14786df0dc6200431b81ab09fe0a343f787f70ba61e8c7438c9d0bf228f44da8383090611ec64d8091072a2d5a3d1c30503a607ec1068a150f3a1f14084834900ca048a147c305138e12bc2dc805d0f8a1e8c233828f1429271e3ab89c70fca06fc3f287eb00ba273628087c48f4718c431b88010f4613ac3fb49c789a209ca4dbc0011db6272a4d6cced19c126a61bd894b161d26064c084c090570d0c415439190a60e443f747d383fe1f4a4d2c94d0cee2102418c31910811a1e2ed86050d0e2a1c3b5886511620c5419a8e3f052608046b4883093430cb447a81df105f11e44324261905e35f45e64239847209824cfc1d30569264e2ef8ea893230d1443a898b998e0cc2483ce8904221e640e989070f560f2c1e384c117421e923b6c76d0b55241e21e88df0866241c1e483cd068a36945ba8069066219cc336898b043a172c3188c15134a24d24c5cc211b3e24d2483cbd11cba241a4c3c769125224ec3cc498594c625bc261420f841e340a4c0c20f03fa220a498c671126224bc441496f8ed225bc19a49758fde3a7c3e2496f841e220a485c697121525ae41b85a48acf07f45d5400d8ace003221fc43f0019094e129800c8fcf1f9c00647df8fbe0032103c2070019162e2c5800c8afb15f4006496996ba0032145ce7d0019016e145805a92cb0a2c5f949619aaa003223cc4790019257e1458d32927b24f4006495193d6003249ac93500192536691800c88b30a2c22c48c1918200321c8c3910019252e661800c92772f54006487590ea0032498ce75001924be651800c829f053c00648f391e60032206c28b0819146e28d800c924324c400645a78b4e003248ecb23001924664c0800c918b2314006490b9ac200323a7c74f001923be635800c91cf0a2c7b148c397e2003245ecbbf001922ce76e800c912b2254006447d88fa00322c6c58d00192296711800c913f392c006489d9ac60032448c9850019222e5d6800c90fb391c00648799c9a0032438c87d0019219e4a5800c89d313a400648579bda0032420ca2f001920de448800c906b2af4006483185162d42416c28b12dd20ae64b800c90532c04006482590e20032410cc570019207e420800c90332d6c006481590520032401cb8300191f265ac800c805b00b4006476f952a00322f1c28b0bc51da64c3800c8ec725ac006407780ee003213cc27900190a86150800c84eb09d400642a7854e0032151c2a300190a7614e800c85eb0bd400640858516021213fc27f001918b6145862c854b0a94006461d8c3a003230dc61b001918ae145862a80f701ec006427b84f6003217cc2f900190866145821881070a2c041430185160c02159c2b300190abe157800c85630ac4006407f80fe003203cc0790019188e311800c8c4b189400642ad855a003215ac2b500191886310800c840b081400641f783ee00320fec1fd0019083e107800c8427084c00642038406003217ec2fd00191d6e1be888a8e7326440064287870e0a1c239472f970e12fa2c6c58d16651c7e5d3800d0e330dec22b470f935a226205cc37b060a0c9c65f832903b6037c51088570171033e1c680ce8dfb1154346cba7001918ce23983ba8b7334f4006409f8692027c0cf8b3c84ef09dc00645758dbe0f7a2b3c3490e6e29c41c380f708fa2d6c0d7896b00b2048a008c349060a163c35c800d0ace1414008821d1de60ef22b3c1d3040a07dc4ad8883125d004636f83490b1e141410e87ad14e22cac58482ad01ee12847a485f90c4a322400884bc8a0b096412d80650ba90b2616482cb0e6d13560bb8ec485570aac00644d38d02226c20180650ba223ec4e6897089a318dc00044cd8d1a1dba1c5cb610226025423a41b788a21f2a045c3450eb6342c4ac87bf07e60f1a034c0690826022c0db811504460c3419e80f709f6140c2778d9f099a1ffc3fa87ef0fee0e2c33f84a112561fa41a28a6d0245133608a8223061a27dc1c3876309a21334457838b1085133633f811504460c3419e80f7094213346658577118e0e2c42444d1908a0e2c45c41b780d213ec0348413036e13446cf808a89a329fc42688af068a10fc0068a3503a6078c57a88c6887f0d145ea89871a161eaa0dbc0690826045411184d08117104c08a822300d230840458801036e10fc268c36f09de118a21fc223184222c457f884e836f13ec034408b8446308404588cf061a27dc2098069070e1d8c42784fb11a600340d3814b022a22c44888b411b421e4c46481b70ef62962045c30d13ee104c08a822300d20e1c610808b14fe134a209c22300d230840de80690826088c186850311aa39043e8867f0942332c2bb88d10fb9104e2838068848b141c3f041bd8a0e1f8a034c30d13ee0e1c111833d18420004318804d00d206f437086d90a9e367c76087e083eb10fc0064069809a088c18689f718420004318806913fe00341c381b3037a1b8436c8553087d06f678188ce80d3013418689f7070e088c6108069119e108c427406984460c3419e80f7009a01a205ec4eb108901a60d986e111862c94426404d861a088c19e89f700021a2c209804d022a0914034837705ae278c3578ca91ebe1f3c3268b7709f2125c12180210e321cbc0fa8005037a) (ReplayFast.packedGroup 6 0x1c2c3f986bf0dbe17e430f880116e62f7c5ed850b04d60244175871284d718dc13584908123076c3ff87f30dbe200419280910fd50c960ed87ff00421fd405d85c90e16200414687f70c8e1aaa00fc29b03b61ffc01087f5064a17cc00f87ef07ce23f455887e503a60bac1c18242803f076c3ff80bb0c32007a192c1db0ffe02ec30c8325003e1fba192c58503b61ffc05d86190bee18c401087f511fa214400087e4803f140c00f429b83b61ffc0f9c0bb0bdd07ae654879b149e2d4c53583e703a6183429d85d70a16227c4f041db864a32a40ed83d3004207ac26d82f903e61fac345830d0d621abc229853b0bf2144450982ac83e7076c17c84db064a32a40f983d300420a6c2fc860d055a09dc4e4848510021a142f844858dc22b120f5c1db03e60f4c3f284d1009a20043f586e103d60a6a192c1db03e61a9c19287eb0ac225441a180690fc90c960ed81f307a60a6c2fc86a9064a07ac26d82f91e76317c156827713922b143a7880107bb0e1c69641eb8bf21f94111800109a218c432688010892090c33481d303d6175c2d24325853617e40f981db07a61b844008d2d17920e1c29e80210fea134414687e50fee136c17c84a1055a09dc4e488191d22101c5578915053e21da14dc1f303b60f4c14d86e110021a1469686371792194c0bb82bd09a22e6214dc1f307a60c94400863705350c960ed83d30d420e744a287f714f207ae01087f507ce121426041db83e60f4c01087f50c1e2a1c3f581db06f61fa418a8f3b1a121f9417586530c6e200437084bb0d420e744a2897507ce29ba0edc60f150e1fac1e980210fea1abc4e2868310021b8425d839d128a19ac3fb88d114f104c65278a6b1126362c0f581db0a7604c437c41f3864a20042c180210fea18440f9875718e20f723abc0210fea0c5c18c875683e70c9440087e903e63d6c30880210fea1de433c84a3094a121449789628ef30c94400858308c600843fa8bf90cf60c743ce828d07e61d4664887f68c2300843fa86110fd238fc0f946118ce600843fa8989146234243f787e50f8a25fc420432588c60f4c37e87eb03e61fa43088375042228a41e984630dfa07cc3f480210fea1fac30883751062160c3a886230c362dcc25183250cf61d5e6c7879c8ea300843fa8831134a1da43ce461187a600843fa84630dfa07cc3f489890fd61a2c2c186b10d5e17e422989a30f0e1014234830d1952184419e853b07da0874285895516e507ce0f987ea8dfb1b8425d86a1116e0a420f9c0210fea293c0e987bb13461fbc27987f68197009c5a9868b000a032c0f989930e5a1dfa366cb0504f60c6c74c863b05fa0ab2355c5030fdd121601087f50cea128c25287d30f3a2534311861b16e50f4e01087f50a0613bc3f786470fed0e0e10e822308c6160c2e685c2864b0c5c4cb428f87ce25f43df4207894a2f5a0d7c8830981053e1a38a648287128c498414189261e2a03cc31d06ca0d9c13b81430282029440f814f00f20ad2057c2f9040d00861478325015e1fac27d87ff0d0a309c146830d071a286c2948021164102be1c181af051e0c943f487ff069a2b243428c270c0e32f468d86ad070214a43a687790a4a30ec31a8bc507a619440578484864b20041c181af0fd213ec4e682538dc206cc1294021851e1ffc1c181af0fd200842fc86070ff60844419832485230e7435086e113921b5c1488ac489770e7437088e6870714040d787e90f8a12ec4008345004219f414787ff1ebe1fac30781af0fd20e741c188e70ff6366437044bb851e1ffc7af87eb0c1e06bc3f486850ed60d141c181b30ff6126c3f784bb164e049c3f2851f808a2e5225dc1af0fd20d14258c1d313c9126e6cb8a1e88cf174403288fb113625c20d7c28f0ffe13ec0d785010f8a06cc38f41af939a0a3c3ff87e5154613ec0d78801036600b414688150fee115e2a8810b0ada0ed409041af939a0a3c3ff849b0fca0d240d781b30dc21a344d48456835f126c3f28305051e1ffc010852d0dfa29ac22a81af169e1fac17c87b50c8a119a24dc0210cfa0a3c3ff8aa305f61fac1ce86a109f606cc370802d0dae0a462a98814846f3a14731823719520a44215446784ee1f0a231c67d0d0220041eec28d0fed0a3e14787571b690c9627f87ee851f1fac27d86e30fe606fc3f287fb1b3e200434887450cde199c73c80dd0c4a078c5c787ef051a1b343fb4091851a1fdc34086910fca06fc2c1851e804300843f4832501220d0c1474091939a0f7404887ff064a1a143b581b31b390f7601087e901221ffc307860710450e0e4ac8d0b1c761e72192c80109f600843f48325068a2732192c9cd0dc202443ff81b3104a183c54387eb073a0efa010c0910ffe1c6401080910ffe1a344e684fb03650b963618b4680430084147c4d10fc9008614787e501221ffc1c18001044604ac56682c902e61d4c1cb87510eba1c6c4e6811509360b946588efb048e090c0108cd9064a1aac30683dd09750e0e1478e8519021f941828383064e35e43a843838002088c0958acd0592118c0818396851f02443ff8321095e1584345830708ce2d0c0d9828f11ea03c4527868b16a61a3425881d70fc90a3e190856108ae1ffa048c0910fd60a3c04887eb07061fa46928801138e16e41b689fd0fca12bc18383df08cd0e0e04887eb138e)) (q (ReplayFast.packedGroup 6 0x8dc4584099802220742578049109e11c44748305064e075c0f281d315822324554811516fe277c3bd80c7043a3994262895718d21e4c2c689e080230aec45d809911920a4c1a480110092213c4678471060a0c9c0e9825f09e6222215dc2bb134622c215dc29300220aec46740998092213c14988cf08e2026444489b1152d02660328049109e0a4c46781ef003e11c41c781ed01310aee024871f109d0a5e1f3897d1e19004600881b285270044781427397ea1fca0f5c68108cd004600881eb1191094e1dd8241870e11cc065c05f1b7102660d383490092213c4d3847c8023094c2578099119e012442780cb002206c61bc80f380b6007a008c3490b1e004400f8911034e11f423c8a2502ba2c9c0c28df513a60522008c3830092213c04c88cf05f2102c07984ef002103ce03282f90692174414b822f0d25032e024884f060a23fc1a48049109e0c1417c832703a60e0c032812315aa096204cc049109e02640f7801f0692069c593888903622194639847881330124427830508e20ca41938027197e1a9c11d8115168e0d2465482410a6614c400f859d01321c544328f5f019614b407942418092213c23886b514d6183c4a5886483d713ec2778503116222ec44482c109a50756024884f08e207bc1c7801f10ba07b441741cf8dd61a3a035c01f0092213c23889a104763a0c07580e911622a8c37d8ca908f2232443283070d162d4c5278b9f14d618340eb877f08561be40f5850f00d50136310824080930f4c3f182bb111a20741e981cf009221940348989165d012653b888d103a0f4c3f18273119e01240e78211040208541bf860f05d61e4c17980c70f0101260e7839b04e6233c00f8049039e06b4398804d1ebe219418a8293151e1e4a026c1cf0e62223440e8273119e0124108847917ee210443287930cee01342ff8b2e80930f4c3f183fb04e6233c446881d039e183c78a8f5f05d62da40248e37003e219423d8a770d0e080410a84970f2607546cd43fb911a20740e788570ed221044328677063201a43c985ff070509ce13983d3839e0e6e1a28d0b1c7909ce3f182730a0e1b8a139c7f3039f09cc444839b039e303a1cdc39b04e6222427f88b087370f4c46784af04e623241cd83fb1b522a5c0e9898514ee37d44ec8d0e87f72324257839b079e26121e9c2730707140c4444273870623241cd8272870713ec46482730706007c1e988cf0d6e1c2a1e9c88d103a078c30a837f0a6e1aca1c1c8c904e60e0c1cdc88d07350e0e446881d04e60e0c4678615176a196c0f1876b1476223440e83450a3e2d321c1c05b0d6e1d12139c3830fc609cc15dc501116109ce13983830fc6141c548427384e60aec1c1c34512690aee51d88b0855306b400f42738ed2083c4678793063209ae19a898503a60aa2129c4fb116108ce3f088b91d42218a0dfc323100e0d0c41c41818646079c3ba409186920d14402402186ee25ea00fc021003e1fec0df87e90466200413587ff0c0e0aec3f282730dc215a4129895103021fac209838307a602441d5840f08d10f4e37086d90c62191431c865287070aec3f281bf0fd208cc4008273003e1fec010856904a61f142a784f70fed06063708315121a0e740c082770aa627240fa42bb837e10743f44273837e1fa400f87fb004215a44a883450a0e1f12135c2730467008411987f4837f00843fa81bf04d50a361da8878844b181c4d641bf837e1fac2e48224837f06fc3f2801f0ff62b04190856104e606fc3f2801f0ff621ac4db80210fea0a34348838d159e1fda112c1bf003e1fec435802115421fd20dfc01f0ff606fc3f582250f8a0d2415d87ff18e60be44a582c7103206cc5a78b4704ee1a844ae8363106a19b418e89390f3a1b7402c820505ba0962163c38708e60ec443480f71ae50aee11287c500421fd42ba826b900208ce14689a30fed089600f87fb044a0c1401f4225803e06fc3f580210fea08cc1c3839d044a20041468305050e1fdc23184a115321a0c342870b0ffd08ce11982bb058d0896119801f037e1fac11d87fb00421fd41c3839d08e62004053828d032213347218305050e1cdc43487f701ee03e425087af0fde11fc13586090dd2089442a4233803e06fc3f583210ff600843fa8d651a820dec3ff85c90d361c2c11985b2858f007c0df87eb00421fd417c836310ee09dc13f827b058e19cc18e879d0a0e1c2c14887c910020a343a842c7803e06fc3f5836304fe00843fa83670d4a2dcc50382c68577007c0df87eb0ff600843fa82bb0ce619e418e831b06be1e741c1870b0ffe31cc17c8205055600dc2604383803e06fc3f583210ff600843fa83831a8231cc6b287ff0b661724119c2330d550e0e00f81bf0fd60c6c18e879d06be00843fa82f9040a0aac01b8a628577007c0df87eb0ff60aec33384631a820d9413b8507003e06fc3f582f90ff615dc46e823b0e1627243ff84850c0e20046968637064b0e545cc42bb822a0a7c00f81bf0fd61fec28382bb18e61ffc15ec6e31b690aee00f81bf0fd61fec01087f505f20aec400828d0fee1284270892b0a3a24e41fd881f14922a443d784c50ffe0f3c6fa845d133e36a215dc6e113f21bf214dc2c90ca60aec15e873684d728f43a1865883b70dc4183859081230e1c1ce8c050fd5007e19287eb03b61ffc00f829b0176) (ReplayFast.packedGroup 6 0x576455865908ee13ec00881ad0dc615bc29e8937010e1af202dc011154621243078f5f138a217c1bf801f0026016c27887dc80b714044554013895e016c4638aa3109211f442f8a7703a60edc24288c7035a2974424847d1346057442f8137027604fc5b4855f00261132242c4af00b50ede25783b700b6231a1dbc6a714ba212423e83b710bd11f67af88c6876f36941d6c34502c7141c3ee4013862a369453b83b7075a058c01a8799038a004c1b280190ce225e223cc58b003d11c625f8c6912dd11be0b1801e88d7057400f44698b0e08044b94467868a17d2231c61b1299113e6fc85f687fb13bc45c43ef8ace2602120c66b0cea1a44362402f907a0fac3e8802f10160d247ad840f10a60fbc1be801f034e090423e43ef9eb6103c4298305153623a41938591096e074c442844f10fd00be551830507d61f4434283fd10fe00bc1c389f710d22a2c56784cb110100be2078853060a118c193837d003e069c274802f151e1e3448e8d8307de2632231c1d303ce2214227837d003e069c2748871151e11943c6444f938a12fc2fc84a51cca1b345b1440f860a0dc45e788f487fb0fac3e88ae909f6007c0d9807d05f6214a1f5cb0b022a268c48b439b84ee27243a7435b87d6113a087c6a1128a251c62e83bf021e1c3c1a54351868a0efa139c35106a609bc097827285c3152c2b642d38a0223b2073c0e701ca210a148cb3f14290a0e1b68c0882fb05f44d18110848f26ac5528681080906860d08b3c82b706cc561407580ea04ec367407582b613c43d3871900e9056e03a81a7069a01f44c887a680eb0f1c26287a4805f0c7418d802f00ea056c18a87a70cf212fc3d281a70e3201f20adc2bd0f55042e551829080eb13ec03a407d918200b203ac31b005e0c741e386790b5d00be20782bd005d01561a482f7077500be63481a700aa00bc33c8d751add00c620888ae805f069c02a843705a600bc7368d81091e002a017c0750bf2069c1cd805500fa00440178031006f0dec4e2403180ea17b42fc802f006e00c418a81a70736015403e80110606210c048835b076a3604175880f19d60b84294821d0672091c329839519b237ca03ac031034e19cc33b85f706be0572017c1a7115e0ff41af828302b600bc03a811f014a042c229c4eb11710ff601b81a706b60c544268031073611ac6c080a507fa0eec1718899196e044a1fec349076a206c17082eb03be2862169c037034e0e6c02a807d168d00de0188315034e0e6c02a807d002219cc33b835b077e0f041a482e305a6058c0ae8035006e0d7c2fb85f9192a16a41fe8685138a1db41bd884287fb206c26886590b9a11fc44343d38822210a169c1a700aa15b2018c31b0736178c0d38d8106b6203c01886310c820b4c0008091077500c60d3839b00aa179c1e988af0636178c01888c703da2e3c6a0888709d622e42018d4e806318c418e831b0ce619dc229820d175600c440d85a3023e0ff408b85bd1a9d114e33b85a50b560fac01984eb024e22e41a48d4f0bae16f21e9c303073624042f3831b0736178c31881a70cee36040b1880f006a00dc32082d30b560ff41dd8349102d01f618d86730cda0f4c36e85e30c86360440740558736069c18a866d060619dc1fd840f00aa36040ae8163026e04fc03e802f0abe0294007811f01ee136415e801108c61a143078453100a0dec35744538c1e0bac48f845288c7213440d812b08a7190459a85ca883b038c4b6435b86b611ca089c84d1932206a02ac40f034e0c7433683d30a9e154c3708113128e112416980550149103e27d81a707f60e6c18a867900b6103c402884d108632143d9883c881f0e6c02d81a707f6103c33c88af190a104e2818886881f140c207841195462042207c67906063214232890111090fee1a48059024d0f4e3ea835b86b634fa1cdc07b14490e3e10288a482670c342a487830e4213e409985e1185d0e0e307876a85e7141c3e342cd9ebe201a15dc80b09e6268c409429387ce01c43e94273885e1cfa0eac5df170906f60d3801e8373199c33684750c7604dc16680a4822f2d841b5836303123152079c2f90789028606d8177173101ae44184be809318346bd401180220284781401180221f8c02480a103aa233a026c1b11ac9012646480a100221f8c024884f060a0134075832908e209cc467404d91920284079806b009a233a035c049109e11c446480f3116200443f18305064e23a4741802701ca268c45d80fd14e206e403586e681e722c40088049109e0c1407988cf08de2a8c40e832703a63a4459740f38092213c0d880110fc623a407280f2814300440de409983ae087c4b6811714e1004614988b109f6004404c84108023026446780a112160042110c62501b900460508099119e0a4c45886b710ce232436085f90c4a35742858011103a012442781e7052622c44b680f101c62f1c0ec897719c1028604c88cf05e623243f982bb0132233c14988b10d6e01244278379003e0bcc4648e530022207417581a706da21940ef811517ea25b407880e30486379c10f82230442357412488eb0dd6176c3cb86ff0c7a0284540805285e701244278011103a077c14988b10c16294c14d8bc714d10aee024884f00222aa440e42938132233c6078bf5134613bc45d425f929a06ba04cc049109e004440e84710132))) (q (q (ReplayFast.packedGroup 6 0x1acc1a289868d671adc3ee83451ebe1aca36acb6108d50d860d9836116990cfe247854f06ca155419f84ce8da70c541d146d180fe11ba35bc5011156268c35b46cf8d0a124c6f9878b17511b3603d87988d8b18dc425447588ea04dc05246c38b920eea35bc4f711691ace6d2885e8d5706a405246a9843e17f430682728d430ef41df82f513911a7e0da8c768c97123c1d286488747123c1d1864a8c9304dc1b3425f80ee029212bc84307ce02ac03887e703fe0a2c12f42558a9606cc02f85c90786226417b825704aa15342a789d10c92355c25b85548d3b140c41e46938a9a2262347c10b0aa91a1e18e831b0f4d1a0e267851f096e113c2e5467f8b06133c51b862d0a3e12dc2e08557080919f62a983c309c20c02339c07b08dd192e13b83648c8b206c44388c70c9619cc32685d30c8919ce2c1881b110e174c2d888b909ee1f82325c8c71036221c33988b9045a08bc10e864b043a1f8407e867c8ce7231c2c1822d0ce608743d780f70cfb0cf4538830d109a3cec431467389521ff41e5464d80ca0d245a646458b061912325c0650c9621341a48b4f156a29c2325c08d08521eaa322c5b107f9146628c8b4e8c730bdc5a78b270825049e1a48127037a18e440c83bb1dd62264431863b826e11aa31cc305069217fe1c38b06824f049c443830506921dd435c886305f2252c28185fe824f0c141a48065169a049c0de87750d72218c172894a8c03231c3008d05060a07b417c81d3110e0ca431c88af0c761f840728f1310c62d7c32182ab04fe0584262813f135d190e03b807b08e620d43d5831d027611d231fc2a916be11bc2358c6906d601ec09d87aa8c77221c11d8f49069201942e88709169918e658d80ef0fc218460de8f4e8c0313fc20588af0c020fac3f04601918e0d2418288e911fe0c9c17c8f1310c6252c4d188b909de17fe0d982c7077517de15485f38be6131228ac95711290ae62508c850ac21fe41f4868113f6145415c45f39bea11ba2f8c13b08d5155e08584910aad0f36085849112290066007852f0032005c1e685ca8bdf2c2c27f87d08bdb133c2a945e38002292a2f0c0011035177e02f85c987420e7c05245b3897612dc5c445af955625b22b0c5710ac21fe22cec69b04d209322c8c349037a0f121acc69106b22f94365458d8c0e180452b458b8922042c48d458780ee007a2bfc53d01ee23322bec07708dd0a7600f829d06c50dae13d8449027e0daa2bac13706c5159e44a8882831715c43fc818b0acb255c2ae44e389c615860c5855c895b18c42a9419d8c62153a0afc13b1139052e33d84ad06cd03162c4851f0aae172c085840480c7018c2458077018903062b680c1033a029205bc0b708dd02160a580848103052c04041478296051a0a2c14b0289007e0af801e82c3058400f419d833a007a0ccc199003d066e0cd801e80ef01dc00f407b80f6007a0d4c1a9003d06960d2801e80ff01fc00f413f827e007a09cc139003d04de09b801e826b04d400f415982b2007a09ec13d003d04ee09d801e874f1b0c1d3455d8d8615722afc6c30c951566361855e80231b7400845578da600422aac6d70021154e36a80108a9f1b64008454d8aa600422a5c6e10021147e31f80108a23155c00843a3874600421d2c3a500210e861d08010873f0e7c008450f8aaa0042274c559002113863228010873b0e7400844d98da20042269c6df0021133e33e801089771a7c00844b78d3a0042248c67f0021123e3508010850308ec140448598d2235a23ec1ff0d9911e60ff896a88c71a14364416d872a05b2225c6a511e10626351818888930c6c49744298b0617fa20ac58508c5050e18a814287d31a0444d43df841a385205bc0b708290a5e0558296813b027400f43b78a9a004214cc01f117a1f32136c0ed01c22152104c6e318f907e622e862c83c315fc2da41b9980208aa0d6c18b0249062613f8b6c82bb111c22585988217153c00840758fe2042a004c3490012133c008815d00ea34c400a415d927e0d2446389dd0846287449488990f32062458c4075801200541bf8375003e217c74481f9041201d2004c93f1092057400488c706f60dc41be885f003e15942be4009927e0d243718009078a069e42f836d05f1057649f8349021e01f436188c70dc60024214826c80fb2124087834900fa007c68a893f138a183c136899b103101f60878849034e2714307881900fa103c163885e821f0d2400883df0dc2043c0d38b2702b9043e1ef86e10aea231c00f810f14fe217a087c3df0dc2043c0aec5031109043e00f83df0dc221242ba88c709f622ac032830506922c9c36d812319de0ee45a783e9064e3c5413b8c8503a61d8a085c9dd12521e6203ec34901e501b602d82bd118d016e17d885f00da13ec085805b00fa2c5c00f407d835a01f2085c6e10d4219f445b810a80db13ec03640c38d0a345423c406d800218c417d885f060a01b4268801080db0c8437086a1073a11244a288b515d213cc00f8885035a043c3bb8947091606e2009c6e30d7a1b043418a4500da1a9c00f80130c4a18745c486990186212446186bd117a217c49684a30eb1030e1828329064e3c4c45e885e80271b0c00f85f905d6004c0ae406d8dc61c2c52286970d32021c5c4838d088a03742fc862505d61b2431a838d061a01b406181e10531) (ReplayFast.packedGroup 6 0x1f5c55383c105c627bc0f186151e4214a437a82490c06295402943b98a960ebe66f8704874b002430a839d074a2a1c3e643a580120e7463986150a9606341c7ca8710710d862a58009071e206c01e81b3074a0ebc1b040a98ada042c1db88b909e6221c0548b6e8763133c25b851f0aa50ebe01e8253109a0e740c043a5903606cc2a58027115e0e941e088150a9a153c3188001099e147c2aa84bb0ade2dbc22d846e874b152c2e483a515d60ea627f8886874b042c229438f80120d741c7816304a638b43e642538a9606cc1a28252871f0d74004838f06ba00241a8c54b0c0e15041d2839d0d420d2c0d98350874b060441c438f83de20121b5c48b0e090d76154854b06ba0d861e088150a9a15b21aec2a906af15f42e443518782067617188150ca615340ce4347899e172433e417d8216162c0be856c82c7152c1ce83150da627241e08163067d020e1ce8350807315cc63484c50916121c19a803901050c6e2ec84051bea130c531867503860cd20c6c34506c1009e15484710a96009c1a5874f031a0f12013c2a90a9617cc262857308d6106c01342fb908a0d1c49d89291a510bd632583a301490b7e36a811e858b06f42f942c383a6272a15bc5371dd9004e0858491091e155c0098554855f0edc2aa4275940a0aba056c0b30559022630e8bd080a71bfc3ca8053011202b44cc425f8a0208d201ec03d0fc1075616180a483772fd435e40c5899e12dc062416f891e01d2088c48f00ea04ec3d3407d8c960e8c02dc25f08dd009e2b6811f02162d82009c2df074a0292004c0270012231c009884900b628ac3ee405b8026212402d8009118e009c1be807c81d3183c3ad405b902e0024463801310922dfc013c05b0026212400488c71eb6009a02dc01310920024463802700b61f7405c8027022203a2098ca870c2e181409841118552152c00488c7004e3d7c42f839d08d60f0409b889881d3004c4248009118e2a8c40b40cb8552152c1ce83be80b7016c01340c1870e032c2e4405b8026212400488c706f62a8c03e8816804f0304013805b00120b92060c0270026212400488c70182103c42f40c1818206a40cd80a5102a06f4009847304ee0ef41b1813b02b20d2c1c7876f0f31030600488c7004e1a1400988490182217c183837102221f74193832901be03a416289c508d604a40ea835682230024463801310920dc4183805b04ea0ca2060c2a10782030440a827b0ae9009e08882b700b6004c4248009118e009c0de83b1077206a40cd87dd014a0b0c42f83070d160dc447a8a4f08be32fc7418ca901d2215424b81bb0e4a05ba161c48f106a09dc1d18363063a05645318bab055509d600488c7002621241b8868b060e01f417d88168223009c0d4819b014a20542e481bd0012231c009884905ea217c1b88307056e0c9c0e98b530bf20ad4156815900fe01ec13c82d904ea16cc5c4854f0f32154c287866d0222250a013c009118e004c42482f510be0dc4345830706361f741938329004e037c235812916a60d4c1ab82c303ab06ec0ea431b8012231c009884905ea217c1b8868b060e016c03e881711d20bee35780690bfa18341938cbf004e075c49942f5856e123c1ce8835018206a40cd8815014a09dc1d18363063a05643cc8a6300720aaa15bc05b11560adc00488c70d0a004c4248b4301860dc442f42b79156016c00488c70026212415b8b3110bd0ade455848f073a1b5c41a81bd0181094e1e283bf031b0e8440a405b831a217c02d854b00262124004840f118d063612988ab05522d7c634818c854315f423942538552016c00488c700262124129802d10be07d640a83af026e0a720c6c36b018311ac237813b0d99016e154805b0782205417a846b030e030202dc0131092002446382a900b6217c12988ab03ea0e1c345811b031a1f746678acf11690636262856d08d611bc0c68a3f0a3a37d41f4855884a70024463801310921a3417d881683eb0e1c00488c7002621241b8868b060e1724493858680b70aa40fa805b115615f423983c1102a31a4324405b91de002446380131092094c1e082f900b6205a129c3a9005907d615486a50d462e2403f801f06ba04dc0fa42218aaa0f040b1c54d1029043e2f485e70ddd021e1a481bd08d604dc44c825280eb0c6c1b5400980121b8c27784fb0f1d01b609f8587003e11cc15083628013004c424806d001201d40438b710fba017442f84ef09921e3a043c0750012004c424830509de22d404387dd1636268c45540878442021c0048013109201b402e80cf10bd01d6004807502c5021e04387dd0a0e0022043c01300da043c03ac06d00ba217c009884906de01d2004c06d0026212400487dd060a021c58d82b71155021e043801310920db46da885e875b0e742a9406d902e0884036801315522122036c013109208840d8850100262124110836d10be2aac0d888170d8217e403685af01c603c41b9c2eb1c1901b6009806d10910b860d982e084431b0430e862518fa2e220d3c5c90aa901d6009884900ba069c2c840138442004c03a881684431acc46383ad0dc6021e104890b04422e22009c6b3118e0eb437180130d7a1b0434b80870c560dcc23082a908dd01d61a180748daf14043ee43ad875a13ec45543ad875a24a419b85070fba2a2468446b7880a070a359c6b70fba)) (q (ReplayFast.packedGroup 6 0x4e639b8da310d10306060881b03ce26dc0de86d1121208741fe84cf0ff2100c26c850f0b9616245b7403b80120e9442681230182206c0de803b06ae06f436883b107822dbc09c8814873f0e1c1d0839f10d22dec56d403b83ce045400dc03b003503060de80c0883f13ec40840c18692030440c421985f21642091c0130012048c20f81230012086420dc013074a0afe27d88ae843312bc15f41ad868a06f41988337062e086401a846e8247004c0d682f3024600240d683a5103618541a28da5066e201c0e9837513e103f607b80fd0ae222e21dcc5d1164e2d3c17b8518835b048c00981ad07710dce1a18929182629ea0d6c0090246182c1a18e890fe2074c0d689f106ea262a0d6c1231d120e946858c1282470024009812309f60afa091c41b06e6004c004812312ce2132091c3730246004c0d681b688b703dc07e8571108906b640280910a0606b441e441b86e6004c00483a5109a106c20fc1e31e4214b415f441b86e60e9420d884c87f706f41fd441b883606da1d6c39d091e133c1d680a90c62212c17183c103361aaa20dc805037a02441fdcf5f1072123c1ce805507760bfc23a83fb0d0d0dce20d83a50012004c20f8c73048a07b408a8372884f123c1d6441f883e0e9400481ed0246004c639860b0fc20c1459c803f0b2a0f6406f857b0536001c10b8735045629c220fc1bd074a00240098d6518e6257c40d886306920e7431c83ba88370de46b2800886e7182c182896d057e38ac0718372835b228426984cf00ca1b6c2e480a90aaa2d3c0d680a4824700246288122858717240cd83be839b0ef416183c48247073400981230773141c34a42c3835217220e6c0090246004c6a085070f95053e0e98e8882470024305812305860022091c123002600240e6860b1a8220f44268a9f1ebe31444b382e3107202440de814e839b0024091801309a622843058d410baa20f423f8c511396201404881d30cb20b8c12d8263043a017c52885c9039a21120a7c39d0775048e09180090c160b0a091c123001235046288804824700242bb80130c22182c09183a509f625240e98967115e327c0a7434181ee0d021d2c4d3181d048e00480131a8218440918f15109907362488349001215dc2a985550c6213a42da8899043a1412091c0090026350430580650aee134c45084fb10860eac0e981230812164c1e7841f08ee194431886db0b9229bc2a94123914201941a48491094232141d28505039a1e9c0848122874b124445084d305fe22642e483a48757252400442c385863a221d2c4e90aa90d0610e834086c3274c5318eff0985057e18e815e801f0d8403e800f10110e6e26784a70a1e100c2734199833204e609c846a86c304fc03e816100f627ea066c68b019a293a18dc07b1c210226312808884d313ec00942618a3e06220bdc4fb0ad101f60bd807c819b09840668b5284a305bc1288679063a32143c8425182f6333417a41a58b3206761e78a6282f7069417a40a989c217b2013c54b033a1a4c0c640139e06002401380130a9602a4134817b063630e4128884c8637152c15483be82f709a405480270026152c17c88f3031a24f41e1884d036605ea134c0a9004e152c0dfc69f0b9105ee13487e08153004c0048027068621340bd81bf18720024013801306860d243f0817b037e213405482688503124434741bf8a9606d442681bf113215346b2819d12be218a0dfc54b031906d617c818c82f70eac2e483870026009c1a1884d060a0d243f0854b14ae22e4085856f0916142444340138502009c2a58009074a004c0df817b144e0a0401381a38a960d841e1417b837e1a82009c3a50a9605ec0d182af06fe0e6c1e181b3036a0c6c0098c730dca13d4422439b8a960d861718360855f0be449e41a38a9605ec1d28349015231cc0db40a9891e152c1cd874f06ca068c33682af01510e962a5818d05c60be41b0c8990a9a153c318884a86a30c8c41c41bf847606fa01cc1b500710a062e4854b004e0a0434f431b98e61f2a140c027073a002411d8281037f38b40df42818012009c1a185c9036a0e742be8615150e31cc41c419d8a96123c2aa866d067d02a62a5848f07360d941b1831d028d00e61a48e66804f00e4013854b033a0a042a786310bc20ec427089c901510a062a583a50b91067608584f71171009e01c8027033a00242a583510c2a31cc4028a87100e0e7418a833e833b002401380390a020afa013c039050200240138607022a152c0ce818d0636150440340278012181c2a5839d100e1a2c357837106ee009c280870286a3042c27b88128637152c1e089c90da60d2c49e419d8a960672140c0090c0e00e42a5828106360d84280870308e20d421b0c54b033a063218dc0390b920e740048607022a152c18d854106c20e9621383ea86c3042c27b885a863717240da839d004e0d3a140c009022a0c8401282890696140401380cb10b1063615483c0807300e41b0803d0012206c2a5818d0636213462884cf07620e941408886874b06cc2a587050ada121c1db8b6e863721341ce805393fe218a01cc3610a96002401c87c7031a31cc402403980720d840048053095e08d2029cc7303c6152c38185371e4100e6004836103c6152c15483a50772014c55187cb0782268c23782e3007227bc267831a80a70aa40f186150a96) (q (ReplayFast.packedGroup 6 0x1a9c3b5812585ca0142009c00d000e0024092801309ae2012092cc731079004e00680070d0a00247348610800f0024009800703c62e3c09240078026102c003800d0012182c0a7817b10360d0c24d88af0082218c1c68295046505ee009818304121b8c0bd84ff1022156c35e8a4317a105ee3718007002600243058343093601442ad86bd0d8219c4520862a829f004c00380090c160d140bd881b029e1cbc457414f829e287a0bdc183000e05ec0038d0b0412004c4ee87f10866237c78084ff1c51064623683130dd61ccc1158dc68307140c009417b83aa0032009c17b0026008a0bdc013000e00340bd881b110e01044318691061a0e340c1803d14ae046c1aa88b883070d0c0d98b2682f7004c00386e302f62a44028417b8026001c006817b03aa049a0bdc013000e049c1a186e30d3e27740d98d0b0fe21e245a4878c824f140401e4013809a001c00983731035004e00982f30026001c27789dd068613ec09389290fe21e82093c3431b2e0eac1a1800d0012182c340823d032216541ec857b1b4a049c429818b10b1049e6108bdb0371004e00384ef1a16004c27d81828027001c685811509de27743f8878d0f4207ac1d581d3039a28e2003c009000e004c2818127100a078c5c78234824f001c009884d001a140c37184ff108636d441c840b024e00f414a8d3b1089049e28186e3001a06cc02e856d1e8620e2092cba50469004e281800903da2e3c20583051aca1ae40d885f7115d001e009800700470bac00481e30c1615a42808285049216640ae8022800f001c4268013036e2014371883d012201940d98125199a1e22003c0130012182c0f6800705d608d4148828502ba29d44a7802399b2008c73d4007801207b41828327129e0f3c00381b1098a22ba003c00903da182c2ca857b12da253c014829b060a350407580e309d6001c37987350e3a08ac0824013802601360bd800880270024009883d110e13ec0264013801a13bc00484fb0482004c42282f10315004e00684ef0012182c0f689cb1aca0db40d8881b1172218c0938012848322bc0268842840b1bdc54541d5868a36940ea41cd801a0e340e641d58dc606cc1a28423078a116416883a6839b2ebc00641a585b2157a087c6ef021e16c416e855e833f1a4432a4183868a204440987db1a1105861c68937130609042bf4123860a0264791861281eb158406687f88027128434084030ac220b4471400d8026141c00640cd8a3a11aa00fc34305e50036091801f0012003400980f50a66033401087cd062a36da066c533019a264207ac013001a048c00f83210012060c303819f039a14b429385310fae09ac4c2876906060c6418a81a5079e1ea43e681e9071201ec34580f5025205820e6c6071e42074c53b86ad0d161f320cfc345066e06f4237807705461b0a0c1c123003e05665258111002a1f1a088ce6b1d1103361bb8cc0815b05641b1401f8026141c00f4093839a0bf41618814803f003409180130012007c05680930f96044429980cc822306f423780770b9211ac1dd881503060482049c1e719f6079c52781110f9a13ec6d487d7079e024c53182fd05e904460f381bd09f6181c7908da9178e38dc2ca85310cc60cac014846f114601dc54f85c9141d02b600f823b0696007c0048013001a02b42998111019b1dc427d80cc828f133c1ce848f0152109c5a782ce8223079c67b40ad8012003400f8013024606f4056860703b238dc0a381d303d2067c296853108de210c03d846b0252044441c868b061a0e2467680f583b2164c61d8661107e13e421584970f2a1c5c3a0844301ea09bc4378c2301a5067e3038e371d2e1ab466087710d160f3c41c838102de1d2c3a688eb0a4a031c1e887a7063620f20a3c607194236a429680cd879e131442140ad8012003400f801303ce13ec3038da91e4232c45e385951c6e14c433184f908560cac3ca875d00520f6c54f847f05d218f4328401b83ce006a00fc00d0026002400f8533015a33c43e540ad801a1a9c0918013001233cc40282f9019a0d441ce8819169e067c1d182770d0e0c741b18205015a051a066c00d14fe004a03ec3c3070e172402f82590682049200fc00d0246004c0048269003e01f43eb87cb0f8e0be404982890f99024e1ce81d5077501f630380cd051206f41af807d100e0e7412883bb0126202a03ec1bd00f90d7e4088859073a2062066c1bd100a01f640c8b270b921b4424680770ad5007e009800d024609a4004807d0fae1f2c3e382f9019a1f34247839d02de181c0ea86d107d20c740d287a903a601ec00f835f05550fa61b38365027e09fc63241d5873a066c0d481d4819b0dc4066407d801a048c1a48091037a20444398b53100e01f4237807b101100360098507024600341d2843f0fc10efe2e483be833b005440d403b9a161e42006c1230026002420d83a500760034283884d0fc20604247839d106a079c4db8503110e0ff425083e9190a1eaa006c0130a0e048c1d2881b05f2004c3f0819d03a6003423b8412801b0e94426834902460be4282821d0f5a003223bc5d11e91067620d83a5109a206c1a4803b0012048c009877506a20e742818819110e2d3c1dc83a3033a256a01dc3a5002600ec12240c181be33f201dc41b074a048c42680090076004c060841288c3133c2c4851f0b85) (ReplayFast.packedGroup 6 0x167435e403b807603f40934161801a347400440898dc6082406e86891056022207ec03b000e078c07e41518dc6037434483c5054a0cba07ec03b01fa00340a8884d09a213fc41e84eb0dc6001c00688451d4a0b840b08c07189220e20a8c009155a03f601d80070192001c07781b3001223a44b684eb06de074c19180d31036204c37182e101123122069c34905f220641c3847306d21cda064c1b3100a21341a480f281830be423b4081801a002442a86eb099a2f1417786f68077003479c8008802b0054004800d000e020401d81b3029e0304059868508d604a426283cf133a31a4162899501fa181c6d4883903b230ec0e981e9137e30846198b85043a099406381d10f4d030600a8009001a001c01d80810366053c26283cf1522045425781cd10c6079c18286911a4a0e344b68b91159e260c09c86cb117233845e180c9008e1514304888e81030054004800d000e00ec05981510c0e009407f80d315220544040801481670d1468583ef066d020600480250c0e102c257800d132a030459085390a56073c0e981e901021e9c26280c7079e23da040c007016602020e7c009001a26fc3038da9178e165427c88a30cc6011c23686f71e5e0812059c43516be1122040c00704f602cc15980810559054600380d31522102c0068015001200ec0d98115095e07340f3830b09a225b407680e1029a055c484821f0df223ac375876102a20f6c30484470b2a196432d819385de073c37b84d50d950546004800d03ce33842cb887b0cb6198428b853d0a8a1fe445c40ff90720ddc4e240d3800e00ec00481dd039a181c0068015032620f44e28b2102a214e42958157137e076402b84c5079e36a47938c3b03d2198c33086e910aa03fc06941cd839a078e21f8d090dc61a220eec03b002a08ec2ec800d001206cc0f3802503020af444384d112da2b0407680e1029a055c484821d043e1be4475876703ba0f3c4a98a6f0b8e324420241dd801a134400481e719c2165c43d865b0cc2145c2a386ed108e050e24084008183001c0a1820f018212f40fe827b07c202cc39c82b301030bf404040b3800e02cc31381b98d4611220c9c00708e100ee01d819280df00240068637139601bc57c4193800e11c40db405785de015a01dc03b01fb005407dc225001100ee0048015007a001c07e8a9114b2039431f4015802a001c07d8193100a21d4233803a8327005407d81b3000e008c40d8009051207bc403814f96be01d40a740fb802a001c07d8471100903ee00a87c7000e008c40d800903de0aa41448807064212bc1a580fb03230e1c0b8c3bb025f18ec40a40238dc6008a00ac12f0c9a0052060c20f00d500560b880c1025e06440068007002a1f2c41c89830142116a0c8c1710012030400382f9025e12bc14487cd014206443188ab30ba22a9448c89ab083229ba0b8c171000e00540db4171800e00240608607001a27141be82a902e10646004800d0c0e001c14d832501f70c140048607001a27141be8b2106762a2c2668ccf01f203ec28685490a761e146718de88183001c00a81cd018203f60068a9110c60e346928691159e08ca060c03d00120034097840b095e001c5488041109a0c1401f80fd0aee18dc57c88dd050e089c0c88395173217e4304819303a6256c060896c83272a4417c82ad04f62d7c03c89950f55064666780d5117103f60068009025e2a44020884d000e0be42e880fd10d20e541c9863f14e20874182803f01ca25b40e981dd04ba06440228193023104be0978009058a06e40f186070366001c00689c506fa0ddc40c89c11071078e00381e3039903ce37180f283c700240d9800705f2078c1b7881902b60b1c191412f825e0fac01e41eb9a22190a0f1c00d000e18043718c7b060a26cc68241cd909a1b8c63e8c070d8104be09781ad800e0052097c1b7001a1a1400489e306fa001c154812f02e30284462814f88de11ac03d813b16c50286004800d0c0e1a1400385770c6e34b40508bc8825f0024144812d87d61f32047c68506ee0e34186866502e20d4c365812d025e1c32026c4e309b9008e35e869901121b02009c0a504ee0d8a003c00900260134004801303c6001c006860b011e053c0d681cd0fae287c01141cd8012097c0094023801a00243058007011e053c0118012835b0024003808f00263b341bf823b0359023e0098007001a00240f1860b15461a144218d1b143e008a026c4af046a0134009c013011e05ee20584ff05762042047c17b011d06e663487ec83070c441ea408f801a001c004808f09ae06da047c013011e102c00381830589023e009800d000e1a1400489e306f613fc4214013801a001c34280090026073404781b90f8e278c1ba880713460c5440983350b1a0e1c24241b9839a05ee00680070d0a00241a181b913c5023e00981cd18320034004860b000e053c3428343011e1abc1bf83750552216423583370276372a047c00d0012182c003814f0bde0d0c003817b06fe0dd415481eb0ba20aa41a1850116521f343408403062a07b41dd808f08e507b617f889905ee1544627847483d7003400381d58d0a046c1c383bb05c61b120e6c00d000e1a1400489e3000e004c1bd81b68027004c00381cd02f60dfc0d641cd800e004c1a2817b03730dd43f8898a83070dfc0bdc009001a32f4003414f8d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x37600a800d001213bc06e850305e1037600a84ef007602b419080dd1026032407dc503101503c600683050112001c4de40dd807600544d1834909de0ee446c40b384f607dc15640ad807602b4059800d1bc20022059c0070166005427788450d3a032600a800d0112002415c835506a102b6003803b002a0244088880509de268c17d403b802a390401d8015001a002406484ef0fb2140c3e8818b00360bc201dc0ad01ba032401d40dd81921a543e540ad802a091400a80890a660582044c0c9011102860cd81a9102a11cc0528277015a0ac2044c0dd000e003404486a70142093443e86bf0c3a31946928298814303740048089002a00340038025037a043408084ef1086006c4088af90692206469282f1043a216420584730baa01dc218856a8113037407887e101420224078c0dd01e2001c00a81bd01f60564277811901420c1440d83490bfe206208cc9a3108903ee06e80f1000e002407d843f0036213207dc0dd000e03ec0348991037a001c0a7883881f732c400440f1804a00343eb84d101f503760038015001a037435380f1021a093443e86bf09de18743ec8c650d021bc414c410d800e06f42378673021a37d44e984c30ce2159a086cae30a2a2aca082c5030029040601287d7000e03f643a876905a903c6012801501ba13bc45387d701e203d6281887e81e306f40038025001a0d5442c869b00ea01ea06ec0dd01e21f1c00a84ef0fb200943eb8acb002a003407a85d1033606a44ce8cdd0b6103c606e8007004a005400684ef01e2043207dc025002a001c006881101e30b9410c40dd81ba02263f08089004a03ec3eb40dd81ba00540068025037a03c445788b901ea104a078c0f10113002400a800d0d0a181c4f189bf08be076471b8f5501122f7c1c68c8c81e303ec00a800d004a03c4079c2e50e0503c60048015001a1a1401281e71d7a117c71b8503039d03762778014807f1c6c01f88ea8193141c00a407f843e005400486ed11d621ec7aa406f9a16250201fc21f061e041201dc015001a00243e584ef1bc208f434087d8804b13ec00a4023843e09ca00ac00900de009400a80230552001c006803b10b200fc4578ebd164203c40f38bc71bd214ec237807b0a1601fc0dc883a807f0aa406e86250c3a01b441d403b807e002401280150046003401d88af03b6210c1a283371d7a074c5908bc71bd214ec2868936807f00240378025002a008c154800d000e1f5c06482bd115e3af459081d901e2079c6808ce1178e16546f4853b0cc6143401f8a8b0dd633f402b86f681e301ec071c703108607f413d807511ca279403f83b5055503260378025002a0aa41a7406f80460054408803b00de001c457802505520284462807b88de11ac03d813b0f4901be00a8023007622bc004885900de0a24421406f802a008c0d688108077005401180070dc6200a011c03b001a1a1400480231cfe009415480150c0e278c59081d90a5203240448a23001a0094011800900761a1473f860713c607645908529019202240378a5501c602044c18101108a0d541f840e3801a002401d860716420d1419b81d3096a36a2044c00701120fda064cce109721cea044c007001a002439e8c170a4900ee0128009004600ec0f38bc701120d3400481e7000e003452c8ac1137e0c1407180f1070a1d2c3a688eb0e7a15ec3b94089804a008c004803b03ce2f1c154800701121b8c06e85f90c4a187418281d919c238ac19583d701c62154237846b0a160a9c00b8149030a0632044c00d004a008c004803b03ce2f1c00388630d220c1c5ed8e2b0656038c5ee8b8513060e345e183588077049c01282a9000e00ec37180dd0c4a30341a281508077001c21f884c805701fc0f54023804600941548007007600240158805005a0a2417e8815100e04dc239829c8057140400480230c0e003459085350a521a144f18025055200ec003868d0f9600ac27f8349070220f45c68b488047001c04480231035022601282a9000e00ec09380c90692206418280f3070e0cec07b8b49075100ee0038025055200ec1a28e8908d6197472e403b801a0c8401d86850012278c00380250c0e2c84294853500560e040448a4b01f334ec5ec8983126e305407c813281130c8400686850012278c00386070a5214d40158381069a0222015c009000e00343a5874d0e5a14942bc8bc7187618d42f2802b03e10226004800d0c0e001c24d85010f8e1f343e882f90406028461085d1156d00ee0038089000e0672012c00d0012005401d80fd0232210c01281e7115e06040aa80e701da038456089bf02ae05340ad85990b2a076432d88eb0dd605d40ae83d1032619620bac6610cb600340048cfd107e015c28b85470625056e371872882ab002407e803b002a046452c88428233003401d801500a21b8c45786851d7a002407e89e316420ddc29c852b10b2076408c81b3068a26fc0aa84b1039d0556006805702aa0e1c1ca83bb194e30aa0aac00d00122a2c2668c8d02ea0cec3318182823300ec00a80510dc622bc00686850012278c75e80fd03b22c840aa852b0a72055c3eb80090a12073c0f4808101f2371c11f811881fb00ec00a80fd115e00240ad81ef1085056e006803b002a03f44578685000e2044004834313c60ddc410885881fb001c00a803b10220be4371870302b6) (ReplayFast.packedGroup 6 0x25b440d80df172e048a096c7e103ce0faa04bc6a5045501de005809703a601dc1be8cf90c1a17f4193832d195a0c241364077812e07fc1098883025a01dc08b84c2825b07fc10988830232130a03bc00b0642025c142834b03fe0a5c0f8810d17560a7415489a308d611bc202813d026a01dc15181c3032602946b683ba812f002c14b8097054a09e414d812d02a6274c12c412d8522103c096429b80160a5c04b82a504f20c841a581f1041209342fc89c506e20a6c154806d02590a6e172829a854b0df454d853916ee28ac3e342998bba041213cc00b052e025c14c84c50222054c1e3829d055211ac237813d026a01dc0c98815014a09e4156429d86420d2c172840f0537140c1c8429983e209760e0815512ae064a04bc1f103fa057413282f9047a07042fc8097078e33e4033409783fa091c48c80970abd019e11e81fd0382064c17c81f102ba04f4235819b0352019c052822f04b90a5e01d81e703fe084c0d74255828e0412003c255000d095e12b8006801300243224295882a001a149c35b000d0a4623e8006851f0a5c003428d8c8e001a145c28f000d0a261498006850f1f7c00342138426001a142c4db000d02be057800681a3002406840ab8156001a13bc829000d09ce310800684230844003426f9122001a135c5b9000d09a62d3800684cb146c003425f929a001a12cc837000d09464458006849b11e400341ff83fe001a122c79f000d07ce0f9800684832344003423f8fe6001a11ec921000d08d6214800684670a2c003422b97f2001a114c965000d089611480068437258400341cb8012072a05dc0bb000d08563af800680e301c4003420f94b6001a0cac195000d08367488006841700244994209946e001a0b4c169000d081e0048a2c840b34bc00342038582001a100c7c1000d07f62e7800683f7248c00341f7942e001a0f8c583000d07be3de800683db20cc00341eb917e001a0f4c5cd000d079e3dd800683c7218400341dd9386001a0edc421000d07663d8800683a31ee400341cf9c7e001a0e6c3df000d072645980068383227c00341ad9bb2001a0d5cb67000d0676232800683272784003418b9ace001a0c2ccdb000d060e5db800683030024388417580121df20b0c0090b0105764eb800682b7282c00341598c36001a0abc619000d05562d4800682a7166c003415183f6001a0a7c20d000d053610a80068293080400341478c46001a099c61f000d04861f680068233168400341178b3e001a088c3f3000d04362d18006820f169400341058b56001a07fc5ad000d02b62c2800681170f8c003403b87ce001a011c5d3000d002e01d800b00461f82044c0070b0616ac34189e08047001c045884c8017002c01d80230112001c1a280271a120cdc10a860f150e331a044c007099e160c238860f150e02243e64023801600ec0118aff0159022e257808a811b001c2c185cf13ae082c04689dd087102b6056880d000e1a14154873108d604a407f88a90f9903fe0038a7702761c02056c4ef0fb200343e380ad0f661f42011c0071772001c10887bb0046215c3e64023852a245a00ac857000d002e01d87cb002a002c011854b0c1e2a1c0a388388047001c26785830046201430782eb153e20f43dd85cd1096074c318833280473c541a483fa801700540118007097e13144ab89a31cca220c1f68b93000e07244ab81b3112e3d7c00588390ab2061c43640f1800e0a5c2c185cf13ae12fc00b866b1106101411688be802f001c3408349037a027c0908b3d11320424117843a802b005404080230366152c0648c69000e133c2c180c10516253406281ff11061e9c33d89db096e005a062c0070b0616ac51b89e10d0616fc06240c9800e173c26d82f90692098c2ef83c28047020434e4015800e1a14064880501e200544df80fd00d6008c181867908ca1a1c41c80ff06ee0e343548c2080d7001c0ff821300d5008e00a80c901fa255c0038805137e1a142c1828b0b5628dc4f085db020220e407f830d06ee0e34610860d004504060038583129a11f40c48e99110616ec33d40fd836611ac488814f147e225c00540f1800e160c27788450942119406e8bb310721a1c6fd8c7081bb001c2c188510b9a043a064c0070b06173c4eb84db05f224841a487b904c608bc116805f169e02941e381070241030625d83b709462daa03fc0070b0601fa056c0070b9a11a44304089800e0c542478335040e19ea040c1c9000d01fe2d483ed0cfd00ee228800713120faa013cc45000d0096402883900370e740134015800e01c442889890515003663380068013163c003c025015a00ec08a8015001a0024044800709de032403f801b10222be431b82f105f20d2410e82270356329428285fb0c12074c136896c80ff0094056803b01920c14006801509de229c0048089000e03c406081e711f226fc52c8bc701da03840a98157020a21fc201807f0ac611ec24181c1043e1bb404083951c8501fe00a800d0a7a14fc2a184df00fe2b4a060c0ad004a005427788a70076204407a800700ca030420185d107f10326012800701fa210a056c089015a037400a800903ce209c003818104760c8401d811509de006c0828b5f0192255c43e844913462364549861d1216062413f8641022e2d3c568812104360a32064c01509de22e444383210191)) (q (ReplayFast.packedGroup 6 0x30c24a40a5815e0292029c0530016025c15f840f001613ec42c40a5801607f417c834904d208141fa409780161482029c4a70d020224220800b03e2014c04b80a51a2a0ea445740a58d4a06f433985ea812f1104029808d80160fc4421408980163902042c00b109a183c036c84318622132009c13f00da06a40cd8473002501fe0f881e9021d01de03388af0fc2206c075830503be0caa033c71901721f5a02fce5b0569014e0f881e90dde076416e81f103d2157c37740178d0207c40f48403038607b2005c017074a002a01ac3b11725005e00580bb0e16002c01a8067095e005c4d180bf15fe014c0e3404d976620e200bc017001600d403384af051e01340d8805f0266055c46d8067011a02ec3408957063d017e0268f2503ed0136033808d038e01344ab8182809b1a0403381fd03e207dc0f7810d17562aec04f8564802f002c05d870b002e013405f8067095e13c40e3803500a706c4554404d801602ec3858017006a019c0f8828f03fa0574202807f0266055c246804d010a15ac239805309de2a4a029c1f103fa057401a800b017620b44fd820f034a0d92026c0bb037a0d840668192802f07c434084a10112067400b403583e6002a00bc1f10d022494026400f845e07ea005c035002e017c005800f00ee025c029881a812f0dec088407780ce06cc2a583490d3e0efa02fc00b0642005c007803500be07c403384cf0112123c2a581b3073a0ec42aa80a90326153406084890149017e24784cf03e207f40ae805f01c2147c0a888830cf627ec18e8193086618b4086405f83e21704033828f02ba26ac0788404802f005c0408412802f003c01a84cf00be002c1bd8305002e240c16640179e2a07f4033828f03e2005c20285c100ee038202fc00f006a133c1ce800b00be020455180fa80bf3c540fe806706920a3c0f881bd002e0eec20281eb0b82092c070400f806a019c0f8800f012e017c06b854b03660394084825f018a04040ff8117035d04260a3815916dd03b60d98048812f003c01a80d70825003e0058035001d0226251844b012e067421e405f83e207f4142825c801f133c033805f01ae003c2a581b3012a01245bf808881cb0edc2b6408986fa201c34586af0bf2255c3ba81d3018901262a5848f073a0882007c0d700920dc41be8cff00ce06f436881f102de003c12f82611106255c0c984c0801f0564007404981ca035c65f8089060a341419481e503ae32a4024820b0d1633fa044c0d700ce07c4247839d106a0224076840504be03c674e8c708113017c267806703e2123c1ce883501da097c044888303a6127c33d40ed8bf2051c0ac86b50a66003a044c4cf03e2097c044844b0879039602f80d701f503660f885c71896170206bc1e90232079a02fc4cf00ce07c41a481fd02ba0a1417c80df04c6096c25184bb00be08bc116867b0b9202945a7843d01b2035c288818e81831034114407f81761afa033c10900ce02ec07881ba80cf042407687e100160c140788121110e019c533881b00fe074c193836d06f2006c431406781da1f842a5832100ce074c142896d06960394049406781da1f842a5832100ce0304526834b10c60e74350412181da0c14190840b03ce0484004823b069638240914109806a03c454840ed8d4e002c07680770211048e2a582a9048215cc338848b068d03b608481d301da002c01a8285024504a62a5809282470c841a583050a961cac049412183d20466038810082130424076800b006a0c8403f834b01d20dec06581119a0a077c166407f8a96079c0fe807e8213002c01a80ed0642019c1be80c111d203945bf87c68183152c26781f103fa057406f84bb094603041db89fb0aaa148c1d080d90289019e2a581e7099e07c4049817d069610140fe815d047a019c2e3822d078d03b6005803501da074c52e89570202045c2624101842607fc14284cf03e2070c1e481c9021a064c25b851f089e118207ec883048103c646a828d15f903b60f38afc81bb04142608a4702b23c3a03bc1d314b901ae2fc8036806b002c01a807701ba01ac07681d3060a03c41bc832681e307c407884bf098a268c3358081022e1ada076c321036603b40fe881b05d62aa40898379008a268c16f40ed92ae079c0f8820902aa064c2f381f1097e268c335817e80d701ac00580dd012a07c44ab89f510c603b45b7819304a903b60f880df02b20a5408281b90f56056418e810081bb13bc45c80dd082503860fe81f103ee05542f381210c59025604080fc80ef00d4005830500ee02540e989e900d502567ad81e703e203f41be8299022223a407680e112ae2a6c65684bf032614e444185db084901de0058305006a04240e989e903a613f40de84ef060a07fc10986d1012a0c9c1b880771526216c0af87a080ef084c0ff8883050a1a0406e804d09820f2408c80768213002c7ad8108805f140c01741098016079c68a81bd09de07c4368809501be103c46c84a10d02013426085bd0a5e054c0c48cfe81bf05540e08192812b06f406689a308d6216c576812907c901de34081091576255c08f855d012a0a1a01ac00b00ee037c3f08add060a1f8409681d3064e0db443185070552268c23781cf08d622e401a813b096620243d581c506c90336251813f019a2d1206fc0771eb6002a03bc00b00ee1f8409681d3050a) (q (ReplayFast.packedGroup 6 0x204443f8685018601ec03084f3022a26fc3428305001607c44538681011a000c00e8395005200cc002803e80671d94342800b02ea23ac33280c7093a019c0e586e9009e050a014c7070e4e0c4c0cb804f09020bbc02b80b10c1a01ca00ec11502722a64434896d00ea03dc0e9811f00660412001c681137e0c1400e800300960794124896d008e00a403a8a99072a1bdc48284930302105c3c586650c9e1b1c289854880eb19c4254807507950236342842d0bfa18d4266805717520e540a04067888a239403a86730f49018640882a906961f5c7918099012e05c201bc08d003f009c005801f006e3d6c457881b11a608740ec8452806f002c421802709d6019c422401f804e004400f803700c202744318355130624dc26580d0813b0aa4015c02b08dd018603080670016030c20784e480c30aa40308089825e00b2042c2930f490186005807b055201840f6407b828e0564036c013107501860ff807a806f04540058843109a2014342803710720e346108355043e260c49b84cd108a309c08184990a8a029201bc00b006e210a00fc011004e002c1a580bf003e00f609388ae803f0aa4005801f060a00f41a787c7163a201a01ec1e90111007e154800b11de007c01e81f5005900f615487d7114e0644667403789d6007c4224027802200dc007809d099e009c11d854b007a0d2410c8061060a068420281eb043a0ce419e838701ee093c1de405991c2216201ec011006e006c11d800b00b20184182806d115e00f4141886280db006c0364061909a3d7c01240598022152c007809d06ae1d3a01bc02703fa002c00881f1055200dc0608349010a03340678863071a0db468281d300c236e402c818a819f3d6c066c34903fa002c0f882f9050a03164b481aa810b213441c8f5f06920aa404282f9050a206411981d105b606641d340c1806e009c0fe8011017e030401e8863071a07c466788b90d020182060c3050552002c34280c100db115403640c180161a3402f8ac7122502fe005884300d714043e5403780220aa4013800b006e02fc1a4806b1eb622bc02a81a108a501561cc805480d700dc154800b1086213441e860f164214a429a862900d60d24235813716c22264745863280d7002c4218685069207f4263868100d605941ca88990d96118c102853d0c622aec12387a6817f00440138037001606dc7ad85ef115d025e1c3847310d21b2405382c9042d01ae65386cf0726118a01bc2a900160be402f814702b2004c119806b0211009e0088037001e027420580270036018c307838f060a1154005806d82622162031c54b05f206d403185c8806f004415480b9006e025c03640b985523d3a04bc1fd0112102c11d80091eb61a32044c00b03e221643eb838d199e229c3408403115901b641c800b108613ac1aa8844806f0044205806d012e02242fc840b047600dc0044089812e0044205806d011201fc05e40978022102c036823b0012183c01b8011055207340f785f10f4d022600588af1eb6210a036c2a90476002c13282f9028e05640048013046601ae016883a80b707a40f881e30dde005c0a4851f03f2055200fc1f103d2078c37781d900ea08c46e04011803e0e94008801f00b601b427d800b046a133c0f888af14fe2164663848f073a0d9478a867b029609ec13f81da80b7016c008801f00d601b2043c7e100ef0d146858d7f066e05343d5406d89f6002c07a406b89f6002c11a81e9099e07c4457881100d6183c5438a5310b2331c318848f073a1bbc0a5406b801608541908703046a07a426781f1042205a40e08147107612ec25587a501c635ac2fa405b801a004600f83a50022002c15f4053811603fa008c4fb001603d4008800b1022007c04b8aa316fe07c40f484ef1c82229c0de86ef15ae1384274805a802313ec008402784760022007c4cf09c2003a008c00b115e002c421801f04ce002c00880b90c1e1f5c7af875b010e2162008c305099e002c13285f9028e056441d84bb0a1e009c43f847f16a6194442c8631073a0042013c1d916760e6a00fc01f00a600340138089068a342c01782eb00d635fc27787a11afe237c219843d0d0207746d2878d12822a046108631043a0062035c345029a0cda033c07f002d009e13980bb0d76002c108819504360ed40134053803e13ec005884304ce014c03f80f480a7002c182826700a6005c07a405384de07dc0d889d4805f342c0d68336803f002c15f801f0bf200bc190800b0d0a1dac079401f80160afc01781f10d0a007c1a280530ed6342c6bf860f042221d41e3810480a70c8400580f2803f1a1401780530ed6183c0058211032a0ad400a802707660d3c00f405380160494017c02f00a617e4005806d00d60afa029c02f00160304029802f00160afc005806706f618bc2088d15010d019e342800b0706210a029c00b005e014c45787e1109a03ac03b896d03a607da029c00b0d0a0e0c0338842805f014c00580c5005e02fa052c19f02ea10aa042c00b03fa0a1417c834904d2029412d8e5b086e09d2017c00b010a00bc15f40c58bf2051c0ac8109164214b441d40c3881e216202fc00b050a0be402f8268810b099400b40538112014c042800b0183025c15f837b1a2a18bc0678858810b002c04282bf1a2a06f409f846a80a7002c02980bf838e099c1fe862f06e2) (ReplayFast.packedGroup 6 0x1d543b340158016004e2998eef015d003e26888048017002c009800f00ee0d146d280148027004c426801b003a00d4001401d803a02e4005401b803a002c057881b00060aa4034802b10c5004e00e800b0026006c5518033004a004c2a5823b004e0e742478281017900ce009800305d61b12012c03d0025006e00e800b007e004e009801b00663d7c38c80248067006c15480030c6e183c7ad8d2d01222842009c01b0552004c0488b271009006e00182a9015e00cc40288110112201c692835c8017007400580811806000c00d80810086183c1758f5f0ca618c431b854b00a214043e684270922197a021c01b007f0d7401bc4d10005006e006881b00360204205860f001a1f1c4088a87100e0c5401b854b073a0cfc08584ed102500de001860f0085006e108800d14ee201c1ae80179a4a000a005c00b109a102c3f080171036000c280830504461c8c12240178fc2005c5fe400b803a002c01b8aa3003a006c0054037800608ec1a584d10251006e001823b0696009c26880ca8017007401f800b0e32004e01b837b0c1e2714357801b0d16005c42c400b8552020400980890d1a002a009c0811022000c15480630d0a18dc69686c702ee004c2fc8b9a80270a141548063004603fc01d8013018500fe001801d100a005c421803f0816183c1c7801b00871a1469686370d8a309c3288393072a0bb43a3403f80062014154806305f20a146968637070e0e4c1c6839510722e642fc81cd02b602cc03c87a6803b000c00c801d068a0cdc198802f029a01a466340358e92206a00ec01909f6000c00e88af109a080c40d8749006706f4019401d806a007401ec23b01020f4a00ec1bd0c1e00dc00e828f030a016200ec0030c1e00dc011834900ca015411c82e31132059400e40378102204201ac003015e06f4019881110862b34095800100d21344165817310b205bc3a980a71eaa0bd42fc8677063a0212019c03b015609045238a6f0da2255c33c84a502d609dc06e401d8086000a00cc0191c81004e01a88e5006619a433b8013003900d61428023028e014a009c13f00260d9c05082a080670a1401181c102aa041c045806c804f000c4028069107100763378677015a05aa00bc2250076005a00cc28d11a9005e10684c3029e220a008c0291085002e1a787c7163e201a001c01100060026371823e800b1b8c135400380060014043800b17f900160018011001200142a581b304a6020c00ac60f068a342c6bf8337150e05344a040058022000c00480050016152c02880170a6e3bbc005854b00a217bc3b48014802f002c2a580510bde002c2a58051002e016c594401783d20aa42a584cf03e2005418b824d04fa12ec1db8587034d00560b4814703d207c41088155038208d426780d9078e14bc25d84aa8013000c008800900ee002c01e40098022000c0028009101a005400b8211068a279c68588751afe243c4a040178a6e002c59085f902d217ba00ac00b102208543eb801510b20e341bb8d3b05ae308404784cd0f9e10bc10f816080130014001801105520024005801703d20074019860f1ebe0bac3298631004e074c0a4814d0492090c6638045043a0064037834e803317c421988df087a0f2401a801904020d1408e8667071500d63c68c750f51009e00580270016279c2f740338016003c2f7401d82f6202a00bc2a90012002c00b801d05d6212c318803303a605240a68243043a17141e48d0b0be20d3a019c2a9001629dc013ce89069d007600b82a9003a06b413885f1100d007600b827114ee201a00bc2a9001607c410881c1020e05542fc845d001e005c00a834e802f08443428a7717a21f1c403850b164214d407c400f84223a22004c00b102208543eb800903d22c2a004c00b042a1f5c0f8800905d6212c31882d30dde0faa004c00b042a0aa40f88211020e01ec1a74005801a000e0088003000a002400780331036273c019800b115e2c54267836f0a96218c00e84e1084d003e00480050006002c0088017115e03bc051800b115e003c26784c9003a218a00bc01101d2002c00789c90a9603240134009800a000c0058011001200cc45783a900660c1440d8e090066002c457801700fe00d200bc017006b13ac0684033801600c658b802996fe2042004c029001622bc1d4823b08160022014c005000600a47ad82f9050a07f400581f1004e0d240624029800a000c40680af0016009e68b898e800b000c008884d000a152c267800b108614dc4878839091e0e7477780a9003b272402440058006002c421884d000a0fc400588430a6e2c842fc801701790016001884d0016210c29b8df70016210c29b8005164217e402f4005815e01aa001c0050006009c00580110a960aa400e801f10360c14481895f10c6123c1ce818d015211bc05a8300803f1c64208401d80220d72002c003004e2134008854b000a183c54383ad1071001600882a90a96024c1a58005003a02dc2b7401d8552152c2a6857d102a17240c640058a960dac2b687050b920edc24380348007007c013800b002200dc00180310e32206c18281df142a206c0ef841d0fc2221c15482eb11a6044c423804509aa0e540b3816d15b605e2001c0270022007c01b800307520aa4005802d102a103c0978807069e08dc22b84eb15d9000e01b80110552007c013800b115e)))) (q (q (ReplayFast.packedGroup 5 0x682008c00303660014008801b90360a1469280d310c5004600d837d00061a1431b8463179232b465487cf0021006e00180050366006c40d8819070e035200dc09503660064408802d08ae205200cc003002f0f7440c40158002245c00089a300270fac2f787d6802305dc501400f8016004c00780111099004e001800b108a2014002884d0d0a004c0d988cb070e2062009c0030016001442686850002101c3e5811b179214041c3853d1086128448a84df1a9e199c14f836700990046001860f0d0a1b1408d8bc916420b9c17681770a1a124c737400b89f6000407a80011346236a000c00b00120002007c2bd002e20e2005c00f00160a2c27d82148017003c0008081074a002c01180130022148427d837904ce0c14193809f03a622647a440138016000c1a48065004606f400089b904720b8c31b80bb14e6194a008c0af001713ec005400f80020064004400b8006134440840018002003c03b8011001e0004005884d002622bc01084528027000c18282031036382405580710512042412f80fc8023000c00780010c6e00942f0400f80021f840408bfc80030054000800f0026094c145860f0016152c15b8050801f00540008003068a13440174001802a003c00d80030026152c0d9800b004a004429b8b171dde2014013800101da0e7431888770782153c0c38814804b004c32640218026152c0d9801d821615b200dc00b002612bc2a581b3003600745bf8256803b004c1d7401b8006080c01d880506fa263c3e78ca9195a09b45238a6f073e089c25681e0801f0054005801b101a02bc0018031001d006e055803b095e002c406825705120df414c821301f9005604080150036004c2a58051001614dc0098eef0042058c5ff401b802a020400580030c6e203400d890f0a02178c12887cc8037000c31b8001002e20440208858802b004c00d80810016005429b854b162e00843e5883909da0e7424782811089006e00d800b15360df40db401b8102002c29b80158fae210c073898e8027004c00a83fc8027002c00c8013003a14cc53e868b153a2642009c00b002a004c0128a7f0a6600ec055801b06fa071a00dc0030446000435a8a9b137617e44fb833d020a0b2c0b981d301361d4a009c0150032002c00d841f0016004c00c4025838e2c5c133401b8006102408a840b095e00ec055820706fa0c1455c85f913aa041200ac015051a0afa00ac019051a002c2998015068a00bc205801d1536131c53f801a803b0d141bf8d0b1afe21d4483401580160054263840b083e00dc00e837d0a41007653f853300371ac44dd865b0006088c4fb833d0b6e036c0b983ff072e) (ReplayFast.packedGroup 3 0xe42e4400780060d2400381b30a960be44d383c28023152c000883d0022009c1ce848f050213cc42240118a960d2400881bf00270d240d981a280230d242a582f9050a0abc41c830d069206cc2a5807c801f000400580050006101c48b83cd0025001600184d10016003c002800109e6221c15e80031a4a214a002c00b001e004400280171eb6201200bc00503660d240ea8002800b000c0d98005002e006c000801909e6202a00bc003100a005c42640118002003c2638916801f000c005800f002a06cc00888131a4a216c0108f5b11721b8c02e4021850a034a008c0111eb6000c0d9800910360d24692886300aa)) (q (ReplayFast.packedGroup 2 0x1e001800b001e06cc002854b0002004400385d700262fb400f40138006001c0d98013070e0e741d08305102a00b45668811100e02541b8868b11ea1edc5354013800e06cc2a5830500260df458a8029064e03940e981c101be064c4a940138366152c0c682e3102a15342a78631089a195a003c0070026) (q (ReplayFast.packedGroup 1 0xd146858d7f066e05340348940800f000c268800180020014006817a80030004405800d000b002c00781b3000a152c003801d0002002444384f31171) (ReplayFast.packedGroup 0 0xe002c00a80010006152c00281b30106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440995 : (runProg 6 (evenMask 217) (s2440995,get4 s2440995 0) p2440995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h3 h27 h28 h32 h33 h44 h52 h56 h58 h60 h64 h74 h94 h96 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440995 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3979,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R (R Z1791 u3 3) u33 33),Z2758⟩,⟨⟨(R Z295 u69 69),Z4106,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1060,(R u56 Z2030 56),(R u121 Z3039 121)⟩,⟨(R u27 Z509 27),(R Z1231 u120 120),(R u60 (R u44 Z2239 44) 60),Z3353⟩,⟨(R u71 Z740 71),(R Z1521 u32 32),(R Z2511 u33 33),Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z922 27),Z1867,Z2797⟩,⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1112,(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨(R (R Z595 u74 74) u108 108),Z1288,(R u101 Z2322 101),Z3443⟩,⟨Z791,(R u96 Z1589 96),Z2586,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4024,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,(R u101 Z1901 101),Z2845⟩,⟨⟨(R u71 Z369 71),Z4151,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),(R (R (R Z2167 u74 74) u108 108) u122 122),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z637,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2388,Z3525⟩,⟨(R Z833 u145 145),(R u96 (R Z1656 u94 94) 96),Z2641,Z3936⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1021,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨Z446,Z1177,(R Z2219 u108 108),(R u96 Z3300 96)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1493,Z2435,Z3641⟩,⟨Z876,Z1749,(R u37 Z2716 37),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1817,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z305 7),Z4113,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),Z2052,(R u57 Z3111 57)⟩,⟨Z523,(R u57 Z1244 57),(R u60 (R u44 Z2243 44) 60),Z3382⟩,⟨(R u71 Z748 71),(R u27 Z1564 27),(R u121 Z2525 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z935 27),(R u37 Z1879 37),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z338 7),Z4133,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1121,(R u121 Z2106 121),Z3167⟩,⟨Z599,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3488⟩,⟨(R u96 Z798 96),(R u96 Z1637 96),(R Z2591 u122 122),Z3902⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z389 1),Z4157,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),(R u44 Z2171 44),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z651 u69 69),(R u96 Z1437 96),Z2404,Z3599⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2645,Z3941⟩⟩,⟨⟨⟨Z190,Z4083,Z190,Z190⟩,Z1028,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121)⟩,⟨Z454,(R u56 Z1189 56),(R u44 Z2224 44),Z3318⟩,⟨(R u7 Z713 7),(R Z1497 u94 94),(R (R Z2482 u108 108) u110 110),Z3661⟩,⟨Z880,Z1753,(R u101 Z2732 101),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,(R u44 Z1827 44),(R u56 Z2769 56)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4117,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1094,(R Z2061 u120 120),(R u57 Z3118 57)⟩,⟨(R Z544 u91 91),(R u57 (R u27 Z1251 27) 57),(R u37 Z2285 37),Z3388⟩,⟨Z765,Z1569,Z2548,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z360 u136 136),Z4139,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1126 u94 94),Z2124,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z618,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2343,Z3500⟩,⟨Z802,(R u96 Z1642 96),Z2613,Z3916⟩⟩,⟨⟨⟨Z161,Z4052,Z161,Z161⟩,Z1003,(R u37 Z1912 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u1 Z405 1),(R u71 Z1163 71),Z2185,Z3245⟩,⟨Z662,(R Z1469 u157 157),Z2415,Z3609⟩,⟨Z859,Z1724,Z2683,Z3948⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4090,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨Z460,(R Z1203 u32 32),(R u44 Z2230 44),Z3322⟩,⟨(R u7 Z720 7),Z1507,(R Z2486 u108 108),Z3668⟩,⟨Z885,Z1757,(R u101 Z2740 101),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3994,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,Z1848,Z2784⟩,⟨⟨(R u71 Z322 71),Z4121,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1102 u150 150),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1271 121),(R u101 Z2313 101),Z3424⟩,⟨Z785,(R u96 Z1581 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z969 u91 91),(R u101 Z1895 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z365 71),Z4145,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1132 7),Z2135,(R (R Z3205 u110 110) u122 122)⟩,⟨Z629,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2349,Z3519⟩,⟨(R u1 Z814 1),(R u96 Z1652 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1017,(R u101 Z1934 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z430 65),(R u71 Z1171 71),Z2214,Z3261⟩,⟨Z680,(R Z1473 u157 157),Z2427,Z3632⟩,⟨Z868,Z1732,(R (R Z2699 u120 120) u124 124),Z3952⟩⟩,⟨⟨⟨Z289,Z4102,Z289,Z289⟩,Z1053,(R u56 Z2023 56),(R u121 Z2944 121)⟩,⟨(R u27 Z496 27),(R u96 Z1219 96),(R u44 Z2234 44),Z3327⟩,⟨(R Z728 u143 143),Z1517,(R u57 Z2493 57),Z3692⟩,⟨Z892,Z1763,Z2753,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,(R u1 Z6 1),(R u1 Z6 1)⟩,Z901,Z1799,Z2760⟩,⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1064,(R u56 Z2031 56),Z3105⟩,⟨(R u27 Z512 27),Z1235,(R u60 (R u44 Z2240 44) 60),Z3359⟩,⟨(R u71 Z742 71),(R Z1522 u32 32),(R u121 Z2516 121),Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z926 27),(R Z1868 u108 108),Z2798⟩,⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1114,(R u121 Z2096 121),(R u121 Z3149 121)⟩,⟨(R (R Z596 u74 74) u108 108),Z1294,(R Z2325 u110 110),Z3445⟩,⟨(R u96 Z794 96),Z1594,(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4025,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),Z2847⟩,⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3211⟩,⟨Z644,(R u96 Z1431 96),Z2392,Z3545⟩,⟨(R u65 Z840 65),(R u96 Z1657 96),Z2642,Z3938⟩⟩,⟨⟨⟨Z186,Z4063,Z186,Z186⟩,Z1022,(R Z1957 u110 110),(R u57 Z2927 57)⟩,⟨Z450,Z1182,(R Z2220 u108 108),(R u96 Z3306 96)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z1494 u94 94),(R (R Z2459 u64 64) u176 176),Z3644⟩,⟨Z877,Z1750,(R u37 Z2719 37),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1818,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z306 7),Z4114,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,Z2055,(R u57 Z3112 57)⟩,⟨Z526,(R u57 Z1245 57),Z2276,Z3384⟩,⟨(R u71 Z749 71),(R u27 Z1565 27),(R u121 Z2529 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z940 u3 3),(R u37 Z1880 37),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4134,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),(R u121 Z2109 121),Z3178⟩,⟨Z602,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2339,Z3489⟩,⟨Z799,(R u96 Z1638 96),(R Z2592 u122 122),Z3904⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,Z997,(R u37 Z1908 37),(R Z2856 u120 120)⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1149 7),(R u44 Z2177 44),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z652,(R (R Z1444 u91 91) u124 124),Z2409,Z3601⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),Z2646,Z3942⟩⟩,⟨⟨⟨Z247,Z4084,Z247,Z247⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121)⟩,⟨Z456,(R u56 Z1195 56),(R u60 (R u44 Z2226 44) 60),Z3319⟩,⟨(R u7 Z714 7),(R Z1498 u94 94),(R (R Z2483 u108 108) u110 110),Z3663⟩,⟨Z881,Z1754,(R u101 Z2734 101),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z1831,Z2770⟩,⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1098 u150 150),(R Z2062 u120 120),(R u57 Z3123 57)⟩,⟨(R Z545 u91 91),(R u57 Z1253 57),(R u37 Z2287 37),Z3390⟩,⟨Z769,(R u27 Z1571 27),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z964 u91 91),(R u101 Z1890 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z362 71),Z4140,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),Z2126,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z621 u5 5),(R (R Z1338 u74 74) u122 122),Z2345,Z3501⟩,⟨(R u96 Z803 96),(R u96 Z1649 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3919⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4053,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1004,(R u37 Z1913 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z410 u137 137),(R u71 Z1165 71),Z2188,Z3258⟩,⟨Z664,(R Z1470 u157 157),Z2418,Z3610⟩,⟨Z864,Z1726,Z2689,Z3949⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4092,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨Z462,Z1209,(R u60 (R u44 Z2231 44) 60),Z3323⟩,⟨(R u7 Z722 7),Z1508,(R (R Z2487 u108 108) u110 110),Z3670⟩,⟨Z887,Z1758,(R u101 Z2742 101),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,Z1857,Z2786⟩,⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨Z580,(R u121 Z1279 121),(R u101 Z2316 101),Z3425⟩,⟨(R u96 Z787 96),(R u96 Z1582 96),Z2579,Z3824⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4021,(R Z87 u74 74),(R Z87 u74 74)⟩,Z970,(R u101 Z1896 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z366 71),Z4146,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R (R Z2142 u58 58) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨Z631,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2351,Z3521⟩,⟨(R u1 Z817 1),(R u96 (R Z1653 u94 94) 96),Z2625,Z3926⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,Z1018,(R u101 Z1935 101),(R u57 Z2923 57)⟩,⟨(R u65 Z431 65),(R u71 Z1172 71),Z2216,Z3262⟩,⟨(R (R Z699 u74 74) u94 94),Z1485,Z2430,Z3633⟩,⟨Z869,(R Z1734 u33 33),Z2700,Z3953⟩⟩,⟨⟨⟨Z290,Z4103,Z290,Z290⟩,Z1054,(R u56 Z2025 56),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u27 Z499 27),Z1220,(R u60 (R u44 Z2235 44) 60),Z3328⟩,⟨(R u71 Z733 71),Z1518,(R u57 Z2497 57),Z3696⟩,⟨Z894,Z1765,(R u56 Z2754 56),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,Z902,Z1813,Z2762⟩,⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1067,Z2033,(R u57 Z3106 57)⟩,⟨(R Z515 u3 3),(R u57 (R u27 Z1239 27) 57),(R u44 Z2241 44),Z3372⟩,⟨(R u71 Z745 71),(R Z1524 u32 32),(R u121 Z2519 121),Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4005,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z928 27),(R Z1869 u108 108),Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨(R Z597 u108 108),Z1305,Z2330,Z3449⟩,⟨Z795,Z1595,(R Z2589 u122 122),Z3898⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1905,Z2850⟩,⟨⟨Z386,Z4153,Z386,Z386⟩,(R u7 Z1145 7),(R (R (R (R Z2169 u74 74) u108 108) u110 110) u122 122),Z3231⟩,⟨(R Z646 u69 69),(R u96 Z1432 96),Z2394,Z3547⟩,⟨(R u65 Z843 65),(R u96 (R Z1658 u94 94) 96),Z2643,Z3939⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,Z1023,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z452,Z1183,(R Z2221 u108 108),(R (R Z3311 u120 120) u124 124)⟩,⟨Z705,(R Z1495 u94 94),Z2469,Z3645⟩,⟨Z878,Z1751,(R Z2722 u181 181),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1822,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z315 7),Z4115,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1083,(R Z2058 u120 120),(R u57 Z3116 57)⟩,⟨(R Z540 u91 91),(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),Z3385⟩,⟨(R u71 Z751 71),(R u27 Z1566 27),(R u121 Z2532 121),Z3767⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4009,(R Z61 u130 130),(R Z61 u130 130)⟩,Z947,(R u37 Z1885 37),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),Z2112,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z605,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2341,Z3491⟩,⟨(R u96 Z800 96),(R u96 Z1639 96),(R Z2593 u122 122),Z3908⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,Z999,(R u37 Z1910 37),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z396 1),Z4161,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1158 71),(R u44 Z2179 44),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z658,Z1447,Z2411,Z3602⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),Z2676,Z3944⟩⟩,⟨⟨⟨Z261,Z4086,Z261,Z261⟩,(R Z1044 u5 5),(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121)⟩,⟨Z457,(R u56 Z1198 56),(R u44 Z2227 44),Z3320⟩,⟨(R u7 Z716 7),Z1505,(R (R Z2484 u108 108) u110 110),Z3665⟩,⟨Z882,Z1755,(R u101 Z2736 101),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,(R u44 Z1833 44),Z2771⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1099 u150 150),Z2064,(R u121 Z3132 121)⟩,⟨Z546,(R u121 Z1268 121),(R u37 Z2291 37),Z3412⟩,⟨Z776,(R u27 Z1572 27),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z967 u91 91),(R u101 Z1891 101),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z363 71),Z4141,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1128 u94 94),(R u44 Z2128 44),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z626,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2346,Z3505⟩,⟨(R u96 Z804 96),(R u96 Z1650 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3920⟩⟩,⟨⟨⟨Z178,Z4054,Z178,Z178⟩,Z1008,(R u37 Z1914 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨(R u65 Z424 65),(R u71 Z1167 71),(R (R Z2196 u59 59) u171 171),Z3259⟩,⟨Z668,(R Z1471 u157 157),Z2420,Z3612⟩,⟨Z865,Z1728,(R (R Z2694 u120 120) u124 124),Z3950⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,Z1050,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨Z466,(R u96 Z1210 96),(R u44 Z2232 44),Z3324⟩,⟨(R u7 Z723 7),Z1509,Z2488,Z3689⟩,⟨Z889,Z1760,(R u101 Z2745 101),Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z917,(R Z1865 u108 108),Z2788⟩,⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,(R u57 Z2083 57),(R u121 Z3142 121)⟩,⟨(R Z593 u74 74),(R u121 Z1280 121),(R u101 Z2317 101),Z3427⟩,⟨Z788,(R u96 Z1583 96),Z2580,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u101 Z1898 101),Z2832⟩,⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),(R (R (R Z2164 u108 108) u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z632,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2382,Z3522⟩,⟨(R u1 Z821 1),(R u96 (R Z1654 u94 94) 96),Z2626,Z3928⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,Z1019,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨(R Z436 u74 74),(R u71 Z1174 71),(R Z2217 u108 108),Z3263⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1489,Z2432,Z3635⟩,⟨Z873,(R Z1735 u33 33),(R u37 Z2706 37),Z3954⟩⟩,⟨⟨⟨Z291,Z4104,Z291,Z291⟩,Z1056,(R u56 Z2027 56),(R u121 Z3036 121)⟩,⟨(R u27 Z503 27),(R u96 Z1222 96),(R u44 Z2236 44),Z3351⟩,⟨(R u71 Z736 71),Z1519,(R u57 Z2499 57),Z3699⟩,⟨Z895,Z1773,(R u56 Z2755 56),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3983,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z903,Z1814,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z304 7),Z4112,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),Z2048,(R u57 Z3110 57)⟩,⟨Z520,(R u57 Z1242 57),(R u60 (R u44 Z2242 44) 60),Z3375⟩,⟨(R u71 Z746 71),Z1553,(R u121 Z2523 121),Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z932 27),(R u37 Z1873 37),(R Z2800 u120 120)⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,Z1118,(R u121 Z2102 121),Z3158⟩,⟨(R (R Z598 u74 74) u108 108),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3471⟩,⟨(R u96 Z796 96),(R Z1605 u91 91),Z2590,Z3900⟩⟩,⟨⟨⟨Z153,Z4027,Z153,Z153⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R Z2853 u120 120)⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,(R u7 Z1146 7),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1434,Z2398,Z3551⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1692 65) 101),Z2644,Z3940⟩⟩,⟨⟨⟨Z189,Z4080,Z189,Z189⟩,Z1025,(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121)⟩,⟨Z453,(R u56 Z1186 56),Z2222,Z3317⟩,⟨(R u7 Z710 7),(R Z1496 u94 94),Z2471,Z3651⟩,⟨Z879,Z1752,(R u101 Z2729 101),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,Z1825,(R u56 Z2768 56)⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1087,(R Z2060 u120 120),(R u57 Z3117 57)⟩,⟨(R Z543 u91 91),(R u57 (R u27 Z1250 27) 57),(R u37 Z2281 37),Z3386⟩,⟨Z754,Z1568,Z2541,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,Z950,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z344 7),Z4138,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1125,Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z609,(R (R Z1336 u94 94) u122 122),Z2342,Z3496⟩,⟨(R u96 Z801 96),(R u96 Z1641 96),Z2594,Z3914⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,Z1002,(R u37 Z1911 37),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z398 1),Z4167,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),Z2183,(R (R Z3237 u59 59) u191 191)⟩,⟨Z659,Z1449,Z2414,Z3603⟩,⟨(R u65 Z856 65),Z1712,Z2677,Z3947⟩⟩,⟨⟨⟨Z264,Z4088,Z264,Z264⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨Z459,(R u56 Z1201 56),(R u60 (R u44 Z2229 44) 60),Z3321⟩,⟨(R u7 Z719 7),Z1506,(R Z2485 u110 110),Z3666⟩,⟨Z884,Z1756,(R u101 Z2738 101),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z911,(R (R Z1841 u52 52) u164 164),Z2773⟩,⟨⟨(R u71 Z321 71),Z4120,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1100 u150 150),(R u57 Z2067 57),(R u121 Z3136 121)⟩,⟨Z548,(R u121 Z1270 121),(R Z2299 u173 173),Z3415⟩,⟨(R Z781 u32 32),(R Z1577 u32 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z968 u91 91),(R u101 Z1892 101),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z364 71),Z4142,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,(R u44 Z2130 44),Z3186⟩,⟨Z628,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2348,Z3506⟩,⟨Z811,(R u96 Z1651 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1015,(R u101 Z1932 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z427 65),(R u71 Z1169 71),Z2207,Z3260⟩,⟨Z671,(R Z1472 u157 157),Z2424,Z3613⟩,⟨Z866,Z1729,(R (R Z2698 u120 120) u124 124),Z3951⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,Z1051,Z2011,(R u121 Z2943 121)⟩,⟨Z493,(R u96 Z1213 96),(R u60 (R u44 Z2233 44) 60),Z3325⟩,⟨(R u7 Z725 7),Z1510,(R u57 Z2490 57),Z3691⟩,⟨Z891,Z1761,Z2748,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z919 27),(R Z1866 u108 108),Z2796⟩,⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,(R Z2086 u33 33),(R u121 Z3143 121)⟩,⟨(R (R Z594 u74 74) u108 108),(R Z1282 u91 91),(R u101 Z2320 101),Z3430⟩,⟨(R u96 Z790 96),(R u96 Z1588 96),Z2583,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u101 Z1899 101),Z2843⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R (R (R (R Z2166 u74 74) u108 108) u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z635,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2385,Z3524⟩,⟨(R u1 Z823 1),(R u96 (R Z1655 u94 94) 96),Z2630,Z3930⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1020,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨Z443,(R u71 Z1175 71),(R Z2218 u108 108),(R u96 Z3294 96)⟩,⟨(R (R Z702 u94 94) u110 110),Z1490,Z2434,Z3639⟩,⟨Z875,(R Z1737 u33 33),(R u37 Z2710 37),Z3955⟩⟩,⟨⟨⟨Z293,Z4105,Z293,Z293⟩,Z1058,(R u56 Z2028 56),(R u121 Z3037 121)⟩,⟨(R u27 Z505 27),(R u96 Z1225 96),(R u60 (R u44 Z2237 44) 60),Z3352⟩,⟨(R u71 Z739 71),Z1520,(R u57 Z2503 57),Z3703⟩,⟨Z897,(R (R Z1787 u3 3) u33 33),(R u56 Z2757 56),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440995 ok2440995)
