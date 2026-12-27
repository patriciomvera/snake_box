import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 114912455614661) (lf 1062977070778040484)) (node (node (lf 918828891648401540) (lf 15436316774) (lf 918828891648401540) (lf 918828891648401540)) (lf 2213825486369090469900) (lf 15101206729) (lf 15906726061)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 6510288969) (lf 8523800663)) (node (lf 53328528793625) (lf 864796144030826654) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 1409359877) (lf 1597447) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 1486246157188972620) (lf 9076870067985174806694)) (node (node (lf 1302663) (lf 12081004588) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 14430134419) (lf 17114718439)) (node (node (lf 396334361072533512) (lf 14228774996) (lf 396334361072533512) (lf 396334361072533512)) (lf 9076626847213796245654) (lf 1008925627905540248) (lf 7248511036)) (node (lf 106113677893785) (lf 141300197695665) (lf 436900847076180048) (lf 3309863))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 468400752277372936) (lf 7315497029) (lf 15638257833)) (node (node (lf 14026940557) (lf 13423247432) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 120960776315090) (lf 17248886961)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 864792845495894168) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (lf 2886000675) (lf 55530236715013) (lf 9445746397716005191840) (lf 3293509))) (node (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 3020251171) (lf 647239) (lf 15906726115)) (node (node (lf 3025491222364862709779) (lf 15033876576) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686313) (lf 1777753) (lf 2056439)) (node (lf 4228112411) (lf 1564735) (lf 121510330736797) (lf 3350935)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 15772442787) (lf 3293521)))) (node (node (node (node (lf 1161947396767268868) (lf 1277959) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 125906229436549) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 385041) (lf 12215189544) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 8265082710607389065360) (lf 15906480301)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 101167217918116) (lf 123709622509781) (lf 17114783927)) (node (lf 53330676293657) (lf 35738356260897) (lf 140202833862815) (lf 3326235))) (node (node (node (lf 4630683653) (lf 1695751) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 1925325) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 119309428072601) (lf 15034081376) (lf 119309428072601) (lf 119309428072601)) (lf 101717107974313) (lf 6241869907) (lf 69826908110910)) (node (lf 123708011454621) (lf 1153027620231119008) (lf 123710025212113) (lf 3326251))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 14832771277) (lf 128108474212521)) (node (node (lf 11879587985) (lf 14362771542) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 1761367) (lf 1153052362330144944)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 4228358171) (lf 6241869909) (lf 17249067201)) (node (lf 11208532131) (lf 11953940565911115702276) (lf 1859683) (lf 3260743))) (node (node (node (lf 110512261243017) (lf 11544002604) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 1695943) (lf 15772442795)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 48934106603545) (lf 2056419)) (node (lf 10805829783) (lf 69823350956079) (lf 69825498701915) (lf 3162383)) (node (lf 10773348923200854310916) (lf 12027664488512367419398) (lf 59930162520101) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 11543085063) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 8560262142083443769540) (lf 4353927054535982596134)) (node (node (lf 385055) (lf 11274936360) (lf 385055) (lf 385055)) (lf 1062944631225090188) (lf 5704933395) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 13893173320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 123709622509721) (lf 1144050110474928310)) (node (lf 10625756967207516225552) (lf 35738289045536) (lf 8265145767599913156766) (lf 3326241))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 1925315) (lf 7047258185)) (node (node (lf 5435957257) (lf 117659287601196) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 414379549934633028) (lf 17248936169)) (node (node (lf 972878685320454294) (lf 15436734566) (lf 972878685320454294) (lf 972878685320454294)) (lf 101717107875993) (lf 14832853203) (lf 140204578824415)) (node (lf 123708011454609) (lf 1614019) (lf 123710025113761) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289445) (lf 15906480325) (lf 7449976939)) (node (node (lf 1204243) (lf 17047126142) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 4353854988144777674774) (lf 1153051262549885104)) (node (node (lf 120957017759898) (lf 139653278580836) (lf 120957017759898) (lf 120957017759898)) (lf 34088887402522) (lf 6241820749) (lf 3162371)) (node (lf 11476983971) (lf 117111478853765) (lf 7181492323) (lf 3244363))) (node (node (node (lf 1207006484530044932) (lf 1597596) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 128654538801323) (lf 53331750395977) (lf 7315742821)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 48934106505241) (lf 1859763)) (node (lf 12819095707) (lf 11732696719620923834398) (lf 69825498701855) (lf 3293455)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 486445941139456036) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 1490951) (lf 1597587) (lf 1597587)) (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 1187975) (lf 123156577386536) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 14430150867) (lf 13503584176538449985582)) (node (node (lf 18143619751945) (lf 125357748158536) (lf 18143619751945) (lf 18143619751945)) (lf 105015642742935) (lf 119311307448473) (lf 7315628093)) (node (lf 106113677910169) (lf 141300197744825) (lf 53332690051153) (lf 3162407))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 5436448837) (lf 15638257893)) (node (node (lf 2951695242168969035784) (lf 139649520484396) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040583343) (lf 414379549934518292) (lf 17248919785)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 16846151899) (lf 140203773386943)) (node (lf 2617548835) (lf 1613893) (lf 123709622460577) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 13892780056) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 15906480269) (lf 7449960491)) (node (node (lf 1812127763) (lf 1491023) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 9076798002144061571222) (lf 811091)) (node (lf 2214846487) (lf 4362575917) (lf 121510733455517) (lf 3252619)) (node (lf 1351717) (lf 125907840311429) (lf 15772459235) (lf 3178833))) (node (node (node (lf 95118293049477) (lf 14228357204) (lf 95118293049477) (lf 95118293049477)) (lf 33538393350181) (lf 123709085556937) (lf 7315693613)) (node (node (lf 10256777031044682629126) (lf 126456722931776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282405043) (lf 53332287332377) (lf 1040503)) (node (lf 14966841503) (lf 140200686117039) (lf 105784551419033653416149022) (lf 3227925)) (node (lf 95119098552453) (lf 3837319128084159971396) (lf 125909316706469) (lf 3260783))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 119310502125765) (lf 8707908163813707907236)) (node (node (lf 918828892453707908) (lf 17046929534) (lf 918828892453707908) (lf 918828892453707908)) (lf 3984766962290204688420) (lf 123709085524113) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 14228676692) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 53332287234073) (lf 7986798679)) (node (lf 53330676293663) (lf 1144019871287591070) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 2483101701) (lf 1597575) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1695949) (lf 1908841)) (node (node (lf 1433735) (lf 12215222316) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 14698569875) (lf 16040911023)) (node (node (lf 88520954929289) (lf 14362001487) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651826838) (lf 1008925627771322520) (lf 7248511036)) (node (lf 123705863938201) (lf 141300197695649) (lf 436900847076180000) (lf 3326247))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 468400752277356552) (lf 7315628109) (lf 128108608430249)) (node (node (lf 10805715081) (lf 1474639) (lf 10805715081) (lf 10805715081)) (lf 35737416622121) (lf 118761551708356) (lf 15638077617)) (node (node (lf 119857371906203) (lf 125358687682646) (lf 119857371906203) (lf 119857371906203)) (lf 864792845361676440) (lf 1810525) (lf 9445881518900173848766)) (node (lf 6644097059) (lf 55531042021381) (lf 9445746397716005126304) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 3154468899) (lf 778319) (lf 15906726059)) (node (node (lf 10403111059) (lf 15302312036) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 53332287348821) (lf 2023651)) (node (lf 4228112407) (lf 4362592303) (lf 1008927827197329612) (lf 3227913)) (node (lf 55528088969221) (lf 8412670172895966150788) (lf 8634112179769926238370) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 1278087) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 128107132035269) (lf 1892455)) (node (node (lf 647185) (lf 105564391079976) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 1728595) (lf 130307497500845)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 12148162724) (lf 119311441764553) (lf 16577781975)) (node (lf 53330676293649) (lf 35738356162593) (lf 140202699612375) (lf 3178785))) (node (node (node (lf 4630814725) (lf 1105999) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 1794255) (lf 7047274569)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 119309428007049) (lf 15301640271) (lf 119309428007049) (lf 119309428007049)) (lf 101717107974297) (lf 6241869851) (lf 69826907979838)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 141302345490653) (lf 3178801))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 15906513101) (lf 15638012073)) (node (node (lf 14027071633) (lf 15033860192) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 4353854988144777773126) (lf 1071986469257216176)) (node (node (lf 121506840682637) (lf 126458870415456) (lf 121506840682637) (lf 121506840682637)) (lf 4094058539) (lf 53332555767885) (lf 141304358772929)) (node (lf 11476967587) (lf 117111747322053) (lf 6913040483) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 1474716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 1827023) (lf 16846250155)) (node (node (lf 46730922074117) (lf 109964048269376) (lf 46730922074117) (lf 46730922074117)) (lf 12953460905) (lf 6510288983) (lf 2056403)) (node (lf 12819112095) (lf 69823350956063) (lf 53332690034719) (lf 3211535)) (node (lf 95119098552483) (lf 12027736546106405347334) (lf 55531981545509) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 11543830572) (lf 1204359) (lf 1204359)) (lf 25841275035683) (lf 8560226109437932765320) (lf 4353900032388126785574)) (node (node (lf 647199) (lf 13892911144) (lf 647199) (lf 647199)) (lf 1062946280693858444) (lf 6107619411) (lf 69826438324271)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 119311441666201) (lf 17114816747)) (node (lf 88521357631641) (lf 35738154827808) (lf 9371954918371161129118) (lf 3178789))) (node (node (node (lf 13221601413) (lf 14362001415) (lf 13221601413) (lf 13221601413)) (lf 8486322021408760414342) (lf 1925339) (lf 7047258153)) (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 414379549934632980) (lf 16040927441)) (node (node (lf 972878684850667656) (lf 17046683727) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703145) (lf 16846135515) (lf 140204578824383)) (node (lf 7084274890716363292816) (lf 1630403) (lf 141302345474257) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 13758931085) (lf 7315742819)) (node (node (lf 1543675923) (lf 12886392896) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 122610110881991) (lf 974947)) (node (node (lf 120956816408716) (lf 139653412798566) (lf 120956816408716) (lf 120956816408716)) (lf 34088887336986) (lf 12839366271999406669900) (lf 3187075)) (node (lf 15235080355) (lf 125907571875973) (lf 6913024035) (lf 3260747))) (node (node (node (lf 86321394720901) (lf 13423050824) (lf 86321394720901) (lf 86321394720901)) (lf 128654538793122) (lf 53331750363153) (lf 59930565189677)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 5973401625) (lf 1728691)) (node (lf 14966579355) (lf 106115691372719) (lf 69825364451415) (lf 3326223)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 468429893160960036) (lf 3178861)))) (node (node (node (node (lf 1597603) (lf 1491079) (lf 1597603) (lf 1597603)) (lf 10847144907794593103878) (lf 647245) (lf 8781695141208057757862)) (node (node (lf 1302673) (lf 125355600674856) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 14698586323) (lf 16040943847)) (node (node (lf 396334361072549908) (lf 126457259802696) (lf 396334361072549908) (lf 396334361072549908)) (lf 7010591510958326464662) (lf 123709622395033) (lf 884828)) (node (lf 123705863954585) (lf 141300197744817) (lf 53332690051105) (lf 3211559))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 468400752277372964) (lf 6241787981) (lf 128108608659657)) (node (node (lf 9731940489) (lf 1491124) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 121510599237843) (lf 15906709681)) (node (node (lf 1270064574955216914) (lf 125358553464916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 864792845495992488) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 2885984291) (lf 55530505183301) (lf 141302345441441) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 7181459499)) (node (node (lf 3422740499) (lf 1695926) (lf 3422740499) (lf 3422740499)) (lf 12953460911) (lf 9076770979996205891734) (lf 811059)) (node (lf 4228128799) (lf 532541) (lf 123709890928845) (lf 3260675)) (node (lf 24741763391523) (lf 125908377182341) (lf 15369789603) (lf 3211601))) (node (node (node (lf 112710479093893) (lf 14362574934) (lf 112710479093893) (lf 112710479093893)) (lf 59926672416805) (lf 14027432137) (lf 7315497005)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 5973385289) (lf 974951)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 105785658228184424664121374) (lf 3277077)) (node (lf 125905692598437) (lf 3837319124235667931144) (lf 130307766132933) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 10200743943) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 110514274869385) (lf 1044961022799544484)) (node (node (lf 139271) (lf 94569274638376) (lf 139271) (lf 139271)) (lf 95119232770189) (lf 14027399313) (lf 15906676941)) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (lf 101167217918116) (lf 6510288921) (lf 17114783975)) (node (lf 35736342700049) (lf 1144019320927797406) (lf 140202833862871) (lf 3195163))) (node (node (node (lf 4630585349) (lf 13422362631) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1679555) (lf 7047274597)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 8043744303020015894674) (lf 17114718383)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 1794139) (lf 2089087)) (node (lf 106113677893777) (lf 869299194036617376) (lf 436900846807679008) (lf 3195179))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 7315496973) (lf 15638241481)) (node (node (lf 11879456905) (lf 1695924) (lf 11879456905) (lf 11879456905)) (lf 35737416605737) (lf 120960574963908) (lf 17248690353)) (node (node (lf 119857371898002) (lf 126458199326806) (lf 119857371898002) (lf 119857371898002)) (lf 4228358195) (lf 53332555817045) (lf 9408965512754617893054)) (node (lf 6644129827) (lf 11953868503918762827780) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 7181000739) (lf 909391) (lf 16040943843)) (node (node (lf 14161240211) (lf 15436529766) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 48934106603593) (lf 2023635)) (node (lf 6375596055) (lf 4362592287) (lf 1826911) (lf 3178765)) (node (lf 55528357404677) (lf 1630279) (lf 1876069) (lf 3342675)))) (node (node (node (node (lf 1204357) (lf 11274616839) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 253959) (lf 13087604776) (lf 253959) (lf 253959)) (lf 1062946280693907620) (lf 5839167571) (lf 1067481769849749676)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12349513892) (lf 119311441764505) (lf 16577781943)) (node (lf 10625612834976808763408) (lf 35738289143856) (lf 140202699612319) (lf 3211553))) (node (node (node (lf 11074084997) (lf 1695879) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1925327) (lf 7047274537)) (node (node (lf 2214731785) (lf 13892943916) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 46734814781461) (lf 16040960233)) (node (node (lf 828750302635278472) (lf 15302516836) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288719529) (lf 423388948615282714) (lf 69826371108926)) (node (lf 123705863905425) (lf 9445602264933327044768) (lf 123710025212065) (lf 3211569))) (node (node (node (lf 22541666164741) (lf 12080840728) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160359) (lf 14027432077) (lf 1049465172316979368)) (node (node (lf 14027202705) (lf 15302295652) (lf 14027202705) (lf 14027202705)) (lf 11215841098488869093392) (lf 4353854988144777773078) (lf 1153052362329948336)) (node (node (lf 87971467575436) (lf 139653010145376) (lf 87971467575436) (lf 87971467575436)) (lf 279256165601591322) (lf 6510321749) (lf 17248821441)) (node (lf 12013838499) (lf 125907840344261) (lf 7181475939) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 1491100) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 1958095) (lf 9224444023324234498218)) (node (node (lf 1243006692703223812) (lf 12885549120) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 11879653521) (lf 53332287348761) (lf 2056371)) (node (lf 14966595743) (lf 8523341871) (lf 69825498701911) (lf 3244303)) (node (lf 99517145063587) (lf 12027736550504854511622) (lf 59930162274341) (lf 3277151)))) (node (node (node (node (lf 1335431) (lf 1474567) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 8560262138234951729288) (lf 4353927054535982366758)) (node (node (lf 647215) (lf 116559507521576) (lf 647215) (lf 647215)) (lf 1433647) (lf 5839151123) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 123709622493385) (lf 17114816731)) (node (lf 106113677910173) (lf 106115691389105) (lf 9371950412022486253726) (lf 3309861))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 57731139051561)) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 396363501956268052) (lf 16040927409)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 14832853147) (lf 140204578693311)) (node (lf 8265006124671624741008) (lf 1728707) (lf 141302345474209) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 15906611405) (lf 7315742763)) (node (node (lf 3422724115) (lf 1597622) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 9076798002144061571270) (lf 974931)) (node (lf 120957017759884) (lf 32988704620570) (lf 123709890978005) (lf 3195139)) (node (lf 12013887651) (lf 125908377247941) (lf 7181459491) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 1278031) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 12396576851988690042896) (lf 7315742765)) (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 53332287332425) (lf 1126035161941164210)) (node (lf 12819095703) (lf 106115691372703) (lf 69825364451359) (lf 3178773)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 486445941139210276) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 745551) (lf 9076843046387410583718)) (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 14295916691) (lf 17114718443)) (node (node (lf 396330512580509704) (lf 139651399532616) (lf 396330512580509704) (lf 396330512580509704)) (lf 9076653869361651925158) (lf 1008925627905638600) (lf 884796)) (node (lf 123708011454623) (lf 141300197744801) (lf 53332689952801) (lf 3227943))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 3837138962656239321096) (lf 7315529805) (lf 128108608659625)) (node (node (lf 10805715085) (lf 12886376512) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 119311307530437) (lf 17248919761)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 864792845495992472) (lf 14698569883) (lf 9445881521099734106302)) (node (lf 3422855203) (lf 55531042054213) (lf 9445746397716005191888) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 1695823) (lf 495455339820105770)) (node (node (lf 5570224147) (lf 14228570196) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 9076798002144061472918) (lf 679987)) (node (lf 6375612447) (lf 499757) (lf 123709890928797) (lf 3285391)) (node (lf 55528088969251) (lf 8412670172896167502018) (lf 15772475619) (lf 3244369))) (node (node (node (lf 112711552966797) (lf 15033663584) (lf 112711552966797) (lf 112711552966797)) (lf 59927477755949) (lf 15101206733) (lf 13429720636300764741676)) (node (node (lf 118207768879251) (lf 13423370312) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 48933972287513) (lf 974935)) (node (lf 1318945) (lf 140200551833775) (lf 105785658223678075989245982) (lf 3211543)) (node (lf 99517145063557) (lf 3837319128084159971336) (lf 128108474179749) (lf 3309935))))) (node (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 119311039013063) (lf 1062975421309026468)) (node (node (lf 253969) (lf 12080971816) (lf 253969) (lf 253969)) (lf 97318390243469) (lf 15101206673) (lf 15906676909)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 12349513906) (lf 5973286937) (lf 17114783959)) (node (lf 53328528744465) (lf 1581121) (lf 123710025162911) (lf 3277083))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 1794253) (lf 57731273498697)) (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 1744981) (lf 140203773485287)) (node (node (lf 119309428007063) (lf 15033172047) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719541) (lf 6376104027) (lf 69826908110942)) (node (lf 123705863938193) (lf 1153027620231119024) (lf 436899747296051232) (lf 3309867))) (node (node (node (lf 1368199) (lf 10470227992) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 14027432133) (lf 15638241449)) (node (node (lf 14026940553) (lf 14228553812) (lf 14026940553) (lf 14026940553)) (lf 26941055115281) (lf 120960776315076) (lf 1153052362330144976)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 4228358187) (lf 6510321755) (lf 17249067233)) (node (lf 3615787041520735256611) (lf 11953940561512800755716) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 11275567144) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 1712335) (lf 16040943787)) (node (node (lf 945853788618670227) (lf 17047142526) (lf 945853788618670227) (lf 945853788618670227)) (lf 11879686289) (lf 5973401685) (lf 2023603)) (node (lf 10805829787) (lf 8523358271) (lf 53332690034775) (lf 3326221)) (node (lf 10773096719422698307588) (lf 56630687899719) (lf 59930162520133) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 128107668971721) (lf 4353927054535982596166)) (node (node (lf 385031) (lf 109962437656616) (lf 385031) (lf 385031)) (lf 1062946280693907596) (lf 6107603027) (lf 1957999)) (node (node (lf 7896026205551489900678) (lf 13422420040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107957927) (lf 123709622509769) (lf 16577650871)) (node (lf 10625756950164884619280) (lf 35738289143840) (lf 140202699579551) (lf 3277089))) (node (node (node (lf 13221568645) (lf 14227767303) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 1794243) (lf 57731273269289)) (node (node (lf 3288473609) (lf 116559775957036) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 51132995510293) (lf 16040960209)) (node (node (lf 972865490711134344) (lf 15435874383) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115288719513) (lf 14967087323) (lf 141304358985967)) (node (lf 123708011454617) (lf 1153027619828400288) (lf 123710025179297) (lf 3260721))) (node (node (node (lf 22541666230281) (lf 12215058456) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 14832738501) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 15436513382) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 4353827965996922093590) (lf 1153052362061512880)) (node (node (lf 990879889489084556) (lf 126459138850916) (lf 990879889489084556) (lf 990879889489084556)) (lf 34088887402538) (lf 6510321741) (lf 141304291655872)) (node (lf 15235063971) (lf 125908377215173) (lf 6778806307) (lf 3195211))) (node (node (node (lf 1207006482650996740) (lf 12886179904) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 95669055742114) (lf 1712209) (lf 1941613)) (node (node (lf 1243039678052057092) (lf 13893107776) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12953460881) (lf 5973401673) (lf 1859795)) (node (lf 10671579287) (lf 8523341855) (lf 53332690001951) (lf 3260687)) (node (lf 125905424130211) (lf 127008023060679) (lf 486445941139456068) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 1474695) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 9961593105864873607174) (lf 117659019165736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 12470404365078758055954) (lf 13503516619794991923246)) (node (node (lf 18143619768329) (lf 123158724870216) (lf 18143619768329) (lf 18143619768329)) (lf 105015642841239) (lf 123709622493337) (lf 139654822969562)) (node (lf 123705863954589) (lf 106115691389089) (lf 1843297) (lf 3326245))) (node (node (node (lf 882795696314450053) (lf 15033171975) (lf 882795696314450053) (lf 882795696314450053)) (lf 1384489) (lf 1679437) (lf 7047028777)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 414377900465750036) (lf 16040730801)) (node (node (lf 972878685320454280) (lf 117661971955796) (lf 972878685320454280) (lf 972878685320454280)) (lf 101716973658265) (lf 14967070931) (lf 140204310257855)) (node (lf 1335331) (lf 1859779) (lf 141302345441489) (lf 3309887))) (node (node (node (lf 79791760533807327459983364) (lf 10201194520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 14832738445) (lf 7449960547)) (node (node (lf 5570207763) (lf 13423263816) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 8191327264458147414166) (lf 974899)) (node (lf 2214846491) (lf 34088216248346) (lf 123709890977949) (lf 3227907)) (node (lf 8338730055520019054755) (lf 117111747289221) (lf 15504023779) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 1695900) (lf 112710479126669) (lf 112710479126669)) (lf 59926403964965) (lf 12396644407632502292496) (lf 7315693645)) (node (node (lf 10256524826167014998022) (lf 125357211287616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 417811) (lf 6510288981) (lf 2023543)) (node (lf 14966579351) (lf 140200686117047) (lf 69825364418591) (lf 3195157)) (node (lf 99517413531813) (lf 1646665) (lf 130307497681093) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 876623) (lf 9076870068535266164902)) (node (node (lf 1695889) (lf 139649252048936) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 14698602707) (lf 16040943791)) (node (node (lf 396334361072549896) (lf 14227767375) (lf 396334361072549896) (lf 396334361072549896)) (lf 9076653869361651925142) (lf 977398781112287384) (lf 753724)) (node (lf 88521223381137) (lf 106115288670369) (lf 53332555735073) (lf 3260711))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 468396903785332744) (lf 6241755205) (lf 15638257865)) (node (node (lf 11879456909) (lf 1597620) (lf 11879456909) (lf 11879456909)) (lf 26941189365801) (lf 990910679573217476) (lf 17248919729)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 833265998702641304) (lf 16846119067) (lf 9445881521099733975230)) (node (lf 6644080675) (lf 46734143692805) (lf 8302034753247350751392) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 3154485291) (lf 663631) (lf 16040960235)) (node (node (lf 5570256915) (lf 14362787926) (lf 5570256915) (lf 5570256915)) (lf 97318390276241) (lf 9076798001593970114710) (lf 64877763379250)) (node (lf 2080595991) (lf 4362575917) (lf 123709890863261) (lf 3326211)) (node (lf 24741763391493) (lf 7822338331541218279556) (lf 15504007331) (lf 3260753))) (node (node (node (lf 918820095555379332) (lf 15302099044) (lf 918820095555379332) (lf 918820095555379332)) (lf 59927477723173) (lf 14027432081) (lf 15906726117)) (node (node (lf 100615985504407) (lf 1597519) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 5973385241) (lf 8523800679)) (node (lf 35736342749209) (lf 140200551833759) (lf 123710025195735) (lf 3227927)) (node (lf 125906229469349) (lf 3837319128084159954952) (lf 1062977070778040516) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21724aac3cf097d 0x724abc4eb0a0a 0xef425844318862 0x1904112825a92b3) (w 0x7b40fe801c92b7 0x257e0d483aa92bb 0x25860d381970151 0x258e38987150869)) (q (w 0x19324b2c1f70609 0x1eaa4b3c1f7040a 0x25c16687691002 0x1c724b5c0b312d3) (w 0x1d843af496d86b6 0xbb4367475f8012 0xaf41c6496f890e 0x25ce337871c92e3))) (q (q (w 0x10843ab87ff0fa1 0x127c26f49758012 0x243ac875692ef 0x1d54401876a8eaf) (w 0x178a3acc009012e 0x5c1064979839e 0x31c368497b801a 0x25f632382ed04ba)) (q (w 0x172c4bfc1e10be1 0x260e03a82929303 0x25f24c2c4870b85 0x6241c7497d83fe) (w 0xa3c0e58272930f 0xaf436849898526 0x1a1c10286009317 0x263e17283aa931b)))) (q (q (q (w 0x1dca4c8c075019d 0x1f2c3b9c0970ec2 0x26562a1871a9327 0x265e11d81d90c01) (w 0x13024ccc62d1235 0x126426a499b893a 0x267e2798914933b 0x13624d0c1710a81)) (q (w 0x159439349a38932 0x269e2b685a2934b 0x26a62eb863d0c31 0x136a4d5c2fd060d) (w 0x157426049ad8932 0x1bbc25e8604935f 0x26ce40187ce9363 0x25c21089b58ed6))) (q (q (w 0x1e7e3fd879e936f 0x26e619a83371115 0x25724ddc6451199 0x39a4aec8fd104e) (w 0x12042e349bd893a 0x20c449080a8937f 0x270e37784be9383 0x271646081ff1231)) (q (w 0x22f2481c9030039 0x1e924e3c3370672 0xbac45247a59006 0x200c3c249c985c2) (w 0x272e1f7861c8f0b 0x1b424e6c70709b1 0x1a1c17284810e9a 0x274624684b4939f))))) (q (q (q (q (w 0x1bbc26149d389ce 0x275e24d84c093ab 0xc124ecc2fb0609 0xb5c05449db83da) (w 0xb5c110825a93bb 0x27861b9831a93bf 0xaac4f1c16b0151 0x87417f831a93cb)) (q (w 0x27a6373832293cf 0x8844f0c9e106e6 0xddc384873c93d7 0x172c31285f293db) (w 0x87417f832093df 0x27ce1e7860493e3 0x27d647c89ef11ed 0x1c724fbc49d0985))) (q (q (w 0x1c2c26d49f98cf2 0x1fec3e449fb87de 0x27f635280a88f93 0x21724ffc22504b1) (w 0x1bec37e886307de 0x1c241bf831e9403 0x7dc170825c9407 0x281e0f8830a940b)) (q (w 0x962504c5d70bfd 0x7ec12e4a0b83de 0x8840544a0d85c2 0xde41bd80a8941f) (w 0x11e623c85c69423 0x1caa509c6ef0981 0x1d843eb4a158ada 0x285e24c84c08ec3)))) (q (q (q (w 0x136250cc54d0971 0x1c1c39f4a1b8dd6 0x12042df4a1d8b0a 0x288617583a4943f) (w 0xc7a32dc65b06ad 0x7fc1844a238e12 0x289e3e78420944b 0xc7a514c5db0c01)) (q (w 0x152425b4a2b8e1e 0x1a1c30444b7891e 0xf3c517c1fb145b 0x28ce1e785fe9463) (w 0x96a51ac5430989 0x1b3a51bc2b7055a 0x1caa51cc6a505b2 0x2c41fc4a3b8dae))) (q (q (w 0x12342664a3d87f6 0x5cc29d8592947f 0x194432b85ee9483 0x8e40dc82189487) (w 0xfd432183f08473 0x291e4018754948b 0x136a524c5cb0be1 0x1082525c10307de)) (q (w 0x2a23a9c7530f9a 0x2a2526c0c9055a 0xb6c0544a4f890a 0xddc39e4a5185de) (w 0x185c374873c94a7 0x1a84112861894ab 0x17c1e8841494af 0x19fc2ec85fe882b)))))) (q (q (q (q (q (w 0x296e16c80a894b3 0xe3a52ec35f0e39 0x3fc0544a5f82fa 0x15fc24f84d494c3) (w 0x1a6c2ee861694c7 0xdec2c4874294cb 0x1a8438286cf14a2 0x1cec2c283f094cf)) (q (w 0x1a8438289630c2e 0x8041ed860492c7 0xf3c31d860494d3 0xf5425f4a6b8bae) (w 0x5b406480a894db 0x29c6100825894df 0x6ac17483390759 0xfbc31d861c94e7))) (q (q (w 0xc8253ac5d70e16 0xbc1ef4a778206 0x964300860508a2 0x181253cca690402) (w 0x141c08e4a7b87a6 0x5bc0a24a7d80aa 0xabc0e8827294ff 0x2a0e03e82929503)) (q (w 0x1d76210875d0fa5 0xd641c647d38fce 0x2a160ef82428fcf 0x1b42543c21d0639) (w 0x48c1294a898c96 0x2a3631e86009517 0x254a547c14502a1 0x1540904a918df6)))) (q (q (q (w 0xc7254ac4fd1527 0x40c18f4a9786c2 0x13d41de84b89533 0x17cc36c84b489eb) (w 0x29fe0718a7e9537 0x17ba54ec10309b5 0x12342584a9f8b96 0x1f463e884209543)) (q (w 0x1802551c1090641 0x114c3034aa58c72 0x2aa6102830a954f 0x2aae0ff83330609) (w 0x2ab61e686450bfd 0xc72557c48d0965 0x40c0994ab1844a 0x2ad60b981449567))) (q (q (w 0x183a55bc2c50725 0x1dac04b4ab98b96 0xb8c16980a88ed7 0x2af61f386129577) (w 0x25d255fc54d0965 0xc72560c5d10ba6 0x1bcc2614ac38dc2 0x1c7a563c309158b)) (q (w 0xad44f14ac986b6 0xff24f1c321063e 0x14542634acb88e6 0x142c2604acd8aba) (w 0x1f5c2104acf8932 0x2b46199830c8faf 0x131426384990a41 0x26d64da809695a7))))) (q (q (q (q (w 0x1bd24f5c32d13d5 0x185a56ac7050bbe 0x1d8a56bc7050d42 0x3c426747638ffe) (w 0x2b6e034825a95b3 0x26d6210815b1369 0x223dfc7ff0f7d 0x132a3a8c8010ea2)) (q (w 0x96a56ec4930ace 0x2b861768adf80ce 0x29c2571c5d715ad 0xba41d74a7180c2) (w 0x2b9e219856295cb 0x1b3a574c48d099d 0x1802575c46d08ce 0x191c576c67f0bb2))) (q (q (w 0x1d0c370874095df 0x1d0e03180ce8e83 0x2bc61be837f0151 0x23e24eec2e913b9) (w 0x188c31686c70d42 0x26664cc888e95e7 0x2bd61d883b30821 0x266431b862b1139)) (q (w 0x2bde375873a9333 0x11a4533847d12c5 0x186456b80470766 0x1c143a586390bae) (w 0x12430f49638d42 0xdcc0544af9808e 0x1a3c4d24afb86ea 0x2bfe07884cc95fb)))) (q (q (q (w 0x1352548c6f91521 0x2a2298c5310a5e 0x1a3c3944b0182ea 0x197c21a4b0386c2) (w 0x197e36786d108aa 0x4b2582c2210639 0x3fc5074b0781f6 0x1c7a507c31f063a)) (q (w 0x175c3014b098a86 0x12b42f9460383f6 0x139c25844ad8db2 0x12045794b0b891a) (w 0x143c50d873e95e7 0xeaa50dc7070b0a 0x2c3650880a905a6 0x2c3e34e86810d99))) (q (q (w 0x2c4631f86a10d9d 0x197a1f1c3b107c5 0x1a24366465f95ea 0x2c4e3a683ae95eb) (w 0x237a4c8c4851321 0x13fc42f4b158dfa 0x1be44734b1789ee 0x29563508a549633)) (q (w 0x13723b7c7fb0edd 0x137258dc70b07de 0x2c2a26bc4d70dca 0x119c2e244dd8772) (w 0x1a9c39e4b1d88d6 0x27404d8384963f 0x1da4400878a870b 0x2c8604b818d0f17))))))) (q (q (q (q (q (q (w 0x1b223c5c78b012d 0x12c2591c7490d42 0x15cc4db4b25895a 0x1d44c44b278aee) (w 0xbbc24386cc9653 0x112422a86cc9657 0x1bbc375866c8893 0x1b242d986ca965b)) (q (w 0x2cc60348136965f 0xc92599c10309ad 0x11402388450e12 0x2cde376873e966b) (w 0x2ce6387810b063d 0x2cee27384ff10b9 0x1ea259ec32f0751 0x1e3a3b0c4210ec2))) (q (q (w 0x287a3c7c7af0ff6 0x200c3fb47af8a36 0x1f3e21086970f9e 0x264259fc5650e55) (w 0x199c139499180ca 0x2d0609d83548ccf 0x2d0e17382d50151 0x16242e186b70e81)) (q (w 0x2d1e2a6871a968b 0x1614240850f0b79 0x20043f9867c9693 0xc7a3e6c4210f9a) (w 0x1b6c2f847f38212 0x2d36344828e9697 0x75a5a7c6e90c31 0x3244f24b518bb6)))) (q (q (q (w 0x2d4e1de85f493cb 0xa325aac3bd07f1 0x19bc5a34b5784da 0x2d6e3a683aa96b3) (w 0x1fa23aac7550011 0x26ce2bc84211366 0x2bec5aec07502a9 0x24523877c96bf)) (q (w 0x1dbe3b78096948f 0x2d8638583ef0c2d 0x1d2c5b1c5850b81 0x2d9e2e5861096cb) (w 0x2da61bb87490759 0x29025b5c4830151 0xecc1f94a4188d6 0x8ce023823287e7))) (q (q (w 0xfc2355c46d0d55 0xecc1fa43f18766 0x1646235859087eb 0x178a2cac46b0b29) (w 0xedc4bc45e3876e 0xf861d883e092f3 0x12921eec3b107b9 0x11ac2c944a5876a)) (q (w 0x8d602382348b27 0x8c2117c047045d 0x1140874231808e 0x4460228110821f) (w 0x1222086c0450219 0x10c035448988ce 0x1b6021806c80d7 0x29ba1efc3b107bd))))) (q (q (q (q (w 0x11b45264a6f88d6 0x3e601e80f8949b 0xfa223bc45f08ed 0x1041f543e98082) (w 0xfb602083ec87d7 0x15ea02bc03b00ad 0x118c2bc457b88c6 0x15f6231857c8af3)) (q (w 0x11d234bc4650d2d 0x119434c447588be 0x3de01e80f68d33 0x86a10cc03f0431) (w 0x19144e7421b807e 0x277e19689de939f 0x281a506c6471419 0xecc5224b6d85f6))) (q (q (w 0x29263128a48948b 0x105211cc03b0471 0x18f430144158a32 0x2b863258ae08c07) (w 0x2aba4c0c6291301 0x11943e74b6f89ce 0x299e3a58a668f9f 0x197a53cc01114f1)) (q (w 0xcc4507465f95d6 0x263ad8008941f 0x25a3adc76d012d 0x1dc404b47698ed2) (w 0x10863ea8420812f 0x1e6224bc7e5092d 0x20043da476d9002 0x1da640087688ee3)))) (q (q (q (w 0x1ef23bbc8030eed 0x200c3aa47999006 0x1ed64018a268eab 0x1de23dec7ff0f8d) (w 0x1ffc3bf47798ffe 0x1e763ff879c8eff 0x1fe23e3c7fb0fbd 0x1fec00447d58ff6)) (q (w 0x1f7e3f787e08013 0x25a3e0c7ef0f81 0x1fbc21040978fde 0x1d9e3dc87668843) (w 0x1e223c1c7b90f05 0x1ee43c847898f72 0x1e5e3dc87968f23 0x1ea23d1c7b90f45))) (q (q (w 0x1ee43d947a98f72 0xede1db801c8f67 0x721d8c3b10039 0xed400e4425884a) (w 0xece1d9801c876b 0x72217c42f0039 0x23fc00e47b99042 0x1f96480801c8fc3)) (q (w 0x723f7c8fd0039 0x223400e47f9914e 0x1ffe486801c8ff7 0x72400c9090039) (w 0x242c00e480390e2 0x21c6482801c9043 0x72446c8bf0039 0x235400e48a791d2)))))) (q (q (q (q (q (w 0x214e429801c917f 0x10d200ec9070039 0x4421a40198032 0x6e00d84348023) (w 0xfa221ac8230869 0x11841f543e988c2 0xfb623083ec87d7 0xfca3f2c82d0fc9)) (q (w 0x11a41f843f388d2 0xfd623483f487e3 0x1ee21d9c0490765 0x20ac3f047b98072) (w 0x10d641684348fc3 0x1fba411c4691489 0x204c3fc47ef904e 0x1fee40787fa8ff3))) (q (q (w 0x20023ffc8450ffd 0x202c4014801907a 0x202e42088209007 0x240a410c83510e1) (w 0x205c44648279062 0x21c640f88a6905b 0x214a446c81b117d 0x20e400e4853900e)) (q (w 0x1fe019807e803b 0x209a453c3b10989 0x1b8c30f48bf8032 0x1bcc262461b8c36) (w 0x23a637584c291ab 0x1b7a47ec5cf0dbd 0x114426248ff8b9a 0x1214067490188aa)))) (q (q (q (w 0x176437a490380ca 0x136438583f2920b 0x140442a44d789ae 0x141c42e49078a0a) (w 0x267c42a490989de 0x141c48e49099212 0x13cc42f490b90ca 0x213a486c9571282)) (q (w 0x2d6a4cfc8e10a0a 0x1dcc3f84a2785ca 0x57429385790166 0x1cac1c7838d0e3e) (w 0x121c3a386d0948b 0x121c3a385c695d7 0x249c41b875896b7 0x2dce37584c096e3))) (q (q (w 0x2dd60b780e30221 0x22625bbc8910eb1 0x185a5bcc9490c66 0x90a5bdc7050d4e) (w 0x11441ef4b7d83c2 0xfb25bfc6050c02 0x12e25c0c4611326 0x6c45f43bf877e)) (q (w 0x6c00c8802917f 0x2e1616287e69707 0x2e1e00c801b0ff1 0x1a5e04b87fd0d2d) (w 0x1ca41ab829f0cb2 0x6400888708cb3 0x444164b898036 0x12ca5c5c01b0032))))) (q (q (q (q (w 0x445c34b8d8922 0x9842e981c6970f 0x13c0c38120971f 0x15a42b889b69723) (w 0x2e560e786f49727 0x2e5e31a83bd1535 0x2e663ad87bd07d5 0x2e4a50ac7011429)) (q (w 0x17ca5cdc47308e2 0x285446f4b9d877a 0x2e8617c8304973f 0x22325d1c2b50461) (w 0x236c00d80110032 0x2e9e0c4887c974b 0x28525c5c8c51715 0x1d4c3ec4ba986ce))) (q (q (w 0x1a3c30b4bab88ea 0xec08e4bad87ca 0x445c14baf807a 0x2e5e27e8b969707) (w 0xc925c4c8ef1711 0x2aea5d8c21101e2 0x2ece1d783a906ea 0x186245fc011117d)) (q (w 0x17c411d85c90422 0xf3431d85fe976b 0x2ee61b7872a976f 0x2eee19083990649) (w 0x2ef624785450965 0x29425dfc3610e51 0x643fd4bc186ea 0x1caa5e1c0110036)))) (q (q (q (w 0x80c1864bc586ce 0x2f0e4498bc2978f 0x17ae36f85eb0969 0x7740f187550922) (w 0x173c25686de9793 0x15c45dc4bcb83ba 0x2f2e17a8bca979b 0x2f3e23284630e4d)) (q (w 0x1caa5e8c78b0321 0xf1a5e9c15b02ba 0x124425984b5087e 0x1da43b587bb0eaa) (w 0x2ee60b28bb897ab 0x1244523ca4701f1 0x15a42964bd7891a 0xe425ecc48f0a8a))) (q (q (w 0x46a5edc2cb030a 0x15e25eecbd31772 0xd8c1c64bdf8fd2 0x3e408e4be18586) (w 0x1e041e38001009a 0x2ebc3b4876f0f76 0x2f961b2838e97c7 0xb3c11d4be782fe)) (q (w 0x4ea0e0c2610382 0x36407c877d0f0a 0x2fae3cd821a97d3 0xae026802b0485) (w 0x1d5a5f6c4410971 0x118c2d24bef85ea 0x23f41e34bf188be 0x1d4c3af87bb05ea)))))))) (q (q (q (q (q (q (q (w 0x196c36f4bf38fae 0xed41db86f48cb7 0x2fde026812097eb 0xc2c18682f90681) (w 0x2fee23a85a697f3 0x90c5fec1d917f1 0x30062b585a297ff 0x300e17c8327060d)) (q (w 0x301601e803b023d 0xbd432c85d30c25 0x15411f4c07979e 0x302e1b38b849813) (w 0x303645982051291 0x8e11d80230481 0x303e0f88a830035 0x304602781850241))) (q (q (w 0xc12609c1630235 0x17c260ac2f9064e 0x6241c94c1783ba 0x306e078831e9833) (w 0x307603a8a110755 0x170a60fc50f11e5 0x1bf451f4c218902 0x2d962878b649847)) (q (w 0x90a612c47d0b85 0x2d8c59d4c27858e 0x22fa614c4e1162e 0x26fc49c48bf9242) (w 0x1d5a615c5051226 0xddc18f4c2d85ee 0x30be38482f9064e 0x1d5a618c0d906a9)))) (q (q (q (w 0x3a40758c339796 0x30de37d860e986b 0x2ffa61ccbb10481 0x1f422d4c3b8232) (w 0x7746168bc8987b 0x30b6619875a9793 0x902619c6f917b9 0x1d5c61fc2430372)) (q (w 0x1340f182429883 0x261457887409887 0x2d740544c458b0a 0x11140374c478b12) (w 0x76c13082830502 0xa0632283de80df 0x184a141c5db0c0d 0x16142e1444587d2))) (q (q (w 0x312e0c2875a9893 0x31361bb83270751 0x2942627c79303d1 0x2a125a2c3ab168a) (w 0x2f041d44a85809a 0x26125e0c327075e 0xd8457d872b0aca 0x314e1ac8ab698a3)) (q (w 0x1bd262ac9d301f1 0x143c2e04c57893e 0x24ac41d89b698b3 0x22ac40889b698b7) (w 0x317e5d789b698bb 0x31862eb863b0c01 0x25d260bc5cf182d 0x2d9446b4c638b9a))))) (q (q (q (q (w 0x2d9658a8b1911c2 0xc2c632c2051145 0x2232634c2f318cf 0x554185807905fa) (w 0x31ae451886d040a 0x31b622f84630b41 0x31be18682870749 0x23dc60b8c630bdd)) (q (w 0x1541fe4c63903a 0x58c0af835098e3 0x274c36e849101f2 0x1e0c3dd83c7096a) (w 0x13427f87d70ea6 0x288e1bb8a2298e7 0x244a2a9c7d30aa5 0x1541fd47d38a0e))) (q (q (w 0xc9c57d8c6e98eb 0xd9c3944c6f80ea 0x1d1c4a84c778df2 0x11dc1fe4c799292) (w 0x2f8c5c087d900aa 0xd3c25a83650ed2 0x1b5c36a86fd0df6 0x2e0627f8c11175e)) (q (w 0x2fe25f1cc0d17f1 0x1d1c45c8c7b840a 0x19c463b8c7917c6 0x24ca63ec6750ca2) (w 0x11944938c770e8e 0x32060c2839298ff 0x20dc4db4c838596 0x321e42189b6990b)))) (q (q (q (w 0x26dc02084cf1365 0xd9c1c7872b022a 0x32143a38c870df2 0x31fc6418c5f0956) (w 0x110c2a48c7d17ce 0x2f8438e871f0a9a 0x17c24d9c4ff06b6 0x31525e4c5cd1792)) (q (w 0x2f245ea83c7000e 0x4843cc877f009a 0x1dac3ad8a950236 0x1ca25e4c4ff17a2) (w 0x2f24349c36d0d26 0x2f2627f8c330df2 0x19743cd86910435 0x1b7c17b834b0eaa))) (q (q (w 0x173462185ef0952 0x4840598bfe8697 0x20744768bc9009e 0x31ec631479b89fe) (w 0x23b407480eb095e 0x274c0798bf297ab 0x1cac0268579091a 0xdb454a811b0242)) (q (w 0x30cc37c8c5f0322 0x1fa43eb879109fe 0x172c5f545798f6a 0x1d5c17b84910dbe) (w 0xac62a4bff9886 0x2ffc62ac1e90002 0x2cc61f82410486 0x2240278121023a)))))) (q (q (q (q (q (w 0x1f443c187970af2 0x30cc3cd87d70f6a 0x23ec37c8bd50f37 0x15242a888f50e8e) (w 0x23b427f871b0a9a 0x318e1ae88a5103a 0x169c2d081810af9 0x1ed43ed87e908ea)) (q (w 0x2ef45b78b9109ea 0x7041ab4c7d89fe 0x1ec43db81dd06e2 0x30b404b87550dae) (w 0x17843364c7f8ed6 0x21c434e871304da 0x178609f813d1712 0x1ed402a87db08e9))) (q (q (w 0x169c0b2856b023e 0x13fc63f81810b46 0x15ae63e80eb01d2 0x1f5c63fc48f0961) (w 0x30fc121875f0bda 0x13c0c385a7016e 0x178405482950ad6 0x1d403c807d0272)) (q (w 0x3a4075815502a2 0x165c3a7872518fa 0x23bc40e88ed09fe 0x4822b5c66f103e) (w 0x1d7c0278c3f0166 0x12441e187d70af2 0x13fc25984b9091e 0x23ac60f8a1e8bc3)))) (q (q (q (w 0x14b41de85650ae6 0x4e43eb848f0962 0x3ac5e581510ebe 0x23ec37c85e101d2) (w 0x19dc2b588f50e8e 0x1c6463d88f70ce2 0xd74452886f18c6 0x15ae40e88ed09fe)) (q (w 0x22942f0cc7b11ed 0x30c250fc6750ce2 0x77c3af8c1f85ee 0x90c5ff867d04ee) (w 0x4740598c3f0482 0x15e4044804f0242 0x1ed43eb86f909fe 0x2ffe21087f50fa2))) (q (q (w 0xd541a781610275 0x1d7c17a86df038a 0x2ffc07480eb0956 0x1be450f87d70f12) (w 0x152447a874711f6 0x1c7438f854d0886 0x26cc476881d0ad6 0x15ae60188e0838b)) (q (w 0xbf41854c318e9a 0x1e400e8c0d18c7 0x1d5c0aa81b7182e 0x249c43e88b30fa2) (w 0x15346184c0d906e 0x1ffa645c71b1913 0x1e418582fd05f6 0x254445c8155040a))))) (q (q (q (q (w 0xbec1854c8d9106 0x238c635c20518d6 0x323e17283a5064e 0x323c648cc031145) (w 0x1be43948361191f 0x19c4649c749191a 0x3256645835d0ca2 0x4ec1b6826306ad)) (q (w 0xf0c5e6875f136e 0x1e243fa867d18fa 0x31b45c887d70842 0x123c24884411862) (w 0x12cc25c86dd0daa 0x55233ec4ff175e 0x220c45c87f598de 0x1be458c8845126a))) (q (q (w 0x55463788e6992f 0x211449a88831172 0x2f641a4872a98df 0xb3c12043498ad2) (w 0xec01f8085011e 0x32663eb87b30ebe 0x325c5e58c6f0692 0xd741c386770e92)) (q (w 0x32763d882ce9937 0x90c01f82a3012e 0xe6418681d9047e 0x169c0c38119191e) (w 0x2f341a487cd087a 0x324c3a48c8d192e 0x13fc1c38c6d1936 0x325433e80eb01d2)))) (q (q (q (w 0x30c4645835d0e32 0x30c65e5875e8cfb 0x71433e8c890e3d 0x22bc63d893a838b) (w 0x1c7433a86710cfb 0x2f12644c8f106b6 0x1d1c49f8c8b8df2 0x1f5c2a385271272)) (q (w 0x1c7c3b984431912 0x2f845f38c830e3a 0x247c41788f106b6 0x324e60188dc9913) (w 0x22f20e2c1c51912 0x1a9c3a24c8986b6 0x326e07c811e992b 0x2a40f982690519))) (q (q (w 0x2e2c0a0813f105a 0x54403a807900fa 0x193c33888cd02aa 0x231440b835d1142) (w 0x301a64fc66f10d6 0x4ec3af836d0426 0x12441e18c5f07d2 0x12e45b78b9109ea)) (q (w 0x13fc37c8bcd0966 0x1ed43e287d70f12 0x3a40758c308f13 0x1be43e687d70f12) (w 0x1ec41678c3e8f13 0x301e3b580970eaa 0xdb439486950cb1 0x4640a88139180e))))))) (q (q (q (q (q (q (w 0x3a407586dd030e 0x10f425c84b10b4e 0xd2464f87890882 0x153437c8bcd0e36) (w 0x1d2417288cb11a2 0x2054461886b0e9a 0xd6c1ae8c891142 0x19444db465989fe)) (q (w 0x2f845f38c8318ee 0x1d343a388bd11a2 0x153422185491196 0x1c7438f88151186) (w 0x7160e288c70cb2 0x19445e982cb136d 0xd9c63b838f071a 0x217c3a388650df2))) (q (q (w 0x1c7c2a684430a92 0x215c4028be10e3a 0x213a32cc85106b6 0x212c42c88070fea) (w 0x153438f835d108e 0x2a6a3c4c74d10be 0x1962618c3c303c6 0x71442d884d0f12)) (q (w 0x12d40ac8bd6838b 0x13fc1de8a7d152a 0x177c11586188cb3 0x328631f87898e1a) (w 0xe32651c7a50ed5 0xe3a652c2c306d2 0x32944db817f06d6 0x32a61628c18994f)))) (q (q (q (w 0x3162655c54d0e3d 0x1f40aa4c598b0a 0x137a656c5811712 0xff424f80f107ca) (w 0x2e24383805514fa 0x120423e851f11d6 0x32b42e185c108de 0x2c3c16a8c46893f)) (q (w 0x17643034cad8b86 0xee41de88f7040a 0x1204475805507fe 0x127c3408cad08de) (w 0x127e40f88ef09fe 0x127c47d86f90f35 0x229443788f517aa 0x15242a888ed103a))) (q (q (w 0x1c6c1ad835d0a9a 0x1e6e27f81c50e3a 0x2d0636e84911681 0x249c642867117c5) (w 0x2f562a885490a9a 0xd4c5f1c38b0241 0x1d5c09d804d0056 0x12d436f82f505ee)) (q (w 0x1d6c3b787871682 0x2e0627f8baf1702 0x4e4656c2f506a9 0x20ec0a8875b0eae) (w 0x3a40758c7b10fe 0x194c32a86711702 0x15242a68719083e 0x31244914caf8aa2))))) (q (q (q (q (w 0x1b7c48786fd0902 0x312625a85e7077a 0x248c658c6a11889 0x183c26588d9125e) (w 0x12d462485e70dae 0x118c22e846508c2 0x2ff454d46d79056 0x1b5e27f86d70952)) (q (w 0x317c36b8c7b18b5 0xe2c1a946d789fe 0x30143d4824104ce 0x1f5c01d803f000a) (w 0x160a88139136e 0x14624c809136d 0x27bc588892e800b 0x243c0ec82870902))) (q (q (w 0x21d41fc8bf902aa 0x316c002845f08c2 0x32bc36b84af18f6 0x2f9c5ea85510a92) (w 0x13fc38c8c8317c2 0x1d5c09d8cac850f 0x1e1c5c080e901d6 0x1dbc32986550ce2)) (q (w 0x22ac4088c5d0eb6 0x15442a4854d0e32 0x2f845f382870daf 0x1d5a143c7191906) (w 0x17cc5eac7d10b9e 0x2fe447b81d90ce2 0x3a407584af18f6 0x21bc47a88a5093e)))) (q (q (q (w 0x71414388ed103a 0x15442a4854d0f36 0x15442a48004850f 0x13fc5f38be11906) (w 0x119463b8932800b 0x1b5c65780049967 0x1c646418be117ce 0x194463b40059966)) (q (w 0x32be33885e08daf 0x1f343e88c3517fd 0x229447d86f9195e 0xa1c00288ed103a) (w 0x15242a6879b0e32 0xfe448740058aa2 0x181c30083b90c8a 0x117c0fa85db050f))) (q (q (w 0x1c244994c3588c2 0x1f8410880e3064a 0x2fe40ec82090476 0x236417c8c3502a2) (w 0x30d661d8c5f10ea 0x17242eb8c37125d 0xa1a61bc46508c2 0x30d2143c46108be)) (q (w 0x2e1462d839306c2 0x2f845f382c51816 0x31ca61ac4ff1906 0x13fc090811b152a) (w 0x3ac03787569877 0x64415f8c3b01d2 0x1e443b387d10ee6 0xbdc3af47678fae)))))) (q (q (q (q (q (w 0xd4c1a8804d04c2 0x5640ad8157023a 0x31ce3eb84ff1876 0x9841aa8161069d) (w 0x3a4075875705ea 0x4720b0c7d118e6 0xbdc074835501b2 0x90c13b81df0ebe)) (q (w 0x1d9c02782c7187e 0x23b440e87d702c2 0x1433c8675186a 0x1c642a685490aa2) (w 0x163cd866f09fe 0x98e1098263038d 0x1b6424885ed0eae 0x12cc25c8c310dba))) (q (q (w 0x7742e78262869f 0x3a4075875705ea 0x127c47a4263869e 0x13fc61988fb18fa) (w 0xc94469434f91da 0x8441b082fd01c6 0x71c1ab88710dee 0x2f2c0ee85cf0382)) (q (w 0x1e409c81b705ea 0x3a40aa81510eae 0x26dc1678c43069e 0x1ecc3e888a5103a) (w 0x90a0e0c8ed0fae 0x4842f6834f8166 0x326a24fc04f0972 0x30fc37e8c358166)))) (q (q (q (w 0x3a407587571796 0x704043804f093e 0x13fc3e8877f04c6 0x1cea0e0c81d11da) (w 0x1c1c639c69d0e26 0x15a42b388fb11e6 0x14b42b28c2111ea 0x54403e81391712)) (q (w 0x12c41de88eb02aa 0x19dc0e08525091e 0x229463d88f70ce2 0x1c7c1ad835d10de) (w 0x13fc0e2879b000a 0xd5c37c8370800b 0xbd42ea82650dbe 0x1e143aa87b70276))) (q (q (w 0x238a0e0c76b012e 0x996496883d0fea 0x14b617e82fb1119 0x9941028c030616) (w 0x21b2132c15500f2 0x99664882651806 0x184a2b3c751189d 0xc9c40c45d58db2)) (q (w 0x76418687d70ebe 0x22e23cdcc170bea 0xc9c62683af05ca 0xde46238c208f6f) (w 0x206c46d88d7144e 0x21b445188e711c2 0xd2c1204c4f8f6e 0x1a4c02781210166))))) (q (q (q (q (w 0xef462786f91792 0xe1c60b85cd0bde 0xd2e27f8baf083e 0xe1c5e88a95189d) (w 0x32be27f8baf083e 0x238447283f712c5 0x1bec5b28b1911c6 0x29f40ac8a94996b)) (q (w 0x284265ccc4f196f 0x236c6238a27130a 0x21b445188e11036 0xa5465dc7b711ce) (w 0xe1c5e48cb9195e 0x2f2627f8baf083e 0x32be37c87b71969 0x124406c83710cb5))) (q (q (w 0x1e4c3b8875105ee 0xffc62740d983d2 0xe1c27f80d90056 0x3666578243187e) (w 0x1e5425a87c1078d 0x183a1b8c1e917ae 0x1e7c1f4821b0d22 0x1b6407c87810f92)) (q (w 0x401584b513a6 0x1b7a1b8c4ff06e2 0x1d4410d82f70ba2 0xac0f487930eda) (w 0x13fc1b883ff0952 0x3641208243187e 0x2d40598caf01b3 0x21c027811d0242)))) (q (q (q (w 0x2ebc1a58bc90112 0x17342f741e989fe 0xa543498cba8697 0xfec4e7882486e3) (w 0xec41b88111076 0xde4647465b8082 0x992349cc8d1976 0x7a60f484af0696)) (q (w 0x1be432cc659189d 0x19623b6c4ff175e 0x2c4232cc4ff175e 0x243c49782e50902) (w 0x317449387719266 0x311c4c2479398be 0x24cc51383791422 0x15e65e785788f3f))) (q (q (w 0x1db45d783870cb2 0x90a3e0c4ff1862 0x2cc17b84910bd6 0x13c3e881210eae) (w 0x30c43b687c10116 0x17ae27f8baf182e 0x236465d8295136d 0x13fc5d78cb90f6e)) (q (w 0x2ebc1c385790edb 0x90a2bcccaf09fe 0x1e540598c3f18aa 0x108408e81210efa) (w 0x22c043804f0f6a 0x15e627f85eb0af2 0x172c1fc87270ee1 0x119423188ab0da6))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c2f7845f08c2 0xfe44e7890e8bd7 0x117c23088ab1256 0x1e5614e87ce8ee3) (w 0xaf41d58bbf0d25 0x70c0df823b0f2a 0x1d5c17a86df1582 0x32bc32d87710fa2)) (q (w 0x12bc2558c0d0bd6 0x7a42bc80e901d6 0xd742a685490aa2 0x6fe27f871d0e36) (w 0x1eec0c88cb7078d 0x1ed43a98c3b0f1a 0x6440ac811c8387 0x1e3461d81c3009a))) (q (q (w 0xd420acc4ff0f6a 0x1b740ad81c382ae 0x5643c684b50322 0x56627f87b51876) (w 0x30dc0f4c2050c0d 0x2d922bcc8ab1256 0x325c1f68c4d18ea 0x2fca2f5c6fd0df6)) (q (w 0x2a6c5cb84a916ca 0x196427f800703ba 0x2ebc1c38bff0f6e 0x236232cc4ff1862) (w 0x196e22e882b1782 0x1c642a685490cb2 0x6fc33c86770ce2 0x30cc63e8cb88cb3)))) (q (q (q (w 0x2ebc3e8826318be 0x13fc259848f093e 0x2f3c307879284c7 0x1194049809518da) (w 0x123c1de826308c2 0x12e424f86d50db2 0x19e427f86590966 0x98e0df86770ce2)) (q (w 0x23604681911809 0x17ac5e58757010a 0x1ed43e887c50f1a 0x3ac074838709fe) (w 0x15342a484af0cb6 0x64633c86770ce2 0x1a8431f82e50d91 0x23941de88d71146))) (q (q (w 0x1bec64b84b10f6e 0x307224fc6d50df2 0x206c46d815505ca 0x1edc637886d1146) (w 0x8ea2f5c6790692 0x209232cc2a3053a 0x1a4e6168b711842 0x1d54121877d1869)) (q (w 0x19643498085009e 0x1cac2b285730aea 0x1b7c62783450e52 0x12c42f385ed077a) (w 0xe1c64c848f0bd6 0x19c424f8bcb0e3e 0x644075867701d2 0x98c0df866f0cf2))))) (q (q (q (q (w 0x1e7c49345eb89fe 0x20ac43a8c6d1156 0x127c2f58bcf08ba 0x19bc33c82630322) (w 0x1b7a0c8c4ff037e 0x32e2131c2f70922 0x2d0224fc4ff1866 0xdc40e0876b0f0a)) (q (w 0xdc45e841c1870e 0xe1c0e0804d0242 0x3620e0c4ff175e 0x47409080b50166) (w 0x98c0e08089009e 0x2ebc3e686530caa 0x36627f8caf093e 0x22c20f8bcf0ed9))) (q (q (w 0x1d5a06cccaf01b2 0x47413b81df183e 0x2cc0278c3f0486 0x2ebc3e88c3b02b2) (w 0x19d432d815989fe 0x15342a4855101b2 0x6440df83870e32 0x238c63588a281b3)) (q (w 0x1edc5df83a88383 0x19440e08371864e 0xee422085790f9a 0x12e41ae86d5091e) (w 0x19bc06c871f0966 0x3660c884ff037e 0xdc436f8c6911c5 0x249a1b8c6510ca6)))) (q (q (q (w 0x32bc1b887cd0ee2 0x2340b0876686e3 0x2363da878d09fe 0x21402782c71881) (w 0x2020b0c7d1011a 0x120455686d105de 0xa1c48782090c8a 0x30dc49383f902aa)) (q (w 0x117c23088751256 0xdc413a867502c2 0x15242a884af0956 0x19bc1c387190a9a) (w 0xa1e07580e909fe 0xa1c38f835d04c9 0x140df819101b2 0x32c449e4005838a))) (q (q (w 0x1bec49f893711ba 0x20c449086f90dfa 0x1345f18c4281b3 0xd4c1aa82f70eae) (w 0xbd447e419184ce 0xa401385f2837f 0xd5436d82f701de 0x3640df82670322)) (q (w 0x151c294852b1272 0xd6c3388679136e 0x1e9c3ad87790886 0x366417891f012e) (w 0x45c0c8c2770485 0x99617b80e106aa 0x642037c06f0ea9 0xbdc13283550232)))))) (q (q (q (q (q (w 0x14a42958a8500de 0x19d416289b70726 0x110c3b580d90cfa 0x1da43b2871d0e3e) (w 0x20bc48f8c8317c2 0x1be478835b17ce 0x1bc27085071855 0x2372037c005038a)) (q (w 0x20c449080d99782 0x160e2800500de 0x19d44308c7b1095 0x70c1c7406f8ce2) (w 0x42c4fe419186ca 0x3c4611885d188a 0x201c17c8709064a 0x15ec108884f10b2))) (q (q (w 0xd841b3824110ca 0xb2c1c9838d015a 0x2f8440289b70156 0x215c3da87e910be) (w 0x99c0ab83528387 0x6445c2838f05ea 0x1f5c3d481c306ca 0x1c740378be110ae)) (q (w 0x1c7c2a885490a9a 0x1be42d885106b6 0x170443285651915 0x217c03784e11852) (w 0x21441ad871f0a9a 0x2f04427406f90b6 0x1bc42c880702af 0x1d52002c1c5000a)))) (q (q (q (w 0x3a4075813b195a 0x194c32a86711702 0x2f9c3b589b70f0a 0x15242a88c8317c2) (w 0x205446188bd0a9a 0x231c644871f0e3a 0xebc5af833e80df 0x231443582e50756)) (q (w 0x1bc1ae88a1102e 0x31420e1c1c5000a 0xcfc1bb88d10df2 0x205c1728a27075e) (w 0x3ac0b04265918a 0x19e433a815901d2 0x15442a4854d0e3a 0x99445041598e3e))) (q (q (w 0x230c2a688cb02b2 0x1bc1c381c30e3e 0x1446381c5000a 0x25fa002c005109a) (w 0x320c653406f8b9a 0x586171898282b3 0x2294343820518c1 0xd7447b88eb11f2)) (q (w 0x175c4c641c386b6 0x99647b88f9038b 0x1a8436342879366 0x24644a78b790902) (w 0x1b5c4a842e38c46 0x31ec49582e30f9a 0x15443378265050e 0x1c7c38e854d0a92))))) (q (q (q (q (w 0x18b40e1862304ea 0x2b8a132c6330c6e 0x245c4a5828787de 0x127e3a383719282) (w 0x1c72255c3ef15ad 0x18cc31b862d0386 0x15e64d988f68973 0x8242f5c08102a9)) (q (w 0x175c63080ab155a 0x21bc4528a1f011a 0x26cc47688eb11f2 0x15e433785490aa2) (w 0x70c13284b91956 0x1431986370c5a 0x18dc31681c30e3e 0x25122bcc0050c66))) (q (q (w 0x143c2e3465b98b2 0x253448e89470902 0x1a4e4938c848cfb 0x1b2424382a905e1) (w 0x175c35086190d8e 0x23ac57988f48dab 0x19d434946dd8c6e 0x1c1436a47679166)) (q (w 0x20fc33a89b68dab 0x1d9c36a88b7125e 0x1b746418be117ce 0x18dc319862305c6) (w 0x22e2171c66f0c5a 0x321a36bcc5d0dae 0x32cc36b8c0b0cea 0x1b5e6418be117ce)))) (q (q (q (w 0x1b1a36ec68f0e4d 0x30843b3c6f915fa 0x23ac47d88f50902 0x18dc31182e30dae) (w 0x196c4cc42e38cde 0x154417184b88cb7 0x18b40e1854d0a92 0x15e438f86330c6e)) (q (w 0x18dc31681c304ca 0x217a132c0050c66 0x12e63a382e39956 0x12e42bccc0b10c9) (w 0xd843a044b990a2 0x12342658b850aca 0xf9450083ef10ba 0x15e461486a115ae))) (q (q (w 0x175c4c6884b0972 0x218442a886310a2 0x18cc31181c304ca 0x70e002862d0c6e) (w 0x20f443f87f50381 0xc2a0e0c275125a 0x8144c682658de2 0x70631181c10973)) (q (w 0x32422bcc35d0e3d 0x153438f86d786ba 0x17ae05585ea8edb 0x3184556808d0412) (w 0x21f438e866f0cea 0x175c38f85490aa2 0x2de448b894b06ba 0x7043b688b3124e))))))) (q (q (q (q (q (q (w 0x18dc31683870e9a 0xac413941c18c66 0x1a1c14685db0bb2 0xc9c4718205131a) (w 0x188c17283ab075e 0x239414388d68ee3 0x10043634287962a 0x20f45e088e28f27)) (q (w 0x1204533479b925a 0x22b445488b71166 0xb6c117479f9026 0x180430c86c903ea) (w 0x1ea62eb86a10e0a 0x30845a287390d8d 0x252c42089310902 0x1c7433787a91332))) (q (q (w 0x188c626879f06ba 0x1be437e867c8f3f 0x308432889a48cfb 0x22a445c88b30f9a) (w 0x17ac04647a99156 0x220a046c92710fa 0x1a3c040872702aa 0x1b44363856505de)) (q (w 0x2ab404684811842 0x2363008209070e 0x21cc1ef845302a9 0x17fc3008209011a) (w 0xb6c355408d8cfa 0x252c24086d10d8e 0x2342eb85d91332 0x15242a887a90cea)))) (q (q (q (w 0x19f438e871f0cde 0x1db43cd879f0dae 0x18cc31181c10ee2 0xb8a046c62d0c6e) (w 0x212c1ae81570e9a 0x218443185d7131a 0x70c046880710b2 0x1431686330c46)) (q (w 0x32a464988f0811b 0x175c4c688af06ba 0x160445f4157927a 0x1b5461086850cfe) (w 0x302c49f41c18e8e 0x70645788f10382 0x24e40e0874d01b1 0x24f42eb898d02ae))) (q (q (w 0x20c442d893b1226 0x18cc311808d1242 0x236002862d0c6e 0x160400c80110765) (w 0x11a462289151842 0x2be43c486850cfe 0x175c35086d515ae 0x1bf414383710cb6)) (q (w 0x6206cc6230dee 0x1a6c01783b1079a 0x185c20b8a630822 0x143c53a83ef0456) (w 0x24744a385d70902 0x2a4458c8845126a 0x55e37b86f90dfa 0x24520e0cc891955))))) (q (q (q (q (w 0x1b1c2348481188a 0x175c3508ad715f2 0xa1c06c86870cb6 0x1bdc311849f06e2) (w 0x55c4a640d98dfa 0x188c37c80d902af 0x127c62c88c881b3 0xfac2bd88d10996)) (q (w 0x1fc43c28c771682 0x1dac32886550f96 0x2f845f389b70ee6 0x232c22185491906) (w 0x205446188c1117a 0x233406c871d0e3e 0x18cc3118c890382 0x36627f862d0c6e))) (q (q (w 0x1bf446884ab1191 0x8ac41641c18df2 0x137c03c80e31176 0x5443858a7507de) (w 0x122c464856502aa 0x10f42588b0b0b42 0x327c1a487cd0882 0xb943438b2311a2)) (q (w 0x230c2a6835d1142 0x175c0e08b4710d6 0x233c65584ff119a 0x273c46541c19182) (w 0x70e1ae88a11182 0x316423588351689 0x2662143c7491842 0xdc41bb828712c6)))) (q (q (q (w 0x1bf465a81570c46 0x23420abc6230df2 0x299c34785650e4e 0x12043a686c70b86) (w 0x230446788cb0cde 0x55c38e8817118a 0x3640e088cd0386 0x18b431b86330c46)) (q (w 0x1404688c7109a 0x133408a85a2800b 0x1234380856d157e 0x13a4557408d8a9a) (w 0x55e27489d081b3 0xbec10282090ff1 0x706183830d05fa 0x12c20e1c5490e3d))) (q (q (w 0x28b2143c5ef0db2 0xadc11742e3840a 0xdc633c897e8693 0x2ca224fc2e5075d) (w 0xae41728a110d3a 0x132c5d687268957 0x15b439345eb8e02 0x16144ce46558e02)) (q (w 0xf3c4ea86048cb7 0xb9c23f8af48cfb 0x3d4079875888ff 0xbfc18083b08dab) (w 0x1c3c08189ac8daf 0x124c24a89748eb3 0xbe419583208edb 0x1be339806e8ee3)))))) (q (q (q (q (q (w 0xc7418f822d14c1 0x2daa339c32f15f6 0x1e6e2e085c70b12 0x183c10b899307d1) (w 0x1ef43e8479f8c22 0x84454b47a987d2 0x1f061768a5a8f6f 0x1fc615a82b70e79)) (q (w 0xec23fac183071d 0x1541ff480787b6 0x20ae37984c09027 0x201a418c5d70c39) (w 0xc2456382fd05f6 0x20f60d28ae4900f 0x183a41fc1890721 0xd41ef484187ce))) (q (q (w 0x1b1c15686aa91fb 0xf4426142ad8da2 0x130c0178132925f 0x258e2ee86f49297) (w 0x12fa4c1c6d90c1d 0x36c07b49938932 0x26ce24684ca81ef 0xe9a47ec8fd0bfd)) (q (w 0x76418549cf9576 0x27f659b831e93a3 0x48408f80e901f1 0x287e10886149403) (w 0xa4c145866304e5 0x29860fc807914b7 0x298e017803504b1 0x26da533c3b90989)))) (q (q (q (w 0x131a548c36906d6 0x2bec4e74a97879e 0x27f24e7c1a5032a 0x1d024fec16902da) (w 0x5dc5014aaf856e 0x1ad452987410dda 0x4b235ac37714a2 0x62c1c94a0382fa)) (q (w 0x151c3e84a538596 0x2afe38f871d0886 0x130a560c5470e3d 0x3ac3aa4af38dca) (w 0xf9c5744af581d2 0x19c40ee897495f3 0x177c15a822e95fb 0x1a8452a8ad70c3e))) (q (q (w 0x13e42a685a28c3f 0x2ca624486d089f3 0x1ed259bc54314cd 0x15ea5a0c5470a9e) (w 0x60408f457b8fd2 0x1d743f6857c8fd3 0x2d7e33a871c968b 0x132a5b2c2e10d91)) (q (w 0x16240544b6b87ce 0x2e063668741090e 0x1209fc13f0a81 0x16925cbc51b0a2a) (w 0x1cf25d6c0b1015a 0x1a84382873b02f2 0x16143a3873a975f 0x1d661f78758977f))))) (q (q (q (q (w 0x293a571c63915c5 0x1802527cb11175e 0x2f262eb868703f6 0x175c53a834916c1) (w 0x2f8e0ca80a897af 0x2fce34d85dd0c31 0x2ffe175833304a9 0x303634d85dd16c1)) (q (w 0x7125f1c1a517c5 0xa6430841c58c72 0x1e743ad4c1d853a 0x30860bb8590983f) (w 0x1cf24ffc33113fd 0xf12614c6a906f2 0x19ca615c7510f76 0x1c1461446738e1a))) (q (q (w 0x1c3c28689ac9853 0x3fc1914c2d8206 0xba416b8afb0152 0x17345ea43238672) (w 0x12d436c85ee97ab 0x30d6338871c9867 0x30de3a48377074d 0x12d425b84911931)) (q (w 0x78433b86710bda 0xa4a25bc1dd03c6 0x2d5a61dcbf905ca 0x14544df4c418d02) (w 0x1143838976937f 0x311621788210766 0xbf4623c335060d 0x27660fa89d8989b)))) (q (q (q (w 0x137a553c459154d 0x11ac236870715ee 0x1c1c62b4af788d2 0x140c0904c4f8e2a) (w 0x27a418d4c5180aa 0x21de43b8b828637 0x8040f783b30c39 0xc0455149e98bae)) (q (w 0x95406282589547 0x3400b820e9707 0x315e17f83b298ab 0xc82634c02f07c5) (w 0x1cfa635c2ff0456 0x131a637c5810e2a 0x5bc0864c778a32 0x1e1c09d835082df))) (q (q (w 0x19c12e47878ede 0x11b4235873a98fb 0x323617e8870990b 0x323e1bc86a50e79) (w 0x3246021804704b5 0x27e23d9c7b30fad 0xbec4ed4c9786be 0x327e22886d093b7)) (q (w 0x184653c20104b9 0x32be34a8728995b 0x2bea658c6ff06d2 0x324418e825b00ce) (w 0x5be071816e9923 0xc82659c35d1141 0xf4c2094cb5844a 0x1754267406180c2)))))))) (q (q (q (q (q (q (q (w 0x32de24e84c48bab 0x96a543c2ff150d 0xc2265cc255005a 0xdf418e4cbb83b2) (w 0xbf41844cbd8442 0x1140238320997f 0x130422783e09983 0x15640084cc38986)) (q (w 0x7f41da4cc58ac2 0x5e42c84cc783da 0x2f8a664c73d0e76 0x332e1d783a706f2) (w 0xc72666ca4109bd 0x25d2667c32102ea 0xffa1ddc3bb0782 0x30d455f4cd188e6))) (q (q (w 0x189c2e58abc99a7 0x335601a88d4957b 0x335e250810909bd 0x10a421883e1196d) (w 0x177c10f861899b3 0xea416b8be299b7 0x16c12e4cdd874e 0x1ac12c405b85d2)) (q (w 0x2ce40544cdf9706 0x1ac4ef4ce195f6 0x1241f8406b813a 0x1ac016825487e3) (w 0x1ae4ef822105ae 0xfe2671c6f119c1 0x18f44184ce58772 0x337441e8afa9063)))) (q (q (q (w 0x8943218c90907b 0x20b2648c6f10dc6 0x29c266ec2ff0602 0x15a43d44a718c92) (w 0x32444e547a98ada 0x338a4e5c2250c86 0x272c30e82e905ae 0x190c386822507de)) (q (w 0x3246387816e9397 0x31f2671c3bd0969 0x1c344184ce785d2 0x1b8c3004ce9844a) (w 0x260e4c184ce8dc7 0x24d400d80190ffd 0x15542ad801a99d7 0x33be1e784c299db))) (q (q (w 0xc22678c0c300d9 0x189c5ce4cf383fa 0x7441184b9d8b96 0x24d40088cea99eb) (w 0x986130835699d7 0xfca1abc1f316ad 0x1241fa43f38092 0x208e024882287eb)) (q (w 0x2e1a03fc45300fd 0x17745bd4b57915a 0x2e1e31f8c0c96f7 0x2a8a606c70f19ad) (w 0x139c6114aa38e1e 0x2ab63428aac9847 0x2a925dbc5d7176d 0x1c3c54e4aa58bae))))) (q (q (q (q (w 0x2efe3838bbe953b 0x323a65ec7091979 0x19246564c8f8e92 0x1863248060995b) (w 0x2e3a1abc68306ad 0x18ec5eb4b8f85ea 0x29563828a5497af 0x1aa4fec37f13f9)) (q (w 0x18f44f4406b865a 0x292e2898a4a93d3 0x29e2130c2f504c1 0x33044f14a7194e2) (w 0x29e64068b7693c7 0x321a5bbc8751891 0x3c5304c499266 0x187e382861e94c3))) (q (q (w 0x20f25e4c6391791 0x118c3d4483d865a 0x272e19689ca8f53 0x2e4a4c1c7031305) (w 0x1c043934b9388c6 0x1e6e58e879a990f 0x1b5258ec463164d 0x118c5cd46d5807a)) (q (w 0x236271808c964f 0x1ad25c0c7471701 0x11b425546b58d82 0x11a4236861a8957) (w 0x11c024861a9737 0x27f638489fc99af 0x1ad2525c70f1495 0x14644ea46b58e12)))) (q (q (q (w 0x17fa67bca33079e 0x1bbc2ff49d593aa 0x33ee3f8832499f3 0x330a5bec63516f9) (w 0x63a662c4c1198a 0xcbc18f478b8f16 0x27b4614822e99fb 0x186c30b86e90bbe)) (q (w 0x15408f49ed8e0a 0x19dc2a389b699ff 0x340661a871d0e3e 0x340e33b854f0e45) (w 0x228c314c62906e1 0x3e2682c5cb1112 0x3e2683c76f0f02 0x342608f812101a6))) (q (q (w 0xea415580c51601 0xc1a580c043075e 0x34c08f4d0b85f6 0x326402a8c511a1b) (w 0xee41e8834b11ae 0x153c46e830b11aa 0x305c38d85430a9a 0x263c470899f02fa)) (q (w 0x7c1c388d912be 0x213c451820305ca 0x26540aa495f8c66 0x2e94292895f0746) (w 0xac419a888911c6 0x19bc34386890d02 0xa2c52d830d15a2 0xb9410180790526)))))) (q (q (q (q (q (w 0x3c1ae88a31176 0x69403981549a1f 0x2656337899480e7 0x34462b085591749) (w 0x15e2689c67f0c0d 0xa0268ac8a30a86 0xa063038601089e 0x345e2ab855f1749)) (q (w 0x235a68cc26b051d 0x188c1dc840b1026 0xe14244440b88de 0x1b3420584c3081e) (w 0x237c34784990d92 0x1c6c3378a150e52 0xccc427899f1112 0x238447383af066a))) (q (q (w 0x2021c2c3611632 0x5c4186814d0062 0x294417282ef072a 0x150c40d88db070a) (w 0xe162b0855d1176 0x263c409c5791145 0x28421c2c543070a 0x346e1d783a905de)) (q (w 0x1cea409c2e51025 0x16844b385650e0a 0x1b340b0846f090a 0xd7433788a30d92) (w 0xeac508871f0e36 0x346c19a899f1026 0x236c1c287130d3a 0x344445d85431036)))) (q (q (q (w 0x228a1c2c55d11c2 0x1c6c1ae866f1a32 0x52c52888138e3e 0x236c1c2819517c6) (w 0xe1668885431036 0x223468ccd0f0e3d 0xc1c4d582fb1a3b 0xe1445d85430746)) (q (w 0x2234018814c9a3f 0xc1c4d582fb028a 0x15446b4d21861a 0x18cc087823f170e) (w 0x81444688e3137a 0x72411981d90606 0x9ac15d828d0422 0x343c38d88a30cde))) (q (q (w 0x213c444814906ba 0xccc1cc88130e3e 0x22ec2a18d21066a 0x29468f83850ab2) (w 0x43e688869f05b6 0x1a5a119c0970ff9 0x237c50a865506da 0x236440c860b0e16)) (q (w 0x90c60e8c068ffb 0x142c46b80550782 0x27bc2e583b90986 0x2ac3fe88e50e22) (w 0x1bd40a6813d0152 0x236440c8669050a 0x764327881b11b6 0x239c58c8bcd1146))))) (q (q (q (q (w 0xa1624e80d10c66 0x13340c38493136d 0x28542b6836d0b46 0x26f4078810711be) (w 0x206403a81490152 0x150c40d88db11b2 0x23845e68d110c9e 0x19ac14241078aba)) (q (w 0x223433b8107051e 0x228c10281f111c6 0x1c6c1ae8d0f0cde 0x213c4cf88890e3e) (w 0xc2c19a83330742 0x2c644708387060e 0x1d24473810f1a3e 0x22ec2ae8d11070a))) (q (q (w 0xbf468e41078a86 0x22ec2a1810705f6 0x238c33c88a2820f 0xa162a18d18821f) (w 0xa0618586f10501 0x61c1c2c04f023d 0xa5407c89b70cd7 0x10cc217827301a2)) (q (w 0x1c4629287d10efe 0x78c25b80e91931 0x26dc1b687290cb2 0x2a40bd80f10cd6) (w 0x19c438881b704d2 0xa0447186770c66 0x158c292852f179a 0xa4c541828d0292)))) (q (q (q (w 0x2341ae88a302c2 0x1c7c38d884f0cde 0xe8c1cc83a11112 0x20641868ad1066a) (w 0xe1c40d88db11b2 0x237427b88bb0a86 0x1c9458c88e1020e 0x18cc32c4161850a)) (q (w 0xd741b687cd0e52 0x1c7c0ec88d9096f 0x1c9458c85430e36 0x1cac15287268e23) (w 0x204e63288e28ffb 0x1c42541c6710cea 0x1c9458c87fd0ad2 0x150c470871b1506))) (q (q (w 0x115c0a647119176 0x14945ec85630272 0x1cac0c389b497b3 0x13c50049b58b46) (w 0x26d42b88b93030e 0x206438887d10efe 0x150c38d8a8311b2 0x13dc5ec808d1176)) (q (w 0x237447087251632 0x19ec33b8812811b 0x234623884e8e23 0x150c083871b0e22) (w 0xa1429688bb02c2 0x2aac087408d9176 0x1dfc500410f83ee 0x15b45c987d10162))))))) (q (q (q (q (q (q (w 0x213c14a85690ae2 0x6845f185a70b46 0x43c444808d02fa 0x206438d8a830e22) (w 0x150c40d88db11b2 0x238408388dd09ee 0x22ec142852d02c2 0x2c603c8292811b)) (q (w 0xa3c23782b30d99 0x5f45f1814b0b4e 0x26da0a5c2e50a86 0x169c0ec8187096e) (w 0x1a3c366846f0616 0x213c39587290ae2 0x2f644c7833506c2 0x228c172814b093e))) (q (q (w 0x206433c86770ce2 0x19bc40d88db11b2 0x1c7c38d8d0f0a5a 0x13dc3928b190a86) (w 0x2384046810711ba 0xd74451408d9176 0x2344718281040a 0x1c7c38d866f1a1e)) (q (w 0x23608388bb0a86 0x7f4296810f0e35 0x150c046888915a2 0x654528408d9176) (w 0x43e3a48ccb1a36 0x228c0a5c35d1955 0x158a142c2e502c3 0x1a943a0852f0892)))) (q (q (q (w 0x127e3a483ab17c6 0x14d40a6807502c1 0x238446e84490ac6 0x19bc25588a282c3) (w 0x5846558b4706ba 0xa1424f83971422 0x2344738749021e 0x237440d88db11c2)) (q (w 0xd74390408d820e 0x2cac33786811146 0x206c46d869d1422 0x6a41d58d170a86) (w 0xa020b0c08d0e9a 0x228c1de88e3040a 0x235c02a835d07fe 0x1b34311846f0902))) (q (q (w 0x343c394868f165e 0x2c6438f871b0cde 0x222427f816111ce 0xcd41998361109e) (w 0x22ec2a183af0756 0x6a43a6810711ba 0xb9468a408d811a 0x2354185408d811a)) (q (w 0x22ec19a8005020f 0xea417581619112 0xc3445d42818756 0xccc45d42858742) (w 0xa0414283a502c2 0xcc018815102e2 0x5120b0c08d02aa 0x23400681510866))))) (q (q (q (q (w 0x32ac26288dc8503 0x2e9429e8d0f050b 0x5443a688e10502 0xa0604681550066) (w 0xbdc3ab867b0fa1 0xd441308b5f0e3a 0x343c29288d91032 0xa041d58361028a)) (q (w 0x3400f816114a2 0x228c40d88db0102 0x2340a8813902aa 0xe6415c86cc82c3) (w 0x1d3414288e084c3 0x51407282610756 0x206c46d8a510152 0xf9c55688d684c3))) (q (q (w 0x27e45af87cf11c6 0x151c26586550ffa 0x138446f871f0ada 0x122c46e84c70932) (w 0x2c641428cab0dde 0x1d243a688e711c2 0x7d41854281886e 0x27e445d88e30743)) (q (w 0x238445182850de6 0x4f444682810b86 0x544451826102e6 0x116403d8453084e) (w 0x2340aa8161089a 0xeba03dc8a306ba 0x206c46d8a510502 0xa041d4426186ba)))) (q (q (q (w 0x1ec1ae826102e2 0x5540a8816108a6 0x30ca03dc8a3011a 0x58631883bd09f6) (w 0x98633f869d0d99 0xa062b283610e55 0xbbc3a689850756 0xdb412f8352850b)) (q (w 0x2d7c2a3854f136e 0x2c641ae8bcd0e3e 0x2ac45188d91032 0x2340a8813900f6) (w 0xa1212fc8e10e4a 0x1ec046825f1632 0x3414471425f8e4a 0xc2c56a81f511ca))) (q (q (w 0x43c45d83330a5a 0x14f438a88db1036 0x5440398141111a 0x97c473807b011a) (w 0x7845a5835080e7 0x188c45d83331112 0x1b3436788e30cde 0x1cc5d2869d04c2)) (q (w 0x43c1d5836106ba 0x4e412f88e70e92 0x5540a880770182 0x236c451807b05de) (w 0x1d82039c08d1036 0xbd413385270886 0x28ec38e871f186a 0x238a03dc35106a6)))))) (q (q (q (w 0x1e403d852d1552 0x2a4473829502aa 0xe640b88b5d161a 0x9d440d88db11b2) (w 0x1ea087c073011a 0xd4c39488e3053e 0x1e4296830b040a 0x1d240aa88e71632)) (q (w 0x23413a88d9131e 0x43c0a8407b80e6 0xc1a03dc08d00f6 0x55403c810f8a5a) (w 0xa1665588dc84bf 0x234039807b04bd 0xa7e046815080f7 0xc01489ef0435))) (q (q (w 0x13c06880ef047e 0x22343bc879d1722 0x7c455f89b70c66 0xc2c54187cd03b2) (w 0x153c03c852d0e3a 0xdb465581550a8e 0x267c444871f06de 0xcd419988e7109e)) (w 0x263c1d288e10e92 0x206403d8361144e 0x1cc172827511b2 0x1ee14f8139011a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522247922920652841),(4,1805962143481249796),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(17,468400752277372933),(21,3837233542096906035205),(43,9740205143287027277828),(45,70124818809616195195641989),(48,8449545644995675234437),(53,70125077104573321095487640),(54,900812294115631236),(55,481942341511651369),(57,869294795184668829),(61,7121262967100609372220),(63,108312365498509),(70,121508988371101),(75,14942214005766452543494),(88,8707655931444088512645),(108,414379000178352148),(123,1252028735968968727),(124,1252047977422446610),(131,990909029164687524),(134,963857191877664914),(135,101167285051524),(136,963870386419851410),(159,75566055071195379098968221),(165,6510256173),(171,391859901389021204),(172,21103644591356310488461676409067347974),(176,486444290798067732),(183,117658147291287),(200,35738154844191),(223,64877964705827),(224,125906430894124),(225,6107603004),(226,127008962420909),(244,8707894651363544965293),(268,1324083581899038754),(269,1324114368627269666),(279,819750800968704162),(280,1035923583082487970),(281,13540261456164526620678),(282,1035927981531652258),(284,1324083581831913481),(303,66497709300378379318722717),(304,9445881512852255801520),(305,64877763403795),(306,15235195044),(320,122608365330550),(321,1062975419295498403),(322,116560447152188),(323,32644834507276465109377092),(335,869294794379337882),(342,77380624464303882124443856),(369,1044961020786155693),(397,855785096552431766),(401,4989982852131919602931171549454470),(420,1076460377775333538),(421,486447590608248900),(423,3837107434709732958216),(427,1058471818326024355),(440,468429893160771625),(450,3246811622151467221009),(464,125906229543075),(472,887298196832829572),(473,109412279795844),(474,950348591616016516),(475,1022406185653944452),(477,2150185509078721673959301611405318),(479,3394597273063909392389),(494,1026937276964864197),(495,954875284611965060),(496,1026932878649892996),(497,1026937276964839556),(500,179226167279687),(501,179227241021511),(502,179227241136199),(504,14362935495),(505,15436677319),(506,15436792007),(517,70427640618884148075241497),(522,8560248627436069265541),(528,1824016129241759820),(530,923326993851793540),(535,986377388634980484),(536,1058434982672908420),(538,128657491853447),(546,807172572763133262769930436646),(570,1513254010118275088),(571,1513262256791060496),(572,77379554481080115515695264),(575,1153052360249286801),(580,1008921229187940496),(587,15052948535398095282194),(594,981902380739747986),(598,3837377677628765667349),(604,127558718234797),(619,67103352950441143751065734),(622,108308070064213),(634,3726679202636424093716),(636,436900846605959193),(662,100067706298500),(664,9076793500193768792262),(681,32040076413534074370113612),(691,30224768970496094926585860),(693,123158255804512),(700,753709),(701,14462814860124271362078),(702,12913288357382577635358),(712,1008928926708973726),(713,1144037465621479582),(714,1144036915530088606),(746,292185285143085369019565654038),(752,58035117842071987956777024),(753,1053968771944571042),(757,4990047236500343923813564195463250),(769,8707903660212067082409),(781,1071984270166769830),(783,77380661339775979484528808),(788,463926293533401129),(810,69826371133527),(812,499956736397221924),(813,77078097811945552831226054),(815,633895425966095133300089233584),(819,131403317862562),(821,3579064689608527888401),(825,571990564950823309456392192134),(830,8560320693277451428004),(841,554629177676250378731163729936),(843,274854729019061305799199555590),(844,1648386740300103726),(853,1144045712696983726),(858,631419847565464346611749888134),(874,215425142586392244015402713092),(875,887309743919513732),(878,131400163311710),(881,1112518865903722660),(904,819754649057599565),(928,1153061708313116862),(929,62870636635070971071570060),(936,1751918947952803844),(937,1751958535203831884),(938,1769933346462285828),(939,1787947744971767812),(940,69823436044575708728975513),(941,14610172612439680614406),(942,1806001730732277836),(943,1841990940500213764),(945,3252489),(947,9445795942809665667199),(948,14351918195407746891782),(949,14462598659850004201478),(950,262469585527588075253608267780),(951,14794640053176776130566),(952,9076622342513851834518),(953,15089787958356128956422),(955,3219733),(956,3252501),(959,3252503),(961,3350807),(962,3219739),(963,14955397134052089004023860286562893830),(964,1071984270166646947),(965,237708063293524588112805756934),(967,2498849),(968,3350817),(969,77380034168492421826535621),(970,4095654622005155168305),(971,3350821),(972,3219781),(973,5192928275965058066074050271379590),(974,3252519),(975,1315893708236805254329856215789287278739849222),(977,3350823),(978,3219755),(980,38387305919409498479984711),(983,8302034753246343725209),(985,1373656166504710220),(986,1769972933713313868),(987,9076626847213795401767),(988,89070240825351),(990,3252551),(991,3252549),(992,927838841360072838),(995,3285329),(996,3285319),(998,32947139744651717431099436),(999,4095654622005155168302),(1000,1783483732595425356),(1001,954873078138699801),(1002,3285359),(1003,1837526928123871308),(1007,3318097),(1008,89070240825423),(1010,113810326306948),(1011,35738289045549),(1012,3579064684110969749512),(1015,900808995714924616),(1016,9445881521099733590183),(1017,74356870862036485904154771),(1018,436884902144081951),(1020,774708206148550700),(1021,756693807639068712),(1022,69826907979823),(1023,1144003375592931454),(1024,1026909785281298532),(1025,89070912028804),(1027,69218973125745250625945734),(1029,1035916984536039526),(1040,963859390498111574),(1041,128107467563177),(1043,954852191243370580),(1045,120960776315059),(1046,98966919331972),(1048,9076838541686392299686),(1054,77378853383189980255592582),(1055,436884902143983641),(1056,35667370430758769427931209),(1065,729666712316706840),(1080,864780198695960640),(1083,128657491853468),(1094,100066430959748),(1107,66498779337624996866474116),(1119,1053962173800874068),(1130,120960574849203),(1140,138003206545604),(1150,584377824689863854081204355237),(1151,531483586680471602),(1152,130306423800013),(1153,7416383839136856023180),(1154,9224480051571094864050),(1155,109961364119641),(1156,117661167190105),(1157,1144024266716463193),(1158,123159664853081),(1175,972894631594893445),(1189,65289853518022462789566597),(1194,8449599696438547857609),(1195,117657945514073),(1196,3726656682439264059465),(1197,8523224525002375504008),(1198,7379512873936181411912),(1199,23386178477850947364714351965923524004722787057705),(1200,8301962670360853979270),(1201,9224480051571229081778),(1202,828761849185280169),(1203,8597218676226257166501),(1204,193133457167108237248782532614),(1205,193133457167108237248983973894),(1206,884801),(1207,9445804950009054306449),(1208,97311141642300),(1209,1941564),(1210,262470492037476315198321115140),(1211,9076798003793328914582),(1212,1053968771944571045),(1213,1026915284316102803),(1214,77379960349964539975245969),(1215,3984965149814423920681),(1216,486445391383207977),(1217,33249297426088779860983830),(1218,9445746397716004733073),(1219,436884902144081945),(1220,8707917141872414662796),(1221,1153051262549884977),(1222,1044961022799421613),(1224,60755016468759768793817233),(1225,990910679707459780),(1226,1941725),(1227,584377824689863794697106169894),(1228,126457260343401),(1229,120960776315027),(1230,9076798002144061595846),(1231,123157517369433),(1232,75566055071195379099230367),(1233,9076798002144061595798),(1234,122604070289518),(1235,4685909894469522219040),(1236,9076870067985375895718),(1237,12349513875),(1238,9076770979996407218326),(1239,1013428677710069917),(1240,8560320693827207323812),(1241,4353854988144777797702),(1243,262470492037476321796196270086),(1244,833265447134036008),(1245,128106594992228),(1246,959364587500781715),(1247,9445746396616023679136),(1248,954858789118541908),(1249,1022438076189417668),(1250,900812845280428104),(1251,101716168220736),(1252,97318120980524),(1253,571993285513613861330126971014),(1254,9408839395470833500310),(1255,5192806948168473227682587933384838),(1256,12148162597),(1257,47834460618772),(1258,8707908163813036957892),(1259,120960977666261),(1260,125906430894243),(1261,101167217844387),(1262,7600927850414539522182),(1263,8560158545546373832840),(1264,7121271975400382447766),(1265,609128765797343324377130909840),(1266,927846538478362758),(1267,7010591510957722460310),(1268,74357461333478982599090322),(1269,869295345141883030),(1270,633902377916810274564417790120),(1271,56631627382820),(1272,9076626847213192241302),(1273,8560320698775009566884),(1274,8486529200179114410020),(1275,118761551593619),(1276,6778486829),(1277,8523368657784919367830),(1278,9445881484811621900447),(1279,70126220757662197494259848),(1281,828746454143139873),(1282,8560118012050081652872),(1283,99517749108899),(1284,1062977070912282820),(1285,70126146975189502417723528),(1286,1031425481348817032),(1287,4989982851225225242723798423306374),(1288,9408767325230800699526),(1289,124809335472341),(1290,69825498636350),(1291,120960776331477),(1292,436897548071370772),(1293,77380661308241986201305238),(1294,9445881521098324631742),(1295,6161744005855139651654),(1296,869299194036560032),(1297,9408708773487305965718),(1298,1031425481885761705),(1300,1062977070777532579),(1301,7932955736791659724950),(1302,1044961020786090148),(1303,1044961020786090153),(1304,8560320691627378450601),(1305,8707908163813708046537),(1306,117112082825309),(1307,8818588603513530818696),(1308,9445881511201578803369),(1309,69825297104947),(1310,3837319124235667931153),(1311,4353854988144777797654),(1312,139653010940059),(1313,499958389490360388),(1314,21103887995129252705357533728846757894),(1315,25993159635432173918535684),(1316,59380540940324),(1317,8523364151435908800665),(1318,1076457628526428294),(1319,5192928283521250221999108084056198),(1320,927847637989965958),(1321,436884902009708561),(1322,9445881511203122495678),(1323,77078097843478997297979561),(1324,129208187396292),(1325,6494037635399687618700),(1326,7248289837),(1327,88515048620092),(1328,6494037635400023122053),(1329,8560176560494236450949),(1330,1108014716520554694),(1331,120960574963781),(1332,8560320698775009304709),(1333,1040457422299799716),(1334,8449599696438547857613),(1335,1004400035360940166),(1336,70126147164348933305843845),(1337,9445602264932320223377),(1338,1040457422434017446),(1339,74356870835014338048475289),(1340,415961757322706005379592093700),(1341,8560320698774203957381),(1342,328785314464317460),(1343,14631002263),(1344,15704875175),(1345,819754649057599595),(1346,3837138964855463813125),(1347,9076653869361651851427),(1348,9445795929614049476777),(1349,455615133428830169469295992983),(1350,8707903660214080315556),(1351,8117549265122504188050),(1352,2576128490155799620173544684650502),(1353,3246955742287815188500),(1354,3136275277845557878804),(1355,1031445275444158665),(1356,74356870862036485904154777),(1357,31435797948646748888268820),(1358,7969961829224420925593),(1359,486445941273698372),(1360,414379550068875332),(1361,968375087236694163),(1362,129757876101284),(1363,1031448573240443021),(1364,125906229543085),(1366,125909249663177),(1367,9445881505702812704935),(1368,74357461157846844609806505),(1369,7969961814929762885768),(1370,122610177499282),(1371,292766964148150304),(1372,4353927054535982620742),(1373,7600927850414807957638),(1374,4353895527688249614374),(1375,1783483733065187388),(1376,6510305340),(1377,9261121310098747441318),(1378,118761551593651),(1379,7969952814327645249700),(1380,753729),(1381,31435650374687562276151304),(1382,1013427027637207197),(1383,120960709206217),(1384,106115020169380),(1385,8265132254051312369816),(1387,1148545463832297670),(1388,5571448183400665071686),(1389,70125113957525223174881433),(1390,4353868500592994476102),(1391,70125113957525223174881425),(1392,905324691513983121),(1393,140203236565190),(1394,9445602261633785397393),(1395,1058469072567173324),(1396,4353827965997123420182),(1397,9408902454662380519569),(1398,129208187396260),(1399,129207985578148),(1400,9408767324130752200838),(1401,135804183290052),(1402,14499523666597409628166),(1403,1153061706769490070),(1404,35667112104275346490728470),(1405,7600927858112060326022),(1406,18112780188792231515967891750195871748),(1407,5571448186699267104850),(1408,77378853383190529407377545),(1409,131404458352758),(1410,74355948497810652570968233),(1411,6789226065828122878088),(1412,1810492),(1413,50583374045252),(1415,9445881512850846253229),(1416,9445881510651823202480),(1417,1013416031379914912),(1418,14362787959),(1419,123155503587413),(1420,17047142519),(1421,8523395679932774949014),(1422,314468810017979606454432301062),(1423,77380661420849021597835454),(1424,193137990638882247014325813254),(1425,9408902454662783312048),(1426,257522056942901639629253148693),(1427,314468810091802614296880726022),(1428,633896635297770132551031455888),(1430,1071986469458567338),(1432,7969898764534040232089),(1433,8191327264457341984921),(1434,855784546460819582),(1435,117112081981509),(1436,7932955736791659724959),(1437,117657945448533),(1438,9445602264933259804825),(1439,122604070289470),(1440,1769972934183198798),(1441,927838841628508294),(1442,311992929939422362203222278174),(1443,7248552021),(1444,9445881507354093740233),(1445,486445941139071012),(1446,923334692245422220),(1447,9261373541367982907558),(1448,8449410519962276364451),(1449,3984965149813551734820),(1450,31435797948646749693878342),(1451,1053962173263740972),(1452,15905595477),(1453,9408852908468805566609),(1454,990887036516016273),(1455,7181140013),(1456,8781695141208057897161),(1457,77380661308244735987212448),(1458,9445804952208547356841),(1459,4353927054535982620710),(1460,9408708773487305949344),(1461,35667112131297494145056841),(1462,12148121763),(1463,50583374045204),(1464,554626153516774707917492453380),(1465,138003475005653),(1466,117659959255191),(1467,47152018080079915230937104),(1468,1026943871617933408),(1469,1148547113166889158),(1470,3726571092053426774024),(1471,70126147164364328548991108),(1472,5172603779724801119059680322502790),(1473,8560118005452542083217),(1474,35738289020969),(1475,129208120172745),(1476,1053962173263904832),(1477,128657491853492),(1478,414379549934125075),(1479,463895503181217827),(1480,3579064689608527872017),(1481,314468810091802611546289471494),(1482,9224480037823776596131),(1483,68010194898106954613522473),(1484,252563344724350988826827685894),(1485,127558852665510),(1486,463926292661215268),(1487,963870384339034174),(1488,101167352160420),(1489,1035932928931324066),(1490,128657491853494),(1491,1008892082800304153),(1492,69825498636353),(1493,32039854998555396720361488),(1494,436900846807162889),(1495,1153061709118496927),(1496,9076653868811559428119),(1497,633887566915096829551097151622),(1498,40878588658345829868817308748528033828),(1499,1062976521022054601),(1500,69826907463703),(1501,77682560577619534917451926),(1502,436899197540278292),(1503,1148555359906701527),(1504,77378853383189981060923526),(1505,1053962173263708200),(1506,69826907979841),(1507,101167217877125),(1508,127008962355369),(1509,35667149056309186600919061),(1510,69826908004383),(1511,8523792463),(1512,237708063957665923211175526406),(1513,69826907480095),(1514,250093812170447533423001124868),(1515,69823915659915026832359586),(1517,292768063391211537),(1518,4686004467858848030740),(1519,14462679751585358856222),(1520,35738154819625),(1521,7600927848764735201414),(1522,35738154696735),(1523,35738154688537),(1524,405371247476826135),(1525,1765467132109578274),(1526,4021804587618616844308),(1527,1787957090820603908),(1528,53332220174368),(1529,1108014716520554662),(1530,75566940325728392431321220),(1531,3246811622151467204613),(1532,864790645533081752),(1533,831925026245498467605738160144),(1534,864790645532983333),(1535,8560158544446459527332),(1536,3579082731499056005151),(1537,12953510069),(1538,48380659310599),(1540,3837251552646923583513),(1541,69823350808617),(1542,999917328065290387),(1543,4787228088294237820824163638861981),(1544,3246919713490326421521),(1545,3246910701343672049684),(1546,106115154485412),(1547,486445941138989091),(1548,436884902009765913),(1549,9076653869361651925015),(1550,4353900032388126613551),(1551,10883930309550351187974),(1552,1008928926708973719),(1553,51682885672982),(1554,9445746397716005101728),(1555,3837125451857222836232),(1556,9445881521098727104687),(1557,207996898847158477818741964804),(1558,968391031162069145),(1559,1148524020133961878),(1560,31435797948646747076198405),(1562,7181475900),(1563,1148524020201087152),(1564,4989943235028163125455763103997960),(1565,71333301857832909684277388),(1566,71334740861516989100040349),(1567,468400752277348360),(1568,1058442681066487971),(1569,3837377657284981891077),(1570,77077212341178725563400278),(1572,628911625031406149845175746576),(1573,980472087565787576298069237766),(1574,106115020038291),(1575,1148542164492017842),(1576,3578997135614587117588),(1577,35737148137504),(1578,1026919682362613907),(1579,896316943174353028),(1580,77380661308244735919988896),(1581,564532698138107373520033136656),(1582,425883413369146834369548369936),(1583,17614096578915487738135293733546131472),(1584,1062976521022021796),(1585,12148048019),(1587,1031424382374133804),(1588,1026937276964839561),(1589,9076838516946373992598),(1590,53332488683599),(1591,9445881518899301408958),(1592,31435318297265438485454873),(1593,1153061708850094302),(1594,31435318265738591692202009),(1595,990909029500354713),(1596,1157550457016320096),(1597,8449473576404843298968),(1598,70125113957525223174865041),(1599,414381199403425860),(1600,292766964349345809),(1601,292766963879583761),(1602,1153061709118619855),(1603,69826371108951),(1604,12886376509),(1605,8523595841),(1606,7084364974254185283648),(1607,1148555360443310255),(1608,1112489723677573271),(1609,116561186037844),(1610,77078245480484181116698814),(1611,6778527789),(1613,688321261383687067046227623944),(1614,14905257468874591666192),(1615,9445777915215808602288),(1616,1071983718397567139),(1617,11031504262140027600902),(1618,571992890830872617),(1619,70126146975193350909526149),(1620,3578961117263801163801),(1621,6510256188),(1622,8449514110450958409861),(1623,572022030774812719),(1624,69825901109295),(1625,12081004605),(1626,74357461130824696754151574),(1627,120960574849171),(1628,8560118009301034123397),(1629,101167217917989),(1630,9408668240540568248489),(1631,101167217803411),(1632,1107986675685277831),(1633,8412688192243150422148),(1634,579424855127228824541451583645),(1635,7785341243557791547526),(1636,633902378359595186578265948374),(1638,628947897159989213746773057686),(1639,9076626847213796245663),(1640,31435650374687562141933576),(1641,1783480984286117948),(1642,990909028023705733),(1643,130857454854279),(1644,581900735353373532180414775428),(1645,9076870068535265927331),(1646,100617395003524),(1647,574464631308560197744541761668),(1648,4361228154418754740303500282036358),(1649,3726638666391285735444),(1650,7268485587786690797638),(1651,70125113998062017867710609),(1652,1040457421293019305),(1653,1144042962843959422),(1654,8634089657922559262883),(1655,1031443076219551945),(1656,900812295256481924),(1657,828761849185247365),(1658,1035923583283822759),(1659,8707908163812835532953),(1660,1062977070777917636),(1661,5192928283521803552253829862252694),(1662,74356059205296692592320662),(1663,3246955742287815188502),(1664,250093207264734787054222835718),(1665,55531847393340),(1667,212949262507803467967247810566),(1668,84023591477500862676541448),(1669,12349513891),(1670,3246771085906261729288),(1671,869294794177814589),(1673,1058471821681655972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3364204840d0d95 0x2e9426284c10d3e 0x4f40a080e50152 0x8140f88289111a) (w 0x14b440d88db0616 0x554002807500fa 0xa7c039808d05ca 0x222419a807b1a1e)) (q (w 0x1cc046825f0666 0x1a8c47240739176 0x2b4c3228cf880f7 0x103c56940e5898a) (w 0x1b34364840b098e 0x137a12fc99f109e 0x112c364428987e6 0x3354296429f8d9e))) (q (q (w 0x32ac46e830d060e 0x1cc0d488e1011a 0xe64687810e8733 0xf6c46a410f9176) (w 0xc2c471852d0733 0x238465588dd13f2 0x1bb4647440b86ba 0x6a4046840a881f)) (q (w 0x257c471440b80e6 0x1c7c33786870a8e 0x14b468780791876 0x68444488e10616) (w 0xe8c20588a30352 0x22ec039810f0666 0xf541e78b288817 0x238a072c0e50bfa)))) (q (q (q (w 0x32ac46e80e513f2 0x102c4b988e106ba 0x654528810f0746 0x6a440d88db034a) (w 0xd7404680730342 0x153465b88dc81cb 0x11262fa871b0772 0x2c9c2e587a90c1d)) (q (w 0x1a8c4738b1911ca 0x11bc366868f0d4a 0x2a0c38885a30b4e 0x18cc224866f0e32) (w 0x2224471888d133e 0x22ec199820503e2 0xa5447088191a1e 0x1ec12f444983b2))) (q (q (w 0x1c741dc866f13de 0x32ac46e849d098a 0x7c444488e3111a 0x23841998203040a) (w 0x102c22488bb03b2 0x654528810f0746 0x6a440d88db17c6 0x228c039817d0342)) (q (w 0xa3a03dc08d01ca 0xe5c087408d80fa 0xc32039c07300f6 0x1d545f5407b83b2) (w 0x43e0748b8c81cb 0x2b9a12fc0eb1861 0x14c56543978852 0xe8e5cf88e080a7))))) (q (q (q (q (w 0x102e341868b0035 0x17c2224c1f30522 0xa7411e444b83b2 0x2d0c5a6423d8546) (w 0x1166337896c889b 0x2314182832711b5 0x7540e5845911de 0x756053842d04e6)) (q (w 0x150c43b81a90b85 0x119c23584230e36 0xe3224fc42b085a 0x1c2464244ab86c2) (w 0x1a2e0ec8a48896f 0x2ffa388c3291741 0x2162390c64703fe 0x25ca3b0c929130e))) (q (q (w 0xd7438e481386be 0x22b44c7c66f12bf 0x26d616489b6933f 0x1c741ad8ad111dd) (w 0x267c462866f03ee 0x1c3c4ce499f9126 0x289e11883249403 0x22b2541cc031189)) (q (w 0x19bc555c68712be 0x19bc4b688ee95ab 0x2c36524892c95cf 0x7644628c1511b5) (w 0x2db41174b0d961a 0x29c0ec88c5182a 0x17242f84b19846e 0x2c6446d870d0c2e)))) (q (q (q (w 0x1a3458689311736 0x2b54496863315ce 0x11a4216842308da 0x231256ac99f0cde) (w 0x1f9403c828b0406 0x151c1dd887701a2 0x17c42fa871b0b9a 0x108c4948b19182e)) (q (w 0x20a422e842b085a 0xeee115849f1222 0x127e0ec8c151189 0xeec31085c90be2) (w 0x11a4236863f0e1a 0x127c52443bb8c46 0x1a3446d83bb1262 0x1ae4496842d0846))) (q (q (w 0x7544cf8ad50d76 0x1545be41d58cde 0x127e13a868c8777 0x1a36101849d0fc9) (w 0x2bdc37483190c41 0x236c4928741096e 0x1bec37e89351262 0x11ac23686f70df2)) (q (w 0x754573446988d2 0x23ba0eac66f1556 0x2b4225bc8db1506 0x7e405846b983ee) (w 0x62c0c18d008163 0x20a422e8393194a 0x249619583068d77 0xb84449835b0d75)))))) (q (q (q (q (q (w 0x1aee15e8c97115a 0x236c4cfc2f90615 0x191431c82f112ce 0x27c35d892d0c8e) (w 0x1d3c3668387014e 0x754233846d0e4a 0x29e2cb84b7070e 0xf8235dc1f70615)) (q (w 0x13042fe8035081a 0x62c3b945fd898a 0x150c2fe830a92cf 0x108c65589210e3e) (w 0x1d82541c6eb05f2 0x2a0c3a28361124a 0xd6c46d82f90e12 0x11b42cb80a7126a))) (q (q (w 0x12aa053c4b708d6 0x1d1c3668741057a 0x754233846b08da 0x1544e882428957) (w 0x145c28a88591222 0x11ac1c9817d0b7e 0x2104498476188ce 0x24b432286391222)) (q (w 0x188c32986510ce2 0x281c34685fc9223 0xb1445684230616 0x150c17c89290ec2) (w 0x29122fec6230e3e 0x3294414845d06ce 0x1b458387e48d1b 0x554186803103e2)))) (q (q (q (w 0x21640d1832b0f5e 0x11ac346891102b2 0x8dc414845d013e 0x150c25589350886) (w 0x216204fc9290e3e 0x22b45af8159124a 0x24842a48877013e 0x110c25589350bfa)) (q (w 0x10b4211871d0e3e 0x24a4414845d0856 0x1d1c49a409f85f2 0xc320acc6f908d2) (w 0x27e4456842383ee 0x224c3238329125a 0xd6c4948159013e 0x27e46d80a7096e))) (q (q (w 0x2f12053c361130d 0x27c46241598a4e 0x10ae3878a98813f 0x902216c3670719) (w 0xbe4492445d842e 0xc82235c8c508d3 0x11ac46d44ab81f6 0xbe4195830888d7)) (q (w 0x1d341ad88ee8bfb 0x119c236809f0d8e 0x23bc15e842d03aa 0x1b1c3a389350e9a) (w 0x119c236809f0d96 0xd7c1c9442d83aa 0x12dc45682bd0312 0x306225bc92910b2))))) (q (q (q (q (w 0xb94477868d86b6 0x12dc4948859057a 0x75404f86cb085a 0x27e235846d08ce) (w 0xed20eac0f109a1 0x10b60fa8209093a 0x86a233c4990985 0x324418d446b983e)) (q (w 0xa8411d446d863a 0x1d861dc85f4896f 0x54a3d7c26706a9 0x7f418647e580f2) (w 0x168c21d85a49053 0xcc55383de90b3 0x22b628589549127 0x96a462c5390de9))) (q (q (w 0x337a063c0c7019a 0x18f42eb89e914e2 0xf5e1eb84c691b7 0x5340aa85350289) (w 0x175c3438a3291df 0x24862a387b49223 0x2a2492c09f12c1 0x27c52840a9813e)) (q (w 0x24b604f89e29253 0x283a498c09f1685 0x27c5084935813e 0x278e04f8af092c3) (w 0x2bea4f2c09f13c9 0x27c00d4a07813e 0x283e04f8aba8037 0x4200cc09f0031)))) (q (q (q (w 0x27c5d94011813e 0x294604f8bc09423 0x1f02541c09f181d 0x27c33947c1813e) (w 0x2a6604f8b808ce7 0x293a35ac09f0d69 0x27c4e74a4f813e 0x20f604f883c939f)) (q (w 0xc8a553c09f19c1 0x27c2244323813e 0x2aae04f8cec8893 0x2772205c09f0815) (w 0x27c4e549dd813e 0x2aee04f8cc49397 0x1132568c09f1601 0x1264456409f813e))) (q (q (w 0x22b64b98600889b 0x2b562d385270af9 0x295435083110c35 0x2bc6350861895cf) (w 0x8ba57bc703126d 0xd8418d4afb8392 0x58c08f4b018422 0x114023831a961b)) (q (w 0x1e6e492879a9633 0x2a2594c9250b81 0x12426d4b2b8d4a 0xf4426344db808a) (w 0x2b5e31f8ad6965f 0x2b8a5a1c0f1023d 0xbc25a6c93707de 0x18fc3634b7d8192))))))) (q (q (q (q (q (q (w 0x2d3449e4b818d42 0x2e363508bbe969b 0x27b21ebc56107ad 0x1d241f786a10c7e) (w 0x2e6e2ed86f493db 0x2e7e00c801b0761 0x2e861ed83d5086a 0x24625d9c4750b41)) (q (w 0x725e0c6370c66 0x2f6600c80110036 0x4400c801b1041 0x2fae1ed84c297c7) (w 0x4400c83b31339 0x2aae2ad85091556 0x18125ffc30118ad 0x8840544c079742))) (q (q (w 0x8945ff8830981f 0x30c621f83f8983f 0x30ce26084030989 0x2ffa61dc7131209) (w 0x1bc4112861d1972 0x1ce039886c988f 0x251637d86fd1289 0x18820afc15f17d1)) (q (w 0x2efa2eec6a70bba 0x1a8430d4b4f969e 0x15545554bbf8c82 0x188441186189557) (w 0x2d3e3208b4e9047 0x2d3a3e9c4ff0fa5 0x19443ca4b4f8d42 0x2fa615e86ca8f2b)))) (q (q (q (w 0x29c262bc05d0265 0x27940964a718c7a 0x89418d8321188e 0x2a2632c05d0662) (w 0x3fc054406580ca 0x278c18e831f045a 0x16409b4c859982 0x323e2b2874080b3)) (q (w 0x24d2505c21d1415 0x2ce2648ccc113c6 0x187259cc0a913c6 0xc443a24c998456) (w 0x332e38a8ba0998b 0x335636380cd0d91 0x2646173819f1321 0x256a411c6a91045))) (q (q (w 0x6c4004cd98f82 0x4266fc0110032 0x67c0544ce18d4e 0x341600c885299db) (w 0x1cea687c2230151 0x2d92688c7150b16 0x11bc1ff4b658c82 0x6ac0cc80a89a2b)) (q (w 0x3466139828e9a2f 0x346e1ed82070c0d 0x2c7a68ec44f0ac5 0x8941914b1f8e26) (w 0xcc4112831a8647 0x20c45ff83209a3f 0x20c6198822518ca 0xcbc68b822d13c1))))) (q (q (q (q (w 0x11ae01f846a93c3 0x348638987150035 0x3412691c3ed07f5 0x307a682c0110036) (w 0x29c6378822514e2 0x1434616894b0765 0x32ac44a494b8206 0xb401a8412983f)) (q (w 0x32662ef8c989a4b 0x4240738a411819 0x1f3c3934d278942 0xb403647cf8ffa) (w 0x26c0b5812d005b 0x2f2c3a8877482d7 0x2c9427a4d2981da 0xd644504d2b877a))) (q (q (w 0x34be1ad8caa9a5b 0x2322635c70d18d5 0x34c6463850d1752 0x2342699c59b0e55) (w 0x20ca698cd2f1a62 0x34d601e804115d2 0x26ca5ccc4611731 0xdac3fa4d378ada)) (q (w 0xdac07b86de8feb 0x3de32a8a150cae 0x168c42c85450f69 0x22f469888ca8caf) (w 0xd8c651826690b3 0x1b7c1a883550b9a 0x216623488589947 0x308a698c2f9060d)))) (q (q (q (w 0x8244384d398ada 0x24c41474d3b83ea 0x23bc0b8814c9a7b 0x350649882929a7f) (w 0x1342021c04300c9 0x21ca032c03d0082 0x2b43c54d4387ce 0x351e2b684ca9a8b)) (q (w 0x168a6a4c2a50c29 0xb2c3c54d4b8712 0x33d26a6c38d071e 0x1a1c6a042af855e) (w 0x2e8e5d1877099eb 0x137c6a7c5651789 0x280c1c74d518de6 0x2cfe59f84de9aa7))) (q (q (w 0x303e58c8c0f0635 0x35565e2856d1191 0x33b2693c3011a4d 0x67c0964ced8326) (w 0xed44534d5780c6 0x35661f383fa914f 0x355c09681930151 0x2c043094d5b80ba)) (q (w 0x2c0626586d90e56 0x271631586251389 0x271448d8631129d 0x27161988d309237) (w 0x20860f681fd1041 0x726aec7c104a5 0x94a6afc1ed03fa 0xb440fc8d618442)))))) (q (q (q (q (q (w 0x358e005805d1ab6 0x125624a80d3099d 0x2a763798bff1539 0xe3a5ffc1c917e9) (w 0x353c26c4d6586b6 0x359e1b38d649a9f 0x33da6b4c0b70b49 0x30c4964cf78c8a)) (q (w 0x40c6b5c1330262 0x19142084d6d8e1e 0x172c3144d6f879e 0x35c60558b1c8c53) (w 0x32ac46384991a9d 0x2164387810306b6 0x3de07b865690b3 0x22f423488591aa9))) (q (q (w 0xcac17c8d6c8caf 0x232c234865690b3 0x121420b465788d2 0x2c060ea8b009a9f) (w 0x2c026aac5cb06e1 0x353a580c62b07ce 0x27a44ff4d4f8c96 0x27a6112870d0c7a)) (q (w 0x23424ffc18317c9 0xe4a32bc65708d2 0x2e744a84be5857a 0x1c7c5a0876a9ae7) (w 0xd42614b4196be 0x1bcc59f4d759986 0x39a6bbcc67167f 0x7d444684a1199a)))) (q (q (q (w 0xd9c59f830b0412 0xef44e889ee911b 0x195c666c8dd11c6 0x150c6a58b3e9af3) (w 0x137c2b28a4102a2 0xfdc1f98d790de6 0xfdc1f98657111a 0x29061ac88a2911b)) (q (w 0x2e744714b3f9552 0xc2c0ec8b3f11ba 0x223632b888d0dce 0x234a69dcd3b0615) (w 0x35da446c657111a 0x352e1b3838d058a 0x319e1c682c518cd 0x352e6a586e706ce))) (q (q (w 0x35de10481f50ff5 0x195c19d8d4b183d 0x352e6a88ccc983f 0x307c6a586e71999) (w 0x223446986570676 0x13841fb851d07e6 0x195c19d81270252 0x235c28988de824f)) (q (w 0x195c4728657024e 0x49e32b88d31752 0x1daa446cb3f18cd 0x1ed41c886590596) (w 0x17342a5859b0e52 0x15a41de85f31a56 0x206439589d10ae2 0x2234471863711b2))))) (q (q (q (q (w 0x237c46e851311ae 0xef4454439189c2 0x14d468e454b916a 0x1e40aa814d006e) (w 0x14d61e185f2806f 0xcea34bc4650d2d 0x22ba1c8c6570722 0x34bc4138b85006e)) (q (w 0x4ac09482fb05fa 0x195c19d83910606 0x80c185412b86ce 0x223650a812a8723) (w 0x1f2c0c5878301ed 0x34dc1f58b990f8a 0x236446e848d147e 0x22341b583691032))) (q (q (w 0x13242b6851d07ee 0x138432b81130256 0x195c44481270c16 0x49e0598d6881ef) (w 0x3de32b80f711a5 0xd22095c3910039 0xd2630e86170392 0x23821b5c4430be9)) (q (w 0x3de07b87838cae 0x3b23e5c6571175 0x78c24880090ef6 0x34ac27a84b103ba) (w 0x2e144514009877a 0xc1c186852d0406 0xd9c07b86570f96 0x2252076c65711a6)))) (q (q (q (w 0x1e0c076888b1a5e 0x3de5d488de81db 0x3da3c1c03307c1 0x234c07686570a1a) (w 0x3b632b88e10cae 0x3b6076865710d9 0xa12446c18312cd 0x202a142c65706b6)) (q (w 0x14d24b3c1f50412 0x195c469453583c6 0x18d40044285850a 0x28fe2a18ac88013) (w 0x3b424c8b3f8982 0x234c32b80f7050a 0x3b632b88e10cae 0x1cb207bc1fb0dc5))) (q (q (w 0xc1a142c46508c6 0xcdc211472d866e 0x26ac41488709733 0x271c45e882993b6) (w 0x13dc3188d2a938f 0x2ae63128ab8983f 0x271e0768d2f138d 0x2e664638b99115d)) (q (w 0x271c46e4c6786be 0x136c1d849c78cae 0x26ac4ed81fd0dce 0x1264261830d060e) (w 0xe8a4edc3370a1a 0x195c3e589db06ce 0x125a1d1c9c701da 0xe8c45e44978ebe)))))))) (q (q (q (q (q (q (q (w 0x1f2e19b88288ebf 0xe8e076875f0746 0x723afc9ab0039 0x357c1864829997e) (w 0x232c19b89c79356 0x3b61d180ed13b7 0xf3c535842d0985 0x10b6104830c8747)) (q (w 0x239a624c2c31891 0x3122076c0ed0cae 0x2c5c42d46578596 0x10fc1b54b178a0a) (w 0x31262b4872a86d7 0x95e108804b04ad 0x110c32885490d25 0x2eb65d6811e8d27))) (q (q (w 0x1b2a4dacb5f1369 0xa843084ccd8d1e 0x2e4c3f18bb29a3b 0x85457a47e38ee6) (w 0x34ae32286ca9767 0xbe44b2c32912c9 0xbe419483069a6f 0x306e1948c1a9a97)) (q (w 0x26226a8cccf1ab9 0xd7c4c342b38566 0x35a633b871a9abb 0x90a6bcc6710e35) (w 0x13626bdc0550c6e 0x1b426bec4a10212 0x81c67a4d7f8d0e 0x2fde0758bf69b03)))) (q (q (q (w 0x1e1a683c03d1a0d 0x1e1e4068a7905ea 0x28a253cc03307bd 0x1a4c38e4a2983ea) (w 0x1c7c5f38ca51906 0x217c1b3872906b6 0xe1c39280ed1a5e 0x360e0c2876a8d27)) (q (w 0xe3c059829d12d1 0x1ca41ad8be7071a 0x217c1b38837124e 0x1c941c3869301da) (w 0x5fc4da46939a5e 0x15243f3838f0582 0x249c1af871f0aa2 0xe1c076885f106e))) (q (q (w 0xd9c3498d2f0e4a 0x80c0f887fa8d27 0x7f43fc4d85910a 0x36166c281f703da) (w 0x35da558c70d1561 0x7f44014d7783fe 0x13945b54d8790ce 0x108c45a4d89891a)) (q (w 0x18841f284ce8847 0x363603181369b17 0x192c3e08c7d0151 0x41409e80e698fb) (w 0x31f411082549b1f 0x35326c8c64b0f82 0x3536652838f02ba 0x9026c9c0550481))))) (q (q (q (q (w 0x312a6cac03b007e 0x5743c54c4b82fe 0x11942318c868f17 0x5fc6c14c879246) (w 0x365e33786c69b07 0x29da6ccc6610bc5 0x15446b44a778e1e 0x351601d8d449ad3)) (q (w 0x1caa5d8cbb1023d 0x26d44b54d4d9a9a 0xe341c78577053a 0x15242a8872b0e52) (w 0xa74522496b8e3e 0x1a4c2cb896b071a 0x42c054496b8e52 0x18c1294a45808a))) (q (q (w 0x367600c83b09b37 0x1e0a296c2f90a59 0xcd4186478388a6 0x32663868c989b3f) (w 0x2c7a2eec7050bb9 0x1c1c6884b1f8e0a 0x2c5e2cb8b169a23 0x24426bec70f1af9)) (q (w 0x1b9c53849118c72 0x1d66285875894e3 0x2af26d0c33719e5 0x19c6a74abd8e06) (w 0x24be28c892e9a9f 0x26aa6c4c7031b11 0xc046c74da38656 0x2d3e3838b4e9b1f)))) (q (q (q (w 0x3212623c6e7188d 0x1c341914c858e1a 0x32461988c908647 0x356a48dc91b1331) (w 0x2c6c04d5b8016 0x108e19b84229b03 0x20c2002c2370009 0x2c63248318c7a)) (q (w 0x252e24c894a98cb 0x1fa20b5c17502d5 0x8dc5cb47e981ea 0x35466608d50972f) (w 0x26d26c5c6fd1b15 0x31b43f149b586be 0x32463848c908fc7 0x3192418c70d1061))) (q (q (w 0x13b43f44c658e1a 0x2d4e3188b528fd3 0x1e1a4dac2c11369 0x2cc3c547879122) (w 0xc323c5c38f071a 0x1cb419b82fd1b0a 0x4400d8bf48e5b 0x28ae1948a2a9b4b)) (q (w 0x32d6194870d1969 0x35326d3c6770bdd 0x2014349859706ce 0x36a637c835b10ae) (w 0x201437c836712d5 0x36a66d4835b10ae 0x106020803f0c25 0x35326d4c4691b51)))))) (q (q (q (q (q (w 0x1edc11d4dab86b6 0x36b610483088f6f 0x36be034805d1985 0xec26d8c527136d) (w 0x17fc64c8db3806a 0x36d62eb8639154a 0x30f26dbc3db098d 0xfea61ec47d0d12)) (q (w 0x124c2654db98bda 0x15845e14dbb8a4e 0x19442e8860e9b7b 0x370634285fe9b7f) (w 0x11de3b487d908ed 0x1f5a08ecc390239 0x154a61cc67b0cea 0x1c7438f8b5f0886))) (q (q (w 0x371617c8aa89b87 0x1e526e3c5471871 0x1c7438f84430a4e 0x372634286088f2b) (w 0x1f326e5c5510f99 0x13b44d34dcd8ca2 0xbe4195842a89db 0x1ed45ef87ce934f)) (q (w 0x1a45024bdf979e 0x3b4349885a940b 0x373e37c8725070e 0x3746009800b10a5) (w 0xd6c37c8d4d12d5 0xb343c7818e92d7 0xe3c14e80b317a6 0x25aa3c7c729071a)))) (q (q (q (w 0x165c6d48285102a 0x1b3a6a6c3671b9e 0x165c6d54da98c96 0x165c40c896a9b57) (w 0x152463f4285850a 0x35341428dce92d7 0xfbc464428586ce 0x192c5024c7f919e)) (q (w 0xd9c6d54a05866e 0x1be46e7882f123e 0x27e449d4d4d850a 0x1be43c74dab850a) (w 0xd9c6e785971b56 0x225442d8c671a9a 0x3722142c2851a9a 0x3334393478f879a))) (q (q (w 0x63c3da878c98cf 0xe3c5af82c917a6 0x1c7c2a48551071a 0x2f3c6e785970df2) (w 0x2f3a0c7c3670df2 0x373438e478d8df2 0x1be414285e50e52 0x1e3438f85510a92)) (q (w 0x18020c7c18f06ce 0x114c53c48fd91fa 0xb841498a2d14f3 0x34b4323868703f6) (w 0x12046954ccd910e 0x1e41018d409a57 0x2bf42f74d418016 0x2bf64b58bd50be6))))) (q (q (q (q (w 0x36426a6c1ed0615 0x19c0674d918652 0x37265ea85f29b57 0x26d2166c7b30599) (w 0x1bbc1f984d51a6a 0x1b2c3008aa50b6e 0x191c0ff86e30d92 0x1be434982bd1a56)) (q (w 0xb3464b8c5b0f0e 0x1462f80e901d6 0x1594347829d0ca2 0x150c2a485510cde) (w 0x1c7c38e872b0e52 0x2cc5e784a70226 0xe3c0bf817d071a 0xd6c37c84ff06ce))) (q (q (w 0xa7440a89b6859b 0x1ca42a485510ca2 0x5fc38f871d059a 0xd9c1c6838f0166) (w 0xa7637c835b179e 0x1c8a166c7471439 0x30d44db85510cee 0x19ec39145b78386)) (q (w 0x20cc4db46938aa2 0x1ece104830a8f0f 0x1fea419c6371b25 0x26ca3fdcd850e22) (w 0x6245f84d2b8dfa 0x36ae3e08daa97e3 0x2e9403a86891311 0x1a9434e89310152)))) (q (q (q (w 0xd841664dcd9036 0x26d464089b6859b 0x16246e64c8196be 0x1d1c39f873d18de) (w 0x1aec1a083069b9b 0x228c6e686e71ba7 0x236443685511902 0xd8c1b281c30e3e)) (q (w 0xb3458a8d3506b6 0x13fc1b083870226 0x373669788e0859b 0x162459542cd859a) (w 0x2cae3a3873f0e7a 0x308c05480f119f5 0x1c2439f85650b12 0x144da896899f7))) (q (q (w 0xf344394dd58156 0x16dc6c4845b10fe 0x2f443d888110ee 0x2ac2538dd5034e) (w 0x248a6eac4870386 0x36aa6ebc4611366 0x26c5f1889700ee 0x221461e8bc29bb3)) (q (w 0x55c64083290772 0x308c0788115063e 0xbe414e8b351bb2 0x30f60be81c3090e) (w 0x21ec4338c1b1845 0x145ad851f187a 0x375c6ea839302fa 0x1c742a185510cde))))))) (q (q (q (q (q (q (w 0x1a744a28d350e3e 0x1cf463785650d42 0x1d1c5958a1d0e7e 0x2cd427f84a70226) (w 0xd6c38482f9053a 0x2c408487fa928b 0x8dc1948a871456 0x1fee459887d05f2)) (q (w 0x306e2db8aa91291 0xaf43fd88990596 0x22cc41b892705f2 0x226417087fa987b) (w 0x30f41c9817d000a 0x249c41b8c811166 0x150c2a685510cde 0x44c0e1871f0e3a))) (q (q (w 0x1fee1ad8709094e 0x1b7c13182f516e1 0xb2c5fb89b70ca6 0x2dc627f8c05124e) (w 0x2dc461ecd371131 0xe4c6028c811166 0x154438e81c309fe 0xd6c38f854d124e)) (q (w 0x22cc0028c3c96e3 0x2dc441b8c8102fa 0x249c4a0848d0dfa 0x1c7c2a1854d0aa2) (w 0x129c08987fb0386 0xd944a287fb86b6 0xb361b082cd06c6 0x28ac05881090ffd)))) (q (q (q (w 0x1c3c17c8329150e 0x16dc5548950928b 0x251444f82cb16e3 0xbe44998843057a) (w 0x220c1ad871d0cde 0x227c1708944987b 0x30f41c9817d000a 0x1c7c2a18883094e)) (q (w 0x25161ad871d0cde 0x194c36f826317dd 0xb2c5fb86570eb6 0x210c1c98d37113e) (w 0x2fbe14e88b91266 0x5f40028965113d 0x251c24686fd17de 0x154464088b9128a))) (q (q (w 0x70c38f871d0a86 0x210c27f84a70226 0xbe414e835b1266 0x25161b1836511ce) (w 0xb361b0829d059a 0x1b843758a1b0511 0x157c4c242898b0a 0x1a944924965924a)) (q (w 0x193250dc7410b86 0x8b414f86cd0d0a 0x147c2e389250552 0x2325f7c55f08fa) (w 0x286a046c6891262 0xa2261ec47d0abe 0x1d0461e86a1008a 0x1b326eac7470b0a))))) (q (q (q (q (w 0x1cc44518dd99262 0x30f4640866f0b12 0x11f443681c30e3a 0x236440d8819086e) (w 0xd6c1b18365174a 0x1c4c38a83610e8e 0x361c1844ddb859a 0x361e11b86ed1baa)) (q (w 0x377643b8b091435 0x1b841948a871b0e 0x121c08487130e2a 0x1a943508289148a) (w 0x361e3a385850e82 0x170c3cf817d19fd 0x1c7c5bb85430ca6 0x1bec316871d0386))) (q (q (w 0x202443a88671102 0x1a3c26484371baa 0x1d04350828901e2 0x377427f87470b0a) (w 0x291405584871b0e 0x1d0435286a10512 0x2cd438987150b0a 0xa263a386ed053a)) (q (w 0x162439887c11531 0x147c3258aea8ca7 0x16f44fe81b3149a 0x1d1c3a08a1b0b86) (w 0x21dc28f8b288367 0x194c0d9847d0902 0x1c7c38e85430cde 0xe1c0898329197a)))) (q (q (q (w 0x2cd43898715094e 0x6ce3a386ed053a 0x194e44289f91135 0x249415489730d99) (w 0x2345568653000a 0x157c23e8a8117de 0x19bc5f286cc811b 0x225c002817d0e3a)) (q (w 0x23419280f11846 0x30f42b285890e62 0x1ba425381130abe 0xa7459a87130dc2) (w 0xd6c0d987470dda 0x1cc46ec408d88fa 0x16f23cfc7470b12 0x21fc3cf8aad0a3e))) (q (q (w 0x150c3378c3510d2 0x2ddc40488751902 0x320c0e1871f0e3a 0x10dc23e808d10ce) (w 0x2cd437484a70226 0x6cc3a386ed053a 0x2d5a3cfc35b0512 0x19bc61c8cdf03d2)) (q (w 0x70c38e87730b6e 0xec43dc87e11906 0x445e18d210032 0xd9414481b30f3e) (w 0x1c54374835b06c6 0xd8414e8b350e26 0x7a66ed82cd0dda 0x37341b183650ff5)))))) (q (q (q (q (q (w 0xa744a281e906c2 0x16dc46641e986c2 0x1e1a144c8c3102a 0x7a445d42cd9246) (w 0x1a1c3228aea8f0f 0xa6c4da82891142 0x2ac40a88c3057a 0x2e5c443479f8386)) (q (w 0x157c03b84791b56 0x1e7c1c9817d10d6 0x58c1f384371182 0x34ac61188cf1716) (w 0x23242b286a10d3a 0x1cfc39e809b090e 0x1d1c5958c6f143a 0x205c3c3870906c2))) (q (q (w 0xa7a23cc4ff03d2 0xc7c1a1824d0f82 0x1cc461180f1064a 0x30f446485650b12) (w 0x205c38487471baa 0x1c543898b8b0dda 0xe1c089847910d6 0xd6c0f4878706c2)) (q (w 0x11e60ad8c12849b 0x7a41268d2f1195 0x7a614e81e911a2 0x2e3a126c1b511dd) (w 0x36923c3c1db042a 0x123c259479f8032 0x1bd429b84a48967 0x1fc4118801703a6)))) (q (q (q (w 0x1e7e21a879e83a7 0x45e08b81150239 0x1c2439f81d30649 0x74e2f186f4823b) (w 0x1b2a2f1c52b06a9 0x70c4da47b98cca 0x1d1c47047f18d26 0x25162af8c248ff7)) (q (w 0x27f639d869d0f3e 0x237a50dc1e9130d 0x25dc5d24a1d943a 0x2e3434e894507e6) (w 0x5d438f854318b2 0x1cec15c8381124a 0x206c43687070b0a 0x5d61c38a1d11be))) (q (q (w 0x21b45d285851879 0x1c4c38a88df1036 0x279436642b982ea 0x1c74337894508fa) (w 0x1cd440d886d174a 0x1c5438982b90e66 0x7a44c388e102ea 0x7a44c387fa82eb)) (q (w 0x14b435d417582ea 0x150c00288890162 0x228c38e871f0cde 0xaf446c886d0fe2) (w 0xe3c1c6817d02fe 0x129c08986fd1a6a 0x5d427484c903d2 0xae6325896e82eb))))) (q (q (q (q (w 0x7a41a881c302bd 0x157c03b815482bf 0x19b433f820c80ef 0x3400b826f0616) (w 0x2f8a137c6f5094a 0x2f8a1a8c713011a 0x2cac34e81a700ee 0x2cd42c283510e7a)) (q (w 0x1c2463782f9053a 0x1296584800486a3 0x2f8c4928d871786 0x30f439f869d0d4a) (w 0x2cd463783510e82 0x1c2414e84a70226 0x129444b435185f2 0x161441a89251a96))) (q (q (w 0x2c244c244e986fa 0x1aee1be89e3124a 0x1cce6608329101d 0x1fee17c87090d76) (w 0x137c3758a5f13f9 0x2c00a8049188a 0x1c2435d8013008a 0x27f43898be28093)) (q (w 0x24944b289850aae 0x13a4024883513c6 0x129c089835106fa 0x12617c870903d2) (w 0x1221a8c2f90e65 0x2aa443f40498e8e 0x34dc43382c30b6e 0x5fc0c287f110d2)))) (q (q (q (w 0x202443a838f071a 0x12617c81e90092 0x22ca274cd4b1131 0x2e140bf82c31836) (w 0x7a41c7838d1906 0x13a441b892705f2 0x2f0a024ca1b0092 0x1cf403b869d1a96)) (q (w 0xd4463782f919f6 0x6cc5e146bb8e12 0x31bc35d8713011a 0x7a41c7817d0992) (w 0xae42a5408d8e12 0x1fc4330826f02ae 0x1b345878261022a 0x121c3cf8c231bae))) (q (q (w 0x15942c087350e72 0xdf43fd89e300ee 0x34d417c84a7011a 0xe3c0bf817d0992) (w 0x13fc37e838d057a 0x1de384835103d2 0x219c3f88d3710d1 0x1d1c03b408d90ea)) (q (w 0xe342648d35011a 0x13fc37e838f02fe 0x129c252407783d2 0x5f40898077011b) (w 0x13a203bc1e9071e 0xe3c0be8077011a 0x7a40898a1b0092 0x1914363404982ea))))))))) (q (q (q (q (q (q (q (q (w 0x1fc44b440778d0a 0xe3c1c6817f030a 0x150c2e1408d83d2 0x159408a846f01b2) (w 0xf9c6c484cf07fa 0x3660be848d0e06 0x36e07c80db02bd 0x8fc0dd81bd0699)) (q (w 0x3a457a813b042a 0x1e143bf80db14fa 0x2343b5875b00aa 0x70c31588151186) (w 0x7a41c7818502fe 0x1c7c6e5871c81b7 0x4ee0e185cb0ba2 0x23402a80d901b5))) (q (q (w 0x5fc3f8813b183a 0x1bec315838f071a 0x205446088cf09fe 0x2363a381e91186) (w 0x362206cc69d0f3d 0x307414440db8aca 0x19bc36886230c8a 0xaf43f8813b0e3a)) (q (w 0xe3c1c6817f030a 0x230c40a88cf0df6 0x1034368415783d2 0x5d63a38b4882bf) (w 0x234240874702ad 0x25143898b8a811b 0x1d1c2c28b8d1a22 0x159461141578d42)))) (q (q (q (w 0x150c4e985c1022a 0x2b8c46683bd1616 0x55c28f83f11192 0x1d1c253811302fa) (w 0x4560f4838f1182 0x45424089711621 0x2343a381e910d6 0x286c465408d8092)) (q (w 0x55e2c6873e822b 0x126024808d0229 0x2caa046c0670825 0x1cf208ac70913c6) (w 0x1c2405489e30d52 0x4565ad81148367 0x6ee024829d11cd 0x12414e88d11a96))) (q (q (w 0xb0c5b888b8837b 0xe346418b8502fe 0x227c4998843071e 0x12414e81e9037a) (w 0x12446881bb05f2 0x163c3a24049853a 0x54c05e81508377 0x6f61ad8048817b)) (q (w 0x71a0f4c3ed1b71 0x163409f41c785ea 0x262403a80a8827f 0x9be51c879a84c3) (w 0x2f62144c5090cb5 0x24ea14ec5610ab2 0x7bc12a42b98cf2 0xd361128bbe85eb))))) (q (q (q (q (w 0xf82274cba11b81 0x13422a5c4c50a2a 0x28c22c6c0f10aca 0x1574137458f8c96) (w 0x9be32584810a2a 0x298232dc50916c5 0x59c0da809d05be 0x1aa618087f285bf)) (q (w 0x2e235dc6ed0e89 0x29a421740b980a2 0x3612399c6f10602 0x6f446e47859356) (w 0x1c7451282b88f37 0xca40de88af06be 0x1a1436842b985f2 0x1fce5f38b408fe3))) (q (q (w 0x6f446382b90f35 0x121c6878b4e8573 0x5d42de816907e6 0xa246398aab0cb6) (w 0x12644e6870709b6 0x13320bac5090b0a 0x1c7461c84930a4e 0x2392144c7730e3e)) (q (w 0x154c5718dbb07ce 0x1c7433c867b11c6 0xfc446b8b5f0e3e 0x237c43684f304de) (w 0x165c0de881b11b2 0x5d41ad88a3162a 0x118c26841758572 0x1fca137c28908c2)))) (q (q (q (w 0xb0416488d91032 0x2904144c8e11832 0x1a620bac1751146 0x17ba119c4650466) (w 0x1d1c14442c1887e 0x5d60ba8a411146 0xa2624c8509135d 0xc7226dc15b1619)) (q (w 0x184a32dc2f9064e 0x1e6e37e83e70c56 0xc721c4c3891641 0x5123f9c1c9039a) (w 0x14823fdc49d0936 0x21d617c83090656 0x1c541f085f90de9 0x10cc0e945f9884e))) (q (q (w 0x15020e9c5910a72 0x19943a245398e2a 0x6418987130dea 0x259638482f9137a) (w 0x36f24b1c71312c5 0x5041d8496f8ab2 0x4fc0da8099017a 0x1ba456b40bd8f3e)) (q (w 0x30cc01a83cb017a 0x2e2209fc963098a 0x15642b089719592 0xcac601813f0a86) (w 0x1c244b1830b060e 0x148455d413f85f2 0xcac3848963027e 0xe4a09fc2f9060e)))))) (q (q (q (q (q (w 0x19944fa835b17d2 0xbe437a80bd1b32 0xee40ec817d0e12 0x10d46ce40bd806a) (w 0xf2c05e87150e26 0x131401a8409081a 0xc1c1958c030982 0x2f617c813f0616)) (q (w 0x10d60508d8f0761 0x74c04c89650761 0x1c2401a8435036a 0xc2c183832b1806) (w 0x15640a3813f05f2 0x2b2443849858ac2 0x26c0e98965139b 0x150c384813f1806))) (q (q (w 0x2f42b08559028e 0x289a4e9c2f9060e 0x1c24052837f02d2 0x22641b888b293fb) (w 0x1e643ed84750b4e 0x17cc2f88441078a 0x31e46ae88f68fb7 0x17243ed88b510c2)) (q (w 0x31cc19286f506c2 0x4408686230e26 0x2594209801f0406 0x15642b0898513a6) (w 0xfdc05e8543028e 0x7640be8725094e 0x74c1fa890d0616 0x32c06180ab0e12)))) (q (q (q (w 0x27f40da809d0462 0xbe4183832b1806 0x35d200fcd4b027e 0xcac185801f0a42) (w 0x23da00fc2f9060e 0x222c47c88a51aaa 0xc941b0891b1aca 0x2f638482f90462)) (q (w 0x2f42ee86a71989 0x43410183d70022 0x27404d83b50b22 0x5f460187090132) (w 0x126c24e86eb1a96 0xc1c29083f1003e 0xf5c67040bd85f2 0x5b44fe83b50e8a))) (q (q (w 0x1bac38480a106fe 0x6d2061c49b093a 0xbe429080c3017a 0x2f600f8d4b1806) (w 0x1c241888c950461 0x4fe1ae89f8821b 0xf5e45281d391ee 0x1bd43268d990f71)) (q (w 0x1584008871312c6 0x2b4c06584990ab2 0x278c4f28925017a 0xbe4005800f006a) (w 0xdf41958d4b0e12 0x1ee66b283d68d4f 0x1f6e1b0817d1806 0xecc5fa873509bd))))) (q (q (q (q (w 0x2640a38499137a 0xbe40da8ad3017a 0xdfc1958c030e12 0x1f6c5b686a70626) (w 0x24946b2881e817b 0xd840be8c03017a 0x346410640bd86fa 0x514009801713ca)) (q (w 0x10a42b0845102a6 0x2f43c183e1084e 0xdfc1be8d4b0d4e 0x22944fc88f6817b) (w 0x2db41c883b2828f 0x7d410483b28627 0x158406c46a794d6 0x52469e40d98e8a))) (q (q (w 0xc2c6a58965041a 0x5c009800d1356 0x1c4c37a86690cc2 0x64384849d05f2) (w 0x1b2a3edc5610ab2 0x199447780c90196 0x258c37a864d0cc2 0x1c2400880310e26)) (q (w 0xbe418585610ab2 0x34845ca491b9a96 0x3404d891a924b 0xd424c84c30a16) (w 0x93248dc2f90616 0x199448d89e30376 0x1c2460184990dea 0x2c00684690aba)))) (q (q (q (w 0x1c4c17c830b0062 0x6ee2b085590022 0x51469f81730e89 0x1bd400f8665029a) (w 0x15642ae870905f2 0x434192424d8e26 0x30c0a68a7f02e6 0x1c4c38480a506fe)) (q (w 0x3662ac80d88187 0xd84477817d0f71 0x12ec061859101b2 0xc40dd8713049a) (w 0x300c00682030022 0x15842ac855d0e12 0xbe41838d4b0616 0x30e2a18c03139a))) (q (q (w 0x19bc1eb835b0e45 0x72c0e7869d0cda 0x150c3ed80c316da 0x16442b0879f0616) (w 0x300c38485590aba 0x2e143fc410d85f2 0x241424e8d3b1aee 0x4346e287b303ea)) (q (w 0x300c3cf80d906c2 0xbe418585610e12 0x4362ac855d0b22 0xe4c6e282c516ad) (w 0x34141ad80c30312 0x644b78bd91712 0x156460187131a42 0x15742348d4b0ac2))))))) (q (q (q (q (q (q (w 0xc940188bfe8187 0x5cc0bb814d137a 0x2841bf80d902da 0xc2c38480c3021a) (w 0x1c4c4b840c385f2 0x3662b085590a86 0x1e7c48281bb1399 0x15642a18c0301b2)) (q (w 0xc2c0618499124a 0x36617c87090ac2 0x52433086691a79 0x24144de86f5041a) (w 0x363c00c81090e26 0x249406c800d0026 0xc2c6a580c30932 0x15842ac870905f2))) (q (q (w 0xbe41948cf28187 0x250c64b88b081b3 0x32a442e410d8dfa 0x36c20a4c9411162) (w 0x3c426784cd08c2 0x56c10882a1064a 0xdac11d803b06c2 0x784121838d015a)) (q (w 0x2b631982c5156e 0x153c2a38be118b9 0x212c4598be71906 0x2184654894882ef) (w 0x2b60a48177015a 0x2b461a8b5f1169 0x51c08686530e3e 0xcac486832905f2)))) (q (q (q (w 0xd6c1ae88a4815b 0x2b638480ad021b 0x26405081b5151d 0x2b45b6839117ea) (w 0x122c375849d0936 0x30c3848c0305f2 0x278c3a240ad8656 0x5143cf80130cca)) (q (w 0x335a0a3c7090b22 0x5044bc842f0d42 0xbe437a81470866 0x640a241478e12) (w 0x1d40a387150e26 0x7c21a815102aa 0x131417c8b6d0616 0x834185401f8186))) (q (q (w 0x103400f832905f2 0x130429083d10796 0xcac05680c3098a 0x7c492830a803f) (w 0x130429083cb05f2 0xcac05680c3098a 0x324130401f8e12 0x2f40da8b35013a)) (q (w 0xbe43928155041a 0xcac19480c31806 0x21441dd88ea815b 0x51e45288f71116) (w 0xc2a0a4c1891ac9 0x10d42148901015a 0x142c3c182f907c2 0x126406184c50982))))) (q (q (q (q (w 0xd418540ad803e 0x131417c80ad02ef 0x2b600f84990186 0x54c0aa81670289) (w 0x5c00783e1084e 0x13042858783015a 0x30c00f8499098a 0x8442e48620803f)) (q (w 0x1a841f8823f06e2 0x23ac02a898111f2 0x2b60f086330cf2 0x78405687611599) (w 0x222c42886790c66 0x1d1c4df40ad91ee 0x30c3298ab702fa 0x1bf413741bb8652))) (q (q (w 0x20ec4a18185022e 0xd841b2867910c2 0xe4c5f087e70e3a 0x24243298bc1058a) (w 0xca438482f90376 0x1c2405682890656 0x7c144832b0652 0x22a2056cc03021a)) (q (w 0x17cc1dc83c1159a 0x328c36a86db03c6 0x149c29581bf099a 0x2f845f38c830926) (w 0x1c7433886770aa6 0x1bf427986330e3e 0x204445588b5110a 0x2b4458884b114a)))) (q (q (q (w 0xca460184a7021a 0x7c14485970656 0x51405e8150815b 0x126c5fa80a1166a) (w 0xbe439286eb093a 0xc9208bc0c30e12 0x16bc00980a9155e 0x5140d380bd0b76)) (q (w 0x10d40a9815502de 0x13144d785f90f06 0x30c38482f9022e 0x202a05ec2890656) (w 0x11c2ee880113de 0x126c5fa879f0626 0xee44d78b73093a 0x2f456683cb0a2a))) (q (q (w 0x2db418581d90406 0x30c38482f9015a 0x7d41da401f803e 0x2fd417c87b2815b) (w 0x1c2417c86eb093a 0x4242c08874817b 0x17e40a089bd0a72 0xf3c1ed83b11742)) (q (w 0x2f426284c11876 0x2f6061870905f2 0x1fe408bc3611709 0x2c1a88b35103e) (w 0xbe439280bd0026 0x300c00f8dc50e12 0x23e45c2889c817b 0x1546ac41bb916e)))))) (q (q (q (q (q (w 0x214447988eb039f 0x2262126c909170a 0xe3c4c3817d022a 0x456126888b1092) (w 0x212c44281cf1151 0x24240dd81151162 0xf3c25e83f10bba 0x28a414186230772)) (q (w 0x1c4c48286630932 0xdf418881d704e2 0x30c38482f906c2 0x3714086832b0652) (w 0x7d42ed80151806 0x1cf208ac01f017a 0x6ee56987470d5a 0x131461d8ccb0de9))) (q (q (w 0x1e7c3428606839f 0x73c24d86eb1742 0x93617c87090186 0x1812137c3cf1a25) (w 0xc920ddc6070376 0x1cf40e887471842 0x17ec34e8b2d0e8a 0x6ec45686eb0e12)) (q (w 0x126424d824d04de 0x7d408a81cf0dd6 0x371408680bd0bb6 0x1c2460182f9003e) (w 0x2b200fc32b0186 0x7c18340ad8412 0x64c0a240bd85f2 0x88c41140c382a6)))) (q (q (q (w 0x22940f0888a822b 0x1e1460a41bb91ee 0x93606a86de839f 0x47c01080ef01ae) (w 0x190452b40218236 0x754192426f8e12 0x756384873d0dda 0x2bc2144c6471afd)) (q (w 0x2b844f143118e0a 0x552189c709063a 0x350403c87e502ce 0x55416f8bf882cf) (w 0xb7e03c87e50406 0xd4617c83291449 0x1c7c2218dbf0f99 0x1e541c643bb8e3a))) (q (q (w 0xf5e37c872b0e52 0x1b3a206c36706b6 0x276443844bb890a 0x18bc6c944bd9356) (w 0xefe07583be8a73 0x130a209c0c50825 0x134c1f845af8a16 0x1440c3811e89a7)) (q (w 0x23e44c088f68bbb 0x1bf446445f99116 0xf441e58b9e8bf7 0x19046238ab08ca7) (w 0x16e100805a8cc3 0xce019845307c5 0x2aca1f1c53b1569 0x114e034850d0662))))) (q (q (q (q (w 0x9ca332c5d71519 0x1e41498291054e 0xbec4388cab021a 0x19a647a830b05fa) (w 0x962336c5290dbd 0x34aa3b0c0690c86 0x1264677479589ce 0x13ac28088f311d6)) (q (w 0x27bc47c47b389c2 0x318c07e81d913f6 0xee44978b6d10e2 0x234a07ec4990986) (w 0x6ec4f747b99496 0xee43dc88f901fa 0x23ac47b84990986 0x14043d9885111e6))) (q (q (w 0x8dc270850509d6 0x216446940fd917a 0x258a3d9c8bd0a1a 0x27444fa47b98e0a) (w 0x3b405e88d28fb7 0x165c3d988f30dfa 0xe4443847b3917a 0x1f9624e86f316da)) (q (w 0x1f1447d83eb1a8d 0xc1c3da8341003e 0x17d438d843f0a8e 0x18cc314867900de) (w 0x22f447688f70376 0x1bf424586f304ea 0x1ecc07e849911e6 0x22f41fb8d3b046e)))) (q (q (q (w 0x34ea1f5c49d0de6 0x248221fc49d0de6 0xafc38d876b06d6 0x6ec33c806f058e) (w 0x1fa421f88f7028e 0xfac475863700aa 0x2074476849911e6 0x8dc3d98851117a)) (q (w 0x2cdc2fa414784ea 0x6ec33c836b8e36 0x23ea1f5c27511ee 0x234c395843f817a) (w 0x1be421f462989b6 0x18a6314843f91a6 0x26da3f3c10d0e39 0x1c7c5c985470c52))) (q (q (w 0xafc1a0801f11f6 0x35ec25e827d058e 0x23b45fc81d90412 0x19ec33a8055103a) (w 0x18dc42883eb0fce 0x3f43d98275028e 0xafe4758237117a 0x19bc163c6451465)) (q (w 0x15645c485d90e36 0xf3c26285430ac2 0x23dc31983ea897b 0x8dc0a382bf097a) (w 0x1314204815e828f 0x1a6c364415f8982 0x61c3f142bf8c7e 0x23cc50a84ed06da)))))))) (q (q (q (q (q (q (q (w 0xafc3ed83b90b5e 0x150c2b085591712 0x2f3440e83f702be 0x2e4c395415f887e) (w 0xf94192805306c2 0x42469382110532 0x35ec290823f0e1e 0x57c4758d7500aa)) (q (w 0x19bc33886771262 0x363c47d874f06d6 0x26ac17e8341003e 0x80c47b88710c66) (w 0x1f945fc81d9040a 0x10fc0a388a516da 0x207c07e87b310a2 0x165c45e8237103a))) (q (q (w 0x35a41de8afc81fb 0x1be40768c7a828f 0x90a0afc59711f6 0x61c02785a7016e) (w 0x2e4c0c084f8857f 0x12da1b5c54d0fc6 0xfae32c87290536 0x2bf42f682bf06d6)) (q (w 0x97c6b48d79028e 0x43c0af88f70c66 0x23ec37c80ed10a2 0x22f411b881d11da) (w 0x23c42a684f70b2e 0x4645fd415f81fa 0x25d43ab8bbd0fba 0x43c11d82430426)))) (q (q (q (w 0x2dbc5a24213857e 0x16842d38119177a 0x71c3ab436b89ee 0x8fc1b584750fba) (w 0x24410982970532 0x13dc2a682bf021e 0x1f7c0c08bfa8123 0x71e3d587b10ed2)) (q (w 0x13dc2d3818106d5 0x1da408c8c008303 0x11d45d587d9177a 0x71c16782430302) (w 0x179c2f682bf0122 0x13dc319810f15fa 0x23b442885e10a9a 0x3f44788237103a))) (q (q (w 0x57c39288bd04ea 0x46632284b88123 0x80c6a08193006d 0x1fcc438418180be) (w 0x1c244f18da3061a 0x604469881f0656 0x3f42cb80911322 0x23ac0af88bd0cde)) (q (w 0x46608c88f68123 0xf0c0f18b251535 0x3f4478854d09ee 0x19dc048415f8c66) (w 0x22f408c867102be 0x8dc5fc409191d6 0x10cc1cb80c28233 0x19a40178079006e))))) (q (q (q (q (w 0x2db437888710c0e 0x81463181191552 0x22f407e88f10b2e 0x13dc0898008806f) (w 0x43c0a340098a9a 0x23dc004885104be 0x23b40488637006e 0x23c42a684f7103a)) (q (w 0x35ea004c66f01fa 0x23c201bc27d04fe 0x2408680fd1956 0x3f45a388f08013) (w 0xbec6a640098012 0x56c1508d448123 0x30e1c6823b0486 0x3f638f8dc70e39))) (q (q (w 0x4208cc40b0505 0x63a0a3c67f0d0a 0x1e40aa40498092 0x80c0f8880a82bf) (w 0x8746cd8c908303 0xc7a0c7c33105fe 0xbe400b80fb1746 0x259c4a741c78656)) (q (w 0x84e0c088b713f2 0x6f449e80bd1101 0x23e4234895310c6 0x84a13ec8f9081a) (w 0x84e13e83271356 0xd7445b89ab0301 0x305413e83270426 0xdd44ee418184fa)))) (q (q (q (w 0x2c4a109c3af0752 0x2d7c5ef427d8352 0xa0e2a3871a84ff 0x26f20c0c18111c9) (w 0x19e45a9436b85fa 0x102e2468958872f 0x130221fc5190cf9 0xbd225bc4990a1a)) (q (w 0x17465342f5843a 0x345c2078c908973 0x1d245b4870914e6 0x27aa207c32d05d6) (w 0xe4a092cd17024a 0x137420840c38186 0x6060c088ce897b 0x5400580131005))) (q (q (w 0x270405e880289bb 0xc9c4388383037a 0x1dc41928cc11ba2 0x2c02280130a5a) (w 0x28404c8047002a 0x13b640b881b0146 0x2c6427cc327102d 0x742b6872b06c2)) (q (w 0x1bdc00a800b0026 0x1c24422870f106a 0x17863a6881b09da 0x23ba27cc4f91035) (w 0x4c13e82e50102 0x251405080990016 0x20d450a88390352 0x1bdc39585650e1e)))))) (q (q (q (q (q (w 0xc6c1b084dd0bc2 0x2114022804709f2 0x11640d84ed0e12 0x26bc6e284370a95) (w 0x200c3fc8b1d0aba 0x6f45c28bdb1382 0xcac1948dd1101e 0x1cac41c8691102e)) (q (w 0xe45d48cb10e52 0x60437b86e50132 0xd9c38788350e1a 0x54009800b10e2) (w 0x1141c18b19108a 0x28c27687090142 0x61c2d3400b9036 0x560c38bac8027))) (q (q (w 0xe611d80af047d 0x1b1a022c5490965 0x18e40c040478cfe 0x2864ad81808133) (w 0x1aaa051c60b07e5 0x182c1fa427d8c16 0xfd62eb818087e7 0x602259c6a10301)) (q (w 0x18740c044dd8c2e 0x13e630c818089db 0x6022a5c61b0301 0x182c11a45d78c42) (w 0x8c63058230846b 0x6022f0c63f0301 0x1c340c046178c76 0x186e305864c8c33)))) (q (q (q (w 0x60230ec6430301 0x19040c046218c7a 0x18e638581808c53 0x60231dc7050301) (w 0x177c0c04225844a 0x18f634d81808bbf 0x60231fc6a30301 0x8ac0c043ef87de)) (q (w 0x87e10f81808457 0x602111c2230301 0x8a40c0422d845a 0x190653a81808453) (w 0x602321ca6b0301 0x180c0c0464d9622 0x196630589988c07 0x602334cb7b0301))) (q (q (w 0x1e240c0469b976a 0x1a8e65081808d43 0x602355cb230301 0x2edc0c0470598c2) (w 0x19ce33981808e17 0x6022f5c5eb0301 0x2ebc0c0470d95c6 0x1e2655281808ed3)) (q (w 0x6023d5cbf30301 0x2f5c0c047b1970e 0x1f6e50481808f67 0x6023eeca550301) (w 0x2d840c0461f8c3e 0x1f9652781808fbf 0xab23f3cbc90301 0x7140c042ad8c16))))) (q (q (q (q (w 0x1fa66148180838b 0x6023f9c9cb0301 0x24440c047f991b6 0x203e58d81809017) (w 0x602157c60b055d 0x31940c048179062 0x207e64c81809037 0x602411cae70301)) (q (w 0x2b5c0c0483193da 0x20e65c08180906b 0x602422cb1f0301 0x347c0c0486393c2) (w 0x220666c818090eb 0x60244ecb650301 0x29c40c048a9988e 0x22c64d48180915b))) (q (q (w 0x60245acc850301 0x31ac0c043238646 0x1d663ac8180916f 0x6021a4c3490301) (w 0xe8c0c048cf93d2 0x236e67481808747 0x602472cab10301 0x362c0c048ef996a)) (q (w 0x243666d818091f3 0x602488cdb50301 0xd340c0491b94ca 0x6ce0d98180869b) (w 0x60208ec60b0239 0x9bc0c043118622 0x1a9e353818084df 0x602330c6610301)))) (q (q (q (w 0x182c2fc47618ec2 0x1ee63dc81808bf3 0x602332c6650301 0x182c0e34115822a) (w 0x71e64781d48303 0x23632584850119 0x6f44138a3f114d 0x142c26a41d58016)) (q (w 0x15c45e985a28c17 0x249603988d29243 0x4c201ec03d148d 0x8ba49ec103065e) (w 0x2c05449418552 0x25160058a6e8153 0x2932494c00b1251 0x2c498494f8016))) (q (q (w 0x24d600589349263 0x278a4a9c00b12c1 0x2c4f249598016 0x25860058a0692b7) (w 0x109226bc00b09ad 0x2c1da44258016 0x10c60058430876b 0xeda217c00b085d)) (q (w 0x2c1d843b78016 0x258e0058a0e8763 0x29424b2c00b1421 0x2c5fa49678016) (w 0x201e005880692df 0x19ca3e0c00b0f81 0x2c36b46738016 0x1ad600586b48daf))))))) (q (q (q (q (q (w 0x273a3f2c00b0fc9 0x2c41e49718016 0x25e60058aa6907b 0x27724c2c00b198d) (w 0x2c3f949918016 0x27e005809e8fe7 0x218a40bc00b102d 0x2c44048638016)) (q (w 0x26660058d169103 0xc8a4d4c00b1671 0x2c45343238016 0x26be0058cf4914f) (w 0x24421d1c00b0745 0x2c63e49118016 0x27060058d90937f 0x6ca4e5c00b1b49))) (q (q (w 0x2c39941b38016 0x98600582608e67 0xc4a4e6c00b1b65 0x2c67643138016) (w 0x194e0058652939f 0x103a056c00b0159 0x2c092440f8016 0x2e0058212824b)) (q (w 0x84e24c86390de9 0x9e611f82790481 0x2a2174c2e90e85 0xea415481690192) (w 0x5a60288aca8193 0x1a844e8cb030639 0x3fc05449d38456 0x278607f831a93bb)))) (q (q (q (w 0xe6e19c839b1322 0xea41d782ef12c1 0xddc20749e3865e 0x27964b083ac881f) (w 0x27a6330806312c1 0x278c1d383731331 0xaac4ac838093db 0x1cec3648cd502f2)) (q (w 0x28c61642ab8e7a 0x266409a438188a6 0x254c0ab80a888a7 0x254e314854a82af) (w 0x25324fac4b30e75 0x14346b649fb9816 0xb143db8b8493fb 0xcac17c8dac8f6f))) (q (q (w 0x28263848180940f 0x6664f681991251 0x27b617d82fd0039 0x283e24e80ad1361) (w 0x1cf2508c361134d 0x131250dc63b0966 0x19f61e7867d1362 0xc4604c83f50621)) (q (w 0xeda4d8c33915b5 0x313c5d04a1d8bb6 0x289e1528698944b 0xbac57089610cc1) (w 0xfc2518c225065a 0xcc41a6888100d2 0x28ce4fc89489103 0x22ca51ccc031195))))) (q (q (q (q (w 0x290651c88f514ba 0x25241fa8099132d 0xb14520866f0cf2 0x265e51c88f51166) (w 0x265c5bc8a070ebd 0x844465832b0456 0x32ec3db475f9132 0x22cc44c875f0c5a)) (q (w 0x28e447a82f90656 0x20a23afc7091196 0x28cc1958a0703fe 0x22cc1af875f043a) (w 0x1d7e4658a3911ea 0x3ec0318d5f1aa1 0x1d7c190831d12b2 0x232c384832b05f2))) (q (q (w 0xc845c288988643 0x1c243af831d06c2 0x23d417c832b1166 0x3b2190c8cb1472) (w 0x28e4190894d0df2 0xd7445940ed91c2 0x18041548afa8643 0xaa618883f50d56)) (q (w 0xe8a3afc9290fc9 0xc8438e47b78a32 0x1f960d58d8c8643 0xc1a414c64914f5) (w 0x191433e49978666 0x126424d8cc89473 0x15ac4654a418dd6 0x291e38a86f48ad7)))) (q (q (w 0x23d444c835102e9 0x232c076885f0ad6 0x9f466a4a4b846e 0xf3c1ea8489013a) (w 0xc843378609055a 0x191c5768a4b0e9e 0x23d40de893903fe 0x232c076885f0ad6)) (q (w 0x23d4459835f1466 0x2f44fd42ad8ad6 0x2264190c87d11c2 0x24e446588b3055a) (w 0x217c2b588f5037a 0x2ad81da 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,990908476992716841),(4,864777446627999785),(5,9445602261634724995232),(8,128657491853445),(9,3579082729849251635217),(10,3579091737044815364113),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,9408798846029609214109),(16,683378568613166744700887179286),(17,468400752277372933),(21,3837233542096906035205),(22,900812295524974729),(25,125358554259597),(27,4021719004379605180441),(28,468396903785332753),(30,3172993119559591542788),(32,531481937547378695),(33,905319193217540233),(34,50033685340180),(35,9445804951658792001744),(36,954832945695694908),(41,31435650374687562276347921),(43,9740205143287027277828),(44,7969822190145161535621),(45,70126147015730145602445445),(48,8449545644995675234437),(50,531476438982516743),(53,70125077104573321095487640),(54,900812294115631236),(55,481942341511651369),(57,1581238),(59,9445804948358646309065),(61,12349513765),(63,108312365498509),(70,905332389907341457),(72,12148088995),(75,14942214005766452543494),(76,15638241382),(79,923333042776555660),(80,6789226074625289551974),(81,13423403111),(83,860240859504279577),(84,11678236816),(86,1031440325292630162),(88,8707655931444424056965),(92,24181209833117721066348556),(94,1148535015250239645),(97,2109608306843768346560514587131928),(99,8560230603689764896913),(100,77378373754333815217905815),(108,100617462030469),(109,1004359347591618633),(114,30829305676286903606886404),(118,123156846288992),(123,9113754549483296104617),(124,1252047977422446610),(126,1837521979516092461),(131,990909029164687524),(134,12886310973),(135,414379549934166035),(136,963870386419851410),(138,77078097816448050262253670),(139,105007722897449),(140,8449590678241492107427),(142,348491517940538934109755182184602239418471),(146,8006756223334684565657),(147,436900846807425041),(149,67706524421509768941813856),(157,3800475182281756475436),(159,827437),(163,130307497607301),(164,53330676531225),(165,6510256173),(171,633902378359595176130824749200),(172,572022030103961665),(175,990887036516016261),(176,486444290798067732),(179,8707854094226343305349),(180,31435650374687562276216849),(181,60453338465722317271195801),(183,117658147291287),(186,9408659227293394673689),(187,108314043498629),(192,74355690229874573739974759),(199,77075773301490041740353689),(200,35738154844191),(204,9445602261634724929689),(217,77380661420814381813465190),(221,8412580083309285474341),(222,5704785945),(223,64877964705827),(224,125906430894124),(225,6107603004),(226,125906229502054),(227,42540468468883128537408631608762359878),(231,7121271975400784101416),(233,125357210992685),(234,729663412841750553),(244,54168251868404479359304285120224337928),(265,9224389968582357172326),(268,1324083581899038754),(269,1324114368627269666),(271,92919941062758),(273,96218610196582),(274,100616656707686),(276,96218475946086),(277,100616522457190),(278,100617059360870),(279,819750800968704162),(280,783718705347706983),(281,38085258972452033805811718),(282,819750800901554279),(284,1324083581831913481),(286,4095645584566042001416),(294,531478637602578451),(299,8560081976655387877385),(303,31435797948646747076239365),(304,71335257226218820917772445),(305,64877763403795),(306,15235195044),(311,1148542162075721830),(316,3837197511650619736072),(318,1144045712696524903),(319,21103888009987555934147574658358419486),(320,122608365330550),(321,7248552027),(322,1026937271796375576),(323,32644834507276465109377092),(324,9445764404414980137129),(334,8634085154322931490912),(335,1153052362061488304),(340,631420755219221883950848082022),(341,633902378359595186579071369408),(342,123156845879392),(343,94019519832167),(345,72242025639115965536231564),(348,954857690344464409),(351,257520848017082000808675057681),(352,3984965149814424313933),(355,1062975421309165769),(358,529870376669163829950157144080),(367,554663635604294138714731511941),(369,1044961020786155693),(372,62871263824369477196325004),(378,70126146975197199670255779),(392,140203101831270),(393,77076437420313189824143526),(397,855785096552431766),(400,67707705026598947527172137),(401,7121267468501817434214),(420,609136625364764877852272533606),(421,486447590608248900),(422,1148526768912932966),(423,3837107434709732958216),(424,125906363785385),(427,1058471818326024355),(437,959366236768223379),(440,468429893160771625),(448,7933059319032393703527),(450,3246811622151467221009),(452,1582183947967596249195681071366150),(456,99517749108869),(459,454910296507916324),(460,1031445275242553477),(461,77680605177708426292412569),(464,125906229543075),(465,8449581680389965389926),(472,108312768168068),(473,109412279795844),(474,116009349562500),(475,124805442584708),(477,2393581855892598078381249943535660),(479,3394597273063909433349),(491,572013232131653692),(494,1026937276964864197),(495,954875284611965060),(496,1026932878649892996),(497,14966546578),(500,179226167279687),(501,4686004476656014925860),(502,179227241136199),(503,118210990497894),(504,14362935495),(505,14362927207),(506,15369789542),(517,3726656682439398301769),(518,8523661377),(519,1148524020133863577),(521,70125372288515545213837457),(522,8560248627436069265541),(528,1824016129241759820),(529,8412530542063110619180),(530,112710814679172),(533,7932955736791659724953),(534,125906430894213),(535,120407396073604),(536,129203489095812),(538,63475874371180876157657220),(543,8560320691627378376857),(546,807172572763133262769930436646),(548,8449590665596907053196),(549,743153319124181090),(550,1031445275377049801),(553,65289115531160426537730184),(556,1941569),(558,3837386664484639416328),(563,118761685950660),(564,12282405017),(565,30830486299435568262791184),(566,57430765657770610398552216),(570,1513254010118275088),(571,237708971168674583382570696710),(572,396351403905458196),(575,1153052360249286801),(580,1008921229187940496),(586,4353827965996116385811),(587,222855202075916985854280646660),(591,1067481769849749549),(594,954851092133806121),(597,74355727132375418844422291),(598,3837377677628765667349),(601,17114718310),(603,120960709206169),(604,70126146975193350909665413),(605,9445804950007443751057),(606,574469467897426504574728593493),(617,122610110759111),(619,8191327264458147430550),(621,396351403905458184),(622,9076870068534930620518),(628,70730720768154582065520845),(630,9076843043636752203878),(634,3726679202636424093716),(636,9076870068534930358374),(662,12148170884),(664,9076793500193768792262),(666,3837377684775725506565),(668,3800358068347996520473),(677,1071984267951915110),(681,32040076413534074370113612),(691,30224768970496094926585860),(693,15033966688),(700,753709),(701,14462814860124271362078),(702,12913288357382577635358),(710,8227927965295285297222),(711,1031441426146500777),(712,1008928926708973726),(713,1144037465621479582),(714,1144036915530088606),(727,968391031967523012),(731,250089580487275943166698717190),(746,292185285143085369019565654038),(747,9076870065234516426854),(750,3579064707200713932817),(751,15235047526),(752,15638012006),(753,418884797151461418),(757,4990047234985534081378692551598162),(764,68915856024422285364953133),(765,14362771575),(766,100617461989529),(769,8707894634869326946406),(773,74357129229059453252870342),(779,128108474212454),(780,16577388646),(781,1049464070926041191),(782,128106594902118),(783,77380661339757836468813926),(784,128108473950310),(788,15637749862),(796,16577650790),(797,17114783846),(798,16040943718),(799,16040452198),(800,1031442525658071142),(801,1031441426146426982),(806,9445881498006969516134),(809,1053962173867958469),(810,69826371133527),(811,5152044032257279179542126351687710),(812,109962437927015),(813,9076667383459068944550),(815,633895425966095133300089233584),(816,7010591510958192271462),(818,1062975417483559014),(819,131403317862562),(820,1148547113166618726),(821,3579064689608527888401),(822,531478638341349426),(825,7121267469050499432550),(830,8560320695476474683556),(837,90716957892709),(838,53330676416537),(841,46734412054573),(843,33551602663442038795665414),(844,1648386740300103726),(845,40878588658308655252281199112474664996),(848,1071984266945257574),(849,1071967224515027046),(851,69218862391245859177250918),(852,9076766462650938220691),(853,9408902454660233035878),(858,9408888922420270260401),(860,106115020202153),(861,9408947493956987895987),(874,215425142586392244015402713092),(875,108314177724548),(878,131400163311710),(881,1112518865903722660),(898,1062975419631042662),(901,1062975419899781222),(902,140203102093414),(904,100617462030500),(912,1031430429688012966),(918,815244451554623528),(921,574473397312222656696186904738),(928,1153061708313116862),(929,62870636635070971071570060),(936,1751918947952803844),(937,1751958535203831884),(938,1769933346462285828),(939,1787947744971767812),(940,7933059328928937877606),(941,14610172612439680614406),(942,1806001730732277836),(943,633902378359392499852666716262),(944,60755311598653848641806438),(945,3252489),(947,9445795942809665667199),(948,1153061709117907046),(949,14462598659850004201478),(950,262469585527588075253608267780),(951,14794640053176776130566),(952,9076622342513851834518),(953,15089787958356128956422),(955,3219733),(956,3252501),(959,3252503),(961,125357748953229),(962,828761848311808040),(963,56627869065251),(964,129757741351014),(965,1947346554134476421422183438548998),(966,1040463),(967,1044961021390299300),(968,3350817),(969,77380034168492421826535621),(970,51682885673030),(971,3350821),(972,3219781),(973,463924643527991334),(974,3252519),(975,9224480051020600803506),(977,3350823),(978,3219755),(980,38387305919409498479984711),(981,1108014716520022118),(983,737844302162140925631242977306),(984,129207046316134),(985,69218936178212807294337126),(986,1769972933713313868),(987,8449568162992671105126),(988,1148547111690059878),(990,3252551),(991,3252549),(992,11879653534),(995,3285329),(996,3285319),(997,864790645600100416),(998,32947139744651717431099436),(999,38387748681803513654362188),(1000,1783483732595425356),(1001,116561655046169),(1002,3285359),(1003,1837526928123871308),(1005,1062977070777794662),(1006,9445881511200907837542),(1007,8781695138458540515430),(1008,89070240825423),(1009,172881056634402428695323078017861426479110),(1010,7969862735737021210769),(1011,125905692598374),(1012,9445881521096176820326),(1015,900808995714924616),(1016,9445777926760882086064),(1017,7933005281335363051622),(1018,572010483352567839),(1020,4990039799489383772207118158020710),(1021,117112149622939),(1022,69826907979823),(1023,1144003375592931454),(1024,1026909785281298532),(1025,89070912028804),(1027,8449581680388824539300),(1029,1031441426146500710),(1031,8191327264457543041126),(1033,15905333293),(1035,8449433037409784873062),(1037,70124449807171929561407590),(1039,1044943977483362406),(1040,7896021708000048857174),(1041,77380661339757836670263398),(1043,954852191243370580),(1044,8449626709787021705349),(1045,120960776315059),(1046,98966919331972),(1048,9408807862025627959398),(1049,328789163828887577),(1050,1148542163283918950),(1052,9445881513400602271846),(1054,1153027619761234077),(1055,436884902143983641),(1056,35667370430758769427931209),(1058,1153061708111528038),(1065,729666712316706840),(1068,972895729294418073),(1073,7121267459704650645606),(1080,864780198695960640),(1082,7010586999660439847014),(1083,128657491853468),(1088,77076917031147808721412198),(1094,123616244075262640916799494),(1097,69219342056131922356371597),(1102,9445804952204587901030),(1107,990909026882699396),(1108,70124486763724767159984230),(1110,8449437548707738624102),(1112,9076870066881837711462),(1114,77075810226508333615022182),(1115,828762947690086502),(1119,1053962173800874068),(1122,9076816020391130185906),(1127,69217755442460957411967078),(1130,120960574849203),(1133,1031433178601300070),(1138,7010591510958326489190),(1140,138003206545604),(1143,6752323580378127450214),(1148,4990062090267444351976442084081686),(1150,71335183677961896250147016),(1151,531483586680471602),(1152,130306423800013),(1153,7416383839136856023180),(1154,9224480051571094864050),(1155,109961364119641),(1156,117661167190105),(1157,1144024266716463193),(1158,9076870068531105128550),(1160,8707894635969509474406),(1165,1108014716520284262),(1168,4686004472810744512543),(1170,1491008),(1172,12953460894),(1174,74355727132375418508853392),(1175,959382182840967301),(1176,11879686302),(1178,74355948493304303560368272),(1182,7969961819877565268121),(1184,819752450236145826),(1186,122607426191521),(1189,64987621946024666032447634),(1191,131403519107230),(1193,1071965574308085862),(1194,8449599696438547857609),(1195,117657945514073),(1196,140200551833744),(1197,12819243169),(1198,7379512873936181411912),(1199,884781),(1200,106115691372688),(1201,106114751766686),(1202,9445602261634725028000),(1203,1153027619761332384),(1204,193133457167108237248782532614),(1205,50033685340228),(1206,884801),(1207,9224480020230516654212),(1208,77378373727311667429384349),(1209,1941564),(1210,262470492037476315198321115140),(1211,9076798003793328914582),(1212,64986884076261718724296848),(1213,1026915284316102803),(1214,77379960349964539975245969),(1215,3984965149814423920681),(1216,486445391383207977),(1217,33249297426088779860983830),(1218,950359038520238226),(1219,436884902144081945),(1220,8707917141872414662796),(1221,1153051262549884977),(1222,1044961022799421613),(1223,1941549),(1224,106114751733918),(1225,990910679707459780),(1226,1941725),(1227,106115020243113),(1228,106114550341785),(1229,120960776315027),(1230,9076798002144061595846),(1231,12282405028),(1232,75566055071195379099230367),(1233,9076798002144061595798),(1234,122604070289518),(1235,968378385771700377),(1236,77076953929147253691629712),(1237,12349513875),(1238,9076770979996407218326),(1239,1031419433430794380),(1240,70125113998057619821215897),(1241,4353854988144777797702),(1242,222852783929048794871435083782),(1243,262470492037476321796196270086),(1244,833265447134036008),(1245,128106594992228),(1246,959364587500781715),(1247,7416419875631530279070),(1248,7416415375880193605790),(1249,1022438076189417668),(1250,100617462030489),(1251,1008907483748835424),(1252,97318120980524),(1253,75566940577960761782321298),(1254,108312969625746),(1255,95668317429913),(1256,609138739435355145068157591670),(1257,4990047222293879353072849135779942),(1258,8707908163813036957892),(1259,120960977666261),(1260,125906430894243),(1261,123156644962400),(1262,824254399589310608),(1263,8560158545546373832840),(1264,7010591510957521100953),(1265,1153027619761160345),(1266,77378373727311667630702736),(1267,7010591510957722460310),(1268,477900472504160116484212858982),(1269,869295345141883030),(1270,1008905834346872928),(1271,56631627382820),(1272,9076626847213192241302),(1273,8560320698775009566884),(1274,9445881521099733975142),(1275,118761551593619),(1276,6778486829),(1278,7933059319583089246361),(1279,53330676514847),(1280,8191327264458348740791),(1281,828746454143139873),(1282,905323042515001497),(1283,1031424932129742981),(1284,77075773324007489383063655),(1285,70126146975197199200444552),(1286,1031425481348817032),(1287,8560320693827207323829),(1288,968374537346555967),(1289,124809335472341),(1290,69825498636350),(1291,120960776331477),(1292,436897548071370772),(1293,1153061709118160998),(1294,125909316288644),(1295,6161744005855139651654),(1296,869299194036560032),(1297,9408708773487305965718),(1298,631420150645618113491829825714),(1299,1648386740300103743),(1300,1062977070777671843),(1301,64986773391292577327947926),(1302,1044961020786090148),(1303,1044961020786090153),(1304,905329640255856742),(1306,117112082825309),(1307,8818588603513530818696),(1308,1031445275242733732),(1309,69825297104947),(1310,3837319124235667931153),(1311,1810497),(1312,77380661402830224303497427),(1313,499958389490360388),(1314,968374536876777616),(1315,9408947487359716966578),(1316,59380540940324),(1321,436884902009708561),(1324,129208187396292),(1325,6494037635399687618700),(1326,7248289837),(1327,88515048620092),(1329,8560176560494236450949),(1331,120960574963781),(1332,8560320698775009304709),(1334,8449599696438547857613),(1339,7932928714643804045465),(1340,116561655931021),(1342,328785314464317460),(1343,14631002263),(1344,15704875175),(1345,584378428746742609997659922589),(1346,3837138964855463813125),(1347,9076653869361651851427),(1348,9445795929614049476777),(1349,455615133428830169469295992983),(1352,2576128490155799620173544684650502),(1353,3246955742287815188500),(1354,3136275277845557878804),(1355,1031445275444158665),(1357,31435797948646748888268820),(1358,7969961814379738636420),(1359,486445941273698372),(1360,414379550068875332),(1361,968375087236694163),(1364,125906229543085),(1366,125909249663177),(1371,292766964148150304),(1372,531485236082286662),(1374,463926292795432998),(1375,1783483733065187388),(1376,6510305340),(1377,9261121310098747441318),(1378,118761551593651),(1379,7969952814327645249700),(1380,753729),(1383,120960709206217),(1384,9445602261633181343881),(1386,7099155351487940967603626408411166),(1388,5571448183400665071686),(1390,4353868500592994476102),(1391,70125113957525223174881425),(1394,9445602261633785397393),(1396,4353827965997123420182),(1398,129208187396260),(1399,129207985578148),(1401,135804183290052),(1403,963886876476629076),(1404,35667112104275346490728470),(1406,141574247927619703868542453061631195791364),(1407,5571448186699267104850),(1408,3732416491514034475475223639154761),(1409,131404458352758),(1410,74355948497810652570968233),(1411,6789226065828122878088),(1412,1810492),(1413,50583374045252),(1419,116558433886297),(1422,314468810017979606454432301062),(1424,193137990638882247014325813254),(1426,257522056942901639629253148693),(1427,314468810091802614296880726022),(1431,990910679573143685),(1432,7969898764534040232089),(1433,8191327264457341984921),(1437,117657945448533),(1438,9445602264933259804825),(1439,118761551708225),(1441,680091924392255496),(1443,7248552021),(1445,486445941139071012),(1446,77077470564091997629104212),(1448,8449410519962276364451),(1449,486444290798067748),(1450,31435797948646749693878342),(1452,15905595477),(1454,990887036516016273),(1455,7181140013),(1459,4353927054535982620710),(1461,35667112131297494145056841),(1462,12148121763),(1463,50583374045204),(1465,138003475005653),(1466,117659959255191),(1467,47152018080079915230937104),(1468,1026943871617933408),(1470,7084346957107568115873),(1471,70126147164364328548991108),(1473,8560118005452542083217),(1474,35738289020969),(1476,1053962173263904832),(1477,128657491853492),(1480,3579064689608527872017),(1481,314468810091802611546289471494),(1484,954856040003436588),(1485,9224480048271284650147),(1486,463926292661215268),(1488,1053968221517553861),(1491,1008892082800304153),(1492,69825498636353),(1493,32039854998555396720361488),(1496,4989943235028163053393220659781640),(1497,973052003854295134329460924422),(1500,69826907463703),(1501,77682560577619534917451926),(1506,69826907979841),(1507,101167217877125),(1509,35667149056309186600919061),(1510,69826908004383),(1511,8523792463),(1512,237708063957665923211175526406),(1513,69826907480095),(1514,250093812170447533423001124868),(1516,1053965472738410592),(1518,4686004467858848030740),(1520,35738154819625),(1521,1053962173935091798),(1523,35738154688537),(1525,1031443076219551877),(1526,4021804587618616844308),(1528,436897547668693017),(1531,3247009785483343634437),(1532,864790645533081752),(1533,831925026245498467605738160144),(1534,864790645532983333),(1537,12953510069),(1538,48380659310599),(1539,70730720768154582065520804),(1540,3837251552646923583513),(1541,69823350808617),(1542,999917328065290387),(1543,57430765657765662059315344),(1544,3246919713490326421521),(1546,106115154485412),(1547,486445941138989091),(1548,436884902009765913),(1550,4353900032388126613551),(1551,3726679202636424093732),(1555,3837125451857222836232),(1557,207996898847158477818741964804),(1558,968391031162069145),(1559,1148524020133961878),(1560,31435502800738821360656454),(1561,990909030104375495),(1562,7181475900),(1563,1148524020201087152),(1564,1837528577391312941),(1567,468400752277348360),(1568,1058442681066487971),(1569,3837377657284981891077),(1572,572022030372397118),(1573,119686534126683053747281926),(1574,106115020038291),(1576,3578997135614587117588),(1577,35737148137504),(1578,1026919682362613907),(1579,7969822195092963901573),(1581,564532698138107373520033136656),(1583,17614096578915487738135293733546131472),(1585,12148048019),(1587,71335183583358810579714142),(1588,1026937276964839561),(1590,53332488683599),(1592,31435318297265438485454873),(1593,1153061708850094302),(1594,31435318265738591692202009),(1595,990909029500354713),(1599,905332938588864598),(1601,292766963879583761),(1603,14362337359),(1604,12886376509),(1605,8523595841),(1606,7084364974254185283648),(1608,9408663734191557648528),(1609,116561186037844),(1611,6778527789),(1613,688321261383687067046227623944),(1614,14905257468874591666192),(1615,9445777915215808602288),(1618,571992890830872617),(1620,3578961117263801163801),(1621,6510256188),(1622,8449514110450958409861),(1623,572022030774812719),(1624,69825901109295),(1625,12081004605),(1627,120960574849171),(1628,8560118009301034123397),(1630,9408668240540568248489),(1631,101167217803411),(1633,8412688192243150422148),(1638,69218825493243658984988712),(1639,9076626847213796245663),(1640,31435650374687562141933576),(1641,1783480984286117948),(1642,1153052362330144913),(1646,100617395003524),(1649,3726638666391285735444),(1650,7268485587786690797638),(1651,70125113998062017867710609),(1653,1144042962843959422),(1655,1031443076219551945),(1656,900812295256481924),(1659,1062975420436652185),(1660,1062977070777917636),(1662,74356059205296692592320662),(1664,250093207264734787054222835718),(1665,55531847393340),(1666,1053962173263577112),(1667,25994783020972103023345680),(1668,84023591477500862676541448),(1669,12349513891),(1670,3246771085906261729288),(1672,1153061708313092311),(1674,7711207445555250233352),(1677,8707894651364685750405),(1678,35667370430758769427734575),(1681,807168341448910074680627986440),(1682,8560226109437932511365),(1684,19608222558515868021109983034174652420),(1685,423386749323616326),(1686,98967589756989),(1687,6510256193),(1688,12349530293),(1689,4686004472810811408417),(1691,100617462063273),(1692,572010484829167638),(1693,8449473576405178662976),(1697,900805694293991495),(1700,35667149065308140994945062),(1701,12282405033),(1703,972888033719558289),(1705,55616233081574212418125884),(1707,6789163013784072274065),(1709,55617007930405251917725829),(1712,55617340003333672759754888),(1713,455617249196601954610082660485),(1715,8523358240),(1716,6778691661),(1717,74356907728502485467472022),(1718,7969961814929763090585),(1719,8449581680390435315910),(1720,359040998698670677621924544518),(1721,76775201828336747751743524),(1723,1031423831544315944),(1724,7181475932),(1725,328789163828871193),(1726,999917878961954963),(1728,1031419433027993733),(1729,118477608307068424572575750),(1730,815242252061605928),(1732,463922444504834121),(1735,945856537733341331),(1738,57177826205703),(1739,1153052362061512813),(1743,106115020128409),(1744,815249400431583365),(1745,100617461899411),(1747,468429893161033796),(1748,9445804936813304217769),(1751,68916741670855886178033801),(1755,1031445275444158597),(1757,4353850486194484994118),(1761,3542180232303420604461),(1762,125906363785389),(1764,17282012691426659095524608977703845892),(1767,1008922873286893592),(1769,7084369478954398359704),(1771,7895737939986670592079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca4fdc3f5058d 0x6f449c88cb0642 0x3b442f856b11ea 0x22ce206894c8643) (w 0xab6156856b11ea 0xab40ba8329138d 0x15ac47a83211132 0x3b646580ed10be)) (q (w 0x2c414586630539 0xc2c4f6807905be 0x3b417088cb01da 0x44c0de893910fa) (w 0x7dc46540b1870e 0x12aa058c0ed0162 0x276c42f41758602 0x1ae446540b18162))) (q (q (w 0x2c607680b111ea 0x55a0e7c275039d 0x27a405041578e2a 0x88454589ea8143) (w 0x1f1422242ad9332 0x300c47a42df842a 0x217c0de832191c2 0x27ba255c8cb1272)) (q (w 0x25d40ee81bf0952 0x2aa44a48c350a6a 0x1544131816713da 0x4ec0e1866f0a86) (w 0x23d41ad871d0e3e 0x3b413a8927106e 0x2c444c862d0df6 0x198e69888e08277)))) (q (q (q (w 0x232c09d86b9866a 0x4ee255887d1272 0x1ae625586b91195 0x22d40cf8b0916b9) (w 0xd6c470832b05f2 0x23d46e7894d1196 0x12ac089813b0d72 0x2f1a09dc0ed10fa)) (q (w 0xf94276419f866a 0x23544ca86068957 0x23d235cc6f107b6 0xa7443e483786b6) (w 0x3b46e288ca90fb 0xf6c30348b591c2 0x1a1c09d86f113da 0xc82493c0ed040a))) (q (q (w 0x13142a1871f06b6 0x27bc00e83b9093a 0x3b45b681d90406 0x2382190c8cb0276) (w 0x232c190830b05f2 0x25244938aa88643 0xc8607688cb0642 0x2382493c47b1071)) (q (w 0x24e646588e188d2 0xe3c4a6801f174d 0x424192836107ae 0x84424e8cc30a42) (w 0x186441b823f003a 0xd040ec83030406 0x3b43318b6d17f2 0x226402a83210276))))) (q (q (q (q (w 0x2c445a8b7910be 0x7e46588f5122e 0x130a41bc56b1272 0x208c30f485f8802) (w 0x187c51f8c328c3f 0x2c4259863b1482 0xc8441b85e10276 0x22cc46588f50cc6)) (q (w 0x187e2b5832111ea 0x9ca203c40710bd 0x1fc3a2828f056a 0x1304261829d0a5e) (w 0x18ec259813b01da 0x25643a2407f8642 0x146426283410a5e 0x1ba45ec807f0812))) (q (q (w 0x101c41a86690a96 0x2c435e848508f6 0x178431d84b30276 0x232c5b686630642) (w 0x1fe076861f0e92 0x1724378844b0615 0x21f4619429d906a 0x1b2c3378681053a)) (q (w 0x252409d80ed00fe 0x12cc05888b516f2 0x1fe46583210bc2 0xa7605888e117f1) (w 0xa7418187b910f9 0x198c190813b1866 0xa7630f87491196 0x1d1400e817306d5)))) (q (q (q (w 0xc2c4ac83151a4a 0x152c37486f1045e 0x24c4362829d106a 0x2c403f82e705aa) (w 0x178431d84b30276 0x232c5b686630642 0x4aa00ec0ed0c3e 0x2db400e86f3093a)) (q (w 0x7c465813b01da 0x7649c861f0e92 0x187c00e856b0e9d 0x153c3fa89b4803b) (w 0x2e200fc71f0a8e 0x153c2d3407f88e6 0x119430740b188e2 0x153463640b988c2))) (q (q (w 0x4ae48f84f701db 0x31c209dc4ef16d5 0xbac4d8422f8a0e 0xad62828bf0853b) (w 0x118c23084eb0995 0x13dc2a685a085cf 0xc5636c80b88607 0x189c5aa43218996)) (q (w 0x8ba203c46108be 0x2f3c499422f8c6e 0x112e3188b548813 0x1f82238c1fb0cc9) (w 0x121600d80190022 0x7228ac5150039 0x1d2c00e41a98352 0x145e28b801c8ad7)))))) (q (q (q (q (q (w 0x7230fc74d0039 0x68c00e41a7834e 0x15762ae801c8347 0x72331c7470039) (w 0x156c00e455f8abe 0x11f623e801c8ab7 0x722d5c5ab0039 0x160400e45858b0a)) (q (w 0x160e2c1801c8b03 0x722c4c5890039 0x16a400e45878b0e 0x16b62d6801c8b53) (w 0x72240c4810039 0x16c400e44838906 0x121e243801c8b63 0x722dcc5b90039))) (q (q (w 0x146c00e45b38b66 0x143e287801c8a37 0x72288c5110039 0x142400e45bb8b76) (w 0x6be0d7801c8a13 0x722aac5550039 0x155c00e45b58b6a 0x15fe2bf801c8aaf)) (q (w 0x720cec19d0039 0x65c00e419b8336 0x6c60d8801c832f 0x720d6c1ad0039) (w 0x16f400e45c78b8e 0x17062e0801c8b7b 0x722e1c5c30039 0x171400e45bf8b7e)))) (q (q (q (w 0x16462cb8590803b 0x12222c9c5970b25 0x165c29044898b2e 0x158e2cb85628a43) (w 0x148a0dac5970369 0x165c28e45238b2e 0x165e2cb874e8a3b 0x28ba2e2c519165d)) (q (w 0x11ec03b46698c8e 0x2e196800a80ef 0x1f920d5c1ab05d1 0xc9c0e742e98672) (w 0xa76325829c839f 0x32a235ec2370e59 0x140c2ee46c586be 0x1cb63818b6a8bbb))) (q (q (w 0x6620b4c50302d1 0xce40504199865e 0xab619c82ac8143 0x4ea274c42709d1) (w 0x56c1c4413b8e06 0xaa604c82a88713 0x171a3a3c6ff1601 0x248a3a5c51b035e)) (q (w 0x1d3e287874d9a56 0x2a4494863f0d9d 0x117c2a185a08fcb 0xad442b482388c6) (w 0x1e5241bc5190a2a 0x112a42fc46308c2 0x13ec43ec46108be 0x23b40de88569133))))) (q (q (q (q (w 0xc1460a832b1167 0x2f45bb48b585f2 0x23862c282cc9197 0x1c0c23183150e59) (w 0x18ac49184ef062b 0x245e24086d091eb 0x1c0c23184610641 0x217e42f891e8643)) (q (w 0x132a18ac62b0629 0x182a49cc48d09ce 0x14541d1460b87de 0x25261dc84c28747) (w 0xc5437e870d0811 0x25363188320862b 0x15446c834d1121 0x25345e783fd1266))) (q (q (w 0x1bf418a892b0c62 0x248c42b890f07e2 0x138428485170a2a 0x25221fec46108be) (w 0x117c26583f90916 0x2526277846308c2 0x16f24d8c3fd0c62 0x10224dac47d0ab6)) (q (w 0x285c2aa848518e6 0x22c4d882cd0c72 0x107420d80950126 0x24ac1fe89b5083e) (w 0x344424249b1921e 0x24cc1668c730966 0x26c437b86f90dfa 0x106c04a80930116)))) (q (q (q (w 0xff44da841f083a 0x1d0437e84088def 0x1ec431e895b1246 0x742aa84850cbe) (w 0x1bdc2f084810b7a 0x2e237bc3fd136a 0x1bdc31285cb0df6 0x155424246f79256)) (q (w 0xf3c32285bd14b2 0x1bdc1fe89b50902 0x26c62aa84c08def 0x1c1c47a49c78936) (w 0x271c2428c730c76 0xff44da878d1266 0x1f821fec6f7121e 0x1e3449946f783ea))) (q (q (w 0x230c0ff880691eb 0x230c19488d8900f 0x134c18a8922936b 0xc561fb84e10a12) (w 0xff418a89b5100d 0x1bf44708932862b 0x254049808b0df2 0x201e20f841d0836)) (q (w 0x2386230845f045d 0xfc427783210e19 0x2f3c49985851246 0x224431b83f7100e) (w 0x12fa18ac3fd062a 0x2ab2190c52f0a6e 0xc84242855b1386 0x14541e7864514b2))))))) (q (q (q (q (q (q (w 0x12fc18a890e897f 0x24a432f431587fa 0x24cc61788d8897f 0x11842688bcf01e2) (w 0x2e24dac4f308c6 0x78434d40b98b96 0x24c433788911156 0x18ec25982bd0f82)) (q (w 0x2e42f0864d1072 0x12045e789330b12 0xff440383151256 0x20e60d781308c9b) (w 0x201c3268949121d 0x2362326c92307fa 0x22445e78933069a 0x215c487894d11c2))) (q (q (w 0x138428b851509a6 0xc5449589230c9a 0x10221a6c3fd100e 0x201c1a684d38b0a) (w 0x92c2a5434d87fa 0x160c242424b8d9e 0x92c31f863d0152 0x353c20884170796)) (q (w 0x92e240851507fa 0x5b4242855b0b8d 0x19c20280a90642 0x275a190c51507fa) (w 0xc8420c86530a5e 0x120428a83fd0c7e 0x194c20c44058496 0x1f0416c85830642)))) (q (q (q (w 0x14541fe84050d9e 0x1022125c24b0902 0x18f436787c10b12 0x224448784810496) (w 0x188c31986310c4a 0x201c18a892b069a 0xfd4512424b87fa 0x24ca18ac4990f72)) (q (w 0x92c190c78d0cc6 0xbf417d87e08497 0xc541f8870c869b 0xfe41e7890f0c56) (w 0x14045e78933069a 0xee41e783db121e 0xc56125846108be 0x122c24c84cb1245))) (q (q (w 0x117c2d08543098a 0xff6125846308c2 0x138427584670599 0x106c04a80930116) (w 0x1016125841f083a 0xc5618a846787fa 0x230a326cc6d0495 0x150c63b4315862a)) (q (w 0x2e631280b88f1b 0x1ee6125850507f9 0x1ee442b878d0c99 0x122c1734405880a) (w 0x1f7c20189230982 0x150c25985e1106a 0xfe42d08933121e 0x118422f80b90e4e))))) (q (q (q (q (w 0x24ac125846308ca 0xb9e23383b9062a 0xed4329863d1219 0xf44372849d0936) (w 0x130441b88ec8807 0x100c6368543132e 0x224448783d1069a 0x188c31986310c4a)) (q (w 0xc54495824b05ce 0x194a173c8c308ce 0x18e41f787b10a62 0x24ac26080b9069b) (w 0x140448784e1062a 0x13ac166849908ce 0x106c20e824b05ce 0x107c04580950126))) (q (q (w 0x142c1a68a1285cf 0xb9c18a892b0172 0x208c4cd440388ce 0x23b2233c24b0a32) (w 0x119c42b82b5136a 0x230c05c85df0fc2 0x248c275840507a2 0xc54495824b0806)) (q (w 0x33941fe42b585ce 0xad448785010c62 0x118422f83151256 0x232c46c424b8496) (w 0x92c37c88c31266 0x106c04a80930116 0x247a125c41f083a 0x102215ac24b01da)))) (q (q (q (w 0x35b2173c2b50cc6 0x6f442b85110656 0x23642b582f911da 0x1be437e8933059a) (w 0x22c46182b505ce 0x107420d80950126 0xb9e125891f083e 0xc82095c24b0255)) (q (w 0x92c48f82e709ee 0x105c181848285cf 0x203c08080a90086 0x92c48f846308be) (w 0x105a080c51307de 0x161c05480430906 0xadc080812b0a26 0xfbc32083f50fbe))) (q (q (w 0x7fc65f41018c2e 0x4043ca8922856f 0x92c48f846308c2 0xc0e125885e8203) (w 0x247c0de883111d9 0xc0c16682370496 0x106c20e810110ae 0x107c04580950126)) (q (w 0x1fcc46c431591ea 0x24c0458303059a 0x107c20e841b012a 0x40442b81bd11da) (w 0xc54448824b123e 0x230c1a888d88203 0xc5610486f68607 0x2dfc5038c151165)))))) (q (q (q (q (q (w 0xc86461824b123e 0x13ec230845f19c9 0x224431b824b123e 0xc0e080890f0606) (w 0x128c37a871511e9 0x29642ff8685090a 0x26419083150606 0x230c46c861905f2)) (q (w 0x247a080c3f50202 0x1042181c24b1132 0xc861f7850f0902 0x375c1f7850f0821) (w 0x1784125891f08c6 0xb321fec2b50902 0x22c27384f70642 0x107420d80950126))) (q (q (w 0x1784125891f083e 0x11ec209829e8643 0x34443ee848512b2 0x236425983ef0f62) (w 0x1be437e8933059a 0x106c04a80930116 0x1784173841f083a 0x171c4a285bc8807)) (q (w 0x321c44c890f0a1e 0x1b44259863f1266 0x247c22784510d8e 0x40449582e70496) (w 0x105c1f7874c880b 0x92c48f846308c2 0x10141ee8c690e9e 0x92c48f846308c2)))) (q (q (q (w 0xc0c48743dd8202 0x24ac15a83dd0bc2 0x2d5448742b58202 0x118422f86230bc2) (w 0x404495824b123e 0xef46cb85ee8607 0x24cc48784b30c62 0x247c36986f90806)) (q (w 0x40449582e70496 0x247a181c303056a 0x404495824b10fa 0xf741fe890e87bb) (w 0x120215ac2b50606 0xad4125891f01da 0x3b4225890e81db 0x92c48f846108be))) (q (q (w 0x253a076c1011256 0x171c36386d10b0e 0x31a422784510b7a 0x17842408321082e) (w 0x13ec166890f07de 0x3b427084e709ee 0x106c04a80930116 0x92c48f841f083a)) (q (w 0x24aa076c10105ce 0x230c37d83150172 0x92c48f88b501da 0x2e62878d7d1186) (w 0x2362080c6a50151 0x2ccc46c40b98172 0x6f415ac8570a22 0x92c48f80b90146))))) (q (q (q (q (w 0x287c39042cd81da 0x18ac461846508c2 0x1bec27d840718b6 0x24c125891f01da) (w 0x22c04a841b083a 0x238415a408b883e 0xb34476808b1122 0x3b405c890f0146)) (q (w 0x22e07686fb09a6 0x118404589391245 0x1bec125891f08c6 0x2292045c12b01da) (w 0x1bd2049c84b037a 0x231204ac53d0a7e 0x310454140b98a6e 0x25c44b240ed83e2))) (q (q (w 0x6660cc89e28257 0x2582125c2110cb5 0x89445842b58362 0x89455183f0859b) (w 0x11f42e342e791b6 0xc56045875a8607 0x25a190c08b0fa1 0x22c3b540978116)) (q (w 0xff6045876e87bb 0x1f5a201c08b0ee5 0x22c3da44058116 0x1026045875c880f) (w 0x1082209c08b0ea5 0x22c62f441b8116 0x107e0458552883b 0x26da210c08b0f99)))) (q (q (q (w 0x22c5e8444b8116 0x118604586d488bf 0x2afa231c08b0ed9 0x22c66944658116) (w 0x11ee0458d0088cf 0x2232242c08b1641 0x22c5ea44d38116 0x14de0458d068a63)) (q (w 0x1e2a29ec08b12d1 0x22c62545538116 0x19360458d828c83 0x3722369c08b1521) (w 0x22c23b46d58116 0x1bde0458dc288ef 0x25d22dbc08b0b6d 0x22c61c47218116))) (q (q (w 0x1d3e0458afc8e9b 0xe223a9c08b1755 0x22c1dd43898116 0x11ae045846a8777) (w 0x3f2061c08b0185 0x22c00f40fd8116 0x22e3cc83c4803f 0x149c0ae82cb0895)) (q (w 0x576395838d071e 0xf143adc7bf0641 0x18e424c860a8ebb 0x1dae31d89f48c17) (w 0x1bd2023c63d008d 0x220a3b6c2f90c32 0x1554675476f8aba 0xf3c2268a590ab6)))))))) (q (q (q (q (q (q (q (w 0x126c2aa89548ee7 0x1e365768c068f17 0x187c0d8819d0fc9 0x1e660d489668f2b) (w 0x1b2a3b7c76f127d 0x103447847b58c7e 0x231c0e288ae8f73 0x194421047cd86be)) (q (w 0x186416647d18886 0x19fc34288be859b 0x256418089348faf 0x97402e8063104e) (w 0x63e384818f0662 0x1f7638385850e7d 0x22fa3f0c64b122d 0x1cec639847f0e2a))) (q (q (w 0x1f963a0870912b2 0x1fce24385b913c9 0x105a403c4870039 0x29c2c0480f8902) (w 0x208e38a876b1436 0x20c60ce81b10151 0x1caa41ac9310d99 0x143c2de48378df2)) (q (w 0x4ae193812a90af 0xa3a42fc96d11e1 0x324442d428f8566 0x21e409588dc8567) (w 0x161426a485f90be 0x1c14449860690fb 0xb84544488d87ea 0x2940e886669123)))) (q (q (q (w 0x270414686c904aa 0x7dc19482e10c96 0x74646e885f0cde 0x112c61a8aa91275) (w 0x1204529854713fe 0xd6c38f8be1105e 0x149415e80ec8ccf 0x320c0be844b0726)) (q (w 0x17f442d800517ce 0x3b65f0882f03e2 0x65c49f81010d99 0x151c1b382bd034e) (w 0x5f4225838f0726 0x216c0028be71906 0x150c1ad8be1105e 0x24ec33884691127))) (q (q (w 0x110c333866f1552 0x225442f835b0e3e 0x21e446e82f903a2 0x854230853683a3) (w 0x27bc11f811f0782 0x1f4c641805502fa 0x216c00281d917ce 0x18ac17c84690616)) (q (w 0x209c0688be11226 0x24ec33880ed02ce 0x150c22188791b8a 0x237442f866f0e3e) (w 0x2372076c1d106b6 0x3b607688951a6e 0x89431482e104a9 0x24fa0b3c1f70652))))) (q (q (q (q (w 0x81438241d1881a 0x1c5438988be8ccf 0x12cc2f089270556 0x11f40b681b48e0b) (w 0x1c7c2a18893000a 0x1c4c23488bf08fe 0x19dc43c835b0e2a 0x1f9444a893b0ce2)) (q (w 0x23740b381d10966 0x217c33788f101da 0x10cc2b1815482db 0x11fc24380cb04c2) (w 0x6cc41a837d0182 0x5b43b48a1b1262 0x217c33781d10966 0x23c443c80ed11ba))) (q (q (w 0x32e47880ed038a 0x2374065812b10f1 0x25840d8800a8197 0x13bc2b6874681db) (w 0x5b61628d7a8257 0x1c8a0d9c961074d 0x27e445741b586be 0x17242eb41d19276)) (q (w 0xd740e842618422 0x24ea0e8c0cb115e 0x208c45f447f992e 0xfd43828aad0cfe) (w 0x1c8e31d838703a2 0x84439188331225 0x22bc16281d10622 0x1ee449f47238196)))) (q (q (q (w 0x7441c387cd0e46 0x8bc3d989128e47 0x1664601893707da 0x151c3de87cf0ada) (w 0x1c7422186f908ca 0x1ece49f88950e3e 0x23f46bd847d1315 0xfd430081d91226)) (q (w 0x123e6c1d10132 0x1ecc3e684810f2a 0x2d7c33785431452 0x32c457871d0e3e) (w 0x23c408981d10132 0x22bc1ae88950e46 0x1e4c3ed47b38196 0x1e4e259870d0132))) (q (q (w 0x1c543b487e90ebd 0x2ab43c9867f117e 0x25e23afc1d107ea 0x335416d82f9064e) (w 0x34443eb86ab0552 0x1c34259875f07e2 0x26439188f10f66 0x23f2154c89503a2)) (q (w 0x1c143ed86c7088e 0x12cc0e883f50132 0x32c4af88ae8d57 0xaa40ff86650cde) (w 0x26ac41342a983a2 0xcd40e8820903ea 0x1daa382c2a910b6 0x1c146cf47238b02)))))) (q (q (q (q (q (w 0x1f5a382c2a910b6 0x12cc35583f11a22 0x1c140e8870d0c76 0x24fc38287b88ebf) (w 0x209a3afc75f0ed3 0x20a43b08cbf043e 0x87e1fa81ff066e 0x24fc38a81171435)) (q (w 0x22bc3c487d70f72 0x225438288f10196 0xaa442d875f043e 0x128c523411783a2) (w 0xfd431d86ab0fae 0x7d441382fd0e0a 0x1da40e881170412 0x32c40988ae822f))) (q (q (w 0x1802154c8f1043f 0xaa40ff864704ca 0x302c44a42a983a2 0x23c406588af0552) (w 0x128e3eb8a288553 0x1aae1548c1511b9 0x209c15483271355 0x744355820903ea)) (q (w 0x55c25142a991ba 0xb6c17786b50462 0xc9c08b81d105d6 0x24fc1bb87090cb6) (w 0x24fc1938c370552 0x170a0abc8dd0552 0xd843a086b31612 0xd7c1c9817d170a)))) (q (q (q (w 0x32c45784a3858a 0xaa449f815711e2 0x1aae0e88647112a 0x1b145c28a1110b5) (w 0x744323889511ba 0x32c457815711e2 0x1ad42c286aa8d6b 0x1292355c2a9127e)) (q (w 0x5f45c28361134e 0x1ad61af82c50726 0xbb40c782b910b5 0x7fc1948cbd1352) (w 0x32c45786b5112a 0x23c4154893f03a2 0x237435582f902ae 0x1aae194897c831f))) (q (q (w 0x1ad62ff84470d8d 0x4ec10886d90f35 0x1cd439884ef038e 0xf9c57b88dd0aca) (w 0x1c5445f8aad1226 0x1ba4154893f0e26 0x63c49b811703a2 0x191c5c28894838f)) (q (w 0x22bc3a086b506c2 0x1f5c0ab88f10196 0x24fc3898715117e 0x71c0e886e90552) (w 0x1cc61b1844a8e0b 0x19d456e8a530306 0xb142518393170a 0x191c44a84ef0e3a))))) (q (q (q (q (w 0x2bdc47888af105e 0x10dc0658157021a 0x22fc556891307ce 0xaa449f87130e2a) (w 0x24dc08b81d10dd2 0x120e3c1c7031e 0x225450486d116fa 0x7fc4e68447089e)) (q (w 0x71c51486010bfe 0x1f5c45f87050d4a 0x32c37487150e26 0xaa449f811703a2) (w 0x22fa0e3c8dd02ae 0x160443c80050abe 0xc74195885b0312 0x5f45c283610e7e))) (q (q (w 0x8dc16282310726 0x24fc46e870905f2 0xd7c0e381170552 0x55c47880cb115e) (w 0xae435582b2863b 0xbe4065831d112a 0xaac352869d1452 0xaa449f81c70e12)) (q (w 0x7440ab88f111ba 0x1cfc2c6811c8557 0x13bc3848b8506c2 0x191444a891307ce) (w 0x32c45782ab0c8e 0x23c4154893f03a2 0x24dc46e82f902ae 0x71c08b818f15ee)))) (q (q (q (w 0x32e0ab88f1043e 0x231a08bc1a70151 0x18ac42040cb8196 0x205c07d88ce823b) (w 0x63e19b82b682af 0x3ec6ab8d8f0151 0x96416c8234838f 0x3c02e84b9140e)) (q (w 0x8ca0e8c1ff066e 0x8943d5421f8546 0x290c11942358c52 0x183c51e81650546) (w 0xef46c48ae9157a 0x2bb2154c3e70b96 0x187c3f942ab83fe 0x258458289788567))) (q (q (w 0x1c4447342b78e1e 0x7dc09f88b8863b 0xc7618e81ff12a2 0x1304262851507c1) (w 0x19244f94437801a 0x128e2868bea889f 0x3e43be877701dd 0x10b43ff458d81a6)) (q (w 0x3b2216c9d91356 0x187c1d340ed8c3e 0x3b619682eb01da 0xeb22ffc56d024d) (w 0xb3a355c61f035e 0x1682167c24104f2 0xfd43004705816a 0x168405a84848e6b))))))) (q (q (q (q (q (q (w 0x1c142d140b58b46 0x1d7e28c89548e0b 0xc8216bc2d71331 0x2443747618f7a) (w 0x1da619c8a208013 0x723b5c4810d8d 0x146c59847778c3e 0x1e4e23e85c28efb)) (q (w 0x11f42e181790b29 0x12042e347b3884e 0x147a3e6c5150f73 0x1f5e2e185c10902) (w 0x2a23f2c49d0769 0x19f23f4c1ad0336 0x1c1c43e467d8c92 0x2823f9c5090932))) (q (q (w 0x14bc2c840a18646 0x94c18c812c8647 0xbac3b4896100c6 0x3032092c1250662) (w 0x25841d245918aca 0xab4129876980c6 0x4c21cdc3310736 0x266419882e913ba)) (q (w 0x4941cd82e98442 0x2c16b82ac824b 0x146c09a400b824a 0x191c466412580d2) (w 0x20c22b87b2855b 0x18c4b0831a8107 0x91e0058331048e 0xcc44f589990259)))) (q (q (q (w 0xe6e4f5845285af 0xb5a229ca150a2d 0x7b4460445781f6 0x7f446047b38016) (w 0x2c22b87b30fde 0x6bc28b81368f67 0x175410f89829027 0x232409588d0843f)) (q (w 0xcc40fe840f1026 0x28c61687b30016 0xcc409541fd8142 0x201c4b045d58142) (w 0x201e0d786ab0c3e 0x175619885d51025 0x2c2ea88211191 0x2840518c2d0f66))) (q (q (w 0x103c46845d588ae 0x1ffa0f6c00b03da 0x7f42ea81ed081e 0x4ac07641ed88ae) (w 0x2a8c5118937127e 0x284198830101f6 0x121c04181aa83fb 0x1aac30f8961107a)) (q (w 0x103c49f812b035e 0x7340f58a77126e 0x9440508331104e 0x1d0a041c00b0492) (w 0x1aac09b89610566 0x24fc49b812b035e 0xc416b840f0206 0x1ecc0f681fd0106))))) (q (q (q (q (w 0x92412880a10662 0xcc41cd40838016 0x20e32580828357 0xe920e6c37513c1) (w 0x3fc4c8825b0632 0x277c4cc833105ae 0x7b6046851c83d7 0x1aaa041c08303d5)) (q (w 0x2a41f982e903da 0x3fc0818319139a 0x87412282d701f6 0x2c05083310442) (w 0x3b20f5c083094e 0x20c253829d0a3a 0x121c2e341ed83d6 0x187c2ca852f12c2))) (q (q (w 0x6bc20788070d56 0x7ac19881cd1322 0x4ac6b941fd83da 0xaea124c87b10e6) (w 0x1ac409b8999073a 0x7344c8825b0332 0x72c0f681eb0662 0x103c12441cb8016)) (q (w 0x28400581d9053a 0x68404181fd03d6 0x20e0f68331026e 0x68404182011005) (w 0x3ec198800b026e 0x20e0e581ed0356 0x20e041810305ad 0xcc412381230ed1)))) (q (q (q (w 0x2e0058083049e 0xa9c1708aed04e1 0x8740f78b5105ea 0x2a2041c33105fe) (w 0x63c46040a18442 0x48e31586251232 0xb6407f8d5b10e5 0x48c3f784b90f82)) (q (w 0x18ac31289190106 0xc22091c3310c46 0x23044ae82f90662 0x72e1688d608357) (w 0x29dc2508221038d 0x23220f5c3010662 0x33403041ed938a 0x355c4354061995a))) (q (q (w 0x7ac6b1882c819b 0xd6435e886b1a5a 0xcc4387810313e2 0x7ac00588bc83d7) (w 0x7ae00581eb0f96 0x30340b8853b0285 0x40c25081c701ce 0x368443841c78662)) (q (w 0x35b428980a3038e 0x23bc3b88a2b0442 0x40c4f8800b05f2 0x2c45e83310e1e) (w 0x356c43c41fd83da 0x7ac4f88cab104e 0xc6c110870f0d52 0x40c43a83810662)))))) (q (q (q (q (q (w 0x6b4607424783da 0x144426c81310b0e 0xcc421586f3048e 0x91e0f6870f0206) (w 0x1444081833118ad 0x6b409a424983da 0x28c599413580c6 0x24b4054812502f2)) (q (w 0x29dc1108225026a 0xcc42888249153a 0x91c0f6870f0206 0x40c1988130824b) (w 0x7ac1c7413583da 0x5f41b081fd0493 0x4d6123813503da 0xd840fe81eb1aa5))) (q (q (w 0x1bac4b7805d048e 0x1c3c198810313e2 0x7ae0f686f30942 0x7b412383610491) (w 0xcc402e8a0303fa 0x25620fec1ed0206 0x10bc2c988031aae 0x49419889f103fa)) (q (w 0x1c3c0f584df02f2 0x49612381ed0206 0x5e6463804911a1 0xcc45518221038d) (w 0x7b409282470602 0xecc314881a824b 0x49405182251546 0x1c3c4f881350a26)))) (q (q (q (w 0x49619881ed0206 0x4940bc845311a1 0x4d61988c5706c2 0xcc409a80cd12b1) (w 0x72c6ad886a826b 0x17409a8d2d03f2 0x2ea446841358662 0x27c43848125038f)) (q (w 0x5c41c141cb8662 0x5d43848179137a 0xcc40e5882d0602 0x4d61ad81350016) (w 0x49409a837d038d 0x4b4034851c826b 0x21ac4e781798262 0x88409284c90662))) (q (q (w 0x12746c741cb826a 0x3346ad80a9105a 0x72c0f5c33110d6 0x4d609a8221043a) (w 0xcc409284c902f1 0x88443581eb139e 0xcc409a89e70636 0x4542e586de826b)) (q (w 0x1c2465e86f105e6 0x44c14288cd11a2 0x231c24684c90662 0x234208ac1250dfa) (w 0x5e646387091a72 0xfc44608af911b5 0x9620e5c6fd0992 0x20b410080610142))))) (q (q (q (q (w 0x19240ab8a0b07e6 0x132419881cb00d2 0x3fc07d80f1024a 0x3fc08a80a880c3) (w 0x231c09284e300c2 0x189c15440a1826a 0xc5c18988810356 0x3ec40a84c90662)) (q (w 0x18446686fd01fe 0x234409a812509c6 0x23401a89be822b 0xfcc31282a91182) (w 0x205426483311102 0x234446686fd01fe 0x4942718061050a 0x2740898135118e))) (q (q (w 0xcc4543882d0142 0x494078817901f6 0xc6408a4035826a 0x44c0308285006a) (w 0x49446384e3026a 0x256435d8c90806b 0x194434540618e12 0x2ac031821f04a6)) (q (w 0x1a3c2b2856f00c2 0xf9c108898309a2 0x230444087c1157a 0x3c440a84c90662) (w 0x1c94466813501fe 0x49427586fd0c46 0x87406340a18c96 0x146420a8417105a)))) (q (q (q (w 0x96a063c0630662 0x230455e821105da 0x132419883f3018e 0x49401a813501f6) (w 0x13244408063119a 0x284092813501fe 0x13141918060818f 0x20b402e8a63146e)) (q (w 0x32441108a870de6 0x28406380a912b2 0x49426483310e12 0xd409a80ff01f6) (w 0x20b201ac125038e 0xcc43e080830972 0x7bc5c18c9080c3 0x182050c33105fe))) (q (q (w 0x3ec07f80350c8e 0xab40504035826a 0x1c242f28175105a 0x3242050c33111a2) (w 0x20b418080fb019a 0xcc446880a1043a 0x1a428d880e8143 0x231c6668048818f)) (q (w 0x66c2aa8142819b 0x26f409884c10346 0x31c0668517093a 0xab4041882d0602) (w 0x179401a8331046e 0x494264881707e6 0xab403040838142 0x179404180fb01fe))))))))) (q (q (q (q (q (q (q (q (w 0x3fc0cd812c8107 0xd419882ad00c2 0x20c02e800d0bca 0x20e203857a80c3) (w 0x28637986e51269 0x145c09b81a310d5 0x29fa063c331006a 0x1e0c1f0814f084e)) (q (w 0x68c2ae8131098e 0x17403485170662 0x31c01a806110d6 0x31e3d1840480bb) (w 0xa1446880350cc5 0x336030811300ba 0x1cf439f85890201 0xd464889590dda))) (q (q (w 0x17414288d10e12 0x33606680610226 0x13941f38ad90259 0x33c019808d1182) (w 0x1f0424383f30e06 0x123426483311102 0xa144688125118e 0x26c030811300ba)) (q (w 0xd406681ad00c6 0xcac17c8d6a8067 0xbe42888d6c806b 0xfc42eb405d8656) (w 0x25844c88ade80c3 0x285a04dc32d06ea 0x159400e40cd8a12 0x42428489ac8203)))) (q (q (q (w 0x187c41883ac822b 0x50e324825c826b 0x17aa0bac5171071 0x5e624684e30ada) (w 0x2282080c1011b11 0x2ac4b0419b9806 0x228423480928357 0x6b623488a08127)) (q (w 0x14541d183f31add 0x1a4420341c78902 0x1cac1ee85270886 0x320c38e871f0e52) (w 0xd9c2068be117ce 0x1be44528811021a 0x7ae1b3838e8397 0x16f20f6c5db089d))) (q (q (w 0x2f443441f98902 0x261418441fd9172 0x87624e82f90652 0x228210fc3e71305) (w 0x72c04988af03fa 0x2212049c1ad1096 0x24e45080931a96 0x183c30982a30431)) (q (w 0x72e2848992835b 0x7f61088b670449 0x1f32123c2ff1735 0x92630f81a90aba) (w 0x26e112861d0135 0x24a2049c19b0125 0x3241d3419b833a 0xea40cd83a68193))))) (q (q (q (q (w 0x18dc604419b8c3e 0x93e2a88bec833b 0x16fa049c0931145 0x1e1418642518aca) (w 0xccc12cc23704a7 0x976220871a84b7 0x1a6a14ecda70e9d 0x124414e42a3857a)) (q (w 0x5dc1f042ad8db2 0xace056830a82ef 0x5de262890102ed 0x35e438d86770809) (w 0xb460de82848577 0x50e19b80690285 0x48216bc95b0039 0x961e28029004a))) (q (q (w 0x197a174c5150f15 0x1204174844d0c8a 0x146c0d7813685db 0xc5e376830a8627) (w 0x91a18cc4990a41 0xc64263431b8e1e 0x7bc0f64319898a 0x1864351806083db)) (q (w 0x4ca030c5df0456 0x45a099c13119e2 0xa8410c4117832e 0x8661528d1c83df) (w 0x12c4248848f0e41 0xe0e2a284b08703 0x112a1cdc5091339 0x1cb4268849301ea)))) (q (q (q (w 0x1d6c1e4440f87ce 0x105615f87528793 0x1f8a20bc4e30961 0x24a215c7050ffa) (w 0x6f442642e585ca 0x14c2227c8c70883 0x12c2229c0e90aa2 0x13f41de825f055a)) (q (w 0x8943fc44578c6a 0x259404942e785ce 0x134651680928927 0x174c10a87c90889) (w 0xf607c803d0f02 0x3e63fe870507b9 0x11160d384830b7d 0x22ec4ac86630e81))) (q (q (w 0x172c307868f088a 0x157422688cd0c4a 0x1c1c2c2899d07ca 0x267463f886b0df6) (w 0x141427087070b0a 0x13cc46485071182 0x572222c4ff118e 0x32940aec71f06ce)) (q (w 0x221c38e86710cee 0x111446886f9102a 0x21ac2ae844d119a 0x230427988c90a0a) (w 0x120e27f88c70a0e 0x107c36585270db9 0x1c7c24082e10c96 0x1c7433786710cee)))))) (q (q (q (q (q (w 0x233424189f90126 0x2304435855d089a 0x232427f88c70a0e 0x234437c850509e6) (w 0x21aa222c35b088a 0x141c46085050492 0x111445e84ff118e 0xa5e14b82668493)) (q (w 0x111646686311181 0x113a226c7e90039 0x942227c51b0a2a 0x56c2d2425182fa) (w 0x22b44e844838ade 0x138e1668619044a 0x158a272c8ad11c9 0x24a212c425085e))) (q (q (w 0x6f449b41fb83f6 0x177c1db451d90ba 0x15ee4c680928a8b 0xeca2cac1bd10c1) (w 0x174e00d80110032 0x127424d84551395 0x11566778a970de6 0x24a0f9c1f30125)) (q (w 0xfc42a545d58cce 0x177e3d5863d0c72 0x1b442e185831251 0x1d2a2f5c61f0f2a) (w 0x14bc00e461d8902 0x120428d87950c3a 0x140402984028a5f 0x191c07b40538ae2)))) (q (q (q (w 0x189e01988ba81ef 0x2ae2226c4810899 0x15545c546358df6 0x197e34380928c73) (w 0xf5a333c527083d 0x1caa1b4ccb106d2 0xda41b386f90aa6 0xe4a1ebc35b100a)) (q (w 0xda400f80fd09a6 0x1b4c3288726803f 0xe341c9818b0b36 0x34ca07ec54f0df2) (w 0x3f40f586f90716 0x2014560871f0e3a 0x24a07ec35b07ae 0x32418f418b840a))) (q (q (w 0x7ae34286b48193 0xfca102c3e70c69 0xb5a1c5c4190a1e 0xb5e2c287dd0a1e) (w 0x214204dc09b09c9 0xbec1d043d781fa 0x106604b8c9c8743 0x1c7c52984430895)) (q (w 0x1692269c71d1582 0x2b426144e595aa 0x24a2a9c335158e 0x191436841198232) (w 0x318c45346518902 0x21320afc15f16da 0xec426146878492 0xa2e14580928d17))))) (q (q (q (q (w 0x1f541f486990c69 0x15f43f587ed0f7a 0x1f6a043c089010e 0x14442e04089888e) (w 0x9e413d871c87d3 0x9e602a819d0482 0x286213dc04f184d 0x1ec2bec54d164a)) (q (w 0x1a6613b895e80f7 0x24a0fbc1f70125 0x81c04942e185c2 0x80e1018092840f) (w 0x24a0f8c1f10125 0x1a0404946898d12 0xa4e14980928d03 0x24a146c28d0125))) (q (q (w 0xa44049407d80fa 0x1a6e4c480928523 0xbc2138c27504e1 0x9d404042f184ea) (w 0x82e13a820a8103 0x24a106c2750419 0x1e404942dd85ba 0x1a0e341809280f3)) (q (w 0x24a136c26d0125 0xb5404942d385a6 0x9a6134809285ab 0x24a135c26b0125) (w 0x2834049407580ea 0x1aae5b680928d47 0x24a358c9310125 0xb8c04946b592c6)))) (q (q (q (w 0x1aee52d809285c7 0x24a224c4490125 0x2aa4049435786ae 0x27e04f80928da7) (w 0x24a36ec7e70125 0x9d46964743935e 0x1d6e69b80928e97 0x24a3b4cd810125)) (q (w 0xe440494771940a 0x1e2e6e280928723 0x24a2c7c58f0125 0x374c04946698cd2) (w 0x6ee13a81ba8f2b 0x24a086c2750219 0x9d44bd42898512 0x1ece44e80928f47))) (q (q (w 0x24a3e4c80b0125 0x180c04941c5838a 0x11c623880928c07 0x24a0e7c1cf0125) (w 0x2f1c049419f833e 0xae613a82b88f97 0x24a0b3c1670125 0xa3c04947d59a36)) (q (w 0x1f764488092851f 0x32ca3f3c8350125 0x3dc049427584ea 0x24e0af809281ef) (w 0x23da0afc1f11399 0x80c3f245958b2a 0xbf410188a68fd7 0x7560ea88528fdf))))))) (q (q (q (q (q (q (w 0xc2a3fcc0190022 0x1f923f5c6ab0fd6 0x1312403c20303e2 0x24ea405c8d50fd6) (w 0x6f442745958b2a 0x204646988dd101f 0x18cc1de84fb0e9d 0x205e31281669027)) (q (w 0x18423fcc01b0ff1 0x234240dca2703de 0x6f448948219806 0x18bc420482390aa) (w 0x1c143fe83888c5f 0x15b46558a150b46 0x197c4ea43898a9a 0x20ce0a0814e9053))) (q (q (w 0x33ac1f986850e15 0x35bc174877314b2 0x14542408645079e 0xcb403581348e17) (w 0x1fc23b9c2eb0c8e 0x1e6447347f188fa 0x20d630f88830f33 0x234449f81bd11f6)) (q (w 0x2a0414785d69073 0x27c1f886190b92 0x17cc214845100fa 0x10dc28a86b113de) (w 0x130421a86330772 0x254440581d902be 0xc2c35587eb0722 0xbe447d8c530f16)))) (q (q (q (w 0x157406688e71806 0x234441c831d113e 0xfdc290409f9106 0x131c3df8499004a) (w 0x153c1dc8321098a 0x1bc2fa82830a86 0x44c5a3871b127e 0x227c0f086330a0a)) (q (w 0x19e4468809f063a 0x10b419388e6804b 0x944a88c5311f6 0x96468831d113e) (w 0x2b04601835b11f5 0x1be04f88d111ce 0x1d4c27281650b49 0x1fb45c88c510236))) (q (q (w 0x21c3a941658812 0x150c1a685a70b46 0x24742858acf0986 0x348a043c9470932) (w 0x3bc01383c113de 0x21c02a811f01a6 0xc843bc87bd02ca 0x24fc04f850500de)) (q (w 0x234418e889f0c66 0x195c62186d4810f 0x300c18588fb03b2 0x3cc07a88e705f2) (w 0x3ce18e889f1086 0x19ac08f80550ea5 0x150c40583b901e6 0xc7444f85a50b46))))) (q (q (q (q (w 0x227c32b868c81e7 0x300c47d40f5863a 0x3cc2b788e701ea 0x1bc49f8633010e) (w 0x227c04f8505004a 0x1b4a043c8d1063a 0x1bc436940f385fa 0x1aac3ff40f58faa)) (q (w 0x197c46880f301ea 0x21c4a880f3804a 0x77420a4087927e 0x1534282863308ae) (w 0x3d4210871a81eb 0x15342d3810f0e42 0x210c037808717ee 0x1414012831d113e))) (q (q (w 0x239a037c8d1013e 0x35e44a8818b182a 0x940de88fb0a9a 0x202a043c8d1013e) (w 0xd2c6bc83b90a86 0x3cc4a886330ce2 0x24fc012831d113e 0x1c6a012c8d1010e)) (q (w 0x14142a785a7087a 0x96012806f013e 0x1e62037c1bd0edd 0x20d446840878c3e) (w 0x23ea04fc06f11f6 0x3ce0de8087810e 0x171c2e1857f0a3d 0x220c07988d081eb)))) (q (q (q (w 0x59618e88d081e7 0x72c2e383b91a29 0xb1403a42838a12 0x84405488330482) (w 0x1ffc3f284351742 0x207c48d84ed0c7e 0x2641fa861909ba 0x18dc066894707ce)) (q (w 0xf941ed870b123a 0x247431b83b907f6 0x7cc08c428f8e16 0x8cc230821e8233) (w 0x90454282a108d6 0xb145c2835f16be 0x18dc02a81b70232 0x1f540ec816c8233))) (q (q (w 0x4643ff81470c0e 0x1314377849b093a 0x15414781cb128e 0x5fc4418165113e) (w 0x940be8843030a 0x1c2c485891d013e 0x239c08980f3127e 0x23ec41088e6813f)) (q (w 0x57a04fc09f01e7 0x202c403807d086e 0x234464b809302aa 0x6f4037893f1106) (w 0x27c043895102fa 0x1be4688883004a 0x1bc012818901e5 0x1be0938418804b)))))) (q (q (q (q (q (w 0x6746bd82990831 0xb4c1d3408788e6 0xcbc249899906e6 0x21b4601886a8127) (w 0x3ce30f861c813f 0x466435846910d9 0x27c43781bd108e 0x57e161845c813f)) (q (w 0x1f820b2c32b160d 0x11f43f3416d85c2 0x1c5443b85890d12 0x12cc50d88450e82) (w 0x7841cb41cb8cc6 0xa3e698886c843f 0xa665608a530895 0x20241b083650396))) (q (q (w 0x1c7c4b6844317c2 0x2dda18ec40d1106 0x25b422189ff1582 0x121c3f3434d8e3e) (w 0x72c331837f12b2 0xc741c682cb069a 0x714259887f186a 0x21b44b6866f17c2)) (q (w 0x21b20e5c40d1106 0x27e443f431d8652 0x35ec0c488730746 0xcac185884703b2) (w 0xd7c629886d05f2 0xa3c18e8867058a 0xd3604f887910de 0xd34437835b0395)))) (q (q (q (w 0x72c18e88668397 0x197c3c441cb851e 0x72e0e5886a851f 0x1bec38f81590ded) (w 0x21bc1af809f0396 0x1c7c5d08a3482b3 0x21e437587150e26 0x10ec618431d813e)) (q (w 0x1c7c1a6cdbb083e 0x350c31584ef0783 0x21e443d81c710e6 0x71e5af86fb013e) (w 0x28c24082d705d9 0x198c0e387f30a12 0x27c43c8883063a 0xd7c43581cb02b2))) (q (q (w 0x3bc23c415990de 0x1d5c3a883150eea 0x141413d883f150a 0x8540688469108e) (w 0x82411d8803042e 0x27c40481d903ea 0x72c316886b02b2 0xc2c4378867058a)) (q (w 0x21b443582f906a2 0x62c4cf886c82b3 0x1f420acc15910d6 0x1c7439488370a4e) (w 0x7dc388886c838f 0x8640b184d310ce 0x14140c489870042 0x172c31286fb1012))))) (q (q (q (q (w 0x119c3bc809f0396 0x21fc437886b186a 0x17f4436402182b2 0x299c4f7416390d6) (w 0x211c0b181d9100e 0x72c38f85430042 0x27c43c815910fe 0x86437835b10d6)) (q (w 0x2bfa0b1c96d10dd 0xd8443d832509e6 0xf9410883530fe6 0x18d430881bf04ce) (w 0x149c294852b0f4e 0x2f8420f80970466 0xd6c641871f17ce 0xbe43ad870910ce))) (q (q (w 0x189437d880910da 0x27c43c81cb0b96 0x19c4437802110d6 0x56443f81630cee) (w 0xd6c0ae40219106 0x19dc33886fb1012 0x32c40ac887f02c6 0x21bc42380210396)) (q (w 0x464436875b10ce 0x19e443f402190d6 0x21bc52e802102b2 0x127405640218042) (w 0x21ac6018020812f 0x14644fb85528043 0x84436409f879e 0x4661e785ae8043)))) (q (q (q (w 0xeaa0acc26d0891 0x26e4443415d9062 0x21920b1c3870672 0x11a44734025804a) (w 0x6a40104025804a 0x12c40f182ac8353 0xd320e5c54d0afa 0x9a45a8421987ce)) (q (w 0x18c4ee4227844e 0x18e3f481370262 0x820d1c1a30041 0x9b626082338aba) (w 0x1302012c02511a1 0x2b44098427b8fca 0xb5e3918024855b 0x82176cd770611))) (q (q (w 0x126408c40bd817a 0xc7607d81328233 0x25e6778097087d 0x6f41a080bd1129) (w 0x222205ec849070e 0x2f605e888b064e 0x52200fc35f003d 0x2224601888b06ce)) (q (w 0x2f642480bd004a 0x13e20a4c0091115 0x1b9c37882230c52 0x208c47542238c7e) (w 0x45e08b80208683 0xd4e44581bd1129 0x820cbc1970041 0x45c3eb41a7834e)))))))) (q (q (q (q (q (q (q (w 0x10b62c189a0882b 0x18fa21ac57f10ad 0x10ee36886cd0c36 0x29b221ec2330199) (w 0xcb415b443f8ab6 0x1f4c282843c856f 0x8221ec1131212 0xbc56241a18342)) (q (w 0xcbc02c81370ce6 0x126c52c8be280b3 0x82224c3cf155a 0x14cc262445d8ab2) (w 0x1ac43da80a888d7 0x130e2ab802088f3 0x27c68244d38b86 0x186412344e59716))) (q (q (w 0x24bc45d85330416 0x126c321809f0ebe 0x213c235876c813f 0x139424d809f109a) (w 0xfd43e48aad14b2 0x10b409a409f879e 0x4d61a4833f0dc2 0x41404ac09501cd)) (q (w 0x4d430c86d71222 0x170428b850907e2 0x121c35b80a90b06 0x2e8424d85550bd6) (w 0xfd431f863d1062 0x187c3ed83db0e6a 0x42424c8094820b 0x4d634187d4812b)))) (q (q (q (w 0x82e2ed81f513e5 0x187c4b382b50335 0x554010419b864e 0x126c28b89b082ab) (w 0x130441587ea848f 0xd2637987ea856b 0x1c6a107c20f0d75 0x2b0a216c5510cf6)) (q (w 0x1614012446b8dda 0x17a4336841e89cb 0x30d438f871d0cee 0x13a4377843e883f) (w 0x19146b78a590ba6 0xba428a83cf0902 0x10fe331802485d3 0x1be414285e5038d))) (q (q (w 0x71e1ad871f06ce 0x6140bf853d0719 0xd9c417838f06d2 0x12142c1c706b6) (w 0x71c089828514be 0xd9c1ad871f0a86 0x47c0698536838f 0x199a142c05518a2)) (q (w 0x1afc0a143698b36 0x209c2ed8a2916fe 0x231c0ff818f0196 0x12e435f87888287) (w 0xcdc0ff814303a2 0x23720a1c8c70196 0x71a1c6c8c706a2 0x11fc1c688951816))))) (q (q (q (q (w 0x1d6c44a41c7838e 0x2b04681844b1906 0xd941b188dd186a 0x71c0128663105e) (w 0xd6c49d88c70196 0x94331835b130e 0x216a1c6c0cb038e 0xa621c6c38d1732)) (q (w 0x19dc3388be113fe 0x198c14cc96d06b6 0x71c012882f0196 0x325c1c688951276) (w 0x198c065438d9276 0x225431b823a88ff 0x111c36582bd048a 0x1cd43ed891303b2))) (q (q (w 0x26455686850422 0x32c45f872f0622 0x71c01287130e2a 0x1e22122c38d07ea) (w 0xe3411d81d90d0a 0x26404486ca8973 0xe3415e82c50cbe 0x9410883108113)) (q (w 0x22425c838d038e 0x12cc01240898c6e 0x23f2188c1c7057b 0xc44044809908b2) (w 0x226489838d07ea 0x1b7415c814310b5 0xe3404488950c42 0x50e1b484cc8113)))) (q (q (q (w 0x122c265859b156d 0x2374137876d112a 0xd6427586fd0e3e 0x7143318b4d07ca) (w 0xfd40e380250e1a 0x231c0448245071a 0x11fc01240898196 0xd444634245838e)) (q (w 0x7d42fe426f871a 0x231c5038a09104e 0xb141ac8c1910b6 0x9141c681c7004a) (w 0x226044826f112a 0x2241c6878b118d 0x71e697808991ba 0x13a2122c46f0fcd))) (q (q (w 0x11f464f426f8852 0xbe4064865a8573 0x1be41f540c9864e 0x42c2c384d88623) (w 0x1604012410b8e1e 0x236c26483f0864f 0x2244784351824a 0x1260248088871b)) (q (w 0x1aa2168c2d10111 0x186411a43eb8e1e 0x73619781cc846b 0x1e3a07bc65f01ed) (w 0x176409a44598c8a 0x1ae005806a826b 0xefa144c2e10511 0x191c15543bf89fa)))))) (q (q (q (q (q (w 0x11e04c80468557 0x26a091c1230cb1 0x7cc113409b865a 0x5662198158844f) (w 0x1cca04bc519012d 0x141c549447f85fe 0x10de24e84368967 0x17fa0e8c64703a1)) (q (w 0x1bcc15944b989d6 0xe0e24783828567 0x18a226c51b0899 0x1c0c31740638662) (w 0x476381811c8997 0x14ba173c35105cd 0x2c3b944cd8c3e 0x1126377844889b3))) (q (q (w 0x1c9a18ec00d0639 0xc0404a44e98df2 0x9762a7825c812b 0xaa2279c4ef0e8d) (w 0x1a6413342a98e06 0x141e17f89d289fb 0x3e21c4c7010711 0x140c14240f99242)) (q (w 0x196032840e850b 0x92207c50b1345 0x1c1c01245038e12 0x14a638980248a4f) (w 0x92295c7150049 0x1d24012452f8c76 0x14f639c80248a6f 0x922a9c69d0049)))) (q (q (q (w 0x1cdc01245578d4a 0xdde1bb80248ab3 0x922aec58b0049 0xdf4012437f86fe) (w 0xde61bc802486fb 0x921bdc37b0049 0x1624012456b8ad6 0x15f63a080248adf)) (q (w 0x922c0c73d0049 0x1cec01245838e7e 0x963a280248b0b 0x164a13ec72504f9) (w 0x1c9438b45878e4a 0x162e39285968b13 0x820a0c1410041 0x1584010413d827a))) (q (q (w 0x1f603e80208ac3 0x820d2c1a50041 0x1d4010407980f2 0x6560ca802080eb) (w 0x820c9c1930041 0x544010455f8abe 0x54e0a9802082a3 0x820a7c14f0041)) (q (w 0xaf43634021829a 0x155c054414d887e 0x1a3c10282bc8b27 0x165e34087e6840b) (w 0x23ca2d7c7c11b51 0x23206dc4e501b6 0x2363e0864b0572 0x23403382b90715))))) (q (q (q (q (w 0x192c24080a90f82 0x2361bf88d280cf 0x2e2215cc1a709a5 0x1d4067437f8abe) (w 0x17e02f8136819f 0x131a1c5c48d082d 0x11744eb44178466 0xf9c27883fa89a7)) (q (w 0x9b628b826c89e3 0x1daa2f5c78302a9 0x69c23c45ff8bc2 0x178425d4479832e) (w 0xa4c62a81448977 0x694054461d8042 0x174e2e984dc8c5f 0x14bc374852b0a52))) (q (q (w 0x190e1fa876c8c77 0x2e2232bc5030b09 0x10fc32b46638ff2 0xb5c29785d28caf) (w 0x44216bc43f0c76 0x44609b812d0a22 0x174e1bd83790151 0x198a333c1a9075d)) (q (w 0xed4345466d8986 0x145c008801b0032 0x26426e40118aaa 0xccc17586668033) (w 0x13ec42a401b8c3e 0x149c2c145558fa6 0x1394293839a8d07 0x139429385848737)))) (q (q (q (w 0x18e631c80ca8d17 0x1a36281837d0b01 0x3f4044c1bd0111 0x1b242d986ca8d33) (w 0x8cc15a45b3932a 0x1e0c2dd81548d3b 0x105a2ddc4c50982 0x2ec33946a58bd6)) (q (w 0xcbc180812d02aa 0x1e40aa40bb90c6 0x1afe21485628d53 0x1b5615e85370b01) (w 0x1b7617785370759 0x1b8626e868b07e1 0x130446a844f0bd5 0x261c0be82330732))) (q (q (w 0x6f41c686f3071e 0xaf42c0444f870e 0xee420f89ef087e 0xbcc1cc88d5119a) (w 0x14242fd86ed0dce 0x1bcc38f85430982 0x113c1b38361071a 0x3342179c387037a)) (q (w 0x2304222844b00a2 0x23341dc83d1186a 0xbcc560839911aa 0x25b438f85430886) (w 0x6f41c6836317ce 0x113c1248815070e 0xbce66e88ba80a3 0x146179835b00a1))))))) (q (q (q (q (q (w 0xe6417c8c9711c5 0xbf40ea81bd071a 0x1441c3811305f6 0xb844b9829285e7) (w 0xe641e8878317f2 0x23544e6811303aa 0xbec1c381bd071a 0xd6c02882f305fa)) (q (w 0x19bc54f822280a3 0xb8417d82930d76 0xe340c4823285e7 0x1421b1c387037a) (w 0x13942c14051947e 0x19141e782e28733 0xf46028830a85c7 0xaf42e9863b0da9))) (q (q (w 0x140c2c0441f8a5e 0x1674633444f86ee 0x15a43b0459d88de 0x1c0611785a107da) (w 0x1dda215c9210855 0xb0415d4703835e 0x15cc58e84030cee 0x187c0cc42c18aee)) (q (w 0x1c261ad80488e0f 0x170c24389611175 0x1be41b0872b0aca 0xeac1ae82e48e17) (w 0x6a438e870b0352 0x1c4e1bb88ba8e1b 0x22ea38ac63b0b01 0x24043664717889e)))) (q (q (q (w 0x1bac2948b8b08fa 0x15bc49483270e2e 0x1a245c547178afa 0x1a0c46446818d02) (w 0x2e2c08e856f0a56 0x155c2a985cb0152 0x1a3c30f85d3083e 0xeac37c8b028d07)) (q (w 0x121c30f88cd0d06 0x1a0e24088c10d66 0xf2422580b70055 0x15411784f10872) (w 0xd8445d84d9110e 0x1ca446685d10542 0x15cc31a860f0c2a 0x18ac1f384e90aee))) (q (q (w 0x2de46086f9102a 0x1a0c08288db1175 0x170c35b86b30d5e 0x18fc31e88310c72) (w 0x145c1f8884d016e 0x129c347861f0a2a 0x18e42e041059192 0x187c31f863d1062)) (q (w 0x187c11985c08793 0x18e40fc80b689b3 0x20c40d7869f109a 0x187c08283c909b2) (w 0x269446484a70d1e 0x200205bc68f0df2 0x1f2c18681f11b46 0xe1c2ca88e30656))))) (q (q (q (w 0x2a4358843a820b 0x55409e81a703f3 0x240422385bb02a6 0x202c21b85150f06) (w 0x7541a482330d3a 0x1aac17c830b0406 0xa1209ec469020a 0xb0c165835b17ce)) (q (w 0x246429084c91af6 0x54e43081891136 0x150c32786531015 0x1c7c56084430842) (w 0x4140a0835b12da 0xff423a8482850b 0x1c7c1c9829b0a9e 0x1f1c0c48505130e))) (q (q (w 0x134077877b06b6 0x3c408f811b0cd6 0x142c4a1828506d6 0x129c41d815307ee) (w 0x75406881d91136 0x1aac17c830b0406 0x4f40c48505020a 0xd2459f846910c2)) (w 0x82c8e3020a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,990908476992716841),(4,105559626350633),(5,106115154387097),(8,8634071639125398855776),(9,3579082729849251635217),(10,3579091737044815364113),(12,9076870066885663178854),(13,106115020169312),(14,9445732883617782431840),(15,572010483352444934),(16,10738679948),(17,468400752277372933),(18,9224480053219892379774),(21,3837233542096906035205),(22,900812295524974729),(25,824257699197952065),(26,9076770962402073321622),(27,4021719004379605180441),(28,468396903785332753),(30,19608222563467931553481106502860292100),(32,531481937547378695),(33,905319193217540233),(34,50033685340180),(35,1153050712592744550),(36,116556755902524),(40,12013019161),(41,67959357408044335892045904457857572870),(43,9740205143287027277828),(44,534854479392446216914869461094),(45,70126147015730145602445445),(46,968374537346556000),(47,7969898764533436194949),(48,1071974371340607590),(49,7969817694243189366880),(50,160630891546948053393114602613965475487760),(51,633887264978744787379294101600),(53,8560190076241860485289),(54,900812294115631236),(55,1967626490880327118079514537869318),(57,1581238),(58,9731940396),(59,1153052361860161737),(60,9463439404),(61,455616642187735187359204548676),(62,13758472236),(63,29319144566479895058849804),(64,918813498284212269),(65,38085074460002242498494494),(67,16118532504828590916540500399706284038),(68,14227611673),(69,14499519186090680950788),(70,864796142486929472),(72,12148088995),(73,1153027619761102892),(74,74357276821027541151572115),(75,8560320691627378516121),(76,15638241382),(77,8449514115399230496870),(79,574473397090807690112963231768),(80,7785381783651287769232),(81,13423403111),(83,860240859504279577),(84,11678236816),(86,1031440325292630162),(88,436897547534540832),(90,1967626492090138448963675242037254),(91,591800024168992969901833445472),(92,1108009768114151602),(93,66498041346259911011623014),(94,6826110551174266232872),(97,257520544789376820230125551640),(99,162185079373900),(100,9445840957363247833269),(101,17181605972),(102,120960709206112),(103,7674638256168252801068),(108,100617462030469),(109,552179290609664534924084453440),(114,30829305676286903606886404),(118,106115154387040),(121,990902431893364832),(122,5192841618348624176098336503431264),(123,135805055344684),(124,970583378548379402239740674054),(126,83571407069208),(128,5192831711501844954797100908585033),(130,8412530541509797748780),(131,990909029164687524),(133,7969961829223414095968),(134,12885401645),(135,414379549934166035),(136,455616946485482163240946434144),(138,74356870965626973914816608),(139,11678261344),(140,125908511531209),(142,495452590436966473),(145,900820541056557159),(146,100616656592982),(147,436900846807425041),(149,55617339782617703767531593),(153,65289373785574159936569476),(154,1058471820808724524),(157,463922444504809545),(159,827437),(160,14698111123),(161,19608263103528943087620161800090427414),(163,130307497607301),(164,105564391350336),(165,6510256173),(166,8707908152262124159072),(167,120957017735308),(168,14765260954),(170,14765260940),(171,8449433037409784758374),(172,1058471817453338668),(174,9445602264932790157408),(175,3837386673830488252424),(176,486444290798067732),(177,106115288473640),(178,6752323570481449033864),(179,824258248953348140),(180,3837359656632313913361),(181,60453338465722317271195801),(182,9445795925763610640428),(183,117658147291287),(186,7859182271293690134624),(187,586852495510515058780119933106),(188,609136625364445078293498749013),(192,74355690229874573739974759),(197,125906229436460),(199,1031423831812808851),(200,35738154844191),(201,10805829785),(202,12953329823),(203,10805829728),(204,140750441865369),(205,106115154485344),(206,328785315336847385),(207,869294244153565228),(208,12953329817),(209,10805780576),(210,12953329809),(211,10805715040),(212,12953329760),(213,106115691372561),(214,727944410248868925175312482338),(215,106113677860960),(216,106113677795424),(217,9445602261634725052560),(218,59379802447917),(221,8412580081103282741285),(222,5704785945),(223,64877964705827),(224,125906430894124),(225,6107603004),(226,125906228920364),(227,14227873857),(229,257522057127369080366348705798),(230,869295344537821337),(231,869295345543512104),(232,8449424030210529992807),(233,125357210992685),(244,54168251868404479359304285120224337928),(245,9445804950009323208909),(246,1031441426146468003),(247,1324092927747874850),(248,99516876611628),(249,125905155678252),(251,99517145063468),(252,5192881235149816792401069902790700),(253,125905424130092),(254,55314591999032214910992485),(257,99516876365868),(258,1076429586952806473),(259,125905155432492),(261,8560320691627378516131),(262,8412471993069535789101),(263,4624835101245879880234078825381932),(265,9224389968582357172326),(268,19608263130768157755804011729968070729),(269,1324114368627269666),(270,959382731389051049),(271,454910296507916329),(273,98418036121702),(274,100616656707686),(275,8449433042359063699500),(276,96218475946086),(277,100616522457190),(278,100617059360870),(279,360328107062009881),(280,783718705347706983),(281,14832803936),(282,129204898570342),(284,1324083581831913481),(286,4095645584566042001416),(290,9445804952203580547116),(291,120410818682976),(292,12080324633),(293,9076667383459068944423),(294,531478637602578451),(295,490940743599890452),(296,8117540284307367256097),(297,101167216820264),(299,8560081976655387877385),(300,101167217844268),(301,106115020169260),(302,6510190661),(303,31435797948646747076239365),(304,9076870049834910638119),(305,64877763403795),(306,15235195044),(308,96218744381484),(309,129204361715756),(310,117112082473056),(311,1044961022799683789),(312,128654538793005),(314,12080095277),(316,3837251554846148182041),(317,990910679572824196),(318,1076488965479981159),(319,21103888009987555934147574658358419486),(320,122608365330550),(321,42539758527608709396449622265197830152),(323,32644834507276465109377092),(324,1153047412648255532),(325,792727003912568876),(326,1062946280492531756),(327,125905088069676),(328,1062942981554798636),(329,1062946280089681964),(331,10994736876432382058530),(332,454916893040779270),(334,17282012711236722370681126024577597444),(335,1153052362061488304),(337,40878588658329509370252511807982084132),(340,2555841132721848326258724927250438),(341,129207985676457),(342,77379222318072003598426249),(343,94019519832167),(345,125908242833554),(346,990910679572979756),(347,7932969247040450404496),(348,9445732885267049750624),(349,224307150815322),(350,16040050790),(351,257520848017082000808675057681),(352,21103644626025583723706970299781218310),(355,1062975421309165769),(358,1071982617677865062),(359,6166110030383342991776328167063560),(360,125358553686081),(361,106114751782956),(362,11879702572),(363,589330189420595642534363709536),(366,106114751733804),(367,7950996749916597936591788721905699),(368,11879653420),(369,1031441426146566188),(370,12953460780),(371,74357387415906546045231206),(372,125908377215072),(374,8449437547608159698984),(376,7084346957107299483693),(377,3671559371878183554208254948573228),(378,70126146975197199670255779),(385,9445723876418326364256),(392,572014330435149860),(393,7416460413524660781152),(394,1783450743219552262),(395,16845807780),(396,8117526769117149986913),(397,9224403479381037998243),(398,65289373785582407280435347),(400,217710416576588),(401,1004424227301081185),(403,122610244370528),(416,954873085051469896),(420,117112149811244),(421,486447590608248900),(422,19608263130766042024916703138560942150),(423,3837107434709732958216),(424,8449509606301105332326),(425,954868685393428505),(427,1058471818325942316),(433,121500397215769),(436,3911137636723953598497),(437,959366236768223379),(440,468429893160771625),(443,106115691372670),(444,106115691307134),(445,106115691176062),(446,105015642808446),(447,8634071641873372151872),(448,2150163225553809895234319899738116),(449,436899197540278340),(450,3246811622151467221009),(452,38386973837479377618796550),(453,436899747228983364),(454,14228652116),(456,99517748781100),(459,454910296507916324),(460,77380476935376840541847648),(461,968391031161602144),(464,15369412771),(465,8449568162992670687328),(472,108312768168068),(473,109412279795844),(474,116009349562500),(475,124805442584708),(477,292185285143139413864361721900),(479,414377899861417989),(480,19608263130766041840444757151832391740),(488,99516808699929),(491,105563317854232),(494,1765436344710070278),(495,954875284611965060),(496,1026932878649892996),(497,14966546578),(500,77379443800615120482279520),(501,968378385838825619),(502,179227241136199),(503,118210990497894),(504,14362935495),(505,14362927207),(506,15369789542),(513,1841997538375368710),(514,224307486343244),(515,216061149134924),(516,220459195646028),(517,3726656682439398301769),(518,8523661377),(519,9076798001594171465878),(521,213862125879372),(522,633892403614634591979918524512),(523,118761551593568),(524,19344621101943064459608070),(525,222658218901580),(526,2150158273793320577191013385404432),(527,8560208090637752320102),(529,8412530542063110619180),(530,8154415732770865184865),(533,21103888019891378627486501300429455366),(534,5704884269),(535,120407396073604),(536,129203489095812),(538,77379370009135229238321248),(542,13422501913),(543,17248010336),(544,98966247743553),(546,125357748813929),(548,70126147110321683514859606),(549,32039854976019803309998086),(550,9445732875369163464800),(551,9445858996500970266750),(553,2048768510207443320906212068868100),(554,619044377325407096303517343945),(555,30528771529025052471402502),(556,125907840344228),(558,14832853205),(559,29016581061176261829853190),(560,26295833830209098598187012),(561,32039744327097051387052036),(562,217710416633916),(563,217710081089596),(564,12282405017),(565,1130507972424163494),(566,57430765657770610398552216),(568,1062975417483051052),(571,29017208385589903601303558),(572,71335183583350562564603948),(573,30528955883860954737410054),(574,14027432032),(575,70126147132839679772483753),(576,14027399264),(578,19344510362924130062434310),(579,14026940512),(580,941364485729419361),(585,9445602261634724921388),(586,4353827965996116385811),(587,222855202075916985854280646660),(591,1067481769849749549),(593,8449577176790941769861),(594,954851092133806121),(597,9076843043634604195911),(598,3837377677628765667349),(601,328785314934104084),(603,120960709206169),(604,572010484828872721),(605,9445804932963335544934),(606,574469467897426504574728593493),(607,5192871329514251331994331001659550),(609,14832853088),(613,4058747620859629346857),(614,70125778116882415158607968),(616,1044961020786016300),(617,14698610901),(619,8191327264458147430550),(621,396351403905458184),(622,9076870068534930620518),(625,69217792399008294432063590),(626,122609975935072),(628,8523726942),(630,9076843043636752203878),(632,31435871731112847029248008),(633,55617339782617703566205001),(634,3726679202636424093716),(636,9076870068534930358374),(638,10994736874783047458850),(641,16577388670),(643,609136623815170811218147328102),(644,119311441764448),(647,119311441666144),(648,119311441272928),(650,119311307448416),(651,119311307055200),(653,119310501748832),(654,963886878691082305),(656,977398780306587745),(657,977397680794959969),(659,16577650814),(660,16846250110),(661,16846119038),(662,12148170884),(663,16576921702),(664,30529029805961730265759748),(666,3837377684775725506565),(667,17248559230),(668,3800358068347996520473),(670,131406606360702),(674,124804368728166),(677,1071984267951915110),(681,16040943742),(682,954873082366599253),(683,16040452222),(684,135804652871806),(685,121510330736736),(686,122610245099646),(687,14832738400),(688,14832804045),(689,995415378645057633),(691,30224768970496094926585860),(693,141300197212256),(695,122606217838688),(700,753709),(701,1044961022799421484),(702,1153052361390276734),(703,122610245099616),(704,9445859000902036734078),(705,9445859000900962992254),(706,9445859000902036996222),(707,1004422574275289185),(708,138004414546047),(709,141300130111585),(710,3173218299540960092164),(711,1031441426146467884),(712,968382783817932895),(713,131402243899518),(714,1026937276159164516),(715,9445804951657180807212),(718,584377822734063074220654075937),(724,122610379268192),(725,141302211256416),(726,122610378874976),(727,9445804936813304160414),(728,122609573568608),(729,1071984269495500896),(730,141302076547168),(731,30528513162003185708171270),(732,119311038685280),(733,77681896616446566134775904),(734,9445732885817342951520),(735,8191345279406278180960),(736,9445732885817342558304),(737,9445732885816805687392),(738,990909029500002437),(739,9445723876418527690848),(745,106115691053182),(746,8707894637618642337836),(747,9076870065234516426854),(750,436889297707253777),(751,1058473469204021350),(752,15638012006),(753,418884797151461418),(757,1026941674742915232),(764,68915856024422285364953133),(765,14362771575),(766,100617461989529),(767,9445804952206466400352),(769,8707894634869057962028),(773,999917329072070758),(779,128108474212454),(780,16577388646),(781,1049464070926041191),(782,39216850804840916115838033075138297900),(783,17248559200),(784,128108473950310),(787,98967389151297),(788,15637749862),(791,106114550341790),(794,60480052568134),(797,9261337509270549151846),(798,16040943718),(799,16040452198),(800,14610114065644726198278),(801,9224403476630446973030),(806,14462540113055049785350),(808,9445795941158921568352),(810,69826371133527),(811,9224444015624162623584),(812,109962437927015),(813,9076667383459068944550),(815,15906676780),(816,7010591510958192271462),(817,1053962173263904920),(818,1062975417483559014),(819,1153027619828400224),(820,125907236102188),(821,3579064689608527888401),(822,8634071634176791216224),(825,7121267469050499432550),(830,8449599694788474773668),(832,130306759098412),(835,12080840793),(836,15906480172),(837,9445858996502446194784),(838,9445858996500299112574),(841,46734412054573),(843,33551602663442038795665414),(844,116558434132033),(845,8707917141872414392364),(846,972894629647876140),(848,1071984266945257574),(849,1031425481080111148),(850,68916889258320926084431968),(851,69218862391245859177250918),(852,120957017563180),(853,12148039724),(856,11879563308),(858,106114751643692),(860,1031441424670032005),(861,6494037630451750895660),(862,99517144965164),(863,1058467423098404961),(866,436884901003075609),(873,125906229542956),(874,9224480028478732746854),(875,108314177724548),(878,7121298997546895679614),(880,42540367076656659825509152104693678176),(881,1112518865903722660),(891,432395047888453677),(896,1416241616779893615192824942443187785156599833),(897,8191327260608715497568),(898,436900847076179985),(899,106115154255968),(900,14228119617),(901,633891798155497004300460089440),(902,77379369892022392036622432),(904,100617462030500),(905,106115691348094),(906,633899657833716126804830306406),(907,633897239059564045778283380832),(912,32039854976013205434843140),(918,3800452665933491224649),(920,262470491963639815251305824262),(929,1031414485225668652),(933,98960409075757),(934,224307687669805),(935,17282012686477014558567416227942154244),(938,1769933346462285828),(939,1787947744971767812),(940,7933059328928937877606),(941,100617462030380),(942,32039855012065095822385156),(945,3252489),(947,9445795942809665667199),(948,1031411185482768428),(952,905323042246434860),(956,3252501),(958,7416419872882147139680),(959,3252503),(961,125357748953229),(962,828761848311808040),(963,56627869065251),(966,8560320698775345209508),(968,3350817),(969,9445732885816604360800),(970,7084369478954398187564),(971,3350821),(973,463924643527991334),(974,3252519),(975,9224480051020600803506),(977,1026913085091373101),(978,3219755),(980,38387305919409498479984711),(981,1108014716520022118),(983,737844302162140925631242977306),(984,129207046316134),(985,9445804952204318916652),(987,8449568162992671105126),(988,9445723876418057928800),(990,3252551),(992,11879653534),(996,1031441426145919020),(997,101167217549356),(998,9445723874768790487136),(999,38387748681803513654362188),(1002,8707894651364685422636),(1003,633892403614634591978979000416),(1005,1062977070777794662),(1006,9445795929614049419308),(1007,8781695138458540515430),(1008,9445795925764081000544),(1009,172881056634402428695323078017861426479110),(1010,117112149655684),(1011,9445804952206936621100),(1012,95668317397088),(1015,66498779207029954796863532),(1016,9445777926760680521824),(1018,572010483352567839),(1020,1053962173263577153),(1021,117112149622939),(1022,69826907979823),(1029,990909029164687404),(1031,100065759371329),(1032,116561118937240),(1033,250089580413547510917431869444),(1035,6752323575426029756460),(1037,498222236856974802118463069831450453147682),(1039,1044943977483362406),(1041,954873082366459969),(1044,8560320693277451386924),(1045,120960776315059),(1046,98966919331972),(1048,106114550341728),(1068,972895729294418073),(1080,864780198695960640),(1094,8707894643664815759462),(1107,990909026882699396),(1108,70124486763724767159984230),(1115,828762947690086502),(1130,120960574849203),(1140,138003206545604),(1148,4990062090267444351976442084081686),(1151,531483586680471602),(1153,7416383839136856023180),(1154,9224480051571094864050),(1155,109961364119641),(1156,117661167190105),(1158,9076870068531105128550),(1165,1108014716520284262),(1168,4686004472810744512543),(1170,1491008),(1172,12953460894),(1178,74355948493304303560368272),(1182,7969961819877565268121),(1184,819752450236145826),(1189,64987621946024666032447634),(1193,1071965574308085862),(1195,117657945514073),(1199,884781),(1200,106115691372688),(1205,50033685340228),(1206,884801),(1211,9076798003793328914582),(1215,3984965149814423920681),(1216,486445391383207977),(1219,436884902144081945),(1223,1941549),(1226,1941725),(1228,106114550341785),(1229,120960776315027),(1231,12282405028),(1237,12349513875),(1241,4353854988144777797702),(1244,833265447134036008),(1245,128106594992228),(1248,7416415375880193605790),(1252,97318120980524),(1271,56631627382820),(1273,8560320698775009566884),(1277,1062975420436652134),(1278,7933059319583089246361),(1280,8191327264458348740791),(1283,1031424932129742981),(1287,8560320693827207323829),(1290,69825498636350),(1291,120960776331477),(1292,436897548071370772),(1294,125909316288644),(1300,1062977070777671843),(1304,905329640255856742),(1308,1031445275242733732),(1309,69825297104947),(1314,968374536876777616),(1316,59380540940324),(1321,436884902009708561),(1324,129208187396292),(1332,8560320698775009304709),(1340,116561655931021),(1342,328785314464317460),(1343,14631002263),(1346,3837138964855463813125),(1354,3136275277845557878804),(1357,31435797948646748888268820),(1360,414379550068875332),(1371,292766964148150304),(1376,6510305340),(1380,753729),(1390,4353868500592994476102),(1394,9445602261633785397393),(1398,129208187396260),(1399,129207985578148),(1401,135804183290052),(1409,131404458352758),(1412,1810492),(1413,50583374045252),(1419,116558433886297),(1422,314468810017979606454432301062),(1427,314468810091802614296880726022),(1433,8191327264457341984921),(1437,117657945448533),(1438,9445602264933259804825),(1441,680091924392255496),(1443,7248552021),(1445,486445941139071012),(1449,486444290798067748),(1452,15905595477),(1455,7181140013),(1463,50583374045204),(1465,138003475005653),(1466,117659959255191),(1474,35738289020969),(1476,1053962173263904832),(1477,128657491853492),(1481,314468810091802611546289471494),(1486,463926292661215268),(1488,1053968221517553861),(1496,4989943235028163053393220659781640),(1497,973052003854295134329460924422),(1500,69826907463703),(1501,77682560577619534917451926),(1506,69826907979841),(1509,35667149056309186600919061),(1510,69826908004383),(1513,69826907480095),(1518,4686004467858848030740),(1520,35738154819625),(1523,35738154688537),(1525,1031443076219551877),(1531,3247009785483343634437),(1532,864790645533081752),(1533,831925026245498467605738160144),(1534,864790645532983333),(1537,12953510069),(1538,48380659310599),(1541,69823350808617),(1542,999917328065290387),(1543,57430765657765662059315344),(1544,3246919713490326421521),(1546,106115154485412),(1547,486445941138989091),(1548,436884902009765913),(1550,4353900032388126613551),(1551,3726679202636424093732),(1557,207996898847158477818741964804),(1558,968391031162069145),(1561,990909030104375495),(1562,7181475900),(1567,468400752277348360),(1569,3837377657284981891077),(1572,572022030372397118),(1574,106115020038291),(1577,35737148137504),(1578,1026919682362613907),(1594,31435318265738591692202009),(1599,905332938588864598),(1601,292766963879583761),(1604,12886376509),(1605,8523595841),(1606,7084364974254185283648),(1609,116561186037844),(1611,6778527789),(1613,688321261383687067046227623944),(1618,571992890830872617),(1620,3578961117263801163801),(1621,6510256188),(1623,572022030774812719),(1624,69825901109295),(1627,120960574849171),(1628,8560118009301034123397),(1639,9076626847213796245663),(1649,3726638666391285735444),(1651,70125113998062017867710609),(1655,1031443076219551945),(1659,1062975420436652185),(1660,1062977070777917636),(1662,74356059205296692592320662),(1665,55531847393340),(1668,84023591477500862676541448),(1669,12349513891),(1670,3246771085906261729288),(1681,807168341448910074680627986440),(1684,19608222558515868021109983034174652420),(1687,6510256193),(1693,8449473576405178662976),(1700,35667149065308140994945062),(1701,12282405033),(1715,8523358240),(1716,6778691661),(1718,7969961814929763090585),(1720,359040998698670677621924544518),(1723,1031423831544315944),(1724,7181475932),(1725,328789163828871193),(1730,815242252061605928),(1732,463922444504834121),(1738,57177826205703),(1751,68916741670855886178033801),(1755,1031445275444158597),(1757,4353850486194484994118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108c185805110c1 0x238a082c10503ee 0x11a4471413d85f2 0x536314814c82a7) (w 0x19d433d82c90895 0x2b041c9829b06ca 0x7560c4898712be 0xc92142cd4b11c5)) (q (w 0x14540e484c10dca 0x5bc0188919041a 0x7640a881551af6 0x33444d88610616) (w 0xe4c0be8b8506c2 0x21842ca813d1952 0xe1c47182c502a6 0x4141af82851136))) (q (q (w 0xc41b183928063 0xa1444d82c506be 0xc6082815310c2 0x2b92082c10b1381) (w 0xb4c418413d8362 0x6ca0a9c3a70752 0x124c0ca81a50d6a 0xddc28180c882df)) (q (w 0xa7c243841e8193 0x23da0d9c2bd0d9e 0xc647180311806 0x8cc1a485150b75) (w 0x1c07741c98d3a 0x1f40aa40038006 0x14542f540078ac2 0x1f634e82331016)))) (q (q (q (w 0xeaa077c5b10d99 0x15a4215420d8352 0x11cc2d342858a8e 0x2654366429b830e) (w 0xab418942c38b86 0xb2156c1af0a36 0x145c352402d818a 0xf8c2df40c58466)) (q (w 0xcb41d242c981c6 0xdec35a431385ba 0xc446643638752 0xf2620085be8063) (w 0x2cca0d9c56b0365 0x1f3406243fd89ca 0x10862b7844c8803 0x170a16ac2d50d62))) (q (q (w 0xa7c20f44238ade 0xa7e29b85e10976 0xc3407d81f110e1 0xcac28180350f96) (w 0x124429a829c886f 0x13945ba443b8db2 0x1b2221c5c1025e 0x150c0b2815500ea)) (q (w 0x23cc0f88aa110e2 0xcac02e87cb061a 0x23ac1de84fb11a6 0x10dc46944478346) (w 0x1f41c684470a36 0x10de0d18031117a 0x2e242a989810bfd 0x171c261855f132a))))) (q (q (q (q (w 0xe5c475851b0902 0xc433c81a3087e 0x110c2a9868c872f 0x121c0178b890152) (w 0x171c1f0856f064e 0x53c21f83030b82 0x8cc5b981a30f06 0x1f32017c517082e)) (q (w 0xe34119802f087e 0x222c21b81bb072e 0x6442db402f8346 0x30c5f086db0596) (w 0x23041de835b0be6 0xfa20c8c633102a 0x150c36f85fb09ca 0x1d3c1c08ce301aa))) (q (q (w 0x205446084fb0876 0x17b42f481e303ba 0x25b433886770322 0xc431981a30226) (w 0xa5c1aa40d5887e 0x1e9c0a880c30272 0x12c420d85430e32 0x17cc25686db0b9e)) (q (w 0xef427d8a9b12d6 0x19c431981a30226 0x11a446b41918cee 0x354018896d0322) (w 0x2f8409c87ae8323 0x1c840a887a705ee 0x1c7c0e185430836 0x19c433b881906b6)))) (q (q (q (w 0x774186832b12da 0x3540c881d903c6 0x2a206ac0310346 0x1f9c2ab8043019e) (w 0x744ca856f0d62 0x35428d84810b8e 0x33e01781a3087e 0x221c06ac4691111)) (q (w 0x1002067c0cf0323 0x6ee11981a3087e 0xc2067c0cf071a 0x325c0674297992e) (w 0x7e2017c031005e 0x65c0d380cf82ee 0x1a245c441f98b72 0xc9c2ab85970fce))) (q (q (w 0x65c0d385bd0152 0x10fc3e684810a2a 0x2342be43818466 0x23ac24087e70ade) (w 0x1a2c4798aa1077a 0x265433185290aa6 0x10fc2a184c30abe 0x15f2046c85109fe)) (q (w 0x19dc409439786fa 0x2a6c07480eb16a6 0x214427f881d077a 0x129c00240eb8c66) (w 0x29242f043e9811a 0x155c3f386cf0cde 0x65c0d386b10152 0x3ac475848107d2)))))) (q (q (q (q (q (w 0x34c40940eb887e 0x115c08f8a950aa2 0x207402a83e902fa 0x3ac0f1885109fe) (w 0x14ac346881081a7 0x1f9c2cb86890cc6 0x65c0d380a90aae 0x34c4758481000a)) (q (w 0x23621f84a7011a 0x65c0d387ef019d 0xd243558bf90b72 0x8cc15a838100fa) (w 0x10fc45e808d071a 0x2042046c02f0062 0x12042cb856f0cae 0x2cec55083bd1046))) (q (q (w 0x14a42a9868b0a3a 0x150c261855f0ff2 0x16da067c43f094e 0xe3c1c983650596) (w 0x69c054829506b6 0x33c002817d032e 0x33e25381bd100a 0x1fbc0bb85930fcd)) (q (w 0x14542dc8197034e 0x1f41a486ab17f2 0x34e21f8233056a 0x5543c187fb0989) (w 0x22ea075c23302a2 0x544075817108da 0x2134028819d0422 0x8cc21f87cd1182)))) (q (q (q (w 0x17b423b83fe81d7 0x25b45f08be70cee 0x154075835b1906 0xe3411987cd1182) (w 0x21341248815087e 0x3ae0188633019e 0xd8433780ef0af9 0x155c1ad838f12da)) (q (w 0x65c0d386b10152 0xd0c21f80eb02fa 0x234067838d01a6 0x1b3a046c02f0062) (w 0x1204067c5e10546 0x14bc15e821f11d6 0x18cc0f0838d1302 0x25fa075c43f0cf2))) (q (q (w 0x3341f8819d04c2 0x23ac4c0852f057a 0x8cc33c863303c2 0x33a077c85101d6) (w 0x2a42ab85f90a5e 0x12043e68197034e 0x10fc075823301de 0x18cc04681e10cf2)) (q (w 0x23464b802f0062 0x34c1a9408d8062 0x2340178849110e 0xc4046888b192e) (w 0x23628d87b8805f 0x1a2a067c0a50841 0xe5a069c5290aa6 0x3be22680eb8aae))))) (q (q (q (q (w 0x112a008c55b0021 0x178427c417197c2 0x14ac29487f882ef 0x68c4dc877c834f) (w 0x26e4186421f846e 0x22f43ad88d28493 0x1eca151c02f04c3 0x1c444694365857a)) (q (w 0x87e10f88bc8703 0xaa4102822512a5 0x207447583f10c62 0x81627384c90062) (w 0xbc4698125043e 0x68c0624125871a 0x105a10fc125018b 0x145c11981a30792))) (q (q (w 0x49447984e50736 0x10fc2e34397843e 0x2dd40a780810182 0x105c2e2812f0796) (w 0x1a428b82330346 0xa8c10f83970992 0x160a040c125005e 0x20ac09b85ad0b6a)) (q (w 0x11ac49a80a11b5e 0x18c04e822106fa 0x145c04085030662 0x114a031c02f024a) (w 0x58414385ef03ca 0x13fc33c896b16a6 0x20640e83bd0c62 0x26545c485530d8d)))) (q (q (q (w 0x1f5a050c4c30abe 0x127a060c1970ade 0x154c2ab82bd00ce 0x3043e085af0fc2) (w 0x81432584810142 0x18c151802f11e6 0xe32033c38d11a6 0x2842de40818102)) (q (w 0x23ac32584810a1e 0xc403384e50102 0x18c42882a3005e 0x11440a64063887e) (w 0x14541f08a4908fa 0x1c4426084c503b2 0xbc45e80d9043a 0x19e4031823311a6))) (q (q (w 0x22ea031c0310546 0x1af401940678d7a 0xe32050c0670103 0x1a3c0fe40c1901e) (w 0x192c2408ccf0d9e 0x59c15488231382 0x7dc17c8329102e 0x1bf427382e10882)) (q (w 0x201428e80c10a06 0x10fc1c681bd0142 0x68c58485c081b3 0x10fc272851106b6) (w 0xc4017806301b2 0x3043ad844081b3 0x18c1c6802f01b2 0xc464b80628183))))))) (q (q (q (q (q (q (w 0x3660dd80c18182 0x18c14b875b1099 0x36606c884f005e 0x2b22092c75b0f29) (w 0xe6c46483e7069a 0x230422286fb0146 0x19c421f816d06ca 0x494343896d0cde)) (q (w 0xc406084a7005e 0x18c06c80510226 0xbe0318031192e 0x1e8c0b5802d0221) (w 0xc3433382ad0752 0xc0a016c1a9066a 0xddc49240638ab6 0xcbc49240c1870e))) (q (q (w 0x15ac1c380c102a6 0xb9410640d9805e 0x15ac06c884f06ee 0xbfc67e40d9805e) (w 0x44607f81cd0462 0x15ac1bb802d0e25 0x22ea097c0d9005e 0x6bc2b58b3d005a)) (q (w 0xb609780d9005e 0xb442780c91099 0xba016c02f0ad6 0xddc10640d980e6) (w 0xb94017856b01b2 0x67446b40d9805e 0xa7c1f885d70422 0x19e44c083710b92)))) (q (q (q (w 0x14f42ac81e10c66 0xdec494837709ca 0xaf449482c2825f 0x6c40978981090e) (w 0x19e42b5837b0ba6 0x175c108819c825f 0x16041f888d70dd2 0x260429782bd053e)) (q (w 0x15ac2b784e51252 0xbc09781e10cf2 0x260415e414d8062 0x15ac0a681538afa) (w 0xc4017812f0cf2 0x175c116815c829b 0x1b542f086e907e2 0x24a44c081b3057a))) (q (q (w 0x19e42b5856f09ca 0x140c018802f025e 0x54c01680d9029a 0xb4017856b025e) (w 0xb601880d90cf2 0xb444480c9110d 0x832016c02f0ad6 0xccc38940d986c2)) (q (w 0xb409e802f005a 0x4be01785d30ad6 0xbc175856b0419 0xe62016c02d025e) (w 0x71c0a4402f8a4e 0xb209ec02d025f 0x205414c414d8292 0x54e0a6802d0062))))) (q (q (q (q (w 0xe44094800707c1 0x14641a484c5060e 0x4a41864007856a 0x1e0c00381550fde) (w 0xd2415a84c50a32 0xd6c58480078d56 0x4f40188c970253 0xa6209ec153029a)) (q (w 0xb4018813d100a 0x354443813d829a 0x5c209ec13d1092 0x2b0461a8d0317ce) (w 0x624602835b1906 0x53401680310a0a 0x2ec40ce414d827a 0x2f4183415380aa))) (q (q (w 0x222c028888702bb 0xb409e8113029a 0x214435e88bc827b 0x244646830a829b) (w 0x58614980790123 0x7dc2a6871b0cde 0x4f41c689c9117a 0x1174331416b805a)) (q (w 0xc8a0cbc56102db 0x9440586630aba 0x9ac15883b90d12 0xa2c14980a50aae) (w 0x1b9c03c86bb05e6 0x49418b86ab0122 0x964e4811303ee 0x24411180790d75)))) (q (q (q (w 0xaf448681f7024a 0x9431186250a5e 0x44c0b589c9117a 0x4f40168031029a) (w 0x296388884e804b 0x4f4050884d03ee 0x11743fc414d804a 0x2f9c398416b8ac2)) (q (w 0xd6c1c78c351582 0x62431880b102d2 0x6c61f28505102a 0x6c4460816b1865) (w 0x89427c854b0dde 0x44c31482bd046a 0x5ae28181bd071a 0x2bc40d80030241))) (q (q (w 0x340c203844b0fee 0x2f9c60e87790f3a 0xe3c61a8ac108ce 0x189437d835b1832) (w 0x205445d816b0b96 0x8dc0188505024a 0x6240288113027a 0x940a681bd005a)) (q (w 0x9464b81d3004b 0x4fc01840258062 0x7641dc8106827b 0x41e2e58a490bde) (w 0x2a209fc2fb0761 0x140c4cc86dd0222 0xeb2088c32f06ee 0x14dc0cc414d85b6)))))) (q (q (q (q (q (w 0x6c61c3824882d7 0xe9c1d781a50ba5 0x225400588dc8367 0x6f637686728377) (w 0x24920e6c1950c5d 0x1872064c3870192 0xdec2e986b500ea 0xd8a0e9c13d004a)) (q (w 0x21220f0c1b30342 0x14dc0f081b305ba 0x21340b1802483c3 0x78609e802503c2) (w 0x74c03a84330d35 0x942e98379072a 0x8dc38d866f027a 0xb9429b83ab03c2))) (q (q (w 0x74e01281a1027a 0x1d40e9854302a9 0x14dc17283ab0ba6 0x213401281a1027a) (w 0x14dc17281b283a7 0x4f401281d30367 0x221c19688ba83a7 0x1a2412241e18366)) (q (w 0x14a42b28b8b0b4a 0x155c227857d0a56 0x5f40ca81a50152 0x8dc19f80c10756) (w 0x14dc17281b303c2 0x69608980c18d0e 0x112c1ee808b0695 0x4f40d280248117)))) (q (q (q (w 0x6c2016c02d03a6 0xef40e541a58f0a 0x74e19980bc8367 0x78637a85270a41) (w 0x9401685370191 0xb6348865c804b 0x111203fc18700fd 0x32601886251462)) (q (w 0x23e206ac0d51091 0x1514438863f0452 0x3ec02184e7091a 0x4dc47980f101fe) (w 0x68c02f8d6d006a 0xd630c82f90a36 0x23ca021c6271179 0x222a02fc8d310b2))) (q (q (w 0x94168813d04c2 0x4f43b888ba81ff 0x7dc0d841378016 0x22ea0d8c13d1182) (w 0x6c431883bd00f6 0xc419c800b026e 0x305209bc0ff09ee 0x213442781b183ee)) (q (w 0x2e4c237801283cb 0x18d434786950d96 0x19dc020842b0f52 0x18945a3866f0ce2) (w 0x9437c80310b96 0x2492009c54d09ee 0x192c0f280131462 0x235a009c13d05ca))))) (q (q (q (q (w 0x4f400988c10362 0x9416880ff026e 0x20b408488ba8027 0x6dc2b2807909ae) (w 0x205446481e701f2 0xaec203825b0f2e 0xe0c1c580270916 0x19dc14984f50962)) (q (w 0x2d1c0ec866f0ce2 0xfdc1de8c1f0a46 0x1be401881370026 0xb942a684f7004a) (w 0x1ea009c13d01fe 0x9e27b8631077a 0x3fc44381630349 0x196a03dc013027a))) (q (q (w 0x1a54108844b0356 0x225c31a86130e1e 0x10ac2b685710f52 0x2d1c3388677050a) (w 0x1be401885cb0c4a 0x20342a684f7004a 0xfac1408c0c81f3 0x4dc6c28c14826f)) (q (w 0x10ac2b6889707de 0x3e45a386710cee 0x74c013888f1112 0x4c406807b110e) (w 0x4f427b854d01fe 0x4e01286f90062 0x6e076801b1175 0x1d6c013cd671179)))) (q (q (q (w 0x1ee0be8025027a 0x1a3c2cb85a9142d 0x15942bf84e90cc6 0x1c3c031810b09aa) (w 0x9409e85090932 0x2f1461a82c080c7 0x22f41ad81851962 0x9437c88c9004e)) (q (w 0x3e601886250b96 0x4f407c82f90249 0x1be42e583d70082 0x3e60188625004a) (w 0x18e051807b00c6 0x59c03dc40d1179 0x9400d813d00c6 0x28042d584c080c7))) (q (q (w 0x3e405185090932 0x59c03d802481f3 0x6c03180f9027a 0x234c028812480c7) (w 0xf5c09e80631176 0x322a031c0250036 0x8cc07cc02704a2 0x14542408025117a)) (q (w 0x3fc0fb810481ff 0x3fe28a813d0932 0x6e42b980c703dd 0x1a3c39486110e4e) (w 0x19bc33886770d96 0x10441dc89ef0bde 0xc42e5862507e6 0x22f2063c0250df2)))))))) (q (q (q (q (q (q (q (w 0xb8447980c702ce 0x192c28a8481027a 0x41600d806301fe 0x1d6c46480c70819) (w 0x4f417080ff020a 0x145424080250036 0x22ea063c0630c96 0x18c28a80c70d3a)) (q (w 0x31e0628063827a 0x3fe09e87711179 0x6c07f87710c4d 0x6e03180c7027a) (w 0x4f400d81cf110d 0xe3a031c01b1112 0x322c38f867706d2 0xc41ad896d06ce))) (q (q (w 0x1be41e040c7804a 0x47434880c681ff 0x33444b84a70b96 0x94031888b0466) (w 0x103400d888f0062 0x6c01280631116 0x4f434e888680c7 0x6e03185150036)) (q (w 0x5d2031c69d1911 0x6a403e410581f6 0x1c2c1d5410b827a 0x6a408582e50c3e) (w 0x42e09e80250466 0x47637c836d195d 0x1f40e482f903f1 0x1a7428a834911a6)))) (q (q (q (w 0x8dc0858233027a 0x1f608588bd0036 0x1f42538c35018d 0x4f403180c78062) (w 0x162437a40638216 0x18642e484270852 0xee44f785f307c2 0x2fe440581d90406)) (q (w 0x8cc09e87950692 0x6c0188633046e 0x9408583d700a2 0x6e031851500fa) (w 0x42c00d8c89018d 0x31424080f88037 0x1c28b802500fa 0x42c09e82330036))) (q (q (w 0x1c8420382de8037 0x1f9a022cb6f008a 0x66c49240638d1e 0x1f6012801b05a2) (w 0xb4444586bd1021 0x9403e813d0036 0x4f444582590652 0x9400d82d100fa)) (q (w 0x316168892480fb 0x221a063c0250036 0x22f403e80c701da 0x9403e801b05a2) (w 0x55403a867280fb 0x258449240c785f2 0x1ca434786cd090e 0xb9430f820d06c2))))) (q (q (q (q (w 0x6c1688005132a 0x1f40d4813d0df2 0x24c49240f9804a 0x3e401282d10c3e) (w 0x2a52049c13d0036 0x11e2074c81301d2 0x107207cc4810bc2 0x2f2c01c848f17ba)) (q (w 0x18cc37c8215037e 0x42e01284ff0062 0x15cc18a803d0709 0x1b7c1a28a3b0aea) (w 0x1c843ab81c3091e 0x98c3a785ed0216 0x19bc33880f90b96 0x23ac08b8295027a))) (q (q (w 0x97c6b4817d01d2 0xf5c31984ff0df2 0xb44018807d103a 0x3e604980250036) (w 0x4962e48bfd0be1 0x1864116863f02ed 0x484027831482c7 0x98c257875717ba)) (q (w 0x4940b185cb0bde 0x23ac07c871b182e 0x5f408b829501d2 0x207445e8d6904be) (w 0xf5c27f86f9046e 0x234c018807d0c66 0x24c012801b05a2 0x26cc01c8b1c81d3)))) (q (q (q (w 0x246c479821107ca 0x18642f087b10f56 0x47a07cc81d0df2 0xc5401e804f069e) (w 0xd1451d85750ae6 0x12b439087570dbe 0xc4407c80450216 0x1d3c47585e70bda)) (q (w 0x1c7c08784570cc6 0x157c261871b1af2 0x234c07480050a86 0x97c168881d1ad2) (w 0x18cc27f801b0df2 0x24c1eb803100fa 0x98c14e403d804a 0x13e0f185e90bda))) (q (q (w 0x7c4036816510e1 0x234c195830d006a 0x9403e823705a2 0x1d403c801b0126) (w 0xf40d1813d02aa 0x12041648130806b 0x234c475832b0a36 0x68c0a88035173a)) (q (w 0x24c00d82d1007a 0x23aa01ac031004a 0x17407c88f30816 0xf43388d6911a6) (w 0x24c40e804f0622 0x9437c801b05a2 0x1e6018807d0c66 0x14d41318d290089)))))) (q (q (q (q (q (w 0x2e2403c85cb173a 0xd42a1855f0986 0x44c40e8633009e 0x1be403e8d69007a) (w 0xb4445e80310ce2 0xd604980250036 0xd427084e700bd 0x9400d82d1117a)) (q (w 0x12d201ac03d0126 0x17b421d874f049a 0x11631981e30bd2 0x764186832b11a5) (w 0xe4524821a809f 0x10145dc87a10806 0x173429880e10836 0x2d2c1e184af0952))) (q (q (w 0x13c18885f50be2 0x152460b8d69103a 0x1be4319871b117a 0x54409c8031004a) (w 0xb4401a871b0a86 0x68c049807d0036 0x32a01ac025007a 0x6c01a838d0c3e)) (q (w 0x9425380c48037 0x63460f8bfa806b 0xa4c3c887d903b2 0x2ac03a82bb0826) (w 0xe941b089611892 0x129c168813d0342 0x153449080310226 0x6c01284f70df2)))) (q (q (q (w 0x4f41728035065e 0x1c6c33b86710cde 0xf6018801b0a9a 0x4e25380130035) (w 0x129c168803d0291 0x4c11b801b004a 0xe44b0824a807b 0x213418887e30156)) (q (w 0x1c3c0e585ed1242 0x10ac2b6885d006a 0x1c6c33b86710366 0x1be400988050c66) (w 0x6c2a6803109ee 0xc445c94035804a 0x6cc022842b057e 0x18cc38d86770ce2))) (q (q (w 0xc427b80250df2 0xe6009801b0a9a 0x17b43d68383080d 0x214047823f059e) (w 0xd401c803b007e 0x19c438f84a705a2 0x4c319871b0cee 0x153401884f7004a)) (q (w 0x6c0a4803d0036 0x8dc01284a705a2 0xf9402940138026 0x12c09b82bb047a) (w 0x31c09684250a86 0x312439488c7033e 0x22dc35d81d90e56 0x24dc48181031226))))) (q (q (q (q (w 0xdcc4b08a1500ea 0x18cc17283a506c2 0x6ec0d0832f0df2 0x94018882f10b6) (w 0x1cc09e80130036 0x22dc62a86ba806b 0x8422e8a7f028a 0x25841ba807502aa)) (q (w 0x300c17283a506e6 0x4f40d0832f0016 0xee601884c8073 0xd603980350072) (w 0x121434880b11725 0x4745e687290e56 0x1d448189130a02 0xe941b089610156))) (q (q (w 0x4c00d882f05ca 0x9401a86ff070e 0x4f403981a1065e 0x3400b820e806b) (w 0x554010845d028a 0xdcc4b0837500ea 0xd460182e5074a 0x4f40d0832f0016)) (q (w 0x36039803b00e6 0xc42988c2b0bdd 0x96c40a40178026 0x38c5dd4035901a) (w 0x22a441680750042 0x141c65c8961073a 0x186411286610c52 0x5bc16e80250df2)))) (q (q (q (w 0x6b201cc13d065a 0x177400a80030f52 0x65460780f10236 0x1dec3d089610626) (w 0x102420d80ab030e 0xcb409e80130896 0x1be4006801b0a0a 0xe01885cb004a)) (q (w 0x1a4401683470e51 0x9437c8671186a 0xa00ac0310b96 0x4745e685470a9e) (w 0x6c44380c9002a 0xc4a016c0250df2 0x31242d1836102fa 0x6c09e80250ad2))) (q (q (w 0xb438d86770006 0xe45e6811d002a 0xc401a88870192 0x3400d85050df2) (w 0x1cc09e81cf004a 0x40268c9a8007 0x232430588c08003 0x16641f6822f005b)) (q (w 0x9400d85650ada 0xc843de87cf006b 0x153c2a380250df2 0x34343aa40398036) (w 0xb43e280550966 0x15942b6859b006a 0x2054012801b0a0a 0x22c06e866a806b))))))) (q (q (q (q (q (q (w 0x305c2828013002e 0x5e01886330036 0xee06e80d714f9 0x125c12084b907b9) (w 0x15401d80e50eaa 0x2f341a288ff002e 0x78c01a872b0ffa 0x173461a8c170be2)) (q (w 0x151c2a780390ce2 0xc400d86330026 0x5e40a80250df2 0x1c043de81e9010d) (w 0x15a4016832100aa 0x141409e85650ada 0x94018801b0c66 0x1c1434b402d902a))) (q (q (w 0x19dc01684e90ffa 0x5c38d8d791242 0x1be4018801b0a0a 0x2d0a00bc815004a) (w 0x103c4f782170472 0x1ea446083c50c26 0x1be431985050026 0x23242b280310b96)) (q (w 0xb6012801b0ada 0x154259858d023d 0x1eec3d08001005a 0x1024209841b0f02) (w 0x15c42b685050026 0x638780250036 0x942b6859b1192 0x136c037402d8036)))) (q (q (q (w 0x141409e804d1886 0xd6018801b0c66 0xbdc1aa80df0dbd 0x1c8413385ef0e32) (w 0x1be409e89ef03ba 0x172c40a8633004a 0x151c20d87a70062 0x1fa01cc01b0a9e)) (q (w 0x15426d844b024e 0xd403880390eba 0x1d94016872b0ffa 0x151c2a780150826) (w 0x20541c380170026 0x6c28280250df2 0x5609e8c03001a 0x2e4c46481870001))) (q (q (w 0x6c012856d0ad2 0x186c2ce4001902a 0x10ac2d185a107ee 0x19bc33b811d0002) (w 0xb9400a871b1af2 0x14141c38815002e 0x34018801b046e 0x4f460180250df2)) (q (w 0x231a000c0730006 0x403980131806 0x4f403381908003 0x4469400387ae) (w 0x92006c025081a 0x7dc0b04015881a 0x4f40a488bd1392 0x5e000866f0036))))) (q (q (q (q (w 0xb602887951175 0x409e8113002e 0xe01280010006 0x409e81130059) (w 0xf5c09488ba805b 0x4f40018009005a 0x6c0128013071a 0x150c08340038002)) (q (w 0x4c1c688bd0e36 0xd601886250002 0xe60068003005a 0xe41eb80a10321) (w 0x94000813d006a 0x22ea006c003001a 0xb42a183d7000e 0xc00680090e36))) (q (q (w 0x4c000838d027a 0x5a001c01b004a 0x2f41294007802a 0x4e0408190801b) (w 0x329452987f508f5 0x5600d80250062 0x1dfc05784b91a11 0xc8460c87f508f6)) (q (w 0x19dc33885470e32 0x6c01285050312 0x1f74460402d8062 0x352c0064035910e) (w 0x169c2378b27006a 0x104658802d0b46 0x4f407e85050312 0x6c2c580030df2)))) (q (q (q (w 0x5c338866f004a 0xc400386250b96 0xc09e80130002 0xd6c00a400d802e) (w 0x172c312800d0082 0x1be40188017000e 0x1d6c45e4007804a 0x400d813d0292)) (q (w 0x6003800312da 0x40c18e88b71295 0x2c197850d0eb2 0x1e2f280008007) (w 0x197c23881c5110d 0x714000400d8002 0x1ef41dc8d228027 0x2d7c33784650fb6))) (q (q (w 0x2fe200ac0010e3a 0x24200bc0010316 0x188453481ff07a2 0x222400dc00107ea) (w 0xb63628008804b 0x4c0128c0b11a5 0x5a018c0731176 0xb5a00dc1130036)) (q (w 0x26413782bd1236 0xfc4000852f07ea 0xb411983a3019a 0xc4000801b004a) (w 0x2bb200dc0731176 0x1a9a012c0010132 0x84c37a83f1093a 0xaf4137863b09ba)))))) (q (q (q (q (q (w 0x429783f50132 0x14ac2948b8a8063 0xe60e08000806b 0x22ea01dc13f0611) (w 0x181201ec001038a 0xcdc0ff818f0076 0x41fa862114d2 0x234c40c801e8077)) (q (w 0x18f44a085b28083 0x7d413d80110bbe 0xfd404c878d0412 0x91c1d185170076) (w 0x213c01e80410002 0x4645d801b00e6 0xbec1f884a30765 0x25c26e86f305fa))) (q (q (w 0xfd404c82bd0062 0x201dc0010a5e 0x4401d403d8f6e 0x4600d88bb109e) (w 0x186404d832d05cd 0x844255401b8002 0x18dc1dc819d07f6 0x23043ed81d900aa)) (q (w 0xfd43e4865f051e 0x404c8687109a 0x44c789fa8077 0x10e400a827e8083) (w 0x1324394836f06ba 0x1a3c292822f07f6 0x13e45c583e507e2 0x9e410885df09da)))) (q (q (q (w 0x10446080550c6e 0x221c30c86f90076 0xfd41378687109a 0x1c5200ac0010132) (w 0x5415e853706ee 0x18641fa809904de 0x6200ac0010036 0xfd41f884e90d1e)) (q (w 0x6600088c90ada 0x186400c8617013d 0x400181130036 0x9bc05b80608033) (w 0x20b400083f50132 0x145c0d7810500b2 0xe001832f0032 0x26413780350da9))) (q (q (w 0xc1bb800107ea 0xe0088619002a 0x3630c803b0019 0x1374109804107e1) (w 0x26413782bd006a 0x1ec000861907ea 0x22f44268051001a 0x560b98586801b)) (q (w 0x115200cc815003d 0xf3c4fd851914b2 0x84a00dc0010132 0x14345f58133061e) (w 0x6c1f884990206 0xaf401a84dd09f2 0x18641fa809904de 0x34019807b0002))))) (q (q (q (q (w 0xe0088003117a 0x3600089ab1aed 0x200dc6490001 0xf340004033879e) (w 0x1060ff80008077 0x2022c6470001 0x15ec000404d8cbe 0x14e2ec8000809f)) (q (w 0x202cc5db0001 0x181c000405f8c12 0x19e300800080c3 0x2037c3db0001) (w 0x17dc000407187aa 0x1f61ec800080f3 0xf1a03fc6850001 0xf4c0004081800e))) (q (q (w 0x21e3228000810b 0x2045c1f50001 0x804000408f8412 0x24e30280008123) (w 0x26ea04bc67f0001 0x1a8c000409b800e 0x2865348000813f 0x2055c9050001)) (q (w 0x27cc00040af89a2 0x2de37180008163 0x2062ccf90001 0x2e8400040c786ae) (w 0x32e67b80008193 0x206bc7430001 0x28a400040dd9a76 0x3863b4800081bf)))) (q (q (q (w 0x2071cdb70001 0x163c00040e595da 0x3e6334800081d3 0x207ec47f0001) (w 0x16c000407780ee 0x416144800080b7 0x2083c0070775 0x51c00040ad815a)) (q (w 0x26604c80008217 0x208dc2f50001 0x1994000412187ea 0x49e1638000824b) (w 0x2094ca070001 0x2964000412d8d72 0x5165078000827b 0x20a3c1570001))) (q (q (w 0x63c00041518baa 0x55e33e800082ab 0x20b0c2ab0001 0x22340004047808e) (w 0x5be166800082cf 0x20b9c1d10001 0x28e4000417583d6 0x61e0f6800082ef)) (q (w 0x20c6c2b30001 0x1c2b3418f89c6 0x6466778000800f 0x20cac4550001) (w 0x1f54000419d83e6 0x6ae3288000834b 0x207bc0f70001 0x62c00041ad8c06))))))))) (q (q (q (q (q (q (q (q (w 0x6c636980008317 0x20d9c1fb0001 0x89c00041b7840e 0x5660ac80008373) (w 0x208cc1190001 0x20a400041bb8fe2 0x7061768000837f 0x20e2c3a10001)) (q (w 0x82c00041c995de 0x73e1a880008397 0x20e8c31b0001 0xba400041dd8892) (w 0x4d609a800083c7 0x20f2c26f0001 0x190c00041e788b2 0x7ae171800083d3))) (q (q (w 0xdaa000ca1d0001 0x4a429f842f01f6 0x44601800283db 0x1bc047809283df) (w 0x10bc2998cb6811f 0x4f43f2866303d2 0x23c0f280330396 0x2f20e5c1210132)) (q (w 0x3418241f18652 0xf5c01682f903e2 0x1bdc2928662805b 0x3341f8810d1236) (w 0x79400984a70466 0xb430c80990242 0x9c2016c0130396 0x1a840eb80250c7e)))) (q (q (q (w 0xbe4090808b0456 0x1622012c0130132 0x27f40f683f11236 0xb40f4803d0656) (w 0x26404780250fca 0xc417c86190242 0x4400181ef05f2 0x4628088c08007)) (q (w 0x14840a0855d0a81 0x14ac22e84d3085e 0x18dc63a40258fca 0xc604a842e805b) (w 0x39a01ec06f0631 0xc40848c0d002a 0x5ba00ac3010932 0x29e41494031857a))) (q (q (w 0x9ca04ac0af011f 0xa4c148800f05a6 0x10cc2138a7907be 0x3e001812100c2) (w 0x6cc16e808f0359 0x158c002408f8006 0x9cc00781d30852 0xe4355839f05a6)) (q (w 0x62c0b382930522 0x182007c00302a2 0xe60c5819f0762 0x3a092c0410249) (w 0x153438d866f0296 0xe2007c00311ba 0xcd46268d0b0296 0x153438d866f001e))))) (q (q (q (q (w 0x22ec001812111ba 0xc0e388bc801f 0x522009c0130073 0x19bc092801306be) (w 0xc1c68cab168e 0x3e00780138072 0x14dc02682e50d91 0x231c0a582bd0132)) (q (w 0xbbc20f41258006 0xaf429b829f00ee 0x2d6403341518bc2 0x5be22088bc82cf) (w 0x48415e843f0dc1 0x5d431d419f8a5e 0x67c09082bd087e 0xb9402686d082eb))) (q (q (w 0x2e2a0cfc61f0902 0x133402381ad8abe 0x178430f80f30902 0x6b626181ac8397) (w 0x1341d58b030d91 0x74e04c861f05ca 0x23e38d866f011d 0xb9404ac04d0129)) (q (w 0xb5a0ebc0030132 0x5d42408077008e 0x48415e8099087e 0x1de384888a808f) (w 0x13a0bac35f0091 0x1cc46981750132 0x5d645d80030242 0x11a0f2c2fd0361)))) (q (q (q (w 0x1702007c00f02ea 0x17a0bac3270986 0x1c9a042c085036e 0x207c347882d0b22) (w 0x4844648c7f0fbe 0x5e433780850bc2 0x4844638b470296 0xc00785e10c32)) (q (w 0xafc20c41e98df2 0x75c0ec8d7b0622 0x213444388c10c6e 0x52c0478699102a) (w 0x2c5c37c854d1242 0xcb40c7408f8006 0x23c00188c6831f 0x117a01cc03903d2))) (q (q (w 0x35ec0a980b317a6 0x15e40e9408f8df2 0x63c44380050a86 0x3c0d486f90006) (w 0xc34c88bd0072 0x140928046800b 0x2ce1a988488073 0x3c0e380310291)) (q (w 0x11c0018039000a 0x7a40e54005800a 0x1a6a018c151000a 0x39c0a080bb0d7e) (w 0x20b403a83010942 0xe940db896106e6 0x40c1ae82e503ae 0x2640bc85071192)))))) (q (q (q (q (q (w 0x68419786190242 0x1c7c3378003118e 0x14007854d168e 0x1be40188003118e) (w 0xc6002800f0e0e 0x186436a86dd0379 0x6840188377065e 0x51a018c00f000a)) (q (w 0x1ea01cc1cf00d2 0x4bc02340698062 0x1401c80030062 0x4a002c069001e) (w 0x4e00780051806 0x45c08680030949 0x1dc090804f02c6 0x17846018d4b0006))) (q (q (w 0x24c0ec808e8063 0x1ca41dc83610542 0x13e41f2868f005a 0x13c13c821109da) (w 0xbe430c81210132 0xc41a086370df2 0x13fc0098d4b00ee 0x300c1c683d7103a)) (q (w 0x1400780030d32 0xe007800508d2 0xe0018013008d 0x55c26280910fc9) (w 0x3e08c8956800b 0x160c380330009 0x69409a86890f3d 0x1bbc375849b0fca)))) (q (q (q (w 0x131437284c511aa 0x1bc4029879e8027 0x14c09340318dd2 0x158422e86811716) (w 0x49a009c0330026 0x126c3f280398216 0x19ec21540478dde 0xc37d856d0e36)) (q (w 0xc0401c843080d3 0x1a428180350156 0x11745c580530c9e 0x11c26285430ac2) (w 0xfdc40a81191192 0x3e009800f0066 0x1640ce809b0161 0x257c33781268027))) (q (q (w 0x22ec00780590026 0x4e24e818c801f 0x13142a1857903d5 0x3e00780330026) (w 0x3e0078c93118e 0x8844b081cd0625 0x6cc196825519ce 0x20b200dc01b05ba)) (q (w 0xc940848a4504d2 0x1d458589611192 0x2dc1dc86d7055e 0x2bc1468293010a) (w 0xc00d82e5010e 0xf745d9823a8073 0xafc08e8bcd0832 0x153431684f70df6))))) (q (q (q (q (w 0x155c0e640478006 0xddc29b86c90756 0xac3e1808080a7 0x10642018a19049e) (w 0x14c08e8bcd008e 0xb9401c81d9057e 0x18b45a3866f0136 0xe1c40a884d110e)) (q (w 0x13dc2a6801b07ee 0x22ec00780030df6 0x6c13a8caa8037 0x2141d8401b801e) (w 0x13404380df00be 0xe441db402b8316 0xe60f286f100b2 0x6c0a581e50055))) (q (q (w 0x2bcc0ca400f801e 0x1464065813d11d2 0x231c00dc0870066 0x14e289893c808f) (w 0x2c08885370299 0x2e0018377065e 0x14c40a88c90712 0x13dc0d081131176)) (q (w 0x1ca023c00f008e 0x3e007804708d2 0x11e44380ed1175 0x21c0cf4053801e) (w 0xfcc25e88c880d3 0x9d425240778006 0x14c03481a903c6 0xec22d4053801e)))) (q (q (q (w 0x14c0cd80728077 0x26543b34053801e 0x120430f80870e06 0x12fa034c51b01e6) (w 0x3cc2408087019e 0x15ac0ba856b0a36 0x14c28d81a900d2 0x21c0df400f801e)) (q (w 0x1312029c5190066 0x11404a40698026 0x1ee00782dd0366 0x16c05086f1056d) (w 0x4ac4648137105a 0x1bfc00780a31182 0x11419682eb0236 0x16e46388bb0006))) (q (q (w 0x3034018853b01cd 0x1c436b80150212 0x28c01e8319114e 0x206001870f0932) (w 0x21602c819d00cd 0xc409a80150861 0x2042b0845d1716 0x56001870f0146)) (q (w 0x25840548a4502f5 0x73403a853f0172 0x31c0dc82930b12 0x16417f819d03a2) (w 0x3c24c870f002a 0x9743488064802b 0x13c432a856d02d2 0x47400a88c907ce))))))) (q (q (q (q (q (q (w 0x3c4608687109a 0xb9402680030dfe 0x1c6c01b871e802b 0x18342cc84e88063) (w 0xc02a802d07fe 0x1641dc831880b3 0x5413c80310a86 0x1a1c443865900aa)) (q (w 0xc00788c1109a 0x232200ac05b1176 0x16600188c10256 0x3c19780a3185a) (w 0x231c45d80150006 0x1cb436c84ca802b 0x30fc3aa405b8006 0x15408e83dd0832))) (q (q (w 0x129c1c3807b110e 0xefc0878921102a 0x153437f862b0536 0x13dc00788c1109a) (w 0x540a58003002a 0xed40ac869a80cb 0xdd426f807501c2 0xe942b2896106e6)) (q (w 0x1c3c08e81a1016a 0xcbc02c81370206 0x28c1c382e51176 0x1c6c33788150226) (w 0x153400784f71242 0x540a580030dfe 0x166060801580ca 0xbac1d6806b0399)))) (q (q (q (w 0x196007832d008a 0xffc192859f1685 0xc6401e83b90dae 0x150c1088cab118e) (w 0x1541ae871f04f2 0x18ac29b8065110e 0x3c48388c1109a 0x22ec281837700b2)) (q (w 0x22ea01ec003002a 0x5600a803d02d6 0x155442d403d808e 0x25841064047887a) (w 0x1ca434786cd090e 0xb94026861f0df6 0xb9445d80d90006 0x129202cc0150c3e))) (q (q (w 0x6a4001862d0506 0x164018854306ba 0x1a1c42680550c3e 0x5400788c11192) (w 0x121c0314059807a 0xd841ba89610e52 0xb94106804d0c3e 0xdc37b40638c3e)) (q (w 0x171c28f84a70e1a 0x36ec2a1861f0352 0x8bc23780630062 0xf9c42680151176) (w 0x242401e86fb1182 0xc00780590992 0x187c0cc88ba806f 0xae201bc037002a))))) (q (q (q (q (w 0x34c2e98b8b090e 0xd42b584e5005e 0x24241cd8046805f 0x1e4a01ac0030146) (w 0x1394069802f035a 0x16a017c1a90ad6 0x1c5c2e1868f0aca 0x3c460856b0466)) (q (w 0x11e01788c90352 0x11c463851f0201 0x23241f3822f08de 0xd42b581a9005e) (w 0x3c4608015006e 0xddc01e8003109a 0x22ea007c0371176 0xdc00781af0016))) (q (q (w 0x300c039400b802a 0x12c278400b8016 0xc07c809f0772 0x1c7c5af834c801f) (w 0xbe00588bc802b 0x9f201bc16f0719 0x7243648489013a 0x6cc17080e900e2)) (q (w 0x114026810501f2 0x64017403d8006 0x11e00581488033 0xf40238189004d) (w 0x2c1eb858b0032 0x13c412b879a8033 0xec42e481151192 0x2141dc806f00ce)))) (q (q (q (w 0x3e407b81b305c2 0x230431580a3009a 0x9e001804503c6 0x33446483e701fd) (w 0xbc119874b16be 0x18ac25388bb004e 0x640f1843d1182 0xf6005800307ae)) (q (w 0x90c61f8c53000d 0xb2c0c284950052 0x15dc21c84771822 0xf9c27984f1045e) (w 0x221c02a80cd1192 0xbc1198cb1102a 0x2304315803d0686 0x1bfc00c81e3087a))) (q (q (w 0x2c00188bb07ae 0x234a003c00b006e 0x52400cc00b1a96 0xc2a014c00b000e) (w 0x7c00b403d8082 0x6240288c05007a 0xf5c28280070052 0x64003401f8016)) (q (w 0xa600b80068033 0x1a2025c00b0032 0x33447984f10772 0x15402580310a86) (w 0x23ac31580191116 0xf5c00f81e3000e 0xf5a00cc00b0006 0x1c020800b07a2)))))) (q (q (q (q (q (w 0x2c01480318032 0x223c10c88968053 0x334605804b8006 0x1c7c11984a70dfe) (w 0x10f432c835f16be 0xa4005800307ae 0x6400f81e30062 0x7e01c804e8033)) (q (w 0x10400c86990701 0x5a014c00b000e 0x5f45fb40318016 0x12940e18b5f0e42) (w 0x374068810d0f0e 0x204417c842d09fe 0x2cc40e83d70062 0x6434c838d0052))) (q (q (w 0x1e0058003000e 0x98200cc0171179 0x6600580190016 0x2c0bb81e702d9) (w 0x1bc01280c88053 0x1c06f805f004b 0x104014898f0063 0x524022802f02c2)) (q (w 0x1312014c00b0032 0x45c211404f818a 0x1b4402cc2d90f82 0x13c1dc83f908de) (w 0x23cc1f3862b087e 0x78c47580a30736 0x13e00580030466 0x3f437a80790989)))) (q (q (q (w 0x25c331852b0936 0x10f4022804f00fe 0x1c281885103c6 0x1612027c00b0466) (w 0x2b42b280610d5a 0x1bac24e81450276 0x131426386ef0916 0x222c01683b9005e)) (q (w 0x140c1f38233009e 0x28c1cd88f311a6 0x10fc0f1843d11d6 0xc00388510052) (w 0x9940b340298016 0x524022802f0082 0x2c014838d0016 0x16621f8058809f))) (q (q (w 0x155c19384350829 0x6ec36780970cc6 0x10fc24080590da2 0x19b202cc00b000e) (w 0x166005805903ce 0x16e020826500cd 0x155c357811701e9 0x17e0038995087e)) (q (w 0x14ac02f865711a5 0x36c02d807f0cc6 0x58402080590682 0xa41c68045005e) (w 0x2c0018007009e 0x16e19382b880b3 0x16c5c4855f0075 0x154c2ab82f1017e))))) (q (q (q (q (w 0x21c21f81ab0d8e 0x45a01dc00b0902 0xc9c32b85c30aae 0x1fc04b86630a56) (w 0x10fc240803b132a 0x195a01dc00b000e 0xdfa02dc5530a52 0x198a02fc00b0986)) (q (w 0x121c23e8a4512ee 0x16c02f85c30fae 0x28c06d80eb022e 0x234c281803b0682) (w 0xa41c6801900b2 0x2c003804f087e 0x21401240198006 0x6cc07c80e901ca))) (q (q (w 0x960268007008a 0x31409e81970989 0x2c02680870066 0xc7c1ad80a68053) (w 0x47c07888bb0a06 0xd0c01488c100aa 0x14140c48025110e 0x2c00c800700a2)) (q (w 0xcf40074025909a 0xc005862b004e 0x320c5f38476801f 0xb40af843906b6) (w 0x3c4438055045e 0x18ac00c8815006a 0x28c1cd88c907ce 0x940f188c1000e)))) (q (q (q (w 0x752007c84d0006 0x3c00c835f102a 0xf9c1e04025909a 0x23041cd862b1192) (w 0x1a1c0f18b5f0146 0x9425386fb000e 0xc00c800f06be 0x292007c00b006e)) (q (w 0x62c00b81b100a2 0x5e005800f0032 0x5dc00280bd0019 0x7842694005801e) (w 0xc433180790936 0x3c020804502c2 0x1c00c8071034e 0x1418c815d0016))) (q (q (w 0xd7c55b8ac90a86 0x640288189002e 0x1040524005801e 0x153c0b8400d801e) (w 0x1c7c00c8183100a 0x344248ab714a6 0x641af8ac116be 0x3a002c005002e)) (q (w 0x3600c8051007a 0x196437d804b0e3d 0x11840a140258006 0x1e1c38f867b08c6) (w 0x209448a895f17c2 0x1bec6418ab716be 0x178c3a640278006 0xbdc4af871f09fa)))))))) (q (q (q (q (q (w 0x193420187570f4a 0x57c61f803f0c82 0x9c02a8d7b0a72 0x2adc5428c8302fe) (w 0x3432c8025058a 0xd406684a716be 0x8cc1ac800703c6 0xc00c8017000a)) (q (w 0xd6c37d8014801b 0xe6c42e83e70c56 0x78c42a80070146 0x1400c84a7002e) (w 0xd2006c003001a 0x1c002800d03c6 0x146a58810800b 0x1292003c00b001e))) (q (q (w 0x314c0be801906b6 0x2240038849002e 0x44c002c0050032 0x19ec2a781b4800f) (w 0x2c0218004801b 0x2c004400f910e 0x1402988c0802b 0x232461688ba802f)) (q (w 0x1402980a30033 0x1bec08340258006 0xd6c00183e70c5a 0x5c1f38add002a) (w 0x3c01280030df6 0x5e00c8004802b 0x112c1f382171a91 0x60c40a88c1002e)))) (q (q (q (w 0x345298ac116be 0x28c1af8c53170a 0x18b411b801b0292 0x1400580030df6) (w 0x77200ac00f002a 0x440c88119010e 0x4600a84e109d6 0x40e0813f0125)) (q (w 0x5cc0208045066e 0x6001800502aa 0x400380d50021 0x2c00480158022) (w 0x6c4096852c8013 0x12dc46f40178316 0x15c2a185fd07ce 0x8c30a871f03b2))) (q (q (w 0x57c10b82a50476 0x1c00180050896 0x345c284650ec6 0xd7c5608b5f14a6) (w 0xb146ca8c530306 0xc31686fb002e 0x2600880150012 0x5f43f48c530371)) (q (w 0x11bc09985bf0676 0x159426783f901e2 0x232409d84ef07ce 0x8dc01786fb1182) (w 0x3340f1800f0c5a 0x266c07188a71056 0x130424584c70772 0x2c00280090a2e))))) (q (q (q (q (w 0x3600482330006 0x34004801304d9 0x2c1c64009800a 0x24384400d8012) (w 0x1428883fc8023 0xd6c0e181068027 0xf9c00680030df6 0x4c09188c11192)) (q (w 0x5600280030146 0x10fc02682d50355 0x150c03b4017800a 0x21c077808d09ca) (w 0x3421f84810a36 0x36244644019800a 0x6405188c10026 0x2d7c0e1815b0106))) (q (q (w 0xe4c0be8b850d26 0x1240e3800f058a 0x2400680030e96 0x4400b8014801f) (w 0x2445d802f038e 0x3e01788bb001e 0xa008c00b11d5 0xcac00240138c5a)) (q (w 0x5e0518002802b 0x1200cc00b11e5 0x2c40e401b8262 0x9607d80048047) (w 0x32013c6fb0005 0x2c43840298aa2 0xbe131800c805b 0x32018c4690009)))) (q (q (w 0x32019c0031b12 0x2402440359a5e 0xee0e1800c806f 0x43201ec6930019) (w 0x604001400b8016 0x4a4002403f800a 0x10e28d80048083 0x29e2022c0090ac5)) (q (w 0x17400240098012 0x12e0b280048093 0x12027c1a30009 0x1c06140518326) (w 0xf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12148088872),(1,102),(2,152),(3,31435613377609475125747748),(4,13423386765),(5,499757),(6,84),(7,180),(8,13422362688),(9,860201),(10,12416639157),(11,1638599),(12,14362001472),(13,118759605141654),(14,9445732883617782431840),(15,15570739244),(16,10738679948),(17,524295),(18,12282159251),(19,119),(20,761933),(21,110513066491948),(22,89070240825408),(23,7919648787),(24,1499317),(25,6308945993),(26,794689),(27,8523358268),(28,15235194924),(29,745532),(30,5167874093),(31,1107986125795164307),(32,12282404997),(33,14564270176),(34,121510666272865),(35,11275083840),(36,118209782390880),(37,824258248349737096),(38,1941548),(39,1319008),(40,1319071),(48,129757540286628),(54,900812294115631236),(62,13758931077),(69,12148056227),(70,9445723868168969199712),(107,90170557825068),(142,8523669551),(167,120957017735308),(197,12148056108),(226,1482915),(242,12147908652),(328,1062942981554798636),(329,1062946280089681964),(472,108312768168068),(497,14966546578),(543,17248010336),(641,16577388670),(852,120957017563180),(912,32039854976013205434843140),(1170,1491008),(1206,884801),(1231,12282405028),(1343,14631002263),(1360,414379550068875332),(1455,7181140013),(1720,359040998698670677621924544518),(1738,57177826205703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x12006caa10019 0x4740014005811a 0x138400688de8007 0x29fc022801d09be) (w 0x84219854307c6 0x1b0436182730d52 0xa4c03e82a700a2 0xee41d8829101ae)) (q (w 0x7c03080170012 0x714018804d0056 0x1bcc373803903ca 0x36007818b0616) (w 0x600782370001 0x2d7c0018d710065 0x1c7c008806d0052 0x12c00d85030086))) (q (q (w 0x640168025007e 0x1044cf80490116 0x13c0058925002a 0x40068023008e) (w 0xb140034003801e 0x600088888023 0x4e40308009029d 0x150c1aa85c9000a)) (q (w 0x19bc13b802f05ee 0x2d7c4b687210e3e 0x76c0ef803b007a 0x4c16280071b2a) (w 0x10fc02780270002 0x340058037006a 0x4c00840058006 0xd400281d90002)))) (w 0xc4006800b0006 0x1e 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h14 h26 h27 h28 h29 h33 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,Z1845,(R Z2589 u122 122)⟩,⟨⟨(R Z296 u69 69),(R Z3975 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1097 u150 150),(R u120 Z2054 120),(R u120 Z2783 120)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,(R u121 Z1277 121),(R u60 Z2240 60),(R u57 Z3011 57)⟩,⟨Z765,(R Z1600 u93 93),Z2411,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3912,(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2646⟩,⟨⟨(R u71 Z327 71),(R Z3999 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u120 Z2837 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4115,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1391,(R Z2274 u124 124),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z796,Z1650,(R (R Z2456 u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z364 71),(R Z4022 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,(R (R Z2166 u74 74) u122 122),(R u120 Z2903 120)⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,(R Z1445 u124 124),Z2325,Z3261⟩,⟨(R u1 Z823 1),Z1728,Z2484,Z3639⟩⟩,⟨⟨⟨Z183,Z3954,Z183,Z183⟩,(R u29 Z1028 29),(R u37 (R u7 Z1971 7) 37),(R u101 Z2732 101)⟩,⟨⟨(R Z410 u137 137),(R Z4043 u27 27),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u120 Z1221 120),Z2223,(R u121 Z2935 121)⟩,⟨(R u7 Z719 7),Z1553,Z2373,Z3328⟩,⟨Z877,Z1761,(R u121 Z2532 121),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3897 u14 14),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z910,Z1855,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z305 7),(R Z3982 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,Z2059,(R u120 Z2795 120)⟩,⟨⟨Z535,Z4092,Z535,Z535⟩,(R (R Z1338 u74 74) u122 122),Z2250,(R u121 Z3038 121)⟩,⟨Z777,Z1609,Z2418,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R u101 Z1892 101),Z2651⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2122,Z2850⟩,⟨⟨Z591,Z4119,Z591,Z591⟩,Z1422,(R u37 Z2281 37),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z800,(R Z1655 u94 94),Z2463,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u101 Z1933 101),Z2689⟩,⟨⟨(R u71 Z368 71),(R Z4026 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,Z2170,(R u120 Z2907 120)⟩,⟨⟨Z687,Z4147,Z687,Z687⟩,(R u29 Z1450 29),(R u62 Z2335 62),(R u120 Z3299 120)⟩,⟨(R u65 Z840 65),(R Z1737 u33 33),Z2488,Z3647⟩⟩,⟨⟨⟨Z187,(R Z3961 u14 14),Z187,Z187⟩,Z1050,(R u101 (R u71 Z1997 71) 101),(R u101 Z2745 101)⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,Z1225,Z2227,(R u121 Z2939 121)⟩,⟨(R u71 Z736 71),Z1562,Z2385,Z3382⟩,⟨(R Z889 u26 26),(R Z1787 u33 33),Z2548,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1865,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z314 7),Z3988,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1127 u94 94),(R u57 Z2074 57),Z2817⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,Z1372,Z2256,(R Z3050 u124 124)⟩,⟨(R Z782 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2430,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,Z966,(R u101 Z1899 101),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z341 7),Z4009,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R (R Z2138 u58 58) u170 170),(R u120 Z2890 120)⟩,⟨⟨(R Z595 u74 74),Z4123,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1428,(R u101 Z2307 101),Z3251⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),Z2470,Z3550⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,Z1009,(R u101 Z1937 101),(R u37 Z2703 37)⟩,⟨⟨Z387,(R Z4033 u26 26),Z387,Z387⟩,Z1209,(R Z2195 u171 171),(R u120 Z2911 120)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4157,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R (R (R u29 Z1470 29) u61 61) u157 157),(R u62 Z2346 62),Z3317⟩,⟨(R u65 Z849 65),Z1753,(R u57 Z2499 57),Z3665⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z3967 u14 14),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R Z1073 u69 69) u93 93),Z2022,(R u62 Z2758 62)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,Z1229,Z2232,(R u121 Z2943 121)⟩,⟨(R u71 Z745 71),(R Z1578 u27 27),Z2392,Z3388⟩,⟨Z895,Z1813,(R (R Z2563 u58 58) u178 178),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3905 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z938 u27 27),Z1870,Z2642⟩,⟨⟨(R u71 Z319 71),Z3992,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R Z2830 u56 56)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1384,Z2264,(R u62 Z3178 62)⟩,⟨Z790,Z1639,Z2437,Z3498⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z973,(R u37 Z1906 37),(R u120 Z2674 120)⟩,⟨⟨(R Z360 u136 136),Z4016,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1175 71),(R (R Z2143 u58 58) u170 170),(R u120 Z2896 120)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1437,(R u101 Z2316 101),Z3257⟩,⟨(R u1 Z814 1),Z1712,Z2479,Z3613⟩⟩,⟨⟨⟨Z178,Z3950,Z178,Z178⟩,Z1020,(R u101 Z1941 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),(R Z4039 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1215 120),Z2219,(R u57 Z2926 57)⟩,⟨(R u7 Z710 7),(R u29 Z1502 29),Z2362,Z3322⟩,⟨Z864,Z1757,(R u121 Z2519 121),Z3689⟩⟩,⟨⟨⟨Z290,(R Z3971 u14 14),Z290,Z290⟩,Z1087,Z2048,(R u62 Z2771 62)⟩,⟨⟨(R Z519 u27 27),Z4074,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u121 Z1265 121),Z2236,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z751 71),Z1588,Z2404,Z3415⟩,⟨Z902,(R Z1839 u164 164),Z2577,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,Z1846,Z2590⟩,⟨⟨(R Z298 u69 69),(R Z3979 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1098 u150 150),Z2055,Z2786⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1316,Z2241,(R u57 Z3013 57)⟩,⟨Z768,(R Z1603 u93 93),Z2412,Z3430⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3914,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u101 Z1889 101),Z2647⟩,⟨⟨(R u71 Z328 71),(R Z4000 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u121 Z2109 121),(R u120 Z2839 120)⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,Z1392,(R Z2275 u124 124),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z797,Z1651,(R (R Z2458 u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1913 37),Z2683⟩,⟨⟨(R u71 Z365 71),(R Z4023 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1187,(R (R Z2167 u74 74) u122 122),(R u120 Z2904 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4141,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R Z1446 u124 124),Z2329,Z3262⟩,⟨(R u1 Z827 1),Z1732,Z2485,Z3641⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,(R u29 Z1034 29),(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),(R Z4044 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,Z2224,(R u121 Z2936 121)⟩,⟨(R u7 Z722 7),(R u29 Z1555 29),(R Z2376 u126 126),Z3353⟩,⟨Z880,Z1763,Z2537,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3898 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z911,Z1856,Z2594⟩,⟨⟨(R u7 Z306 7),Z3984,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),Z2064,Z2798⟩,⟨⟨Z538,Z4094,Z538,Z538⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2251,(R u121 Z3039 121)⟩,⟨Z778,Z1614,Z2420,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u101 Z1895 101),(R u60 Z2655 60)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,(R u71 Z1163 71),Z2124,Z2858⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,Z1423,(R u37 Z2285 37),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z801,(R Z1656 u94 94),Z2464,Z3545⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z1002,(R u101 Z1934 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z369 71),(R Z4027 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,(R Z2191 u171 171),(R u120 Z2908 120)⟩,⟨⟨Z693,Z4148,Z693,Z693⟩,(R u29 Z1452 29),Z2340,Z3300⟩,⟨(R u65 Z843 65),Z1749,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨Z189,(R (R Z3962 u14 14) u26 26),Z189,Z189⟩,Z1053,(R u101 (R u71 Z1999 71) 101),(R u101 Z2746 101)⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,(R u120 Z1226 120),(R u60 Z2229 60),(R u121 Z2940 121)⟩,⟨(R u71 Z739 71),Z1563,Z2386,Z3384⟩,⟨Z891,(R Z1788 u33 33),Z2551,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z918,Z1867,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z315 7),Z3989,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1128 u94 94),(R u57 Z2076 57),Z2821⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,Z1373,Z2258,(R u121 Z3142 121)⟩,⟨Z785,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2432,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R u101 Z1901 101),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z342 7),Z4010,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R (R Z2140 u58 58) u170 170),(R u120 Z2891 120)⟩,⟨⟨(R Z596 u74 74),Z4130,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1431,(R u101 Z2310 101),Z3252⟩,⟨Z805,(R u101 (R u65 Z1698 65) 101),Z2475,Z3551⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,Z1017,(R u101 Z1938 101),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),(R Z4035 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,Z2201,(R u57 Z2920 57)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4161,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R (R (R u29 Z1471 29) u61 61) u157 157),(R Z2351 u14 14),Z3318⟩,⟨(R u65 Z853 65),Z1754,(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨Z284,(R Z3968 u14 14),Z284,Z284⟩,(R (R Z1075 u69 69) u93 93),Z2029,Z2760⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,Z1235,(R u60 Z2233 60),(R u121 Z2944 121)⟩,⟨(R u71 Z746 71),Z1584,Z2394,Z3390⟩,⟨Z897,Z1814,(R (R Z2565 u58 58) u178 178),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3906 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z943 u27 27),(R u37 Z1873 37),Z2643⟩,⟨⟨(R u71 Z320 71),Z3993,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R u120 Z2833 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4109,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1388,Z2267,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z791,Z1641,Z2439,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),Z2676⟩,⟨⟨(R u71 Z361 71),(R (R Z4017 u26 26) u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,Z2144,(R u120 Z2898 120)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4134,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1442 u124 124),(R u101 Z2317 101),Z3258⟩,⟨(R u1 Z817 1),Z1724,Z2480,Z3632⟩⟩,⟨⟨⟨Z179,Z3951,Z179,Z179⟩,Z1021,Z1957,(R u37 Z2719 37)⟩,⟨⟨(R u1 Z401 1),(R Z4040 u27 27),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1217 120),Z2220,(R u57 Z2927 57)⟩,⟨(R u7 Z713 7),(R u62 (R u29 Z1504 29) 62),Z2366,Z3323⟩,⟨Z865,Z1758,(R u121 Z2523 121),Z3690⟩⟩,⟨⟨⟨Z291,(R Z3972 u14 14),Z291,Z291⟩,Z1089,(R u120 Z2049 120),(R u62 Z2773 62)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,(R u121 Z1270 121),(R u60 Z2237 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z754,Z1589,Z2406,Z3417⟩,⟨Z903,(R Z1842 u164 164),Z2579,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3895,(R u1 Z10 1),(R u1 Z10 1)⟩,Z908,Z1848,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z303 7),Z3980,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1108,(R u120 Z2056 120),(R u120 Z2791 120)⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,(R (R Z1336 u94 94) u122 122),(R u60 Z2242 60),(R u121 Z3036 121)⟩,⟨Z775,(R Z1605 u93 93),Z2414,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R u101 Z1890 101),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2112,(R u120 Z2841 120)⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,Z1393,Z2276,Z3211⟩,⟨Z798,(R Z1653 u94 94),(R (R Z2460 u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R u37 Z1915 37),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z366 71),(R Z4024 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1193,(R (R Z2168 u74 74) u122 122),(R u120 Z2905 120)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4142,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u29 Z1448 29),Z2330,Z3263⟩,⟨(R u1 Z830 1),(R Z1734 u33 33),Z2486,Z3644⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u29 Z1041 29),(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z431 65),(R Z4045 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u120 Z1223 120),Z2225,(R u121 Z2937 121)⟩,⟨(R u7 Z723 7),(R u29 Z1556 29),Z2382,Z3372⟩,⟨Z883,Z1765,Z2541,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,Z1858,Z2613⟩,⟨⟨(R u7 Z311 7),Z3986,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1124 u94 94),(R u57 Z2067 57),(R Z2804 u126 126)⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2253,(R u121 Z3040 121)⟩,⟨(R Z779 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2424,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3920,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,(R u101 Z1896 101),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z339 7),Z4007,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2126,(R u120 Z2886 120)⟩,⟨⟨(R Z593 u74 74),Z4121,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1425,(R (R Z2299 u61 61) u173 173),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z802,Z1657,Z2465,Z3546⟩⟩,⟨⟨⟨Z155,(R Z3942 u26 26),Z155,Z155⟩,Z1005,(R u101 Z1935 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z4028 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u56 56),(R Z2193 u171 171),(R u120 Z2909 120)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4152,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R (R u29 Z1468 29) u157 157),(R u62 Z2341 62),(R u120 Z3310 120)⟩,⟨(R u65 Z845 65),Z1750,(R u57 Z2493 57),Z3661⟩⟩,⟨⟨⟨Z190,(R (R Z3963 u14 14) u27 27),Z190,Z190⟩,Z1056,(R u101 (R u71 Z2000 71) 101),Z2748⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4068,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u120 Z1227 120),Z2230,(R u121 Z2941 121)⟩,⟨(R u71 Z740 71),(R u29 Z1568 29),Z2388,Z3385⟩,⟨Z892,(R Z1791 u33 33),Z2560,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3903 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z1868,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z316 7),Z3990,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,(R u57 Z2080 57),Z2824⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,Z1375,Z2260,(R u121 Z3143 121)⟩,⟨Z787,Z1637,Z2434,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2663⟩,⟨⟨(R u7 Z343 7),Z4011,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R (R Z2141 u58 58) u170 170),(R u120 Z2892 120)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1432,(R u101 Z2311 101),Z3253⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2477,Z3606⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z1018,(R u101 Z1939 101),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z395 1),(R Z4037 u27 27),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1212 120),Z2217,(R u57 Z2921 57)⟩,⟨(R (R Z704 u74 74) u94 94),(R (R (R u29 Z1472 29) u61 61) u157 157),Z2356,Z3319⟩,⟨(R u65 Z854 65),Z1755,(R u57 Z2506 57),Z3668⟩⟩,⟨⟨⟨Z287,(R Z3969 u14 14),Z287,Z287⟩,Z1076,(R Z2034 u56 56),(R u62 Z2762 62)⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,(R u57 (R u29 Z1253 29) 57),Z2234,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z748 71),Z1585,Z2398,Z3412⟩,⟨Z899,Z1817,(R (R Z2567 u58 58) u178 178),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u37 Z1879 37),Z2644⟩,⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u120 Z2834 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4113,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1389,(R Z2270 u124 124),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z794,Z1642,Z2444,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z993 u148 148),(R u37 Z1908 37),Z2677⟩,⟨⟨(R u71 Z362 71),(R Z4019 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2145,(R u120 Z2899 120)⟩,⟨⟨Z626,Z4135,Z626,Z626⟩,(R Z1443 u124 124),(R u101 Z2320 101),Z3259⟩,⟨(R u1 Z819 1),Z1726,Z2482,Z3633⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,Z1022,Z1958,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z402 1),(R Z4041 u27 27),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1219,Z2221,(R u57 Z2928 57)⟩,⟨(R u7 Z714 7),(R u62 (R u29 Z1509 29) 62),Z2368,Z3324⟩,⟨Z868,Z1759,(R u121 Z2525 121),Z3691⟩⟩,⟨⟨⟨Z293,(R Z3973 u14 14),Z293,Z293⟩,Z1091,(R u120 Z2051 120),(R Z2776 u56 56)⟩,⟨⟨Z523,Z4080,Z523,Z523⟩,(R u121 Z1271 121),Z2238,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z758,Z1597,Z2408,Z3424⟩,⟨Z904,(R Z1843 u164 164),Z2583,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,Z1849,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z304 7),(R Z3981 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1114,(R u120 Z2057 120),(R u120 Z2792 120)⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u60 Z2243 60),(R u121 Z3037 121)⟩,⟨Z776,Z1606,Z2415,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u101 Z1891 101),Z2650⟩,⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2117,Z2843⟩,⟨⟨Z582,Z4118,Z582,Z582⟩,Z1421,(R u37 Z2278 37),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z799,(R Z1654 u94 94),(R (R Z2461 u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u101 Z1932 101),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z367 71),(R Z4025 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1194,(R (R Z2169 u74 74) u122 122),(R u120 Z2906 120)⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,(R u29 Z1449 29),(R u62 Z2332 62),(R u120 Z3298 120)⟩,⟨(R Z833 u145 145),(R Z1735 u33 33),Z2487,Z3645⟩⟩,⟨⟨⟨Z186,(R Z3960 u14 14),Z186,Z186⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R Z436 u74 74),(R Z4049 u27 27),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u120 Z1224 120),(R u60 Z2226 60),(R u121 Z2938 121)⟩,⟨(R u71 Z733 71),(R u29 Z1557 29),Z2383,Z3380⟩,⟨(R Z885 u26 26),Z1773,Z2547,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,Z914,Z1861,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z312 7),Z3987,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1126 u94 94),(R u57 Z2070 57),Z2806⟩,⟨⟨Z544,Z4103,Z544,Z544⟩,Z1369,Z2254,(R u121 Z3041 121)⟩,⟨(R Z780 u14 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2427,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3921,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R u101 Z1898 101),Z2657⟩,⟨⟨(R u7 Z340 7),Z4008,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2135,(R u120 Z2888 120)⟩,⟨⟨(R Z594 u74 74),Z4122,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1426,(R u101 Z2304 101),Z3239⟩,⟨Z803,(R Z1658 u94 94),Z2468,Z3548⟩⟩,⟨⟨⟨Z158,(R Z3943 u27 27),Z158,Z158⟩,Z1008,(R u101 Z1936 101),Z2700⟩,⟨⟨Z386,(R Z4029 u26 26),Z386,Z386⟩,(R Z1206 u56 56),(R Z2194 u171 171),(R u120 Z2910 120)⟩,⟨⟨(R Z700 u74 74),Z4153,(R Z700 u74 74),(R Z700 u74 74)⟩,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u62 Z2343 62),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u65 Z847 65),Z1752,(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3965 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1070 u69 69) u93 93),Z2011,Z2753⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4069,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R u120 Z1228 120),(R u60 Z2231 60),(R u121 Z2942 121)⟩,⟨(R u71 Z742 71),(R u29 Z1569 29),Z2389,Z3386⟩,⟨Z894,Z1799,(R (R Z2562 u58 58) u178 178),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3904 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1869,Z2641⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3991,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),(R Z2086 u33 33),(R Z2829 u56 56)⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1379,Z2262,(R (R Z3155 u93 93) u126 126)⟩,⟨Z788,Z1638,Z2435,Z3496⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3925,(R Z87 u74 74),(R Z87 u74 74)⟩,Z970,Z1905,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z344 7),Z4012,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R (R Z2142 u58 58) u170 170),(R u120 Z2895 120)⟩,⟨⟨(R Z598 u74 74),Z4132,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1434,(R u101 Z2313 101),Z3256⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2478,Z3611⟩⟩,⟨⟨⟨Z163,Z3949,Z163,Z163⟩,Z1019,(R u101 Z1940 101),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z396 1),(R Z4038 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1213,Z2218,(R u57 Z2922 57)⟩,⟨(R u7 Z707 7),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2359,Z3321⟩,⟨Z859,Z1756,(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨Z288,(R Z3970 u14 14),Z288,Z288⟩,Z1083,(R Z2035 u56 56),(R u62 Z2770 62)⟩,⟨⟨(R Z514 u27 27),Z4073,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u57 (R u29 Z1254 29) 57),(R u60 Z2235 60),Z2999⟩,⟨(R u71 Z749 71),Z1586,Z2401,Z3413⟩,⟨Z901,Z1818,Z2573,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z947,(R u37 Z1880 37),Z2645⟩,⟨⟨(R u71 Z322 71),Z3998,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u121 Z2102 121),(R u120 Z2836 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4114,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1390,(R Z2273 u124 124),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z795,Z1649,Z2450,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1910 37),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z363 71),(R Z4021 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1183,(R Z2164 u122 122),(R u120 Z2900 120)⟩,⟨⟨Z629,Z4139,Z629,Z629⟩,(R Z1444 u124 124),(R u101 Z2322 101),Z3260⟩,⟨(R u1 Z821 1),Z1727,Z2483,Z3635⟩⟩,⟨⟨⟨Z182,Z3953,Z182,Z182⟩,(R u29 Z1025 29),(R u37 (R u7 Z1962 7) 37),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z405 1),(R Z4042 u27 27),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1220,Z2222,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u7 Z716 7),(R u62 Z1515 62),Z2370,Z3327⟩,⟨Z876,Z1760,(R u121 Z2529 121),Z3692⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3974 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1094,(R u120 Z2053 120),(R u120 Z2780 120)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R u121 Z1276 121),(R u60 Z2239 60),(R u57 Z3010 57)⟩,⟨Z764,Z1598,Z2409,Z3425⟩,⟨Z905,(R Z1844 u164 164),(R Z2588 u122 122),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
