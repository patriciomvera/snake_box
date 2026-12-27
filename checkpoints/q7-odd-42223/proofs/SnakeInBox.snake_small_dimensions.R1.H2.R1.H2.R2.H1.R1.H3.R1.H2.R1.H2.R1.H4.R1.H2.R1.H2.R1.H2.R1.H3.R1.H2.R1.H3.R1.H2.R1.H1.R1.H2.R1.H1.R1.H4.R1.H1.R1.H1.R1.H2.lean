import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087801408) (lf 286725) (lf 286725)) (lf 125905692565667) (lf 40136939708425) (lf 17248936173)) (node (lf 1302663) (lf 102815948431523) (lf 14027399313) (lf 3187075)) (node (lf 118209782161559) (lf 11879686289) (lf 1810525) (lf 3342667)) (node (lf 4228112411) (lf 12550750362) (lf 130857454854342) (lf 14362574934))) (node (node (node (lf 2483200005) (lf 13893173320) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 7969930299079227113608) (lf 1007699)) (node (lf 14027202705) (lf 95119232770189) (lf 52232641470487) (lf 3211535)) (node (lf 396334361072533512) (lf 3557179412) (lf 8523604055) (lf 3211631)) (node (lf 4362346527) (lf 69823216672799) (lf 15638257893) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 15435874388) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 5436448837) (lf 7986667575)) (node (lf 46730922074131) (lf 7449468971) (lf 48934106603593) (lf 3178785)) (node (lf 1270064574955216914) (lf 531458844581478422) (lf 51683221241888) (lf 13422878792)) (node (lf 2885984291) (lf 1153027619828400288) (lf 8255299691) (lf 102266661453876))) (node (node (lf 110512261243017) (lf 128104447402149) (lf 8707854109071898083468) (lf 69827243663423)) (node (lf 702645114753925252) (lf 26941055115281) (lf 119311441666201) (lf 3211583)) (node (lf 121506572230797) (lf 106115288604825) (lf 486445941139456068) (lf 109961363914776)) (node (lf 29140078370853) (lf 125907571875973) (lf 130307900350637) (lf 13893025846)))) (node (node (node (node (lf 1335429) (lf 12885590080) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 3837319128084159971396) (lf 15638077617)) (node (lf 1187857) (lf 129205167055019) (lf 5704933395) (lf 3260675)) (node (lf 118209782210711) (lf 12953460881) (lf 6241820749) (lf 3293521)) (node (lf 6375858207) (lf 69823350956091) (lf 1071984270166769830) (lf 94569274638376))) (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 8560262142083443753096) (lf 679987)) (node (lf 1812111379) (lf 792728653582860428) (lf 4353854988144777773078) (lf 3326223)) (node (lf 119307817394327) (lf 12416622757) (lf 140202699612375) (lf 3342703)) (node (lf 4362346513) (lf 1581121) (lf 15638257833) (lf 102266124582956))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 7315497029) (lf 1007675)) (node (lf 46732801155093) (lf 11879702699) (lf 729175) (lf 3211559)) (node (lf 102814874558611) (lf 101167352037526) (lf 6913040483) (lf 14362402902)) (node (lf 3615787041520735256611) (lf 46734412161093) (lf 16040943787) (lf 12080242740))) (node (node (lf 95118293082253) (lf 8560081976655523119240) (lf 778319) (lf 572024230804963390)) (node (lf 30238650343447) (lf 11215908654132681342992) (lf 1794139) (lf 3178821)) (node (lf 121506572181645) (lf 864792845495894168) (lf 486445941139210276) (lf 125354526933016)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 130307497500845) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 3837319128084159954952) (lf 1153052362329948336)) (node (lf 3288604689) (lf 1417261) (lf 51132995624981) (lf 3350935)) (node (lf 1253401) (lf 3557187603) (lf 14832845004) (lf 3342675)) (node (lf 14966595743) (lf 69823350956079) (lf 57731273498665) (lf 105564391079976))) (node (node (node (lf 13221666949) (lf 14362992726) (lf 13221666949) (lf 13221666949)) (lf 10847144912193109426215) (lf 1679555) (lf 974951)) (node (lf 3422740499) (lf 1062944631225090188) (lf 122609976533143) (lf 3211543)) (node (lf 119309428072601) (lf 34638307680295) (lf 1144036915530088654) (lf 10201653272)) (node (lf 106113677910169) (lf 4362469408) (lf 128108474212521) (lf 11543371820))) (node (node (lf 84122371432581) (lf 57727649128485) (lf 14832771277) (lf 8255266875)) (node (lf 10182981059645083369476) (lf 16040452267) (lf 729173) (lf 3162411)) (node (lf 120409073868947) (lf 101717107974313) (lf 6913024035) (lf 10470227992)) (node (lf 93469629776035) (lf 55530236715013) (lf 59930565189677) (lf 125356405981236))) (node (node (lf 112711552966797) (lf 1400875) (lf 1827023) (lf 17181958382)) (node (lf 10256632915856673923090) (lf 106114751783081) (lf 6241869851) (lf 3227975)) (node (lf 990878240020267148) (lf 549473243359494170) (lf 61029942616135) (lf 11544002604)) (node (lf 55528894275589) (lf 1468229558850879559) (lf 13503516619794991923246) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 8412526037914533249156) (lf 128106595147913) (lf 974947)) (node (lf 10805715085) (lf 216197523944275980) (lf 414379549934632980) (lf 3326217)) (node (lf 18143619751945) (lf 3959840803) (lf 1826911) (lf 3318163)) (node (lf 999887088878043286) (lf 69823216705591) (lf 7047258185) (lf 13892911144))) (node (node (node (lf 1237127) (lf 17046683727) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 1794243) (lf 8523800663)) (node (lf 10403111059) (lf 3288719399) (lf 118761685827734) (lf 3195163)) (node (lf 7969822186296669536392) (lf 279253416822489110) (lf 6376104017) (lf 12080701492)) (node (lf 106113677861009) (lf 140750441873584) (lf 7449976939) (lf 125355869110316))) (node (node (lf 110512261111941) (lf 468400752277372936) (lf 13758931085) (lf 999516)) (node (lf 86321931657349) (lf 26941189365801) (lf 5973385241) (lf 3211569)) (node (lf 88521223397517) (lf 101717107875993) (lf 59930162520133) (lf 100065759117336)) (node (lf 55528088969251) (lf 11953940561512800755716) (lf 7315497005) (lf 105565330604086))) (node (node (lf 1216014783430770704) (lf 10994736874783114616866) (lf 5436448785) (lf 17114710238)) (node (lf 100615582834835) (lf 97318390276241) (lf 14967087323) (lf 3195211)) (node (lf 2214846487) (lf 1532074) (lf 4353927054535982596134) (lf 12886179904)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 17114718439) (lf 117660227125306))))) (node (node (node (node (node (lf 141839281831940) (lf 109964048269376) (lf 141839281831940) (lf 141839281831940)) (lf 125906229436579) (lf 57729796874309) (lf 17248936169)) (node (lf 1433735) (lf 129204227498147) (lf 941365585509941392) (lf 3195139)) (node (lf 100615985488019) (lf 106114751733905) (lf 6241869909) (lf 3178833)) (node (lf 6375596059) (lf 35738356244535) (lf 130857454854310) (lf 15302099044))) (node (node (node (lf 4630683653) (lf 13422461000) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 8560226109437932765320) (lf 1007667)) (node (lf 7674638256168252833928) (lf 130303739125925) (lf 47834326425623) (lf 3244303)) (node (lf 101715094462613) (lf 29140413874196) (lf 6376054815) (lf 3244399)) (node (lf 35736342700049) (lf 96111964126363120197550110) (lf 128108608659657) (lf 139649252048936))) (node (node (node (lf 40134925950981) (lf 17046683732) (lf 40134925950981) (lf 40134925950981)) (lf 127005875364007) (lf 6241787981) (lf 1040507)) (node (lf 46732801122323) (lf 4228243495) (lf 5973401685) (lf 3244321)) (node (lf 87421711769747) (lf 101167352037526) (lf 51683221176352) (lf 1105999)) (node (lf 6644080675) (lf 1614019) (lf 7449960491) (lf 105565196386356))) (node (node (lf 7379382255801213173892) (lf 97318121808009) (lf 1695823) (lf 69826438225983)) (node (lf 810731505810817156) (lf 35737416605713) (lf 14564376776) (lf 3244351)) (node (lf 88521223348365) (lf 864792845495992488) (lf 486445941139456036) (lf 13892780056)) (node (lf 24741763391493) (lf 125907840311429) (lf 15906676941) (lf 12214501430)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 3837283095438648967176) (lf 1153052362330144976)) (node (lf 2214731785) (lf 129205167022243) (lf 6107619411) (lf 3285391)) (node (lf 6715326495144419672198) (lf 3691421747) (lf 761941) (lf 3342673)) (node (lf 3468267126628559306774) (lf 35738356211759) (lf 1908841) (lf 98967321215016))) (node (node (node (lf 10000375941) (lf 139651399532616) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 876635) (lf 549504032302579762)) (node (lf 3422724115) (lf 1062946280693907620) (lf 4353827965996922093590) (lf 3178773)) (node (lf 101715094462601) (lf 12416622741) (lf 122610245099679) (lf 3252619)) (node (lf 10625612834976808763408) (lf 35738356162593) (lf 128108608430249) (lf 105564659515436))) (node (node (node (lf 9740061028098951421956) (lf 139653278580836) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1384489) (lf 7315628109) (lf 8523833451)) (node (lf 46732801122309) (lf 11879702695) (lf 5973401625) (lf 3227943)) (node (lf 120409073885339) (lf 101167352037526) (lf 7181475939) (lf 15301927012)) (node (lf 11208532131) (lf 55530505183301) (lf 130857723322538) (lf 13893009460))) (node (node (lf 112711552868493) (lf 8560118005452542083208) (lf 909391) (lf 572024230268092478)) (node (lf 47832447000599) (lf 97318524526761) (lf 6376104027) (lf 3227973)) (node (lf 720662262378037388) (lf 864792845361676440) (lf 15638241445) (lf 126454038577176)) (node (lf 55528088969221) (lf 1630279) (lf 1957999) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 110514274869385) (lf 1153052362061512880)) (node (lf 5436088337) (lf 59926672416811) (lf 46734814781461) (lf 3178761)) (node (lf 18143619768341) (lf 3959873587) (lf 14832844956) (lf 3211615)) (node (lf 10671579287) (lf 69823350956063) (lf 7047274569) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 15302516836) (lf 13221798021) (lf 13221798021)) (lf 96218610196643) (lf 1794253) (lf 974935)) (node (lf 5570224147) (lf 1062946280693858444) (lf 122060287959238) (lf 3227927)) (node (lf 6789122479188201341064) (lf 34638307680279) (lf 1004422578034032798) (lf 1278087)) (node (lf 88521223381137) (lf 106115288670369) (lf 15638012073) (lf 13892943916))) (node (node (lf 92918464454789) (lf 216195324652584968) (lf 15906513101) (lf 8255283293)) (node (lf 86321931657363) (lf 16040452263) (lf 5973385241) (lf 3195179)) (node (lf 981871590655615122) (lf 101717107974297) (lf 7181459491) (lf 92369177608216)) (node (lf 1351717) (lf 55531042086981) (lf 7315742765) (lf 126455917625396))) (node (node (lf 918820095555379332) (lf 32438747504683) (lf 1958095) (lf 17181958366)) (node (lf 10256777031044749778962) (lf 11879702697) (lf 6376087635) (lf 3293511)) (node (lf 990879889489035404) (lf 549471593488007194) (lf 61029808365639) (lf 12080873524)) (node (lf 88253503491431971867082756) (lf 1468229559387799623) (lf 13503584176538449985582) (lf 12482895930)))) (node (node (node (node (lf 872488965) (lf 15302418532) (lf 872488965) (lf 872488965)) (lf 8412526040113556504708) (lf 119310502109321) (lf 974931)) (node (lf 10805715081) (lf 486415151055323172) (lf 396363501956268052) (lf 3195149)) (node (lf 396334361072549908) (lf 3959840787) (lf 6376087639) (lf 3309923)) (node (lf 1318945) (lf 69823216705583) (lf 7047258153) (lf 11274977320))) (node (node (node (lf 1368199) (lf 17047347326) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1925339) (lf 8523800631)) (node (lf 84672462880915) (lf 4228259887) (lf 122060220711062) (lf 3244315)) (node (lf 7969822190145161576584) (lf 531458844581576742) (lf 6376103969) (lf 12214919222)) (node (lf 864779649745649808) (lf 140750441873568) (lf 7315742819) (lf 126455380754476))) (node (node (lf 92919001391241) (lf 468400752277356552) (lf 15906611405) (lf 8188166236)) (node (lf 99516339658901) (lf 35737416622125) (lf 729161) (lf 3260721)) (node (lf 121506840682651) (lf 106115288703145) (lf 59930162520101) (lf 102264782405656)) (node (lf 29140078338083) (lf 11953940565911115702276) (lf 13429720636300764741676) (lf 13087719478))) (node (node (lf 1187975) (lf 10994736881380318609451) (lf 5436416017) (lf 17249067201)) (node (lf 118207768879251) (lf 11879686313) (lf 14832853147) (lf 3244363)) (node (lf 4228128799) (lf 1532058) (lf 4353900032388126785574) (lf 1597596)) (node (lf 99517145063587) (lf 8486466157489704943750) (lf 16040911023) (lf 125356808634426))))) (node (node (node (node (node (lf 1106053) (lf 12885549120) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 44535120437257) (lf 16040730801)) (node (lf 1433759) (lf 129205167038635) (lf 5839167571) (lf 3227907)) (node (lf 118208171532435) (lf 12953460905) (lf 761947) (lf 3211601)) (node (lf 4228112407) (lf 35738356244527) (lf 1071984270166769830) (lf 15436316774))) (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 8560262138234951729288) (lf 811091)) (node (lf 1204243) (lf 130303739125901) (lf 52232641372183) (lf 3260687)) (node (lf 119307280507029) (lf 3557064724) (lf 8523603999) (lf 3285391)) (node (lf 2214797329) (lf 96114251527134608856825886) (lf 128108608659625) (lf 98967589650476))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 7315529805) (lf 1007723)) (node (lf 29138736029701) (lf 7449468967) (lf 48934106603545) (lf 3178789)) (node (lf 102815008792731) (lf 12349530278) (lf 51682952740896) (lf 1695879)) (node (lf 3422871587) (lf 1630403) (lf 7181459499) (lf 13087703092))) (node (node (lf 1207006482650996740) (lf 6789194545579406164104) (lf 663631) (lf 572024230805094494)) (node (lf 1237015) (lf 35737416572945) (lf 14564376728) (lf 3277119)) (node (lf 121506840682645) (lf 864792845495992472) (lf 468429893160960036) (lf 10201235480)) (node (lf 55528357437477) (lf 1026932878649893058) (lf 15906676909) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 3837319124235667931144) (lf 1153052362330144944)) (node (lf 3288473609) (lf 1053937981860438178) (lf 5839151123) (lf 3293443)) (node (lf 7895918115861830975622) (lf 3959857203) (lf 761933) (lf 3227987)) (node (lf 10805829787) (lf 35738356211743) (lf 7047274597) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 688207) (lf 13221601413) (lf 13221601413)) (lf 10846928735012546469922) (lf 1486246157188972620) (lf 1876149)) (node (lf 5570207763) (lf 8707655931444491223180) (lf 4353854988144777674774) (lf 3277077)) (node (lf 101715094446217) (lf 101167217803412) (lf 140202699612319) (lf 3187075)) (node (lf 88521357631641) (lf 4362584112) (lf 15638241481) (lf 13087637548))) (node (node (node (lf 9740205143287027277828) (lf 139653412798566) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 57727112241189) (lf 7315496973) (lf 8523833435)) (node (lf 10182836929063844724740) (lf 16040468655) (lf 5973401673) (lf 3309863)) (node (lf 102815008776339) (lf 12282282134) (lf 6778806307) (lf 15436144742)) (node (lf 11476967587) (lf 55531042054213) (lf 1941613) (lf 12080283700))) (node (node (lf 95118293049477) (lf 8560118009301034123400) (lf 1712335) (lf 572022031244836926)) (node (lf 47832446984211) (lf 106114751783085) (lf 6241869907) (lf 3342661)) (node (lf 990879889489084564) (lf 1531963) (lf 1062977070777794724) (lf 139648178307096)) (node (lf 29140078338053) (lf 56630687899719) (lf 69826438324327) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 1695939) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 128107668906183) (lf 1153051262549885104)) (node (lf 5436219409) (lf 59926403964965) (lf 51132995510293) (lf 3211529)) (node (lf 13745439023113) (lf 3691405347) (lf 121510666272924) (lf 3244383)) (node (lf 14966579355) (lf 34638576148527) (lf 7047274537) (lf 109962437656616))) (node (node (node (lf 7231862348606289805445) (lf 15435874383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 1925325) (lf 974903)) (node (lf 10134659219) (lf 1433647) (lf 999917878962077846) (lf 3277079)) (node (lf 7969714099905612644488) (lf 30239992635415) (lf 1144036915530023070) (lf 11275395112)) (node (lf 106113677893785) (lf 141300197695665) (lf 1049465172316979368) (lf 11543412780))) (node (node (lf 92919001325701) (lf 468400752277372964) (lf 14832738501) (lf 8188166236)) (node (lf 99516071190675) (lf 1071953480082866342) (lf 5973385289) (lf 3309867)) (node (lf 981886983952621714) (lf 106115288719529) (lf 13060772241828668530722) (lf 94568200896536)) (node (lf 24741763391523) (lf 55531042021381) (lf 7315693645) (lf 139650057355316))) (node (node (lf 918828891648401540) (lf 32438613270563) (lf 1712209) (lf 140754603065566)) (node (lf 10256777044239291965458) (lf 12953460911) (lf 8255168603) (lf 3342663)) (node (lf 1302559) (lf 4501284809600976371738) (lf 61029808136231) (lf 12215091254)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 16040943847) (lf 13893058618)))) (node (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 128107668906121) (lf 974899)) (node (lf 11879456905) (lf 97318390292645) (lf 414379549934518292) (lf 3326221)) (node (lf 396330512580509704) (lf 1482805) (lf 8523604059) (lf 3178861)) (node (lf 35736342749209) (lf 69823216705567) (lf 57731139051561) (lf 117659019165736))) (node (node (node (lf 1630343) (lf 14362001492) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 1053962173398220994) (lf 7986798679)) (node (lf 1220629) (lf 7449485359) (lf 1777753) (lf 3277083)) (node (lf 7969822190145161560200) (lf 531458844581576726) (lf 6241787937) (lf 12483354682)) (node (lf 1335331) (lf 140750441808032) (lf 7315742763) (lf 139649520484396))) (node (node (lf 110511187435657) (lf 97318121824421) (lf 14832738445) (lf 884828)) (node (lf 99516071190661) (lf 35737416622121) (lf 729113) (lf 3309873)) (node (lf 86322065875085) (lf 106115288703129) (lf 59930430971973) (lf 105563317338136)) (node (lf 55528357404707) (lf 125907840344261) (lf 15906726117) (lf 109963377180726))) (node (node (lf 1302673) (lf 96218878664867) (lf 12396576851988690042896) (lf 17249059008)) (node (lf 100615985504407) (lf 106114751766673) (lf 14967070875) (lf 3260747)) (node (lf 6375612447) (lf 12550750362) (lf 4353927054535982366758) (lf 13423050824)) (node (lf 125905424130211) (lf 1646665) (lf 17114718383) (lf 126456320278586))))) (node (node (node (node (node (lf 1204357) (lf 13893107776) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 57729259970569) (lf 17248919785)) (node (lf 927837191354318982) (lf 102816082649251) (lf 6107603027) (lf 3252619)) (node (lf 118209782145171) (lf 11879653521) (lf 6241869909) (lf 3244369)) (node (lf 6375596055) (lf 35738356244511) (lf 127558852591782) (lf 17046929534))) (node (node (node (lf 10000343173) (lf 125357748158536) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 8560262142083443769480) (lf 811059)) (node (lf 1543675923) (lf 97318390243469) (lf 4353854988144777773126) (lf 3293455)) (node (lf 88520954929289) (lf 101716973625493) (lf 105785658223678075989245982) (lf 3309935)) (node (lf 4362346521) (lf 96114251522628260181950494) (lf 15638257865) (lf 100067101294636))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 6241755205) (lf 1007707)) (node (lf 46730922074117) (lf 7449600047) (lf 5973401673) (lf 3227941)) (node (lf 120407194837147) (lf 12349530262) (lf 50583441113120) (lf 1106004)) (node (lf 3422904355) (lf 1613893) (lf 15906726059) (lf 109963242962996))) (node (node (lf 95117487743109) (lf 8560118009301034123428) (lf 647239) (lf 572024230805094462)) (node (lf 30238247673875) (lf 11215841098488869093392) (lf 14564262040) (lf 3350935)) (node (lf 121506840682637) (lf 833265998702641304) (lf 486444291670442020) (lf 117657945423896)) (node (lf 29139809902597) (lf 918844288368394372) (lf 15906480301) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 3837319128084159971336) (lf 1071986469257216176)) (node (lf 5435957257) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 3326211)) (node (lf 7896026205551422750854) (lf 3557187619) (lf 6241820749) (lf 3277139)) (node (lf 10805829783) (lf 69823350956087) (lf 57731273498697) (lf 102265856147496))) (node (node (node (lf 11074183301) (lf 1695828) (lf 11074183301) (lf 11074183301)) (lf 10847144907794660253730) (lf 1695949) (lf 1040503)) (node (lf 1812127763) (lf 1062946280693907596) (lf 122610110881943) (lf 3326229)) (node (lf 119309428007061) (lf 1499191) (lf 140202699579551) (lf 3219847)) (node (lf 106113677910173) (lf 4362584096) (lf 15638241449) (lf 109962706092076))) (node (node (lf 9740205152083120300036) (lf 26940786647049) (lf 14027432133) (lf 8523833403)) (node (lf 10182981044251920580612) (lf 11745452199) (lf 5973385289) (lf 3326247)) (node (lf 120409073901723) (lf 106115288719541) (lf 7181492323) (lf 17046757502)) (node (lf 11476983971) (lf 46734143692805) (lf 7315742821) (lf 117659824472116))) (node (node (lf 112710479093893) (lf 8560118009301034107016) (lf 1695943) (lf 140754603065566)) (node (lf 47832447049751) (lf 11879702701) (lf 8255152219) (lf 3211591)) (node (lf 990879889489084556) (lf 549473243359494186) (lf 1892455) (lf 11275567144)) (node (lf 55528894341157) (lf 1468220762757857351) (lf 69826438291503) (lf 13087752250)))) (node (node (node (node (lf 873787397950718084) (lf 1597524) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 119310502125705) (lf 1007735)) (node (lf 9731940489) (lf 59926672416805) (lf 414379549934633028) (lf 3227913)) (node (lf 18143619768329) (lf 3691405331) (lf 14832730268) (lf 3277151)) (node (lf 14966579351) (lf 34638576148511) (lf 57731273269289) (lf 11274936360))) (node (node (node (lf 1122439) (lf 15436734566) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 1794255) (lf 8523800679)) (node (lf 10403094675) (lf 3288719403) (lf 122060287959190) (lf 3326231)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 1144036915261587614) (lf 11543830572)) (node (lf 106113677893777) (lf 106115221553312) (lf 1925227) (lf 117659287601196))) (node (node (lf 110511187370117) (lf 468396903785332744) (lf 15906480325) (lf 999532)) (node (lf 99516339626131) (lf 1450033) (lf 48933972287513) (lf 3178801)) (node (lf 88521223397525) (lf 106115288719513) (lf 1876069) (lf 98966247473176)) (node (lf 29139809902627) (lf 11953868503918762827780) (lf 7315693613) (lf 102266795671606))) (node (node (lf 253969) (lf 32438747488291) (lf 5436448841) (lf 140754603065566)) (node (lf 87421443301523) (lf 106114751766697) (lf 6376087579) (lf 3162443)) (node (lf 2214846491) (lf 12550750362) (lf 4353927054535982596166) (lf 12483526714)) (node (lf 88255274414894044026257412) (lf 7896134315035445444742) (lf 17114718443) (lf 12482936890)))) (node (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (lf 25841275035683) (lf 8560262142083443769540) (lf 1007715)) (node (lf 11879587985) (lf 97318390292621) (lf 1761367) (lf 3162383)) (node (lf 396334361072549896) (lf 3557179428) (lf 6376087583) (lf 3244397)) (node (lf 2214846489) (lf 69823216672815) (lf 7047028777) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 15301640276) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 1679437) (lf 7986798647)) (node (lf 29138736029715) (lf 4228243499) (lf 5973401685) (lf 3326235)) (node (lf 1269787) (lf 531454995955236886) (lf 51683221241936) (lf 12886007872)) (node (lf 2617548835) (lf 1153027619828400288) (lf 7449960547) (lf 100067638165556))) (node (node (lf 110512261177481) (lf 92919941079177) (lf 15906480269) (lf 2089087)) (node (lf 99516339626117) (lf 35737416605737) (lf 5973286937) (lf 3326257)) (node (lf 121506572230805) (lf 101716973658265) (lf 59930162274341) (lf 13087473688)) (node (lf 55528894275619) (lf 112713432342661) (lf 15906726061) (lf 12214460470))) (node (node (lf 1433745) (lf 102816082665643) (lf 14027432137) (lf 3162371)) (node (lf 118208171548823) (lf 12953460909) (lf 122060556427418) (lf 3293515)) (node (lf 2080595991) (lf 12550750362) (lf 4353927053985891008550) (lf 1278036)) (node (lf 99517413499043) (lf 44535120453701) (lf 140203773485287) (lf 139650460008506))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf2427c4c91079 0xcea428c4a90c52 0x214e11485790c4e 0x21562d4823d04d9) (w 0x1b5a42bc5fd0ce1 0x1e4173869f0e5a 0x216e324865690b3 0x1a3a42ec3610781)) (q (w 0x1bea42fc0030d22 0xc21686850e56 0x218e185832090c3 0x1a12432c30d063d) (w 0x219e00186878d0e 0x1e4341872f0d41 0x7942b148698006 0x21b61ad83b890d7))) (q (q (w 0xeba437c0690565 0x7341474871834e 0xc82439c2b3055e 0x7a418f4875861a) (w 0xc1c02d826c90ef 0x214e31f885290f3 0xef243dc2290675 0x73c124487d85fe)) (q (w 0x220607b80ba90ff 0x28a441c1ef063d 0x78418f488580d2 0x1e434886a8910f) (w 0x1972444c6f50d53 0xcfa445c5cd0a02 0x223631f85790c4e 0x20a2447c14506f5)))) (q (q (q (w 0x74c13748918b2a 0x8a42bc4893863e 0x225e2908540912b 0x10b4350872f0df1) (w 0xe64334489980f2 0xd741af87909137 0x227e2d687d0913b 0x22863f7873d002d)) (q (w 0x228e3a3882f010d 0x99240bc817002d 0x1b4a452c36105ee 0x16c413446d38e5e) (w 0xc143d548a78412 0x1cbc35c48a985f6 0x109422783e88d73 0x72c10d48ab884e))) (q (q (w 0x21a456c26f04da 0x8e413648af85e2 0x8d41a148b185e2 0x22d611c83429167) (w 0x109245bc30b0645 0x159245cc3c3078a 0x9ba45dc5490b1a 0x188432c48bd840a)) (q (w 0x23063248658917f 0x230e32185d70cad 0x9aa462c3f50971 0xbec13748c7847a) (w 0x7f413548c9840a 0x2336179826c9197 0x21a467c2810555 0x72c13748d18472))))) (q (q (q (q (w 0x175c32e48d384da 0x235e13f837891ab 0x19a246cc18d06f5 0x1a4438048db8a42) (w 0xa041bf4691885a 0x237e285849c91bb 0xdf2470c145010d 0xc141db48e3851a)) (q (w 0x239e18283c091cb 0x5ba474c5b304d9 0x1be421648eb854a 0x23be0a480ba91db) (w 0x12ea478c27f010d 0x9fc47048f387ea 0x23de447808691eb 0x188c32c48f991ae))) (q (q (w 0x18ec1cc833c91f7 0xb4c166826c91fb 0x17f4179861291ff 0x240e03488f89203) (w 0x241630e86230cd1 0x19aa483c64f06dd 0x126a335c66d0c2e 0x135c336c3210c52)) (q (w 0x23c20449098192 0x1214254490b881a 0x65427e8534921b 0x16e42df8560921f) (w 0x11b4239860e9223 0x245632186569227 0x158a48bc72f0d05 0x40446249198a92)))) (q (q (q (w 0x1a0437b842c9237 0x1bdc39686e88d03 0x125c21680cb07b2 0x188432386450932) (w 0xb34043491d8caa 0xbd404342cd813e 0x8f42c1491f8612 0x248e17980869243)) (q (w 0x8061088201002d 0x33c33f872d0d55 0x1c9437240cf8006 0x1e41d386ab8d4a) (w 0x6e4181885c924b 0x14142e9842c924f 0x24a632c86570896 0x24ae22d85c70879))) (q (q (w 0x95a496c0c90649 0x952497c2290b2e 0x195a498c5910452 0x99a499c5630c3e) (w 0x18fc43d49358b4a 0xfd42d1858690f7 0x24e60808348926f 0x158a49dc30d110d)) (q (w 0x24fe32d893d8c3e 0x250602484df0239 0x250e16781cf051d 0x251611283950675) (w 0x1bf24a3c0710565 0x96a345c42d0d16 0x8d41a246fd83c6 0x252e2d986149293)))))) (q (q (q (q (q (w 0x21924a6c12704c9 0xd641a3494f83a6 0x21324a9c10112a3 0x12409049558c62) (w 0xd1a4acc4d712af 0xf3424e495b8202 0x189424d495d899e 0x14ec08d495f8aca)) (q (w 0x258e08084b892c3 0x125a4b2c5490ac1 0x1bec2164967890a 0x25ae31a87ea92d3) (w 0x25b6189838310f5 0x12624b7c2df04b5 0x8f41a24971890a 0x25d623f861492e7))) (q (q (w 0xec24bbc1e910c9 0x25dc3ff497985be 0x25f62a4857692f7 0x21a350c6a100f1) (w 0x15ea4bfc2fd05da 0x5141bb498187da 0x3ac320833c9307 0x261e28c84ba930b)) (q (w 0xc8c4c4c6290931 0x25961e689649317 0x21a24c6c21d0691 0xc7a4c7c0e901ce) (w 0x188424c49918616 0x26561fa85809327 0x21824cbc50b0931 0x196a4ccc54f0aa2)))) (q (q (q (w 0x34c00b499b8c46 0x324090499d81b2 0x12dc20b84ba933f 0x268623d840e882f) (w 0xd324d1c30b067d 0x173432e49a5843a 0x26a6316884a934f 0xcb24d5c7010859)) (q (w 0xd5445a49ad86b6 0x26c622e8510935f 0x1a5a4d9c5f90b01 0x18413646978e56) (w 0x1bae39586ea936b 0x26de396867f0005 0x26e632386450859 0x240c4ddc1b302e5))) (q (q (w 0x1a44dd49bd91f2 0x26fe32186689377 0x2706245851b094d 0x160a4e1c8fb0641) (w 0x5b24e2c23b0bf6 0x22dc00b80bd0292 0x271e0e981f9040e 0x27260fc82810551)) (q (w 0x12da4e5c5c90519 0x273e07289cd8a32 0x3244c4c9890641 0x274e28089d189b2) (w 0x19624eac73d010d 0x187419049d78c86 0x145c219851293b3 0x145e33d83ba8a27))))) (q (q (q (q (w 0x18442d684510905 0x276e04385fd0c1a 0xc7a4eec8fb110d 0x10e428849df91f6) (w 0x121425549e18862 0x1964310849693c7 0x279e0f789de93cb 0xd8447349e9901a)) (q (w 0x19742eb879f11cf 0x14044ee8513036a 0x279c3b449eb8cf6 0x14044e989e913d6) (w 0x144427c867493cf 0x21c4ed85fd0bc6 0x1d4c3988763060a 0x144c0db81af036a))) (q (q (w 0xc141de46758cf6 0x239a4edc67b0ea6 0x23043c749e98cf6 0x19742ec89b893d7) (w 0x1a3c37387011252 0x32c06181db0006 0x27743cb89c313be 0x277433a89db13d2)) (q (w 0x269c2b646758a02 0x277c4f281d3078e 0x279c33a87910b5e 0x274c28084d113ba) (w 0x1e5e080813a8ceb 0x22ba494c101096d 0x24ec3ad48af8606 0x276e1ab83ba934f)))) (q (q (q (w 0x1d024f3c1e11321 0x1e524f4c7350b3e 0x164c3d047959122 0x247a3cac7950b3e) (w 0x22461bd83bd028a 0x27b601d803d0b11 0x27be0f781e10f3d 0x107a4f8c56d1089)) (q (w 0x255220fc45508a2 0x13e425949558c5e 0x13841fa841f0a22 0x27ce0da8512883f) (w 0x224a4fac2390689 0x1e8c1b08061060a 0x1db442585ad110e 0x196432e86430bae))) (q (q (w 0x107a449c50111f6 0x1db4423841f8b4e 0x2556317863312aa 0x15b24fbc0bd0649) (w 0x1e8c0e989f98b5e 0x1974443831f0b9a 0x27941e383cd1096 0x23424fdc4d50616)) (q (w 0x23461a3834501fa 0xd5c3d189f311c9 0x20ac4fd87eb13ba 0x224e44985010eda) (w 0x27ee22a845b0ad9 0x224a4fec50113ad 0x2042449c50113ae 0x274c33a889313ae))))))) (q (q (q (q (q (q (w 0x8242b646758a02 0x5c07d84b69127 0xdfc405828109c2 0xf1c1f08497090a) (w 0x1cfc40082090ada 0x1894249856481f7 0x13ec27c80fa93a7 0x8242b684550a22)) (q (w 0x157c18f40fb8a02 0x19524ffc65d13ca 0xc2c4ff4a018c42 0x32424e49ff89a2) (w 0x15b407d83c70eba 0x13444ff880d0412 0x1fb444586750f56 0xde207dc5011182))) (q (q (w 0x3ec3ec488b850a 0x1b9c37640fb8b66 0xc224868f07b2 0x188424486551407) (w 0x75c0f3849d0932 0x140426889ff116e 0x280c4f24a0587fa 0x277c06180cb03ae)) (q (w 0x134450283fd0a02 0x280e27d837a93bf 0x277c48e843f0a22 0x140426888c10fda) (w 0x14044ff880507fa 0x3ee07d87910fb2 0x10fe24284c3092d 0x247604382ed0779)))) (q (q (q (w 0xef24efc30b10ed 0x17e43094a058336 0x1bac38f4a078b4e 0x156406585db07b2) (w 0x10fc31584990892 0xf0c1f4471f890a 0x1174034851487d3 0x1a40b545158146)) (q (w 0x282e185833a9413 0xc14506c361076d 0x2212508c9f3141f 0x14843fc48858902) (w 0x18d43f24a138ffe 0x10dc28847e58c66 0x157c4f8442f885e 0x12141e386550b9a))) (q (q (w 0x126424e81d30c42 0x17ec47044379316 0x179c22e860f02d6 0x23841fd842291c3) (w 0x14442288455110a 0x10bc4f085131406 0x11d41f5842291c3 0x10fc29f84a7078e)) (q (w 0x23843fc8a13090a 0x23d415748e18a02 0x144422e816b13e3 0x285621785131406) (w 0x28543eb89ff0ff5 0x221447085ad0c0e 0x14043f288c10a26 0x18ac2dd871e91c3))))) (q (q (q (q (w 0xc2c242871f8caa 0x1d3c39d87490c86 0xedc33d812f11c2 0x12f427087e5077a) (w 0x27cc17f83fd0a02 0x285e185887a8fcb 0x140447080bd086d 0x262c0e982b2886f)) (q (w 0x10dc05e81690c0e 0x144c28084d111c2 0x285422d8510886f 0x237400b48e19406) (w 0x2384069815f01b2 0xaca46ec9e10a26 0x4d406981690402 0xcfc2e687fb01ca))) (q (q (w 0x190c114865513fe 0x1e3c3ff87fd0616 0x144c28088c10fae 0xef433d895513c2) (w 0x144c44288dd0222 0x10dc20f89f305fe 0x27cc17f83bd0cf6 0xacc2f2874a886f)) (q (w 0x5a445b81d303d2 0x1cec39a8135017a 0xbfc3f284370072 0x10de50889f30a26) (w 0x19ec3de86430e3d 0x1c7e2688485077a 0x74c50189fb0a21 0x16b409a80bd116e)))) (q (q (q (w 0x27fc19f87b901ca 0x138420f87bb0452 0x18d446087a90616 0x10ec471441f8a02) (w 0x117403a85110012 0xbd405e814502d6 0x1c7c24c8309123e 0x1ea420f87b7090a)) (q (w 0x18d418584d11182 0x10dc39b87a70f12 0x144c1fe85011422 0x1ffa03ac9f3085e) (w 0x10de460841f93ae 0xbfc1de88dd0cf6 0xdc02e89f30a02 0x243c20b47e580ea))) (q (q (w 0x4ac09687b702d6 0xef41db871f0cf6 0xc2c4f9842f07fa 0x1ea4501851108ba) (w 0x144c28086351182 0x105e0f487b8825b 0x4b438fc88f123d 0x1f943d388c10f52)) (q (w 0x144c2808075006e 0x18bc4b54075885e 0xbfc0db8884825b 0x238e2f585888fcb) (w 0x188415985cd0ca9 0x5a44c5849903a6 0xdf24aac501017a 0x6bc043896b84fe)))))) (q (q (q (q (q (w 0x144c21788e102b6 0x157c2b687fa9423 0x18841e386550b9a 0x22dc24c849d03a6) (w 0x28443ad87d70192 0x134428088c112aa 0x74c4c54a158a26 0x1cc41348a198192)) (q (w 0x14042d98a150076 0x144c3f282ff09a2 0x262c064875a9437 0x181c15981d31182) (w 0xbfc2688501142a 0xaca303c2ff1422 0x22dc32a81d30b9a 0x1cc43a780c90c86))) (q (q (w 0x59c0b286070e76 0xd9c1dc83b70cf6 0xc7417f87e51436 0x181e03a85130a02) (w 0x157c3dc85ad0ad9 0x18841e386550b9a 0x22dc0e98499093a 0x13443d387550192)) (q (w 0x286e1b383b68fcb 0xee250ec1b700be 0xd9c21b8a1f8cf6 0x28544aa85b31422) (w 0xbfc2688501063a 0x181c01b8a1d0a26 0x144c03a87e505fe 0x1a9203ac501063a)))) (q (q (q (w 0x1aac03c44378e4a 0x5aa352c3a50c0f 0xdf4140829f133a 0x57c1bd46ab828a) (w 0x1f9601f813482bf 0x1d633a807501f5 0x6cc0d688f1055d 0x179444940fb82ce)) (q (w 0xacc0a4820091e3 0x2384034899d82d6 0x1794289873f13c2 0x27fc40685e501f6) (w 0x1fb439f842f12aa 0x144c28084d51182 0x23862f5858281f7 0xbbc04381ad0d55))) (q (q (w 0x10bc4f080fb0602 0x140446087ed0e7e 0x220404340fb8a26 0x1b413f8281002e) (w 0xacc155806902c2 0x1aae289842f13c2 0x6ac34f872d0d81 0x41405d46c180f2)) (q (w 0x9fc1408017010e 0xaac034816100da 0x10bc4f089550566 0x8944c741058a26) (w 0x75c4cf8259034a 0x22a43c880491282 0x15b42c5810505ae 0xf3c32a880b0b9a))))) (q (q (q (q (w 0x74c3108485078e 0x22dc4cb849d101a 0x3ec3ae80c912ba 0x200c26a88c10fda) (w 0x1404402873f0fb2 0xeda07dc0750cea 0xa04157410593e6 0x1454028845b002e)) (q (w 0x14440b584510292 0x278446e8a0300d2 0x586289895513e6 0x21ec33388e30e99) (w 0x15b246ec03d0076 0x1b6a471c94707ce 0x3cc17486b50e4a 0xcfc4978255008e))) (q (q (w 0x161c3a646db8452 0x74c4c580c30db6 0x23741d0839f11c6 0xf401d80050616) (w 0x1b6a46ec49f0e82 0x251c0e9898b0186 0xe841cf8a030a22 0x23742d0874d10f6)) (q (w 0x14041de867b0e9e 0x27cc088851313c2 0x173424f87410616 0x1cd44f486750caa) (w 0xe401b813509c6 0x1d2c4f9851312aa 0x1404082836113fe 0x8840e448dd82c2)))) (q (q (q (w 0x74c001827111c7 0x11744a38685055e 0x1bec288872b08b6 0x30c1e489b91406) (w 0x18844cb84970196 0x1d0439a88dd0c3e 0x4141b081610e86 0x1cec18585130a02)) (q (w 0x3ec03a84d102c2 0x251c1038016820b 0x14440a489c908b6 0xedc501816b06ce) (w 0xc7450881b700d2 0x586289895513c2 0x265c24284b90e91 0xe401e87310192))) (q (q (w 0x3ec08284e702c2 0x12d2082c07509a2 0x4120b0c7490a32 0x129a082c0fb05fe) (w 0x1b6a37dc53f07fe 0x107a36dc3a1073e 0x23044f983bd0cf6 0x107e28080fb020a)) (q (w 0x191c32283c90d21 0xc32c89e50d1e 0x1a4606180cb03ae 0x188432a85cd13f1) (w 0xf1c4c581d30932 0x23043ad80c9093a 0x173415981671436 0x12640e986210caa)))))))) (q (q (q (q (q (q (q (w 0x107c3ad80c91316 0x1fec28980fb063a 0x134446087d713fe 0x3ec17f81050a02) (w 0x8044bf86aa820b 0x52424b83cd0fce 0x116c22e816b028a 0x27cc0af8a030a22)) (q (w 0x144c21789e10a02 0x17e4306415f8e76 0x17942b641678cf6 0x57c46087d6883f) (w 0x14044cb80c90eb2 0x1f7430d80fb09a2 0x3ee082863500ea 0x4160db81651421))) (q (q (w 0x8a42bc85b90859 0x168437387bb0e02 0xf24001856d0d1e 0x18942448487078e) (w 0x12740e981e703ae 0x18d43d888b7132e 0x167c2e689ff0f72 0x10fc29086fa82bf)) (q (w 0x13ec0b54165890a 0x11541f3802d0a22 0x21ea355c9e10a26 0xb4430746db8db6) (w 0x73421a8451051a 0x15b450183790a22 0x1aac36d87bb0b42 0x57c05e80c30d22)))) (q (q (q (w 0x27fc3dc830b0f62 0x27cc08888c10f52 0x190c32a85cd0f56 0x1404268863502ca) (w 0x1e2433a87af0b3e 0x1ef43d589f3141a 0x26c40b546918cea 0x57c0cc80bd09f2)) (q (w 0x247c3c4814501fe 0x1ea439b842f060a 0x27cc28985011182 0x19540b287b70d22) (w 0x18d43d587bd0c86 0x134433a85010f5e 0x1aae33d83bc8d23 0x1c7c33a87ab13e6))) (q (q (w 0x1ea439b842f0d22 0x19d43d585011182 0x57c3c446918a26 0x19542e6856d0b5e) (w 0x27fc3dc89970c42 0xf1c45b81d30f5e 0x1e9c3aa80c9093a 0x3ec3d3869109a2)) (q (w 0x1d603a86750a02 0x218207dc9d3092d 0x79c0eb8489090e 0x3ca0afc98b0932) (w 0x218a348c4850912 0xa428a46db8192 0xacc00b84510a2b 0x24ac0ad81490a22))))) (q (q (q (q (w 0x280c18080690502 0x278447c837906f6 0x23043f647b1885e 0x1ec639f85010f62) (w 0x5a28ac5150565 0x145410c47dd8502 0x11444f08a11133a 0x116c1578947039a)) (q (w 0x866082851108ba 0x134410c80bd1315 0x74c08283b706aa 0x116c280831d128e) (w 0x41617f8a030a22 0x1cc210cc0c91315 0xbfc1ab89471432 0xe401d834309a2))) (q (q (w 0x280c288845b020a 0x32408d41058a02 0x26bc07288c10eb6 0x27cc0db81af010e) (w 0x14041aa83b70336 0x23764e8876c8a2b 0xef41db83570cf6 0x114422d86109257)) (q (w 0x255633d8856925f 0x6dc0d788dd010e 0x10bc280892b13e6 0xfe427384b2933b) (w 0x15b427c85ad0b42 0x251c3fd87f90a22 0x74c0f48485078e 0x3244c58997093a)))) (q (q (q (w 0x10bc4f085010eb6 0x26e61ab83b69363 0x17344d889c993e6 0x190c460878f0caa) (w 0x10bc2808515133a 0x1d43d884d1020a 0x1456460873c885f 0x41428a82ff085d)) (q (w 0x4163d880750a02 0x10be3a981e90ed1 0xd0a28ac7f513a9 0x21c3d8c0390076) (w 0xe401d834c933b 0x86626c82189363 0x117622d845d055d 0x144a4eac109068d))) (q (q (w 0x27cc4ed4105820a 0x27464e887548a27 0x12ca289c5010a26 0x139c1fc86650a32) (w 0x14044e489d093c3 0x27a607e83469393 0x1cdc3d983b5123e 0x14044e889c90a26)) (q (w 0x19d403a81050f56 0x1be4397872080eb 0x1aea082c42d0be2 0xed60a080030d0e) (w 0x704057817f0196 0xdbc1b88875063e 0x144e324830b067a 0x221233ac50b1181)))))) (q (q (q (q (q (w 0x34c440468780ba 0xa040438017028a 0xacc155806d04fe 0xdf237cc2b300d2) (w 0x177c21e814b11d6 0x23d415447b38bce 0xa941bc488182de 0x34c06c87dc854b)) (q (w 0x1f7603489bb055e 0xde2442c9f102dd 0x1be43ee88850542 0x1f7614083788df3) (w 0x21a37cc7b30df1 0x6cc0d687b391ae 0x23ae2e4828e910b 0xdca47ac6750fd9))) (q (q (w 0xe5c2e289c98282 0x141c2878513085a 0x1a3c37387010c92 0xc342872b0d76) (w 0x32c185831f0386 0x21a0e1c8750186 0xde2177c30105de 0x70c3154513853e)) (q (w 0x18d419088c10922 0xdea0e1c6490616 0x1b400b85c58292 0x1a1615582b30502) (w 0x10f401384530145 0x52c0a485c701c6 0x22040b9816f0552 0x1c0650089968d1f)))) (q (q (q (w 0x51417748818a16 0x21d43f649d182de 0x1d437c877893e3 0x27ce39f88071002) (w 0x1de439f88071109 0x1c742ed488593e6 0x1bde21686f70e5a 0x1b12442c88511e9)) (q (w 0xc0fa867f0e5a 0xbc0a480e28cff 0x1a3a4f9c17302de 0xdda347c685054a) (w 0x1c4150843d0296 0xdde445868f13e6 0x27c24f9c107068d 0x1d418e877906ee))) (q (q (w 0x32439f88071002 0x1952508c8850eba 0x26c47c4a158c86 0x10f400b8457006a) (w 0xdec0a5814902ae 0x1a1415282a90502 0x201c400821903a6 0x1de44458a110e7e)) (q (w 0x158a152c8850eba 0x179c15746858c4e 0x27c428582a49423 0xa96442875d0192) (w 0x1cfc152851313a1 0xc82289c80700ea 0x144c47a48858192 0x27c47c45138ef2))))) (q (q (q (q (w 0xa9439f880711ea 0x262a152c7790a26 0x270a289c50b09a2 0x74c289498b8a16) (w 0x26ec15980bd13a3 0x9fc47b4a1980d2 0x1eca47bc1d30556 0x144c05e816d028a)) (q (w 0x28542e68a1911ee 0x1d437c881f0a16 0x1ece28586548df3 0xa941de867b0df1) (w 0x230450a87fe8df3 0x142c4ff48f78a16 0x286628589d693ff 0x142c4608a1b8ffe))) (q (q (w 0xa0c15546f98df2 0xef433d86f8943b 0x8a412b46f9854a 0x5c10088ce9443) (w 0x5cc0b6806d0292 0xedc07284b5025e 0x5941148831067e 0x19ec41088371076)) (q (w 0x244c30885ad0b42 0x1e644ff88330bca 0x11b42388473141a 0x142c185846f102a) (w 0x1fd20b2c4d10c6a 0x59623181650386 0x1be40b289b90fc1 0xaaa0b2c2a500ea)))) (q (q (q (w 0x271c34742018b9a 0x17343d946f9863a 0x21c13f86210556 0x1264034814503a6) (w 0x3240b9816d0432 0x2c3af80e30a16 0x134418e86f90026 0x1a3c06489d08df3)) (q (w 0x1a3e18e87db0eb2 0xedc34786f906cd 0x14c132468f863a 0x1e6633a87d68df3) (w 0x17342af89f90ff5 0x74c31083c70f66 0x142c2898997093a 0xd9c33a875b0192))) (q (q (w 0xc74268868f076e 0x1a3e0b282a500ea 0xb52341c6830005 0x2d425d48218476) (w 0x1b400b814902da 0x173415582b30502 0x188424287b31062 0x11bc40a8471132e)) (q (w 0x1fd445b883183a6 0x1d8c26c80c90386 0x1d434784630fc2 0x240c0b941c382ca) (w 0xddc009800b01c6 0xdde0b28075063a 0x2782231c355076d 0x15b42dc85ad0b42))))))) (q (q (q (q (q (q (w 0x11243fd87f902be 0x7a424285cd078e 0x23dc321849d03a6 0x3242858513132e) (w 0x1fcc3ad87ff0f1e 0x142c495865f0fde 0x23720afc4630cea 0x57c31786ab0a16)) (q (w 0x70c0b282a509a2 0x181c1d1415f86ee 0xc3c0f388668387 0x20c428943778622) (w 0x1d8c06484d900ea 0x1fd2303c16502be 0x1d8c064860710ea 0x1e1a0afc16502be))) (q (q (w 0x57e152815f0d56 0x3cc00189170d61 0xa9621b807882cb 0x12a20afca1902bd) (w 0x196221bc48501d6 0x15242bc46079326 0x1aae238890e8d1f 0xfe23b1c2d11395)) (q (w 0xf141fb43f9878a 0xfee1e283fa87ef 0x14da298c4710a61 0x11c4299453788e2) (w 0xf961e183e48a67 0x213a29ac4710a69 0xec12447ef89a2 0x91601d82448493)))) (q (q (q (w 0x21fa123c03b048d 0xe40854831859e 0x43e01c810e8217 0x120a086c0390219) (w 0xdc031446d88da 0xf9e1e183e680c7 0x2712166c4730599 0x11a429344838b52)) (q (w 0x17c623585f08a4f 0x17ca23ec46508f9 0xd5445845f388d6 0x20de18988fc9067) (w 0x224a427c58d1231 0x13644cf487f8b4a 0x10de26284369127 0x25c2455c8b91155))) (q (q (w 0x11ac08248b18986 0x22e61ac88d0820b 0xa37dc4c70df5 0x1a3400146898d12) (w 0x1a3635180788007 0x1e234fc69f00f1 0x1bfc21640798d4e 0x1a8e387848e885b)) (q (w 0x123a353c711091d 0x1c6c2aa448f8e1a 0x1b4639686d08aab 0x1a6a34fc72d0d3d) (w 0x1cbc341469b8e5e 0x1bfe39788ec8d07 0x1aca378c72b0de1 0x1cac36346b38e56))))) (q (q (q (q (w 0x1b2e39586ca8d8f 0x1a22247c72b091d 0x1c6437946898e4a 0x1c2638c87088de7) (w 0x1e2001c7190005 0x1c6421640798e32 0x1a663738698885b 0x1aba34ec6e70d39)) (q (w 0x1b9c35b46af8dce 0x1afe37386be8d6f 0x1b7a367c6e70d9d 0xf0c00b46df8dce) (w 0x10c621880168787 0x5a1e2c3c5002d 0x205400b44398872 0x1c3640980168dcf))) (q (q (w 0x5a387c7ad002d 0x207c00b47118f26 0x1c6e40d80168e33 0x5a392c77b002d) (w 0x206400b472b903a 0x1cbe3e280168e5b 0x5a3bdc801002d 0x1d7c00b47938fb6)) (q (w 0x4e009843c802f 0x10f2005c00b0879 0x119c1f74015802a 0xfc623383f087df) (w 0x1b9a1f9c46707e5 0x11bc1fc443d8e8a 0xfde23783f687f3 0x20c21fdc46f07f5)))) (q (q (q (w 0xf41e2446f8076 0x1b9e3a0870c878b 0x1c42386c7370e1d 0x1d3c38c470f8e6a) (w 0x1c663a5871a8e23 0x1caa38dc7330e49 0x1d2439647258e9a 0x1cb63a388168e57)) (q (w 0x1dea397c7390e5d 0x1cec3c947338e7e 0x5e39880168e8b 0x224221bc641086d) (w 0x4c39947318cf6 0x2c4038281050a 0x7d23afc807050a 0x219c36289690baa))) (q (q (w 0x10f404341f5936e 0x1cb221ec27f0502 0x54421c477b8026 0x1eb6185833c8f27) (w 0x18aa3e2c983010d 0x1a8c42f87db8a9a 0x147429089ab0d16 0xbb417e87c48d47)) (q (w 0x20063c9837a8f8b 0x204e187831110cd 0x28a40ac14b06f5 0x1d8240bc05d0902) (w 0x4a40cc4dd09b6 0x27a44bf481b9116 0x172a40ec357076e 0x18ec19d45ff8bfe)))))) (q (q (q (q (q (w 0x20c60f2825a903f 0x2226233888907e5 0x224611081d504ad 0x263a468c3cf0939) (w 0x1aec0a048dd8442 0x10dc28c86728d77 0x237611288dc91db 0xcea3bdc0150ef5)) (q (w 0x18ec189883711ba 0xb7c1d648f78732 0xc36a827891fb 0x12d2487c5c31207) (w 0x2c399491387d6 0x1cba48bc0150026 0x246600a80130016 0x95a495c4890931))) (q (q (w 0x69409049838082 0x149444c499f808a 0xf344af49b98a3a 0x15ea4e3c59d138b) (w 0x8a42c889cb8a92 0x1bc41f849d18c7e 0x18e446d49e18d1a 0x27e61e6856491b7)) (q (w 0x27fe06180cb10c1 0x1d12506c64f11b5 0x1f8400a800b0026 0x1f2e3e589189447) (w 0x2466327838911b5 0x289623e86810e05 0x289e1c883930d19 0x28a61f585eb0b01)))) (q (q (q (w 0x245a20bc1e1082d 0x2c3bd4807900e 0x245e28c84fe8ef7 0x12621cec39d0cd1) (w 0x1512515c4870a06 0x11f42a24a2d88ea 0x28c6107832c945f 0x7642a689d30c55)) (q (w 0x193c292839c9467 0x28ce18c8a32946b 0x19a251bc0af0769 0xe7251cc17b02fa) (w 0x28da1cec64f030e 0xe141d64a3789ee 0xe1c1d74a3b85ba 0x95251fc19d147b))) (q (q (w 0x1ae40a04a4185ae 0x290e05780f50d62 0x1bfc24c84470935 0x104012825a948b) (w 0x2926224849c948f 0x292e23284690a89 0x1ba418c87db07b1 0x1f6e4d5868110be)) (q (w 0x1272526c0410241 0x151a527c4430882 0x147c2a04a5188fa 0x294e2a8857a8a3f) (w 0x95a52ac5030a81 0x7c12c4a578092 0x251c00a4a5984aa 0x61408d4a5b83fe))))) (q (q (q (q (w 0x37c4504a5d833e 0x7642b14a5f81ae 0x298e0d383b094c3 0x2432532c0e5068d) (w 0xb1412a490d8c66 0x193c1cd82d90cce 0x1dee417877a94cf 0x29a61db834f0fc5)) (q (w 0xc6c4334a6b8732 0x29be1a7834494db 0x15e2538c3970679 0xc4c1b84a73844e) (w 0xf3424a8a5094eb 0x6fc12c4a7787a6 0x1b401a4a7984b6 0x1040f5825a94f7))) (q (q (w 0x29fe1f7857a94fb 0xeea540c1a30d19 0x1b140fb4a83869e 0xcec46e833c950b) (w 0x7541108254950f 0x219c02086fc9513 0x153453046fd9512 0x127402083d894c3)) (q (w 0x95a544c9590242 0x11a429f4a8b822a 0xa9c1db4a8d88ca 0x12420742a7865a) (w 0x29e608c8a78951f 0x25fa548c17f06e1 0xd3c549c3b713aa 0x1d1c41783990fc6)))) (q (q (q (w 0x2a5626f88228e8f 0x2a5e0cf80e9023d 0xec2153c34f054d 0x196254cc2e50346) (w 0x18b44064a9b8a16 0x14fc0cf8526953b 0x1c14389847d0a8e 0x22c44cf895d0dfe)) (q (w 0x125a54fc4d91456 0x2440904aa1890e 0x2a9631687b89547 0xdd2553c6dd05d1) (w 0xe643334aa98732 0x2ab6316883e9557 0x2abe32486570b9e 0x112c55785051355))) (q (q (w 0x2a6432b86590d52 0x19244048a3b147e 0x23dc5344aaf905a 0x199c16282bd14b2) (w 0x20b44cf86a90736 0x20f247bc2ff146a 0x199433385210e8e 0x19242e985b90f6a)) (q (w 0x4fc53a87e28e8f 0x2f40b9816d054e 0xa9e17f88f714d6 0x7540f18a6d06dd) (w 0x9ce1cd8a6704e6 0x96c053802101a1 0x267c0d282e1023e 0x1ed413986a9008a))))))))) (q (q (q (q (q (q (q (q (w 0x26ac4b486af054e 0x112c282877f0e8e 0x18bc51a885b0cb2 0x2abc33d884309ba) (w 0x192418e8675105a 0x1a840eb868284e7 0xb7451f831f054f 0xec405f80c505ca)) (q (w 0x1d1e18681a70642 0x148435348f7905a 0x1a9e332862b10be 0x16ec05f80c503ae) (w 0x245443a831f0b72 0x202433d88430c5e 0xc34324842b11ee 0xdc415f827894cf))) (q (q (w 0x1b544b484f106e6 0x75c225800310ce 0x230432b80bf018a 0x192449d8875063e) (w 0x1f345338a69861a 0x9ce1398675105a 0x257a533c62d0ed1 0x1d92535c3d503d6)) (q (w 0x9ce1398a6d8cea 0x29d619681d30ad1 0x297c450806d02e5 0x2ac6285865c94bf) (w 0x2ad61398ab38fee 0x2ade16e83910759 0x1c140d38a77153d 0x19644f286470dfe)))) (q (q (q (w 0x173c2ea850b13ae 0x1c1626c8a990fe6 0x1c1454fc62d0ff5 0x9cc3f6875b0fee) (w 0xcdc12c4705956a 0x1c1433d8a1a956b 0x262a382c2730fee 0xbfc0af498b8192)) (q (w 0x1f0255cc7a91437 0x1d6c3828abb9316 0x219a139c2730fee 0x722382c9690a9a) (w 0x7642a6821f04ee 0x18b43c142778632 0x2a164db8a84957b 0x29c255fc6250af5))) (q (q (w 0x2512560c31301d2 0x152c2b049458626 0x2b1615e81049587 0x9520bbc17706e1) (w 0x18aa563c2c5057a 0xc6e18d8ac98912 0x2b2e06f80d70e59 0x1ed2557c675155d)) (q (w 0x2264566c5d310fa 0x2b3e416844b0a0a 0x1962193c3270565 0x18d45608945159e) (w 0x216c3248a830fc6 0x95a568c99f159f 0x3441b88021066e 0x5b435780e7027e))))) (q (q (q (q (w 0x6943bf89ab023e 0x19245678505008a 0x2b4405e882d063a 0x1f8c1898acd0896) (w 0x192432c885b1506 0x9cc33a8aaf09ba 0xe1c0bb83ae81a3 0x5e40c3854082ef)) (q (w 0x3460688a6c8d5f 0x20b43e687471011 0x2b3432b47478cea 0x20b43e68aaf94d2) (w 0x192413987470cea 0x26fa068ca6d01a2 0x1a40b947478a32 0x2a7e2ea8a9e94db))) (q (q (w 0x2242566c54b10d5 0x1ba442f83d90092 0x1fda567c6811356 0x2b4e0688ad19536) (w 0x2aca56ac4890935 0x67453b4ab381a2 0x50c28a82b51132 0x18b40348a5f0ff6)) (q (w 0x1a0438187ed1532 0x2f43bb816d02e6 0x26ac060885f037a 0x1fcc32386450892) (w 0x194c24c89e50046 0x136456986211566 0x145606887f70eb6 0x1ea416f8a790761)))) (q (q (q (w 0x3044d5885f0a2a 0x279424c84490046 0x13643f98ab30ca6 0x3443f6875b0fee) (w 0x2b4c32386450c42 0x29de17e886e8a2b 0x1a452f81431239 0x217c0b9816d037a)) (q (w 0x2f406089ab0eee 0x279424c8a9f0046 0x188432286470ca6 0x1fcc3fa873d15a2) (w 0x1fd63fb84d91562 0x126401180c1159d 0x1884323865313ca 0x176454187d71536))) (q (q (w 0x1fd43d485d30bae 0x1fdc26c87f31562 0x3443ad82730a2a 0x24b40f08ab884e7) (w 0x2aea28ac7ed0e7a 0x3443fb875b04e6 0x1e1406b872481a3 0x1cf61fa89b284e7)) (q (w 0x3442cd86751559 0x20b433d8aae8feb 0x23de47b88090c92 0x75c2dc85bb0d4d) (w 0x2fc062831f0cae 0x275c190850514d2 0x192447b88430c5e 0x1d943e6830d105a)))))) (q (q (q (q (q (w 0x1ea2353c7f50cea 0x27740e983c7083e 0x1fe42858513087e 0xeb23fac9b307ea) (w 0x79c1288813144e 0x145454c83250642 0x1f0406487f50ffe 0x1fec3f887fd0c5a)) (q (w 0x1a9c3f987f70eb6 0x162c2cd859f0b2a 0xe5434640d181a2 0x134c4cb4251872e) (w 0x14561cc8a0c872b 0x25c2353c5bf0c55 0x37c3a247f1898a 0x37c13947f58eea))) (q (q (w 0x84c38642738f0a 0x2476283865891ef 0x16f40a086bf1355 0x2bc4b8c36f06e2) (w 0x189424b4a0d86e2 0xb4c1224a5f8ac2 0x29e62eb886a94d3 0x19921e0c2ff0781)) (q (w 0x28a631c84a71452 0x2a0e31c85210cc9 0x2a7e1c7863b0cd1 0x2abe18a83170d05) (w 0x2182559c4750c1d 0xd2255cc48b091a 0x17445664abb86a6 0x2b3610e83448ba3)))) (q (q (q (w 0x1082153c1e7054d 0xc1c4914acf878e 0x2b460e7828c9247 0x2b42569c1f10645) (w 0x1bbc1f74ad1859e 0x12242bd8ad78d06 0x3ca56cc61b090a 0xcec34481850d6a)) (q (w 0x6841d74adb867e 0x1f5a56fc38d15bb 0xd444a44ae18c92 0x2b9642f86ec95c7) (w 0x27fa573c3ed0aed 0x12a2284c5030a12 0x3ac26589850c52 0x27fe32686648997))) (q (q (w 0x3c2574c64d1131 0xf444094aeb8162 0x2bbe24284a695db 0x1512574c64b15d1) (w 0x2d40854af18a32 0x42e25c84b3032e 0xd32579c97f0771 0xf1c2b04af58482)) (q (w 0x1484291892495ef 0x2bee2e0862a95f3 0x196257ec61f0ca9 0x29c0784aff8a02) (w 0xc941bb83209603 0x2c0e0e9841e86ef 0xc7a579c1af15e5 0x2fc19046858d0a))))) (q (q (q (q (w 0x1a8434686831026 0x2c1e0628812960b 0x1582584c325063e 0x146c44c4b0b8c3e) (w 0x65c0874b0d8a46 0x2c3e0d483b0821f 0x6a444c4b1185ca 0xec456f838b1627)) (q (w 0x66c1db4b15875a 0x2c662828968962f 0x2c6e32c86570896 0x2c7628286470cb1) (w 0xcfa58fc4411131 0x2ad408f4b21955e 0x3040638682956b 0x2c961f689e29647))) (q (q (w 0x2c9e2e781d910c1 0x1502594caaf0d41 0x12e2595c4d30a16 0xcfc2bd80e507d6) (w 0x8941108868965b 0x142c45f8394965f 0x1a2c38b8526917f 0x22642ec82e69663)) (q (w 0x196432e86450c8e 0x195a599c69f0dae 0xb9c59ac6450ba6 0x2ccc282850d1356) (w 0xe34354869f0dae 0x6fc18f4b338716 0x24261e68908966f 0x129a500ca01092d)))) (q (q (q (w 0x51c27f4b3987da 0x2afe55f84a6828f 0x2cee047808b0a89 0x195a59ec5f90ce1) (w 0x16844d94b0b9616 0x21760da885c9367 0xf9e016845907cd 0x116649b8a691329)) (q (w 0x21a59fc67b0ce1 0xd6c1334b41835e 0x17d44ca4b43860a 0x2d060db8b40968b) (w 0x15925a3c1df10cd 0xfca5a4c31f0c4e 0x102e208840b099a 0x8f45a5c3590689))) (q (q (w 0xaf415c8578969b 0x2540c4868c969f 0x2d4615d85470a82 0x2d4e09e818f0271) (w 0xf5a463c359118d 0x195a5aac9b70dd2 0x7bc2eb831f0c46 0x2cfe2fc8b3e96af)) (q (w 0x1c121a5c0fd0695 0x18942b047058a96 0x7bc3424b598936 0x173c32b4b5b8bae) (w 0x2fc1914b5d8c8a 0x28725afc1e90622 0xfd42c44a1d8bbe 0xf142c345898b56))))))) (q (q (q (q (q (q (w 0xd225b0c20d03fa 0x64c0864b638482 0x70415b8868821b 0x2d960d483ab06de) (w 0x9ba5b3c05f04dd 0x40c1a34b6980c2 0x1316262880a96d7 0xeda5b5cb6b010d)) (q (w 0x115c1f44b6d9682 0x82c38843e98846 0x834137445783f6 0x199a5b8c05916df) (w 0x2dce31b83910bde 0xc0c043819306f5 0xd1c1a2823916da 0x2e605c810c8327))) (q (q (w 0x108a086c23d0691 0xd1a5bac05907c2 0x81c1374b77816a 0x2dee17c805316f3) (w 0x18325bec6430cc9 0xf444304b7f8b9a 0x11ec2084b818796 0x2e165ae8b1a9707)) (q (w 0x26062c785491301 0x15125c3c14902e1 0x6a42a34b8988f6 0x163c4e54b8b88f6) (w 0x27564ea80869397 0x2e3603f80631065 0x99a1fbc03d07ed 0x8e41788b8d0052)))) (q (q (q (w 0x16942c34b8d9066 0x12ec20a84b6971f 0x2bde2e68af6882b 0x2d9a37cc2070df1) (w 0x8f45c74b918606 0x440038800971f 0x11840ad81529003 0xa74151837b0146)) (q (w 0x19c00380330052 0x15242c785628547 0x5400987109727 0xfb44154b959076) (w 0x2e661c187ac972f 0x27e25cdc28506fd 0x2ca24fcc5490b1e 0x91a594c0450082))) (q (q (w 0x2c5ca4b9d839e 0x5243884b959076 0x2e7e0b9816d00da 0xfea1fcc03d07f1) (w 0x169c5a243fb807a 0x2436261890c968b 0x2dd25b8c5b116e1 0x163c4b24b758b62)) (q (w 0x1be617c86f892cb 0x116248ec6471239 0xd545c644598b46 0x2d862d28b60971b) (w 0x226248dc4e11235 0x345b54ba19072 0x64e1aa819296d7 0x132a4dcc4691371))))) (q (q (q (q (w 0x190442844cb8c82 0x2c362348b0c90a3 0x2d4257cc46915f1 0x189456c4b519496) (w 0x1a8e23486a295b3 0x13fa400c00d1001 0x17d42e54ba38296 0x23822fac2850bbe)) (q (w 0x8a419f48e1843a 0x20c25d2c30b0c7e 0xd5c1a348318b3a 0x79c0eb8866974f) (w 0xc7c5838b849753 0x143432e4b07864a 0xc7a5d6c5d51757 0x7a458381e90c46))) (q (q (w 0x164453c4b07905a 0xa9435a80f4975f 0x171e2e3837881eb 0x17141bc828b0e89) (w 0xa2614483789763 0x1f9a441c30d1105 0x1e43934bb38bae 0x694022811e976b)) (q (w 0x19a41638664976f 0x2eee03682b29773 0xee41dd81af123d 0x1c7c3cc4bbd8cf6) (w 0x144238fc73b0fc2 0x17f433b84f9125e 0x1e6633d83bd1682 0x1e62497ca9b0fc5)))) (q (q (q (w 0x1f844fe87eb0e3e 0x24ba38fc7e30e76 0x24be3f587998c86 0xd9a5dfc1ef0649) (w 0xd9a5e0c0d301ae 0x2f043a287f501b2 0x1fd605e88748e8b 0x2f061ad80d10f19)) (q (w 0x16641e684d516b1 0x1cc443a87d696b3 0x2f0e05e873b0fc2 0x204a5e2c5cd1229) (w 0xc9459a8b1b03da 0x1fac3218bc78642 0x1e9c3ef87bf1786 0x1eca195c32b017a))) (q (q (w 0x2ece3f1862d1766 0x1f7c5d98bc70f7d 0x2ef43f58643017a 0x1e9c39d87e10656) (w 0x52c5d88a228657 0xc7c14a86568fbf 0x1e9c14ac30d06e6 0x1efc1ae8bc09447)) (q (w 0x2b845de813f1446 0x1f8439d87310fae 0x1fac38f832b02da 0x1c7c068432b8f32) (w 0x1e661ad878d06ba 0x1f843cc8bbd125d 0x1fd43df47998e76 0x8023fac7d70f32)))))) (q (q (q (q (q (w 0xc7c32b827103a6 0xc3457082ff06e6 0xcac3eb87990f7e 0x1c7c3fa816d027e) (w 0x1cec0af87e28403 0xdf414087448f33 0x574193474582da 0x1c403687de864f)) (q (w 0x17343a2832702e6 0x1efc1ad87e30f66 0x1fac32183b70f32 0xcac17f82010e62) (w 0x1c7c1d4873b0fc2 0x2d044aa892e8403 0x806100873b0fc2 0xc9e30984530c19))) (q (q (w 0x2f4195c1d30659 0x2bf438085630e3f 0x1e66060892a8e8b 0x207a3efc0c714d5) (w 0x11c4d047e18732 0x207e32188da8feb 0xcea497c9cf0cd1 0x12aa4d0c6270c32)) (q (w 0x20fa4e7c48501d6 0x2022511c79b0b36 0x187419c4ae180ea 0x36c19643398682) (w 0x28461778a108683 0x2bf641f80c90ed1 0xcfa3f0c3130fc1 0x20ea5d8c31701ce)))) (q (q (q (w 0x213a41dc6430cf2 0xb8c3504bb383de 0x22625dec6ff05b6 0x29c19f4bc185c6) (w 0x11c4239883a9787 0x11ce11487e088e3 0x20ee2908b170a81 0x213a58bc4a30af5)) (q (w 0x8144d64bc78bae 0x81c01582b29793 0x2eee1038bba9797 0xce2417ca9b105d) (w 0x11c44174bcd8452 0x20be1e689e488e3 0x6a43544bcf8a16 0x2f4e048889897a3))) (q (q (w 0x15e2587c2e3161d 0x7841924bd58c3e 0xd2607c834897af 0x9125ecc0e50959) (w 0x15340e44245839e 0x2f7634b804c97b7 0x9525efcba912d1 0x1b40b84be18586)) (q (w 0x6fc4344be381be 0x2f9e031826497cb 0x15da5f4c2f702bd 0x217c37a4beb8802) (w 0x2fbe37883ee97db 0xeba5f8c3830759 0x110c2a24bf38712 0x2fc42f44438a82))))) (q (q (q (q (w 0xba436f86f497eb 0x8441f1856c8dbf 0xbc0b94bf78bd2 0x2fe603882a908ba) (w 0x552355c6ab096d 0x5560b5817309f6 0x21a5fdc5050dfd 0x11c447c408788e2)) (q (w 0x247e238891e91f3 0xbba4dec4711379 0x11c44ce42ef88e2 0x22e623888b8933b) (w 0x2072398c4710e61 0x11c400a481d88e2 0x1f1623887c4802b 0x206a4bfc47112fd))) (q (q (w 0x11c4009481b88e2 0x2e238800a8027 0x296a549c4711525 0x11c44914a5b88e2) (w 0x2d062388b409247 0x2752579c47115e5 0x11c45b549d588e2 0x64e238819296d7)) (q (w 0x22ba5b6c47116d9 0x11c450848af88e2 0x151c275852688e3 0x27bc20b87889423) (w 0x2ff62fc858293df 0x2c124b7c1e112dd 0x61408f4bff8576 0x1e6c583883e9803)))) (q (q (q (w 0x276606489d8960f 0x12e2583c98b160d 0x210a601c039007a 0x22144214c059316) (w 0x1cf2603c62f0c3a 0xfd44d9473d8b4e 0x2acc2074c09907a 0xec43da82d70bca)) (q (w 0x208c2cf804912f2 0x17e42d08c0907d6 0x187444288411366 0x13743198631180e) (w 0x1e6a442cb07034e 0xe52442c8851316 0x186c44288090192 0x186e43b883e872b))) (q (q (w 0x14fa43bc62f1085 0x2cfc420488588fa 0xe5643b8631072a 0x209a10ac00b0429) (w 0xe5243bc59f0b36 0x8e4043439593b2 0x12c625886789567 0x8f4583c5a917f9)) (q (w 0xe542d489209813 0x8043ba43958bf2 0xd543d881928403 0x248618283b88327) (w 0x1f8a521c17f1485 0x301a605c63513b2 0x21021cacc0b072a 0xe56318839513b2)))))))) (q (q (q (q (q (q (q (w 0x27662d485f90b09 0x1cca54ac4d91529 0x16e45624c0781a6 0x302e4d28252958b) (w 0x21a086c3590219 0x6845b24c0d80ba 0x90c07e808696cb 0x303e3d88345068e)) (q (w 0x304606c80510279 0x232a4b1c3f912c5 0x1ec445c48cb846a 0x305600580169827) (w 0x1a1a60bc2410b0d 0x304a343c3010366 0x248c42a4c1386b2 0x306e30b8a9a9833))) (q (q (w 0x21a5d1ca031745 0x36453d4c1d8366 0x19be294866e94f7 0x307e0dc81b1010d) (w 0x19e222ac4550a21 0x1a40aa45298a52 0x281e2408a0682ab 0x30863178c1b1085)) (q (w 0xd1a611c68711f1 0x30842fc89b30962 0x18d43ac86330ece 0x92c18e836b072a) (w 0x10bc30e831e8963 0x10be12583950962 0x21a258c61d0c35 0xdcc3fb461b828a)))) (q (q (q (w 0x16842de89ed137a 0x143405486f70bf2 0x1dfc06785010a0a 0x19640f381d70f6a) (w 0x2f418f88870cae 0x185c30e882d0642 0x306c2ab8c21072a 0x306c3f14395885e)) (q (w 0xe5460d84b0885f 0x2e9a1cacc21167e 0x2a45b244b18202 0xe5460d879a8c3b) (w 0x8f45838c20872b 0xe5631a842f072a 0x185c217ca9b1081 0x108a1cac3950c62))) (q (q (w 0x25ca3b3c0290066 0x1aac05d49ed86a2 0x2a445064b65820e 0x7fc1078710941b) (w 0x74c12d82df0f7a 0x4c609883469523 0x21a610c2430699 0xd2612cc21111e)) (q (w 0x3e44774c2787c6 0x34c06c872c91df 0x34c06c872a9853 0x4a609483469857) (w 0x19965dc81050cc9 0x2572616ca190f35 0x1422617c3cd01f6 0x30bc4e3854b0a9a))))) (q (q (q (q (w 0x14260f483cd0aca 0x161a4e3c5a1182d 0xf2437b4c318b42 0x1974322864713ba) (w 0x142454d850b13ca 0x1e8c619c82b0b3e 0x12f450c87d51072 0xeb40f3861c986b)) (q (w 0x2fcc432887506e2 0x1fdc186864f0712 0x1b43964c37905a 0x30a447781731873) (w 0x14ec3324c3b8fba 0x30ec3da8b3512f2 0x4c428085050a1a 0x138c080864313ae))) (q (q (w 0x14342dc8664987b 0x24542908a830a0a 0x30f2332c64313ae 0xb0c4924c3d8ade) (w 0xeb412a81a10352 0x210a61fc1e112f2 0x30f661a879b187a 0x210c61bcc370f35)) (q (w 0x30d661a8c3d0f9a 0x41261ec2df04a9 0x3106282850d0b72 0x1e1c621ca190efd) (w 0x278261acc35188b 0x148457749e188ce 0x3c40588320988f 0xe4c56e40b19602)))) (q (q (q (w 0x1a4c026825295bb 0x249406589b70586 0xeb4192830f0622 0x24ec16f81e1110e) (w 0x312e3a78c229893 0x275c48a8c4116f9 0x20f43cd8521156e 0x2f7c18f4c419432)) (q (w 0x191c5efc0c30892 0x279447d865d0c8a 0x210c2858a9b1386 0x15bc62088390f46) (w 0x310625e8c3509c2 0x16fc1c98aeb0c55 0x2bae3258a8311b6 0x150422185030dfd))) (q (q (w 0x6a455b89e08a07 0x1adc57585030342 0x24341f886ef0dea 0x1f342908485188e) (w 0x1f243ea878b0f9e 0x30d41fe84e11882 0x15bc25e832f0222 0x2bac50c881095d7)) (q (w 0x79c0eb80ce986b 0x18a42468321063e 0x2bac61a88089883 0x30d606c872e95d7) (w 0x199a575cb4d15d5 0x19d43ff4c4d8c86 0x2bac1a98344989f 0x10c421c851098a3)))))) (q (q (q (q (q (w 0x23bc04b805102e6 0x36c09987b1184a 0x256a094c3530252 0x314e5758c2586a6) (w 0x645f64c5589c6 0x1cb441f83f117b6 0x24342568629091a 0x20f262bc5210952)) (q (w 0x9c462b8c599432 0x74c09480e506f2 0x12f419688ef0c5a 0x87406d83530ade) (w 0x2a6c41e41298482 0x243262bc643103e 0x284c3fc87f701ca 0x4a462b8389068e))) (q (q (w 0x314c62a83fd06a6 0x1ef2094cc5115d6 0x212c107859b187a 0x23bc31681d30e22) (w 0x313c06d8353065a 0x2bac09487a31086 0x4a66288241043a 0x138c24285a71451)) (q (w 0x148432184bd1012 0x4a44088c531016 0x35406e871a8253 0x23be1a983468ff3) (w 0x14844864a1395d6 0x30f63bf87811453 0x314c0948a1301ca 0xd4c4b981290f0e)))) (q (q (q (w 0xb3c123412995d6 0xaca509c34d06f2 0x73c1bc4aeb85de 0x28240434c4f869a) (w 0x3032504c00d0292 0xb8c1d84c0d806e 0x284e6278a1298a3 0x6840d482271249)) (q (w 0x23f40f0897904aa 0x89e2ca82df1276 0x5aa627ca290f6d 0x15cc3154c53835a) (w 0x20e46194c559506 0x30ce27084bd1432 0x2c4e59a8b1312f1 0x4c45898c3b0f69))) (q (q (w 0x2b74280850d0a0a 0x20b44eb8c37156e 0x4c60808c331086 0x191c21f8bdf0cb9) (w 0x142c4e186230c8a 0x286441c88471536 0x1bfc35880b097bf 0x143428284a90bda)) (q (w 0x14846208add1506 0x20f4416864313ae 0x2c619781111082 0x4a40988bdf097a) (w 0x4c60988bdf1086 0x4c60988c2d0f45 0x1f545efca190f99 0x1b02098cc450262))))) (q (q (q (q (w 0x150429f8a390126 0x28644044c339772 0x2e72098c1311022 0xde41a28b9d859e) (w 0x31062f28aea9877 0x4c229dc53b075d 0x286441e8c45984a 0x1414588889898af)) (q (w 0x2df44eb85ed0a1a 0x2adc56e8841105a 0x4a450c8c570a42 0x14846194c57985a) (w 0x190c2858c451016 0x315c40284bd0222 0x1ffa622cc571012 0xd4c32c86491876))) (q (q (w 0x4a462281310a16 0x1502098cc451086 0x2acc1a14987930e 0x6b460e4ab38f62) (w 0x16c0d98132983b 0x2fcc30e83ac988b 0xc341c4864f06e2 0xc34190831f0042)) (q (w 0x4c44a984e28c3b 0x6a4516860a98af 0x17b42e688990b66 0x2dcc56e89150bd6) (w 0x275c286850516fa 0x210441685210c86 0x315c25e84e1107a 0x286409881290cfa)))) (q (q (q (w 0x315e4a98130945b 0x4cc62dc1ad010d 0x15406c8c5d988a 0x1ccc0698c5c98bf) (w 0xd0c11c873f18be 0x315c27180611166 0x315e516813106b2 0x129c312898d0af5)) (q (w 0x28b462b8778931b 0x2024486880a98af 0x28b462b80e50202 0x13841fc84ba98af) (w 0x1464290880b0202 0x28b60948a2d18ae 0x315e0fd820b0e55 0x31760fd820b0e59))) (q (q (w 0x1de2630c9190fed 0x1b241164c6381b6 0x311462d4c658d06 0x319e11c826498b7) (w 0x311409981ad1565 0x120445c4ab386b2 0xd64491826f0ece 0x1d3c2d980fd00c2)) (q (w 0x31a44a4871098d3 0x18455980f906b2 0xbac17c80869567 0x1c42634c1f904ca) (w 0x49406c80d31166 0xd6427187871566 0x4a4098895307f6 0x1c842f94125945a))))))) (q (q (q (q (q (q (w 0x4c628e8a548253 0x28b635882230d05 0x1ccc3ee8bd70f55 0x1de405e80d901a6) (w 0x1f960cd87e49567 0xb7c0f089791816 0x25e43f2825a9817 0x284a3f2c2df03c2)) (q (w 0x66c09a4c6b8ade 0x1fbc2b780b098db 0x2c650c8c6b0202 0xec4637c0950a89) (w 0x2b742f688990352 0x14342828b7316fa 0x190c29084c913ae 0x2864058879a96e7))) (q (q (w 0x12da058c35317be 0x30da25bc1010e8e 0x1f3a3a3c0b11432 0x1f041c48919096e) (w 0x2c41a981250e8e 0x12de61b87cc8163 0x284a3a3c44916a9 0xfb423e49198202)) (q (w 0x28e40c28545095a 0x1c0c37283a300ee 0x143428286810d16 0x2a0c5dc8c330bda) (w 0x202c29084c9103e 0x15bc19781111232 0xe8e321836d100a 0x2c650c80b11011)))) (q (q (q (w 0x28644168b731079 0x20f240fc0b112b6 0x15245d74b5598c2 0xe8e40f83a2975f) (w 0x3c40cd85030d61 0x3942f6831b026e 0x311c4868a830ae6 0x193c08884d1146a)) (q (w 0x256c40588090a42 0x49419783a30fda 0x2c640f88050162 0x1f0c4f88ab30f85) (w 0x1e4405880bd18c6 0x15bc61d40b1903e 0x25c355816a8747 0xf404381b3026a))) (q (q (w 0x40450984b91842 0x5146294503911e 0x1b40d681728d57 0x1f744dd872d1146) (w 0x28644eb85010f6a 0x2d9448c8c211816 0x1ac662c81250202 0x49435885030f9d)) (q (w 0x2c433245039886 0x2c4c3da45038a06 0x14343d889bd0ccb 0x20b44eb85010a0a) (w 0x2adc56e83530efe 0x12da281c5031432 0x1ac628184b79432 0xd4c4ad8a1916a9))))) (q (q (q (q (w 0x10fa281c5030d62 0x30b2358c4850df6 0x286442045038a06 0x112c2828664903f) (w 0x275c3ee8ab715ba 0x28644168c29122a 0x12de28184b71886 0x40425c8b630789)) (q (w 0x3945b187f8878b 0x3743c283c5187a 0x12dc1a980d501b6 0x30b428180b1024a) (w 0x1484494880a8163 0x190c2858c330a32 0x134440281250222 0x2cec12c43c58162))) (q (q (w 0x2c41e28808896f 0x190c2858c328163 0x140e07c8346878b 0x2632213c481084d) (w 0x87455d466597b2 0x164c1f686648ff3 0x24662d984268ccb 0x243425683ed1045)) (q (w 0x263601b81389253 0x8f42d28b61118d 0x231e4a980b08b4b 0x26ee09c8a191851) (w 0x26ea4deca191045 0x2dca4ddc3591166 0x26ec07284ad08ce 0x207c33289bd00c2)))) (q (q (q (w 0x49462c852106b2 0x231c3f788c70162 0x1fbe0588b4d1886 0x202426485210789) (w 0x2c408889531016 0x27342a040b1900a 0x2c63f780b0878b 0x1fbe06a80f90271)) (q (w 0x22e602d80371171 0xf84463c21114f5 0x66c51e86a09377 0x2f406181350d06) (w 0x21d45888a3b03ce 0x6f43ee87ff10ca 0x34c5b249bd9072 0x284c4bd884a939b))) (q (q (w 0x4044de87111376 0x213411387bd12c6 0x1e8c3c3832f1072 0x27c60d08a3c92f7) (w 0x79c06186830d42 0x219443a8b111476 0x284c38887ff037a 0x258c4e6897b00ae)) (q (w 0x1e8c41c87870202 0x10fc29c840892c7 0x28b42bd440989a2 0xc82078c99901e2) (w 0x284e188897b8186 0x10241e483cf01e2 0x270425389e30a46 0x20e4268859507da)))))) (q (q (q (q (q (w 0x148c43440f1890a 0x2c4451d81e70186 0x3944328875121a 0x6f43ee89bd0ffe) (w 0x11d456743c99072 0x66c2858547092e 0x1c4407c80d3026a 0x1ffa1e7c7bd1376)) (q (w 0x212c0f488651846 0x1e1c3a783c9079e 0x20e426882270f7a 0x20ac24283fb1022) (w 0x1e8c426884701e2 0x21921e4c111065e 0x23e43ff85ad1606 0x125c1e7c3c70e9e))) (q (q (w 0x10263de84d10a16 0x212c0f489a504ad 0xfc095805d0812 0x1214078882b0792) (w 0x4940888963108e 0x213411385950f0e 0x2c440887a31072 0x1214204412b865e)) (q (w 0x7a456682568813 0x20ac02e84091096 0x211c1e480f1007e 0x494088812b12b6) (w 0x213411385950f0e 0xcbc40887a31072 0x66c1e240f18162 0x1c42095c0d9026a)))) (q (q (q (w 0x142c095822795ea 0x1f92095c10109a2 0x1ffa1e2c1e113ee 0x1d3c02888c111f2) (w 0x1ef4285812b044e 0x1e8c415859f078a 0x273448d81011022 0x21c1218c308257)) (q (w 0x3e409a81ad0366 0xf1c46389c70e22 0x142c458843f017a 0x89e425874f0f7a) (w 0x89c16f893b187d 0x20ac1fb859f0a12 0x1e1c2688839065e 0x3946364227908e))) (q (q (w 0xfac23a89e30a8e 0xf1c05e84250852 0x142c2d1843f0932 0xf1624284d11096) (w 0x7a44328c4b0ffd 0x1e1c3de83c50793 0x2c440d08c48878b 0xff41e2840992f2)) (q (w 0x20e41978111044e 0x1d3c47c4227908e 0xa9e51d82a6878b 0x2824388442990ca) (w 0x1fc03e81b300a2 0x30c21487ff078a 0x1ac424c8523017a 0x1ef428589c71716))))) (q (q (q (q (w 0x142442584850f0e 0x20e42cf881109a2 0x20ac1fb859f12de 0xf1601f88471022) (w 0x212c28583cf087d 0x1e1c3de83c90f7a 0xff4204805d0162 0x4ac4238227078a)) (q (w 0xcbc088878701e2 0x20443d18839024a 0x1084415405d8162 0x3e43fc40f188ea) (w 0xcb40e98a9104ae 0x3c2095c0db06a6 0x12ac2a383eb07fe 0x4e409e80e50336))) (q (q (w 0x166c42540f1878e 0xfc3c3812b0c5a 0x265c21f80bd01e2 0x309442384850a16) (w 0x1e8c02e87d506a6 0x2c42688811024a 0x126405e80f080bb 0x142c24284d1087e)) (q (w 0x1744a9884706b2 0xa92078c0b1024a 0x4dc35a8c5b056a 0x11ec24c80bd1602) (w 0x103c29180e50a72 0x164c1f684a713c6 0x3c401f80611056 0x21344a98847090a)))) (w 0x20e4092832f0222 0x1e1c02e83590e9e 0x1745a680b109a2 0xbb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,729666712316706840),(46,9371810781188489920597),(49,900803498022609028),(58,121501739647029),(60,1824000733125787664),(67,95668115996806),(88,9371810781188489994358),(92,117658147291287),(103,3099206139966084235268),(104,990894183341555753),(122,212949262803023434589264822288),(125,257522056942901639629253148693),(130,4095654622005155168302),(133,7969961822626277163157),(134,1040432130579177622),(135,1004420376862843026),(148,1765480330611736622),(150,17047142519),(152,572007186361393184),(163,999920078253449373),(170,460565986559529553624057397393),(175,53199119357142800555049013),(176,7969885235041178214486),(178,25993159635432724009992196),(179,9408902454662783312048),(187,549474892626935839),(201,869297544702009501),(225,193137991266184148706750873616),(250,18112881600840248593723887170487468036),(256,12953501750),(266,579421832369809290518511001762),(268,414377898519330841),(290,819750801170038951),(291,1035923583082487970),(292,1035927981531652258),(296,14610172621787475927056),(313,1035927430970384486),(315,454896001111892003),(324,15772115119),(330,549471593689358362),(337,36225682133948456856493475803564220549),(339,1582188899123548771359143726563344),(358,1076457628526428294),(375,97318390186118),(397,4501537032622934810643),(403,1153052362061488304),(405,101167217672229),(412,34088551759894),(416,828761848245624985),(420,828762947891437715),(421,828762947891486873),(443,218256615219220),(458,974901),(462,572022027821768727),(465,842274297670336615),(474,3320567072149536391172),(480,1153027619828375712),(481,887298196832829572),(498,125358017413317),(499,13423386765),(500,586853704731460055642573701252),(503,179226167279687),(504,179227241021511),(505,179227241136199),(507,14362935495),(508,15436677319),(509,15436792007),(517,98531291680770756681695240),(522,1049460773398061206),(523,1026915276597567525),(527,1044961020786090148),(531,8560262138234951311496),(534,1824016129241759820),(535,15436038246),(536,923326993851793540),(539,423386199433338905),(540,986377388634980484),(542,463041867043928677747883294852),(543,50583374045252),(545,51682952716320),(554,14832844997),(555,9371761233896812986494),(556,69823915659915026832359586),(558,995408229403304106),(561,869295345208991904),(566,114912656949392),(567,126456052408487),(568,7563944286425543966854),(569,572013781484757033),(574,1513254010118275088),(577,15503581353),(583,14647120165776485146642),(600,118210453495961),(603,31435539694209374177509393),(610,7896071203610115440665),(613,423386197889835033),(641,101167351931027),(649,46732801245204),(650,69824827318327),(651,140200686059680),(655,414381199402991647),(659,12913288357382577635358),(660,140203706245335),(664,139652943790294),(665,122610177982622),(666,139652943790238),(667,139652943757470),(669,52233043976254),(682,14905446649199623692322),(708,8781690628810659405990),(722,69823915515782244624121992),(738,12550643859),(739,15906726075),(744,481942341511651369),(760,1648378493627318318),(761,1648386740300103726),(762,129208119943341),(767,1148547663124029610),(771,50583441154068),(781,6899865996224600604806),(782,572000037992095797),(818,455617247167162834287646662729),(821,69826371108926),(822,396363501016621076),(823,1153061708313092311),(826,696379),(831,30224768984008544149979140),(832,1751958535203831884),(833,216056316706820),(834,486445941139087396),(835,905318643394617489),(836,220454363217924),(837,1806001730732277836),(838,1783468336479453200),(839,4353927054535982620710),(840,10256772556582583205911),(843,3252489),(844,3350793),(845,3219725),(846,3350797),(847,1751943139087859728),(848,1765453937969971216),(849,172883715516359266454563899264606765465604),(850,311984466314865314643757482000),(851,4501537039771236974642),(852,1842015131635269648),(853,6899798442230055862412),(855,50583440711703),(857,3252503),(859,3350807),(860,3219739),(861,1783474932475453458),(863,3350811),(864,23576414872910430543740944),(867,3252517),(869,3252519),(871,3350823),(872,3186987),(873,3219755),(877,46732935602201),(879,12064458881523320717328),(883,900808995714924616),(885,3252549),(888,3252551),(889,3318087),(891,32947139744651717431099436),(892,6789181034780523896965),(893,35666780080896418026954821),(894,982955825293259964260374749202),(895,1769972933713313868),(896,486439343197167636),(898,30529029805962833669799940),(900,3318097),(902,774708206148550700),(903,756693807639068712),(904,1144003375592931454),(908,1026909785281298532),(909,89070912028804),(911,101167216762901),(914,1035916984536039526),(917,963859390498111574),(918,89070240825428),(919,810737003167514676),(920,9408708775135029731462),(921,864780198695960640),(926,140203236450505),(930,455616642335322652947054788693),(931,32946327961800136819097604),(943,65893984305373307922112576),(945,131403183644834),(947,8560226109437932511365),(957,128657491853396),(969,8080516166485946712196),(970,126457260343401),(971,65289927187904618030112904),(972,414379549934166035),(982,531458844581601302),(984,12349530247),(985,8188166229),(994,58337570675921678262050950),(997,1053962173263806516),(1005,1360506088001651258648640794274103314287312900),(1006,12550774947),(1007,31435797948646747076239365),(1008,69822948237350),(1015,65288783485267348429103240),(1016,414379000178352148),(1018,3837319124235667709969),(1024,14698373267),(1027,1053962173263904832),(1033,218256615301124),(1034,14698373277),(1035,7416383839136856023180),(1036,13423018073),(1037,981896881503576211),(1038,7121267466302190198918),(1039,15436079206),(1040,8781690607368437842089),(1047,454914145805574217),(1048,3726571092053426774024),(1049,8560158545546373832840),(1051,69822948237334),(1053,58337459990928342374875223),(1063,59380540940324),(1064,3468384250457521315862),(1065,4058752127206357917737),(1066,8523224525002375504008),(1067,17181958319),(1068,23575861470594267242283024),(1069,884795),(1070,9445602257235738861721),(1071,224852409729028),(1072,32039854985043495507607556),(1073,3691421716),(1074,3959857188),(1075,218255339962372),(1077,3984965149814423920681),(1078,1153027619627073705),(1079,8707655931444088512657),(1080,4362584089),(1081,71335257271255916770336908),(1082,3959857172),(1083,125357748199465),(1084,8560118005452541993105),(1085,463904850171019305),(1086,140750441783456),(1087,8707903660212067082409),(1088,59379534176276),(1089,55529297059885),(1090,101553237249894257401593872),(1091,29140413947945),(1092,3763523139640452431888),(1093,15772115117),(1094,4058752127205888016406),(1095,12550660253),(1096,3837170490052855488520),(1097,382835107532316680),(1098,35667370430758769427669033),(1099,572007736117223456),(1100,32039854985043496313012240),(1101,4686022498754260066359),(1102,833265447134036008),(1103,1049449226176331828),(1104,837758600931737658),(1105,95668115996756),(1106,58337054131054968682258568),(1107,69218419556783805007446152),(1108,97318120980524),(1109,70126110225834137407783044),(1110,4706083584322330994628697533776004),(1111,869292046204256390),(1112,50583374045204),(1113,828762948092846230),(1114,828762948495548566),(1115,30240126828564),(1116,100616656593033),(1117,56631627382820),(1118,70124486754715918436475016),(1119,5704458260),(1120,753723),(1121,8523653165),(1122,1040450275608436886),(1124,8560118012050081652872),(1125,70126146975197199200444552),(1126,8560118008751278309512),(1127,8707705472689861066915),(1128,3394597273063909392389),(1129,8560118009301034098824),(1130,6778748973),(1131,12550791341),(1132,12550676639),(1133,69827176357950),(1134,193135270371347692210505252868),(1135,48384216432660),(1136,127558851878951),(1137,29620711947609596695445539),(1138,106115221495968),(1139,1153027618821636249),(1140,7416419876731041923208),(1141,1076462577201275042),(1142,9445881431478730416153),(1143,100617461899414),(1144,1044961020786090153),(1145,1040453574143320214),(1146,105565599211584),(1147,69217681669002059599462444),(1148,842268248611356806),(1149,753715),(1150,35738289020969),(1151,8818588603513530818696),(1152,9445881511201578803369),(1153,32038231518424479794610180),(1154,69825297104947),(1155,571991241496346666),(1156,454910296507981849),(1157,3837319124235667931153),(1158,51682885672982),(1159,33549388792942766262992900),(1160,499958389490360388),(1161,999917878961684551),(1162,1040492),(1163,120960977158239),(1164,7969898772230621503624),(1166,745557),(1167,106114751643782),(1168,140750441873577),(1169,97318121750662),(1170,311984466277949306299178270736),(1171,1153027618821578897),(1172,60450644876255298761449494),(1173,414379549934125075),(1174,46732801245209),(1175,65289926931165901346029591),(1176,3800484172986323378212),(1177,59380608049188),(1178,69823915520289693616095396),(1179,1040457422434017446),(1180,968375087236694169),(1181,32439150157865),(1182,554002134774620196),(1183,486445941139406884),(1184,328785314464317460),(1185,128655344099495),(1186,531457195314110505),(1187,8707786537483153735837),(1188,101167352062115),(1189,9445795929614049476777),(1190,455615133428830169469295992983),(1191,11073445941),(1192,100616656593046),(1193,118209782292633),(1194,17114341551),(1195,3246955742287815188500),(1196,3136275277845557878804),(1198,454914145604149268),(1199,31435797948646748888268820),(1200,3505300257150349787156),(1202,486445391383535689),(1203,414379550068875332),(1204,1783483732595425356),(1205,102816082665626),(1206,463906499706937385),(1208,20272937941219549022894557490112086034),(1209,127005942538409),(1210,9445795942808457650352),(1211,55529297059881),(1212,35737148137504),(1213,46732801359891),(1214,4353927054535982620742),(1215,869292046472691846),(1216,4353895527688249614374),(1217,3837107435809445978117),(1218,391847256133091353),(1219,7932991746890873372704),(1220,414379549934395412),(1221,5704687641),(1222,7969822186296669536391),(1223,193135270555792614949463916548),(1224,3691421732),(1225,553993337607725076),(1226,1071984270166909129),(1227,48384216547348),(1228,31133492715770148257153028),(1229,7248511027),(1230,828762948428349584),(1231,396339308874858513),(1232,54429986775078),(1233,531454996156563478),(1235,6862873371703391887384),(1236,139650124464228),(1237,1837526928123871308),(1238,869294245227561108),(1239,869295345141883030),(1240,1499271),(1241,140203236565190),(1242,70125113957525223174881433),(1243,213857293451268),(1244,4685950428514630352912),(1247,69826907979838),(1248,531474789715075142),(1249,6174449684),(1250,31435797948646749223813140),(1252,698235057715132394369278263314),(1253,4353895527687310065702),(1255,35666558697448435058401305),(1256,463926291654434857),(1257,3837377677628765667349),(1258,7932928714643535429766),(1259,1040476),(1260,1148544911861424294),(1261,1153027619761160345),(1262,50581092016169),(1263,55529028624425),(1264,3763460089245669244944),(1265,4353827965997123420182),(1266,50583441154116),(1267,30240126902313),(1268,101167351980185),(1269,102265856426024),(1270,127005875413161),(1271,1026915284315185189),(1272,4362559519),(1273,118209849516179),(1274,101167352111273),(1276,463926292661215268),(1277,1044961022464073892),(1278,1810559),(1279,572022031244836955),(1280,486439343197167684),(1281,14832853179),(1282,140750441807905),(1283,9445881510651353235601),(1285,531458844581601318),(1286,2474723869777776980333808287367191),(1287,106114214789273),(1288,866596112168361791304782577694),(1289,5704687635),(1290,8523710556),(1291,463904850171043881),(1292,1040469),(1293,58337054090504974547550261),(1294,1058442681066487971),(1295,140200686059696),(1296,3837386668332527419400),(1297,125355600715860),(1298,32039854998555396720361488),(1299,14610393306415957008400),(1300,69824827531286),(1301,50033685340180),(1303,101553237231873261553582096),(1304,828761848849531013),(1305,2474746156930573076588095393259541),(1306,69826907693087),(1307,3505034512886631948292),(1308,572024230804463647),(1309,35738087710761),(1311,35738087579673),(1312,797194311400996900),(1313,405371249087438871),(1314,973052910733338980513516994580),(1315,3837233542096906035205),(1316,4021804587618616844308),(1317,5906227232),(1318,3246811622151467204613),(1319,396363501889232916),(1320,101553163444896966715375632),(1321,4353900032386247475235),(1322,423388398658166816),(1323,3837251552646923583513),(1324,468400752277372933),(1325,584378428746742609997659922589),(1326,396351403905458196),(1327,32644834507276465109377092),(1328,486445941138989091),(1329,4362469401),(1330,12349530135),(1331,99516003680280),(1332,1076460377775333538),(1333,31435797948646747076198405),(1334,8117346603139205333137),(1335,106115154485414),(1336,4353697344013394501654),(1337,35667370430758769427603497),(1338,55617266090219750353051716),(1339,8707732492637753811089),(1340,468429893160771625),(1342,3837377657284981891077),(1343,807172572763133262769930436646),(1344,119686534126683053747322905),(1345,69827176546391),(1346,30225064149928122012286980),(1347,2393517470617405200426043208499204),(1348,53835762298057024752476861734204940308),(1349,31433584114150981452881941),(1350,6174736463),(1351,31435318297265438485454873),(1352,5152180223495322671225823971057672),(1353,64986884076261718388637830),(1354,13422501913),(1355,396347005858947080),(1356,35736879570961),(1357,999509),(1358,105565263790144),(1359,572024229194113079),(1360,414381199403425860),(1361,3246847647099859902472),(1362,99517345857580),(1363,14905257468874591666192),(1364,38387896044061079367925786),(1365,4686022498755333808183),(1366,12147523668),(1367,216057726263300),(1368,884821),(1370,2109588495269298967992738181750792),(1372,32039744327098153717481476),(1374,12147982436),(1375,292185285143112391168226803750),(1376,531457195313979417),(1377,486447590608248900),(1378,4095668132804037279793),(1379,499956736397221924),(1380,4501537032622934736915),(1381,815240603533221972),(1382,12349530151),(1384,128654404575399),(1385,454892702778163205),(1386,396363501016350739),(1387,3173164278886158188548),(1388,257522661147534504764931063812),(1389,2393537275542229060697059556999172),(1390,8523358239),(1391,4362526751),(1392,121508920295477),(1393,100617462030499),(1394,178672921362436),(1395,35667370430758769427931209),(1396,38387933023129164310626320),(1397,8707642415697001283718),(1398,14647169698224553762867),(1399,4353854988144777797702),(1400,122601452732448),(1401,77378373727306169065906310),(1403,1067461420562292834),(1404,28715198233074934347055120),(1405,4353931559784541732914),(1406,1026904284635504661),(1407,1810554),(1410,193134666092882810383789850628),(1411,140203236073638),(1412,218256615178265),(1413,59380608049220),(1414,3911137633424881598480),(1415,4362444817),(1416,4362412049),(1417,222852783929048793222167732254),(1418,32039854985043497588285488),(1419,292185285143130405016711774231),(1420,1783483732796751948),(1421,217711490449486),(1422,91),(1423,262470492148165806083165896720),(1424,14499672296930857369604),(1425,1769961385082691605),(1426,35667112104275346490728470),(1427,2211032737889676698726549285912580),(1428,193135270740314107678650736649),(1429,51682751021081),(1430,4381532824272802590414346522083366),(1431,193135270371347694958948777988),(1432,311992929939422362203222278174),(1433,23576451842971867531247632),(1434,876589),(1435,29140413898787),(1436,35667112131297494145056841),(1437,51682952224777),(1438,17181958375),(1439,17114652865),(1440,869290396399935622),(1441,8560158544446459527332),(1442,129208120172745),(1443,14647169687227289714692),(1444,468429891147571236),(1445,100616656699545),(1447,4353900032388126613551),(1448,14610235685926422847520),(1449,7969822189595405746312),(1451,6778429485),(1452,486444290798067732),(1453,57181383073837),(1454,876645),(1455,454892702174224403),(1459,70125113957525223174865041),(1460,70125113957525223174865049),(1461,828762948428259472),(1462,7121271971552024567942),(1463,70126146975193350909526149),(1464,8449514110450958409861),(1466,8449545644995675234437),(1467,101167351898259),(1468,70124486732196270763475077),(1469,8560118007651766509701),(1470,69826908110942),(1471,1153052362061250669),(1472,262473817026211141840735059986),(1473,3837319124235533295624),(1474,217711490408526),(1475,8117409651884117090444),(1476,423386748383658001),(1478,70125077104573321095487640),(1479,1040457421293019305),(1480,70125113998062017867710609),(1481,486445391383437348),(1482,1144042962843959422),(1483,9371846778646071795783),(1484,4353724367810517704726),(1485,129205167038618),(1486,126455314186407),(1487,5152276789468475225108085965226110),(1488,628911625031406149845175746576),(1489,122060489056413),(1490,463901001746030614),(1491,106115154256022),(1492,1787958191875989522),(1493,884813),(1494,827469),(1495,56631627194409),(1496,531454995149824019),(1497,486445391383273517),(1498,1652863947285708816),(1499,396339308874874897),(1500,572024230804963375),(1501,8707655931444424056965),(1502,262470492037476332242832039966),(1503,55528894341140),(1504,2150158270771006113733280138633246),(1505,4353679326865300561939),(1506,1941631),(1507,56631627194404),(1508,869294245496037524),(1509,8707655931444423991429),(1510,463904850170945558),(1511,55531243479113),(1512,15089787968802563301406),(1513,262470492037476323446537592862),(1514,4538430527368699109414),(1515,29140078370836),(1517,3726467505962992566307),(1518,14647039066893768007684),(1519,12080635956),(1520,3837206520499544596516),(1521,8117382639083049926789),(1522,193132550214457578549212741636),(1523,4056937535863762914958918949142660),(1524,477897147441575265350059556917),(1525,292187098568775839152672907273),(1526,179772432990212),(1527,218258830065735),(1528,35738087776304),(1529,69823350923296),(1530,15089675361768039424004),(1531,1044961021390069893),(1532,61963942288379895728021637),(1533,1769972933914640460),(1534,140203303690406),(1535,1582183945549855294934464673742852),(1536,3246910701343672049672),(1537,14497276039),(1538,139646432878617),(1539,58034416793731346417614912),(1540,140203236188329),(1542,905319193217540233),(1543,1040432681274515600),(1544,65288783381671362860032133),(1545,100616656593040),(1546,70730204146695338711990296),(1547,1044962120432017571),(1548,69822255308815611099938950),(1549,974933),(1550,783714856385847430),(1551,869290396399902854),(1554,118209782390937),(1555,69218567076679453313663109),(1556,729669461565677652),(1557,7895936133009253769302),(1559,31435797966662797806346276),(1562,54407639334887458893611060),(1564,6383303118964600709204),(1565,1035930730981941416),(1568,8449387998665067561094),(1570,55616823408919120069165201),(1571,4686004467862606618694),(1574,69826908110910),(1575,7895981152508288794646),(1576,35737148063761),(1578,314473646569880356005538750514),(1579,7896021708000048857174),(1582,815244452360765524),(1583,455614528965879823710009999493),(1586,16322195845417702990692356),(1587,55617340003333672759754888),(1588,455614226734465457947457683590),(1589,842273746907742311),(1591,423386746773045265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe2078c9f91095 0x17442141258832 0xc44067405d8162 0x19842bc40b1861e) (w 0xf343d7412b8c56 0x13ec22a41398f72 0x1b40b9816b006a 0xa961ea8564844f)) (q (w 0x29a21e2c09118dd 0xf262c385810396 0xf4c21f844b0ad1 0x1a2435680cc879f) (w 0x7640f584890813 0xf34617895d092e 0x10a606c8c068833 0x1c9222ac1a117a1))) (q (q (w 0x20da109c2030426 0xa9227dc64f125e 0xcc21242a583d6 0x7fc46744259156) (w 0x168e31687c28a13 0x4a330c2290d1d 0x1062344c1491736 0x374518468f8b3a)) (q (w 0x1ad6061892a8d63 0x2a7a3a7c3e10ad9 0x190c1c789d70a76 0x1ca423c86a88a77) (w 0x2afa23cc5f1020a 0x1ca6263859707da 0x1f9640981db063d 0x1fe63418b0f0d41)))) (q (q (q (w 0x151a061c0c315a9 0x16646174869812a 0x16344be48ab89a2 0xd7c1028340918f) (w 0x246e102832c919f 0x2022495c0bd0659 0x17450c87e30a76 0x24be0f789908a77)) (q (w 0x282c04882b917c9 0x1fe24adc3ad075e 0xf7c01a47f983b6 0x11e0238b2e87bf) (w 0x258e06a80dd0e21 0xe2c1d588690d41 0x11244ad86ff162a 0x197406586450c8e))) (q (q (w 0x264454d89e515be 0x20e4185897b1312 0x25be40884d10a16 0xe2c32384491625) (w 0x2a6c4f28adf0cba 0x25ee268850b11fa 0x3034107806d07bd 0xa1413f8711172a)) (q (w 0xde42e281450296 0x20ac3ee80db06f6 0x142c08887870832 0x166c33a87ff09a2) (w 0x25bc3ea862d1096 0x1fac421897b0f7a 0x14ec41c881100ba 0x16cc16b88bc87bf))))) (q (q (q (q (w 0x20ac58a87bd00c2 0x2f3c32383d30bae 0x2a6c4f2865d16ba 0x212c1ef87a306be) (w 0x13444b787d50c5a 0x1fac41c88430a16 0x17629d881100ba 0x843d680a712b5)) (q (w 0x2cd45e08b1487bf 0x2ef458a441995be 0x13443b2453b95be 0x147433447ad89ba) (w 0xc0443748398c9a 0x78437b48bd91f2 0x2cec08f495b83d2 0x25ee59a8bc092df))) (q (q (w 0x11f402786990e15 0x4840478a4f080a 0x13e269849d0a8e 0x2212202c2c30af1) (w 0x134e35489b90e16 0x20c234cc2231645 0x1674617470b85be 0xb4616888729063)) (q (w 0x1952442c5d50ca9 0x179430a497d8b9e 0x26961088c409313 0x12724ddc0c71499) (w 0x2384333492b9256 0x68c35048e18fc2 0x73c21c8152937b 0xd141bd837901fa)))) (q (q (q (w 0xcb406d80dd068e 0x1c3a06ec5030f62 0x1c3e3c4820f03fe 0x8140fd820b0e19) (w 0x130459c470f8e1e 0x173442744c1890a 0x27360698c34938f 0x21a4fbc05b0279)) (q (w 0x28262d9892316ce 0x2ee08181430175 0x248c504823904cd 0x12412c41038b66) (w 0x28b60ce8a808287 0x28c65c380710d11 0x22120cec19d1379 0x140c38748858a1e))) (q (q (w 0x2abc19e49bd81ba 0xe40848086947b 0x293618883208213 0x912527c05b04c9) (w 0xd741a04245859e 0x273606d89cc94d3 0x1fba505c3951415 0x18f44c047ef86a6)) (q (w 0x246602f89189303 0x140a260c63d0981 0xe544d14a7b86a6 0x2a061ca8b989347) (w 0x311a54fc00f18d1 0x16443304ab38c72 0x19860028c5e8b23 0x3724d2c0051349)))))) (q (q (q (q (q (w 0x1f745cf40dd86a6 0x2aee2678bce956f 0x2a4a494c63d1251 0x18f43944a938f62) (w 0x11e623584788e53 0x134a151c07d0545 0x12fc55944d3951a 0x164631f8590951b)) (q (w 0x30ba14ac6490529 0x10cc15144cf899e 0x10ce16d897a8547 0xcf23fcc1ed0ff1) (w 0x60e0c1817f120a 0x5e451c86230679 0x25ee2ea856082f3 0x10fa450ca7b1141))) (q (q (w 0x112c4b84ab3879a 0x11e021804692e3 0xf0a55fc1db10c1 0x122c2544acf8066) (w 0x2ea405f837695ab 0x18ec4704af59612 0x17642e989aa91c3 0x2b12581c5051603)) (q (w 0x24544eb844b09d6 0x2c3e2f1856c958b 0x132a589c0490e15 0x143c37b44cb8a42) (w 0x26f61a989bc969b 0x7d60f481df03e9 0x1d925aac0611191 0x197c1d4805d1432)))) (q (q (q (w 0x1400b4b618c5e 0x141c5504b63801a 0xd7c2d98b548a0f 0x2d56461883e9543) (w 0x219a587c3dd161d 0x7b41924b658fca 0x2dce5b280cb16cf 0x2baa145c28b06f1)) (q (w 0x2bae002806d041e 0x1582158c06d0561 0x141c3828565164e 0x2c9e1a881028acb) (w 0x31420e8c23303a1 0x241a119ca27145a 0x1e2213ac31904ea 0xc6639a876f11f2))) (q (q (w 0x9fc3ba873b0c35 0xaac1a8837b0c37 0x2caa513c205065a 0x1c4c1d380eb0a4e) (w 0x28b61b686ff0dc2 0x18ac1998a271549 0x19642e685bb0922 0x2f45ae86450cae)) (q (w 0x289c2878a2c944f 0x11245164b878112 0x13645c389e50cba 0x47c48e8089144e) (w 0x28641d882d7011a 0x27b43dd4a2789b2 0x186c1bc4a2d8f4e 0x814196835106f6))))) (q (q (q (q (w 0x289c3188635145a 0xec230dc089017a 0x22430d831905ca 0x2cbc2a981c88633) (w 0x30444c8b23155e 0x143c2a9c6a1018e 0x186e1bc827103a6 0x279432e84490aa5)) (q (w 0x74c1bc82710c36 0x21641258369065a 0xec4492832f123a 0xdb450c83a90222) (w 0xc6618c84d9017a 0x143c2a9c3d313c9 0x289e0c48b2a8c37 0x112434543198632))) (q (q (w 0x196432e89e50c8a 0x7244304a2d923a 0x2f6a0e4c91d11f6 0xc6445f4b8784f6) (w 0x22fe15d83b08633 0x143c21943198632 0x197422484329717 0xe3448e8b8b13ca)) (q (w 0x1bfc3704b8b89b2 0x101c5f54b99874e 0x1bac1ec82310be6 0x740e486cd0e4e) (w 0x46c3cc842d12d2 0x2e644f28185023e 0x17642eb82970526 0x196432e86170c3e)))) (q (q (q (w 0xdb448e8b350a16 0x286416f8b8b09b2 0x8c645f83b10632 0x2b4214bc5d90cb9) (w 0x143c14b43198b92 0x8c60d38230880f 0x2baa2e4c6470c55 0x18cc57746178bce)) (q (w 0x13640d38a4a917f 0x191458f42318462 0x247432c89e5012a 0x142c26c854714c6) (w 0xe2c1c68aef834e 0x19d411887f30fae 0xe9c51686e4963f 0x289c28584d91432))) (q (q (w 0xe9e0d38a630576 0x2c7c19782310fe6 0x262c3df42318cea 0x1b6c3e48aee8dcb) (w 0x8c4372838b071a 0x1b9648e88608db7 0x1f2436d832f074d 0x8c64c586750462)) (q (w 0x10ca1d3c8151729 0x21c2219c407123a 0x2bfc06842318462 0x1ec41a887348db7) (w 0x19645a686568f63 0x247430f85490a9e 0x1a3457a88588f93 0x108e02f84228fe7))))))) (q (q (q (q (q (q (w 0x289e185830d0fad 0x105625d841507f1 0x21a25dc4811295 0x18b43e9485790ae) (w 0x81c01a494b9092 0x14b40a34aef80a6 0x21cc0348086828f 0x37c06b87108a5b)) (q (w 0x246e1a8891a90e7 0x2d9258fc1f1168d 0x19625a3c321017e 0x2c2431189690a0a) (w 0x204c5a34b4d863e 0x25a43238b1a968f 0x2e662eb883e9717 0x27625cdc1fd04cd))) (q (q (w 0x177c00549d9847a 0xb8c5998870973f 0xde2599c1a70762 0x2ef633883450632) (w 0x8c43da882d1665 0x272c20085609667 0x20fc5cc811f0a92 0x208c13785930b5e)) (q (w 0x8743188b2700a6 0x3944208c5d0e5a 0x27b44f98949068a 0x2754183807d068e) (w 0x8c43d8835113ea 0x2afa029c4dd034e 0x2d3406280bf0a0a 0x62452e84430a82)))) (q (q (q (w 0x31443a47b1834e 0x1ec43468925168e 0xb8c16d8871166a 0x1ec626e81a70762) (w 0x5d449489191339 0x2fea48cc92515f2 0x195c32c86a10bb2 0x39448c8649147e)) (q (w 0x27b41a3884107f6 0xec417182db10e2 0x27d459a883d09ca 0x1ec43e6835100a6) (w 0x2ccc3f181a709ba 0x8c4088882d0f6a 0xb6c1d640538cbe 0x2c2248cc38b0f63))) (q (q (w 0x18aa4cecb4703da 0x68c62849cb815a 0x11ac5da85f28347 0x27560bd8c0088d7) (w 0x18cc1f685930af5 0x297660f805c93db 0xd12213c5ad084d 0x16bc1374abf8396)) (q (w 0xadc149885895f3 0x195c1b78177075a 0x175c42d42938c92 0x1ea446a87fa9667) (w 0x1ee25a3c6590c92 0x24ca5a6cb5d166a 0x2e662cd81e50bae 0x22624c6c0391319))))) (q (q (q (q (w 0x197432c84450c8a 0x15040c48a4b0a8e 0x26225dac1a709ba 0x8d454f49898b5e) (w 0x129c07789e0953f 0x3540994bc18952 0x1c00880f70436 0xdbc160866681ef)) (q (w 0x156c4e5421b8736 0x195c0f881df019e 0x192433a886510ea 0x5ca0f8c395061a) (w 0x2bac0368be3031a 0x25ae4b58b408583 0x2f3e14287c5055d 0x2cd432e850d12d1))) (q (q (w 0x2f6629084ac97a3 0x26fc3338ac50759 0x26fe1c486430c5e 0x25f2562cacb0efd) (w 0xb1c594497d8c8a 0x8a45e68591067e 0x17e42c8880e9653 0x8745fe4bdb8bd6)) (q (w 0x165c0a14be5901e 0x234606388d08287 0x18aa5f5c8650fd9 0x143c24b4bfb8c92) (w 0x17a42f088069803 0x2aae3278aaa8bc3 0xc7a603c0211609 0x6fc4874a27944e)))) (q (q (q (w 0x1f844838667014e 0x86c0108399106e 0x7040548902921f 0x241c1b886670b86) (w 0x3ca10dc21b0042 0x3ce19f833b030a 0x11dc3418043081d 0x10e3fa88990d42)) (q (w 0x12e2207c5b10e9d 0x25a2091c12f0246 0x4be59a8407123a 0x284c065874f96ca) (w 0x1d7c15887328feb 0x202a158c7dd0d12 0x18c4319880f0e7a 0x240e276862a8ebf))) (q (q (w 0x241e03085ab04d5 0x5b403681490e65 0x2b84605c7dd02e6 0x3072570c7dd0852) (w 0x1eac39f8ae111ae 0x2b860f48beb16ae 0x2b843ae892d1011 0x284c3724ae183d2)) (q (w 0x293605f8a4c8dcb 0x1eac404850b13b9 0x30862dd862a97d7 0x1f7410885c50e65) (w 0xac41f184609847 0x1b40b8814b0bc2 0x151c23a85c50e66 0x5c63ee8c0b0336)))))) (q (q (q (q (q (w 0x139c07283f90971 0xf641fe89410b42 0x202c42f856d0dda 0x75c2e683c70892) (w 0x1274458875d03ce 0x2f421485130e02 0x1f7435a8c2302e2 0x202447a80750a16)) (q (w 0x5c65f58ae1101a 0x5c60b884d11011 0xcfc16380ed0085 0x189c2a8854f1342) (w 0x27b44e0857d0a46 0x18cc11483ed0e52 0x8a407a40438b3e 0xf342b240f59112))) (q (q (w 0x25412d42b1910a 0xf8e0d280450a8e 0x134c4dc819f1655 0xaec5f044298a16) (w 0xf8c2148ac70cce 0x25f415885650abe 0x20342cd87df110a 0x1743ae87990c5a)) (q (w 0x2014408862f0c86 0x142c26881710f86 0x46452844299012 0x21844338a2b0e0e) (w 0x1e6412a825b043e 0x22c4598421f87c6 0x14fc2a381191456 0xae40e444d389a2)))) (q (q (q (w 0x142c3cc821f056e 0x67c52841c989a2 0x1b5c36e869f0e12 0x151c0cf84d2843f) (w 0x46428f42b789a2 0x28943818a2b0d3e 0xba412d82b708fa 0x157c1f181c9043e)) (q (w 0x166c3cc85650ab2 0x1d7454e850b09a2 0x1f0c1488809100a 0x726214865f02e2) (w 0x83c57581ad044d 0x2f9210fc0db00ae 0x151a113c2551262 0x201c23a84e917a6))) (q (q (w 0xb5c4a38a1d0c1e 0xc6c2b242b7900a 0x134e324855b0abe 0x28740ba827d0a59) (w 0x89c16b82b70556 0x1f644a28bdb09a6 0x1fb41a083530ebe 0x1cfc40287dd03fe)) (q (w 0x166c21485cd0a16 0x5c43e1862d101a 0x1b0a0bac80909a2 0x2cbc0d5825717ba) (w 0x14fc2a3817d0122 0x20145ed860f08ea 0x2704405417d85ae 0x161443083eb07ea))))) (q (q (q (q (w 0x24c410e8221101e 0x18d45ed817d04aa 0x15942af8a7b0fb2 0x20140ba8733014a) (w 0x87c08884290a16 0x18b4406859b0b9a 0x13440b887c31006 0x2f7439141759012)) (q (w 0x2b1c12b85f3011a 0x125a0bec2291262 0x5f40ec855f15b2 0x1cca0bec5910452) (w 0xd4c53d8341157e 0x169c0be880e8357 0x87c0d587d902ea 0x444316880d0b36))) (q (q (w 0x202428584d10392 0x197c0b887c30b9a 0x257a0bac8030852 0x3ec4af417d818e) (w 0x13441ea81eb01f7 0x6ae2cd88090a16 0x173c0d585d502e9 0x5d60b887c3153a)) (q (w 0x1a3a0d5c1710b45 0x72628584d10222 0x5d40d58abb1019 0x175c54e41759012) (w 0x5c43e181750f56 0x5c6404850b0cba 0x195a0bacb1f1611 0x14fa0d5c6591606)))) (q (q (q (w 0x308210fc4c708f6 0x112c1ca86e50922 0x89e43a830d0cb2 0x1c9215bc96b02dd) (w 0x1daa214c20f03fe 0x25c2248c8410462 0x195c32c80af09e2 0x18d419e837102ee)) (q (w 0x5de32483830626 0x304a1efcadf07bd 0x131e1ac80f9188a 0xd6411a8a4f1825) (w 0x147e105872489a7 0x168e06d84c703f6 0x1eec5cc82131091 0x40c27142138852))) (q (q (w 0x16c622813d0202 0x304c2d18c1d00fa 0x36c1a9874d13ea 0x29ec109832c8853) (w 0x1e1406d84290f42 0x10a6407849106a6 0x2c2a248c23116c1 0xd3c19645a38bae)) (q (w 0x2524139c2730852 0x1eea2f0c429069e 0x1e140db8a931732 0x1e84139823f0212) (w 0x29bc18e894b0bc2 0x9ce214834f068e 0x1c9410582130f41 0xd3c4f98273157e)))))))) (q (q (q (q (q (q (q (w 0x192421742138852 0x26bc60f813284e7 0xd3c07c80d500c2 0x10a41a78c3a885f) (w 0x10a22f0c2730ffa 0x147c06e468f94de 0x8d41a380b901f2 0xd3c1bd85e10d1e)) (q (w 0x10a413987fd0426 0x3761ea88668173 0x2852109c2f50771 0x142c42044298b9a) (w 0x178640f884c8a3f 0x11d43048a050a89 0x6bc0db88568c13 0x1464304468f8e62))) (q (q (w 0x1a3c13987fc8c13 0x9ce3a687850bc2 0x183430886090ced 0x17861de8b410bfa) (w 0x28a304c64f1135 0x141432a40298052 0x275c426468f8c8e 0x9ce28f82730cf6)) (q (w 0x191c4f283d31629 0x142c2688a9b0c8a 0x20d431688491082 0x9cc40780b90fd2) (w 0x2c4416e88988a3f 0x20a456f8aa10f42 0x191c4f28abb07a6 0x134454d876b0c8a)))) (q (q (q (w 0x212442082310a16 0x2e43f488350c5a 0x1b0e28f8273101e 0x1eec4208adf0865) (w 0x1fa441a851f0d86 0x2e6139880f0172 0x2ffa139c4d11081 0xec40c2808d003e)) (q (w 0x69c08d8121075e 0x10ce190830f064a 0x157c37281db0ded 0x197418f80210892) (w 0x188c322899313ca 0x210454d850b123a 0x9cc05c87d3106a 0x9ce58882a68173))) (q (q (w 0xa9e33d82ff0bc1 0xdca28fc0c516cd 0x56415745e1861a 0x1b0e5a0896b04fe) (w 0x2dba384c2351735 0x249c609472580aa 0x84c5a047298cf6 0x55c4b542138776)) (q (w 0x1d7e270879682af 0x9ba3b5cb1f12d1 0xc923c2c06106c2 0x19b6065866d004a) (w 0x86a3cbc0e5174d 0x193c487421b8c9e 0x86e1c4821a8f43 0x1d3a3ddc7f50641))))) (q (q (q (q (w 0x54147474f9426 0x1cee4d8873a851f 0x1cb23e9c1b50e35 0x3c002800d09a2) (w 0xf1c21f87488fd3 0x146423a8421096a 0x7242a085470e82 0xf401b80390a16)) (q (w 0x26341af87350fd2 0x726007831d139a 0x7243fac62d0e95 0x20403d819b0376) (w 0x3c002800d0e5a 0x4d44e6871a8393 0x1401b80390392 0x72618e800f001a))) (q (q (w 0xe445881610a81 0x4ea0b0c7e9007a 0xe40e4835d0fa6 0x3c0068005006e) (w 0x1f4e05e88628393 0x1ff639d81c90e72 0x34002850b0e59 0x2bec29d4805801e)) (q (w 0x2e439b89990aee 0x1d2c2d789b311e2 0x1d041e6840307fe 0x146c1e384410842) (w 0x1741b18485087e 0x12d40da87490e66 0x32c28c84750e36 0x1ad40b085410a8e)))) (q (q (q (w 0x66c3fe898d100a 0xf401b87430072 0x1ce41858635065e 0x34002872d0392) (w 0x1763f4873b001e 0xf445881230e91 0x2f409d800f0e5a 0xdc01c805d026a)) (q (w 0x1cb42858005001a 0x1760078005001a 0x48e21b80eb12c1 0x10dc290867b0e21) (w 0x1cec0078005001a 0x1c4447682310e7e 0x3439d84370a42 0x1745b1800f000a))) (q (q (w 0x314569405d801e 0x20402e88a2826b 0x1d2202ec07b0106 0x25ba02ec05d1806) (w 0x127c272407b834a 0x2864352408180ba 0x1d0c0d282c3034e 0x2d8c3968675033e)) (q (w 0xcfc0078005001a 0x20e39d8635067a 0x20c08988630e75 0x1d320b0c00f16c6) (w 0x23a20e4c74b126e 0xec01b835b060a 0x1f7c49b874a86c7 0x95c11488dd0e9a)))))) (q (q (q (q (q (w 0x100e39d803b0e86 0xec2cd85950391 0x18942a78a448393 0x1a8437a83ef0af6) (w 0x8a412c82bb0d52 0x12d639d874310f6 0x2a1c4c782bb04b1 0x1d2c3ef81d9165e)) (q (w 0x100c25a874d126e 0x28ac1b187350392 0xec3a183fd0e5a 0x2043a486350fd2) (w 0x69c39f819f034a 0x1cec0738005001a 0x2d8c04181170226 0x139c0b08739001e))) (q (q (w 0x124510405d80ba 0xf401c89868107 0x2043a4850b0fd2 0x14006872d00ba) (w 0x142c47d403d801e 0x3c002800d0e5a 0xdc452403d807a 0x23412b403b8076)) (q (w 0xd74099405d84aa 0x3c01c8739139a 0xc7a01bc1b5006e 0xc2c01cc32107be) (w 0x3400287330e86 0x20639d8635001e 0x126424b80230811 0x1cec3148315062e)))) (q (q (q (w 0x33451686ac82c3 0x181c0888743014e 0xf543fa41c98a16 0x142c4f24363893a) (w 0x14006872d0fd2 0x8c1b143df801e 0x58419e83df0392 0xf408880810e72)) (q (w 0x343f4872d0a16 0x1cec31a800f000a 0x22641d588688103 0x19743228449162a) (w 0xe341ef8a9b123a 0x1d0c39980810716 0x1cb428587e90e76 0x2060078005001a))) (q (q (w 0x25a401d8ba90e69 0x191422481d30e1a 0x247432e831f0e9e 0x1d0c3368a9b13ca) (w 0x142c39d86b50616 0xf438d8081006e 0x3c00680050e5a 0x168405c40058fd2)) (q (w 0x3e42a80b8801b 0xfea01bc56f07f1 0x17e405c403b8ade 0x2062c080b8807b) (w 0x2e20b0c5870171 0x161405c41c98b06 0x9262b7824886c7 0x11ba123c56f048d))))) (q (q (q (q (w 0x169c05c43df8ade 0xfee2b785b487f3 0x2e2201c5ab0171 0x8f405c44098b52) (w 0x11be2fd80b8847b 0x2e21fac3f50171 0x8dc05c42418482 0x8ee11d80b8846f)) (q (w 0x2e2121c2430171 0x24dc05c44b5918a 0x160649a80b889cb 0x1e522c1c87f0171) (w 0x208405c45858ade 0x120e24180b88b0f 0x2e22d0c5ff0171 0x26cc05c416782ce))) (q (q (w 0x16a659e80b88b4f 0x2e22d5cb450171 0x265405c445988b2 0x17e659f80b88b6b) (w 0x2e22c4c5890171 0x17d405c45fb91e6 0x17fe2b78b9c8beb 0x2e2086c10d0171)) (q (w 0x1cf405c466d982e 0x1cde60c80b88e6b 0x2e239cca070171 0xf2405c473b981e) (w 0x16962d280b88793 0x2e2092c56f0249 0x25cc05c473d971e 0x1d0647080b88e7f)))) (q (q (q (w 0x10523a1c9d90171 0x2ff405c44158ade 0x1d2658380b88adf 0x2e23a5cc090171) (w 0x120421140b9920e 0x191c0fa44238b66 0x196432e831f026a 0x2d745268b5711f6)) (q (w 0x7d6118872c826b 0x1d362928a390a81 0x21a100c2010fb1 0x2fe4159827f0546) (w 0x1b40a2815b12fe 0xa8e002845108b6 0x1f7c515879910c1 0x301c1c287b08e9f))) (q (q (w 0xc7c0ed8321147e 0x13c45804795861a 0x192432b88c1052a 0x68e0d187948f63) (w 0x21a3cac3ef14a5 0x1447c4087800a 0x1fd6002891e8fd3 0xbba166c0050599)) (q (w 0x1439842ef800a 0x57e002815e8e63 0x10c23fec0051039 0x143e24431800a) (w 0x10e600284388f8b 0x10f21e1c0050785 0x144bf443d800a 0x1e4e0028792900b))))))) (q (q (q (q (q (q (w 0x2d02403c0051245 0x14579480f800a 0x207e0028b6c903b 0x11c2410c005115d) (w 0x1439b4471800a 0x20a60028c1e8e6f 0x40a41ac0051179 0x145044103800a)) (q (w 0x21260028b269083 0x2fa2296c0050a59 0x14567484d800a 0x215e0028c1c90ab) (w 0x2f3a43fc00512d5 0x1452e4889800a 0xade00282b69137 0xa9a217c005085d))) (q (q (w 0x1436142a7800a 0x84e00282128d87 0x286a0abc00502ad 0xa1c0e84005800a) (w 0x63c04f808683a3 0x1c1204fc3bb0596 0x552061c0c30196 0x27d4609885700fa)) (q (w 0x21a0aac359098e 0xa1e330818f81fa 0x2082165c23d1695 0x22961b088a38696) (w 0x134032869b0d29 0x162c2c681668d37 0x22f6414813a915f 0xee40d8c1b10fe9)))) (q (q (q (w 0xa7c0a282b6918b 0x15ba46ec7c5100a 0xd844da48e1801a 0x23b616385f291d3) (w 0x2eca479c3550e7d 0x1841fb48f58bae 0x1cde1ac87430e6e 0x245448e84071419)) (q (w 0x190c1898399106e 0x6e60dc89f6880f 0x26b23a1c31317f5 0x46004801101c2) (w 0x2d0a3a4c2370e91 0x23e60fd82370812 0x1bf412c80450d19 0x243e1228378920f))) (q (q (w 0x2da21b2c36504dd 0xe5401c491f8b66 0xd6428140398616 0x21b617b886c9247) (w 0x12ee25d89c70e71 0x20a411c894d135d 0xbe417580868e73 0xbfc1ae8a1e924f)) (q (w 0x88c3778a7e926b 0x25f41e6874f0dfe 0x12643128a2b093a 0x256406082b08933) (w 0xd741db42b19376 0x20741dd474f836a 0x1f1614e87c4903b 0x1bda49bc35d0d61))))) (q (q (q (q (w 0x1f94582476b8ed6 0xb8c5258433018a 0x8cc0d384dd0762 0x21c415d8add1496) (w 0x8ce0d384dd0762 0x149a3a0c3990e81 0xf142bf811f094a 0xb9c2f98077011a)) (q (w 0x1c5c36e8727037e 0x21844cc899d1612 0x14145c5868b085a 0xec443882bb0a1a) (w 0x292c21980c5149a 0x1de0d384dd072a 0x191c222899d0ded 0x19642a38b51026a))) (q (q (w 0xec443880770cba 0x1de26e81a71496 0x292c5a8850d1631 0xb9e2668b38826b) (w 0x23a2219c4df151d 0x142c29f44a5860a 0x11a4232882d09a2 0x10ce2cf843288cb)) (q (w 0x203a234c3f502c1 0x23c2293c73112aa 0x1fc44d457f8b5e 0x182631d86088e2f) (w 0x6e2398c63b1555 0x16cc25241b986c2 0x18e631c8bd8894b 0x1cfa3f2c3571189)))) (q (q (q (w 0xd8439c473f86c2 0x60e31d81828e73 0xb9a041c5970105 0x5ec0bc42e78c7a) (w 0x5ee1d4884c82f3 0x3d22cbc24b00a5 0xea400240f588ce 0x119e3208bc0800b)) (q (w 0x13ea31ec6370cc9 0x18fc59444fb8c76 0x18ee31d87a08c83 0x1eaa332c24506c5) (w 0x14b23d0c7550462 0xa0c0b4828f028e 0xaac159894704fa 0x1f740ff8b610eda))) (q (q (w 0x8c406f80d7002e 0x66c36d414781b6 0x1f743ad86490762 0xb5c06f80d7002e) (w 0x8c406d8753028e 0x1d6a0a3c14705f6 0x35c00b87dd10b6 0x173406d823101be)) (q (w 0x51e06d87a1028e 0x1f743f686490f65 0x1e8406b80df0e66 0x2fea141c0db028e) (w 0x121426c849b0ab2 0x2b8c3ec83130c66 0x2f4405862d101a 0x1ccc3ee87ed0eba)))))) (q (q (q (q (q (w 0x36c3d080d701be 0x21a147c283028e 0x5a413e84ff0a56 0xacc155815d00d2) (w 0x7fc4548a1d14b6 0x173406b80df0e66 0x36c3d08283051e 0xbbc159415d828e)) (q (w 0x7fc50e8a5a8507 0x5740b88790851f 0xcd42bd415d828e 0x1f944ed452b8c4e) (w 0x85600a82148a5b 0x592123c1cb048d 0x1f8441b85150442 0x1456232892482cb))) (q (q (w 0x266236dc465131d 0x1194346473388ca 0x1f9623289688d1b 0x1e234fc4650d3d) (w 0x1194350407988ca 0x1aa623286a88d43 0x1bfa416c4651355 0x119434546ff88ca)) (q (w 0x1a0623286808d17 0x2262216c4650859 0x119437b484d88ca 0x1f6e23287da8def) (w 0x1a92128c46504a1 0x119455c46a588ca 0x226e2328b149133 0x2c6a474c465165d)))) (q (q (q (w 0x11945c048f188ca 0x25062328b84924b 0x1b0230ec4650c39 0x11940e146c188ca) (w 0x115623284548387 0x2ba2382c4650e09 0x119420c494b88ca 0x2536232895a8833)) (q (w 0x216229dc4650a75 0x11943fc485988ca 0x676232819c8ff3 0x2182023c465008d) (w 0x1194580486188ca 0x1596232856492ab 0xa4a3e4c4650f91 0x1194512429388ca))) (q (q (w 0x1906232864092b3 0x2f42097c465025d 0x1194372495b88ca 0x10e23280428dcb) (w 0x68a139c46504e5 0x11943d841a388ca 0x89e23282268f63 0x1fca0bbc46502ed)) (q (w 0x11940d547f388ca 0x30e23280c28357 0x101a3ddc4650f75 0x1194483440788ca) (w 0xe62328038920f 0xac224cc4650931 0x11943b542b188ca 0x11962328b8a8ed7))))) (q (q (q (q (w 0x1f924afc8c10fed 0xf5e1eb86eb8dd6 0x1f3a4b0c62d0fa9 0xe4c3f949698c5a) (w 0x69c1d88b110722 0x1f321c8c23310e2 0x230c3da43938c5a 0x112c2dc86f68fe7)) (q (w 0x25be39185f092d7 0x5b40b981491871 0x2e7c57549718fba 0x1cb45f1818d0c2e) (w 0x2b2c40a89711462 0x15544e549738fba 0x25c22aac42d10c2 0x2b419049719852))) (q (q (w 0x2c7c2ad83110c56 0x17c13440ad872a 0x60405483b480bf 0x25342de85e106de) (w 0x1dfa0c0c02103ae 0x7c43fb836f906a 0x102441f85cf00ee 0x17340e9879b0b5e)) (q (w 0xd6445c826e83e3 0x18ac2508a42906b 0x47c2de85bb0bc2 0x21643b583c5011a) (w 0xe1c282850d017e 0x196419083b1070a 0x1d943d681a710e2 0x1fdc1868649106a)))) (q (q (q (w 0x74c1ca81f106de 0x1e6c17d82910b9a 0xa4a0f8c7e30cbe 0xdbe5f883af0122) (w 0x12862f385df0ef5 0x21f42dec1b50efd 0x25fe1b383b8929b 0xcbc12582ff129a)) (q (w 0xb8436d494d863a 0x50c44881e305b2 0x261e11480490106 0x26361ae85bd077d) (w 0x1ed2153c2a70efd 0x18b43e6894d13ce 0x18ac059833e929b 0x190c2f68925062e))) (q (q (w 0x1584274866f1086 0x18342e684a114c2 0x29e42f587b505fe 0x8a42ca86310b22) (w 0x152412583fb1046 0x1dfa337c94d107e 0xaf4426485d90ba 0x2443338a390b72)) (q (w 0x190c31783af075a 0x202448a86590896 0xe0c0f8494d8c86 0xebc432885b04e6) (w 0x69c19080bf147e 0x210c0f8c7b5061a 0x9cc1c4894c84e7 0xaca139c4e90752))))))))) (q (q (q (q (q (q (q (q (w 0x171422d872d041e 0x1284141438992e6 0x1dec13f808700d6 0x13f40ca8379050a) (w 0xe243bf428386f6 0x1ac3ee8283053a 0x1dec0ca827f010e 0xdec27e8379050a)) (q (w 0x1cb40a4877e8507 0xa0e1418672853b 0x210c3bf89fd12e5 0x233c3bf42838506) (w 0xa0c42d87f68713 0x20761a7881c929b 0x288c41182fb12e9 0x25d655685570b32))) (q (q (w 0x1ca168c2d1055d 0xf04015809902c6 0x8141ad8bc90566 0x18b44ba8a2305fe) (w 0x1ce4a685cd0b16 0x59c2f586671085 0x16f41e040998c1a 0xfe454a876506ba)) (q (w 0x25342e682ff0132 0x58e14187f70c92 0xf4412d80950815 0x1bcc03c800303d6) (w 0xfcc1e88bec8007 0x11d44c284330822 0xf449a86110eca 0x1c9c2f886671086)))) (q (q (q (w 0x5fc05780470006 0x18b441f85cf067a 0x8844a283f91046 0xbfc04c84090f36) (w 0x58c19d85cd0c92 0x25340bb880900e6 0xa0c3fb83130c6a 0x199c2d088428007)) (q (w 0x1c8427485f10ef6 0x1b543698071085a 0xdd41388279055e 0x1e6c4a282210006) (w 0x2642ea85cf0812 0xa4431682ff107e 0x202419d86490b9a 0xc4c31a894d02ee))) (q (q (w 0xe14187f70efe 0x66c039c47515e1 0xef430886770f5a 0x210c17f8935007a) (w 0x5dc40480030732 0x25342e682830fee 0x2663d682a68007 0x1e6c04c84731085)) (q (w 0xa0c3fb886d131a 0xbfc001894d0b9a 0xc0bb88088007 0xe3f182830fee) (w 0x99c04281cf11d5 0x16cc42482ab0c1a 0xa0c102835105f6 0x266001894d0b9a))))) (q (q (q (q (w 0xa3a0b1c3530681 0x21341d884e905ae 0x34451f8a990336 0x28ec0ff81630eca) (w 0x141442641638fee 0x28ec3b28a3f1532 0xb043968a7b0fee 0x20fc2e781631596)) (q (w 0x14042e681638c5a 0x253432486590896 0x1fdc00180990f36 0x1dfa04cc77f0506) (w 0x1964280844b02c6 0xc324894d0b9a 0x2f9a0b1c2830fee 0x8145658069046a))) (q (q (w 0x2641c4877f06a2 0xbec159891b1796 0x58c3cd82050006 0x99a04cc94d0b9a) (w 0xd4411e840905f6 0x26fc4214163840a 0x264404417f8b52 0x26440e877e8133)) (q (w 0x260441f40038006 0x249407684aa8133 0x195c5ae86210c8e 0x152431885d70ac2) (w 0x8ac1f684cd0b1a 0x1f8c00187b50132 0x148431e4099907e 0xc3f941cf899a)))) (q (q (q (w 0x2c4c3b24235907e 0xd441a982838f36 0xa3c5668980851f 0x26441f80030f6a) (w 0x29bc10e89ec851f 0x152404c828f1012 0x2ef43fb4099907e 0x230c32b88430c92)) (q (w 0x20fc00187b50bae 0xd4c1418808851f 0x1ed4147834f06a2 0x1062141c83f0006) (w 0x195c2b086470796 0x1ed42a485d71232 0x163414187e30006 0x42c196428f907e))) (q (q (w 0x175c5c981d309ce 0xdc41f80030f6a 0x1f8c337879b06b6 0xff404c883d0506) (w 0x217201bc28f1012 0x19bc3cd8037060a 0xa0c3f1828f1012 0xde1fe8099107a)) (q (w 0x20fa04cc5b31201 0x42e00187b5175e 0x9bc04381d30975 0xd7c03088070132) (w 0x20fc085879b0b66 0x1dfa04cc0371046 0xd7c62e80f7035a 0xfa430540f780c2)))))) (q (q (q (q (q (w 0x15e42bd85eb07d6 0x8744f482490012 0xd7c03080f704d6 0x152431880030b66) (w 0xdc411883f0b1a 0x1e6a004c099010a 0x2600480998216 0x317447f842f0491)) (q (w 0x12943c288d30c26 0x1e6c2d98061060a 0x2d84404835d0216 0xdc41180091086) (w 0x17f45bf40098222 0x9b40e98249109e 0x1842d9891f11a6 0x3dc302867081ef))) (q (q (w 0x20fc1af82351086 0x26401b88230012 0x42c609879a8133 0x208c00484810132) (w 0x8d44214009806e 0xc140298808806f 0x1e6c00487650006 0xc0294099806e)) (q (w 0xdc3cd80090eca 0xd6c04c83b88013 0x42c3cd80091012 0xde5cc879a8013) (w 0xb845db80a70df9 0x14e42687e5133e 0x1ed45aa85a91085 0xe31680090006)))) (q (q (q (w 0x1f8a004c9551755 0x33c0aa80a71502 0x1dfc05e87f70eca 0x304c0d187648133) (w 0xc1c3da8bf10fc6 0xc3e682d705f6 0x17dc5f9884281ef 0x113c208877b0232)) (q (w 0x262430683c708ea 0x1ed413985e50afe 0x208c2d78a950346 0xc3e6830d0642) (w 0x5561c180388217 0x42c3b288350fc6 0x208c2c9886503a6 0x3dc2d780030f9a))) (q (q (w 0x87450587e28217 0x1f340e98269106a 0x1d9403085af0006 0x8d600187cd10ca) (w 0x8343968c29098d 0x1f8c41a83591196 0x16bc3bf82350706 0x42c07b876500c2)) (q (w 0xc0d187cc81ef 0x7c430e88428217 0xc3e680f70216 0xc04c87cc81ef) (w 0x197c5ae80768133 0x1f343cd80f7107e 0x86c421410b8006 0x77c3da80990216))))) (q (q (q (q (w 0xc8443288830042 0xe543cd80f7107e 0xc3e687f7061a 0x1c7436882788133) (w 0x10ac27885db0bc2 0x230442d844b0302 0x221c4bb81d70c92 0x2641908a3b10ca)) (q (w 0xc3e687f7061a 0x3de2c98ae68133 0x1692085c74b0f35 0x5fa086c10d01f2) (w 0xeb204cc7f70132 0x2c4434682dd0716 0x1eec3b5417f95be 0x23ec3228449063e))) (q (q (w 0x247432c89e50cba 0x284c5b941a39426 0x94011832483bf 0x311405d808683e3) (w 0x68a05dc0f901a6 0x8d6285821b89a2 0x211a094c6ff0251 0x18cc096823d1272)) (q (w 0x1ef2139c35f0c62 0xf343c388cf0b46 0x210c316884b0b32 0x233c2eb87bc84f3) (w 0x1e1c141c62d1096 0x212c1af8a74851f 0xa3c3c380db0c5a 0x142c4b38846851f)))) (q (q (q (w 0x8ec46642a789c2 0x201c06a8b528477 0xd7c05c826d08ae 0x212c2c6858b00c2) (w 0x1c5c04340b98c5a 0x8dc4b18b53027a 0x163411d82730172 0x1842c5862d1096)) (q (w 0x210c14782a706be 0x2ac205cc2791056 0x210c316884b0aba 0xcac49e40b98172) (w 0xd7c06d82830f66 0x1e1c421862d1096 0x134442140b98172 0x244423540b98172))) (q (q (w 0x15dc4858187058a 0xf3426089e31302 0x1c120c3c3ed0a92 0x175c2b386251802) (w 0xcb45e481d30f7a 0x237c05e80c70182 0x8c4408835b0a0e 0x8da11dc0b90eda)) (q (w 0x16cc5a1887307be 0x22a410282ab1792 0x20442e685d70f7a 0xcb405e888084e7) (w 0x1db4118881106b6 0x171422b42798172 0x9cc42d87ff04f2 0xf3441582310f0e))))))) (q (q (q (q (q (q (w 0x26a405c876d0476 0x210c05c876d09b2 0x81459987bc8477 0x64c3ff862d1096) (w 0x64e408823b0f0e 0x64c196894910e5 0x64e11d83510f0e 0x1db40c982311085)) (q (w 0x1d442140b98172 0x5ac15b88730faa 0x22220c9c7dd1022 0x7ac4c1423b8bbe) (w 0x1b42e2871084e7 0x1c4213cc7dd0566 0xa0e3ee81490546 0x1f1436183a90325))) (q (q (w 0x52c1418b948327 0xdf415081928507 0xbfc13c41938506 0x13e45d141938326) (w 0x64e0c9845b172a 0x52c13f84711729 0x21fc0c6880f02b2 0x21a0c6c193156e)) (q (w 0xacc13f84530146 0x1c440178bf9004e 0x1c40b78149028a 0x6340ab83a70fba) (w 0x8ea013c19311ba 0x10ec344871100da 0x9e3ee8027086a 0x28e17e80670565)))) (q (q (q (w 0x158415283d310c1 0x25f453086550c3e 0x76418a88e282af 0xcea0c6c8670e0a) (w 0x71c110827b057e 0x1f9443086d5031a 0x25f40ab85d5085a 0x39c1108682831b)) (q (w 0x39e5578a3d0676 0x1a3436d86f10f29 0x22da0c9c0eb01d2 0x11920e3c1e7018a) (w 0x173c18f8b4915da 0x22a441d423b9266 0xea43d9850b0bae 0xf1213cc4c30c86))) (q (q (w 0x148425b827b8a42 0xa3e2dc86568507 0x1c9c4a58a830be2 0xa0c36080790886) (w 0x167c29080eb066e 0xe7c1d084c90086 0x7ac3c14283871e 0xa86174800d04b6)) (q (w 0xa8400685d10f05 0x23a436b87270be2 0xa86023869f00f2 0x111c012828f10c1) (w 0x9ec10f841104b6 0x17ac1b182a108f6 0x2a0c10e8221008e 0x1884246848b067e))))) (q (q (q (q (w 0xe7c14184a90c52 0x148431a838f0742 0xfdc26480430b3e 0x41210fc49f07fa) (w 0x14fc13dc411088e 0xcec162804708f2 0x193432580ef01da 0x236c428866b120a)) (q (w 0x18d42cf8043043e 0x25ba021c5210992 0x192c25383f10de2 0x132446d866b0c42) (w 0x24c29f421f8a42 0x87c59d827a8507 0x17ac1f583630b16 0x15d423c853f043a))) (q (q (w 0xcec1628621094e 0x192c42880ef120a 0x132446d864d0cd6 0x8ba10fc5210c6a) (w 0x1044023804b0002 0x252c34986cd088e 0x87c34f807908ce 0xd8c23c858b0a7e)) (q (w 0x87416283eb0aea 0x192c2f5833b094e 0x3bc07686210c9a 0x214446d866b120a) (w 0x132c29084c90c6a 0x187c2b98a828003 0x12e58b812a808f 0x14843128047094d)))) (q (q (q (w 0x12e025833e81db 0x4ae31483330951 0x8a42ca80ed0096 0x34204879e843f) (w 0x162c2f885b90ac6 0x1a0a117c22f037e 0x93c17481e31122 0xa862dc85f084f7)) (q (w 0x150429f80930d81 0xa0e14185408127 0x121424b86fb08cd 0x18d410f42a38506) (w 0x87e00085210992 0x132445f828313c1 0x142c0958a8d18aa 0x14842648635090a))) (q (q (w 0x190c000839f0742 0x18e407586c0854f 0x17b423e83f10a8a 0x1aa442687030dea) (w 0x1f3215bc5210d3e 0x2132160c3fd054e 0x1b0423b80eb15aa 0x1504141853f0b72)) (q (w 0x14842648635142a 0x41cf83a1071e 0xccc28587cc8667 0xb043e386431506) (w 0x148431a8b7c8583 0x20342858ab2866f 0x41c7862d1012 0x104401188e886a3)))))) (q (q (q (q (q (w 0x12a419f853d091a 0x3ac08e811f00f6 0x1d94199859f0092 0x409583a10f36) (w 0x47631a84c90a42 0xa8a021c0430edd 0xd6c08e84c10a16 0x1484264863506ba)) (q (w 0xd4419b8001073e 0x4142e887b48547 0x167c10f8973107e 0x14343cd87f70c5a) (w 0xccc280850b0a0a 0xcdc0008399073e 0x3ac4948482843f 0x203c41d850b0eca))) (q (q (w 0x87c4728305036a 0xd441fe85210992 0x9e43bf421f8546 0x87c021862d0f06) (w 0x14fa021c3510546 0x132445f843f07fe 0x15c42ba804a843f 0xe7c1d089e101da)) (q (w 0x12b4025c5210256 0x3b629080eb00f6 0xfc4377828f0dfd 0x1f9213cc33f0aea) (w 0x11c2df83f10de2 0x141413c84a30c56 0x10c02582830a1a 0x409586430582)))) (q (q (q (w 0x18d429084c916fa 0x11e0b887788087 0x1d3c1bd81450fe9 0x4ae3bf87f71012) (w 0x1d9407580430c71 0xe641c784c90256 0x22fa095c2c10002 0x1324290812b0086)) (q (w 0x270422182b68087 0xe3c290804b0d82 0xa9a025c39f0742 0x4ae290850b043e) (w 0x1c9c125822f06c5 0x18941f585750d9a 0x12b403c811d043a 0x1ec07689a30952))) (q (q (w 0x17ac095876501d6 0xe7c1d0852116fa 0x10c31a84c90002 0x3b63ee897080f7) (w 0x2cd42aa889905cd 0x26440f681db0642 0x6d407687b5125e 0x142c404877f0fee)) (q (w 0xccc280850d0a0a 0xc2c0008399071e 0x14845be864300f6 0x1e6a08ec0430c6a) (w 0x26440f0812b941e 0x6d428080ed0f6a 0x20243bf87f70506 0x2df408e82a70096))))) (q (q (q (q (w 0x41cc838f0a42 0x44402186350992 0x53c1be400180f6 0x195c22483da8097) (w 0x3b611b846880f7 0x23c208ec1df025d 0x195c2e7823b015a 0x4be32c85990a1a)) (q (w 0xd644528739076d 0x6e40c78136829f 0xeda0b8c82906b2 0x254407e818f9042) (w 0x6e611c882906b2 0x97c1a1414f829e 0x4ca0efc14f06b2 0x87e1ac89af1052))) (q (q (w 0x1c42117c9af1179 0x73c42142378e52 0xd6449c883d0e52 0x208c0a782610e7e) (w 0x8be1ac822e8477 0x234a11dc5b30475 0x53c1ac81cb1146 0xec21184e28397)) (q (w 0x5c407e8101010e 0x1cfc019802f043e 0x5c611d8833029e 0x3e410f80d30efd) (w 0x8ec0e581710e5a 0x6e425284e282e3 0x1df40e780f08397 0xb5441440f18f02)))) (q (q (q (w 0x21144e28824843f 0x278c5148b968477 0x87c09e80bd0476 0x74c394852d0c06) (w 0x9b42c5873f0c62 0x6e41ac834b1042 0x13440e5822f01ca 0x53c0fe81cd02e2)) (q (w 0xd2c410826d0b66 0x3c210fc1b906b2 0x53c0e984a50e52 0x6d40b881b90e7e) (w 0x3c60e58359027a 0x6d4078820d0e35 0x3e41ac814f027a 0x3c610f81cb045e))) (q (q (w 0xbc3958a29046d 0x39407c821f01e2 0x5c40a781cb045e 0xbe1ac81b91272) (w 0xd640ef8127076d 0xbe0a7802f04c6 0x21a078c3591291 0x19843be41278472)) (q (w 0x1c9440382f301fa 0x209c07889230dce 0xd642c585930b1a 0x5c602a8b78829f) (w 0x6e626983071825 0x20f20e5c2eb18cd 0xbc40588470922 0x2dc40508b7483bf)))))))) (q (q (q (q (q (q (q (w 0xd641838af88143 0xa1a10fc20d00aa 0x87c609422f86b2 0x8de491872a843f) (w 0x87e1ac8949043e 0xd14211803b0479 0x1cda11dc3591826 0x77e0ef8c1300fa)) (q (w 0x2efc18f89f90161 0x87c42288250222 0x74c62b87cf04bf 0xd6400c880704de) (w 0x234a131c05b00fa 0x304c02d8359060e 0x22b427187ee84db 0x201c02d83590e56))) (q (q (w 0x98a13ccc1300fa 0x1edc1368279000e 0x1e0ef8c13043e 0x1c54f8b7b046d) (w 0x8ec609807d00b6 0x175c4b2400786b2 0x7be0f7825e83bf 0x87c42281df1079)) (q (w 0x1c2d988250812 0x6e60fc81b883bf 0x30ac0368aef045d 0x22e439587810396) (w 0x7e60dc83591246 0x98410383490e55 0x77c3db81b903f2 0x8ba003c359000e)))) (q (q (q (w 0xbec1ac81cb10de 0x15242b085cd0f02 0xbec007891f029e 0xf1c10f884506b2) (w 0xf0c3db88b9000e 0xd64281800710aa 0x21541ac8102801f 0x304c03e80071246)) (q (w 0x87c0f788448207 0x53c19687ce829f 0x8f400783590206 0xf0c018801910aa) (w 0xd641a280071246 0x1e4a983591292 0x4dc099806109c5 0xd643b98857139a))) (q (q (w 0xd0c11c8007093e 0x27d2007c3591166 0x2c9439e403186b2 0x18cc24f83f70f8e) (w 0x284093826a8207 0x232c01d872f041a 0x40c03085b1021a 0x394003849f06b2)) (q (w 0x21a081c0fd01f2 0xc600780fd0062 0x2102086c58f030d 0x61c3e384230066) (w 0xd6439b803b0b1a 0x1f4431980fd093e 0x12fc0818b610faa 0x44400787cd000e))))) (q (q (q (q (w 0x2524397803100fe 0x3e00780f906b2 0x133a018c35313d1 0xce0e9859b0a16) (w 0x2132081c3f91055 0xad42e781279622 0xf1c2108481010e 0x109408188bb109e)) (q (w 0x278c291851b07d6 0xfc319890d079e 0x3e40808a91108e 0x20ac0e9855701ca) (w 0x13442cd80310066 0x1ef201fc8ef0f46 0x1c4437f820f0ba2 0xfac1f8866d0dde))) (q (q (w 0x3e448689e30a36 0x166c1e7863301ca 0xd4c1fc834703a6 0x138442384bd1056) (w 0x16e453941039056 0x1a5434986ff0d3e 0x2b3402e4137809a 0x2a44291851b026e)) (q (w 0x23bc07280f9121a 0x40c2a4884f054a 0x13844238633079e 0x74c019882b007e) (w 0x1e8c2cd83530222 0xfe1a087868067 0x152c34982a50099 0x40e2918b0d0d3e)))) (q (q (q (w 0x26a40198353007d 0xbec48f40339086 0x4de2408766807f 0x2ce05980eb091d) (w 0x130c3aa84b10f6d 0xa0c3a686c0829f 0x147432681311772 0x1c24f8736830f)) (q (w 0x18cc26a8aa5021a 0xd4c3de89e9000e 0x1ebc3d584910f42 0x6e60ae8770821b) (w 0x18b43dc850b1061 0x237a0e5c1d309aa 0x18b405e81df8272 0x4343c481cb065a))) (q (q (w 0x1e841a987af09aa 0x6e4196410d8f4a 0x1c3a0dcc7a106a6 0x72e3d081b914f6) (w 0x95c48682dd0205 0x3941e7805d04aa 0xd141a387b7043a 0x18b43dc859b184a)) (q (w 0x8c40dc81d30396 0xff43d083530f56 0x40e3da87a5021a 0x23da076c40301d9) (w 0xfe4234410d8406 0xb944ea85148373 0x1d1a0e5c2bb0092 0x1a14187831103e2)))))) (q (q (q (q (q (w 0x2cda0f7c31f1692 0x7e65268c65061e 0x17cc16382bd0759 0x2d3c16183ac8407) (w 0x1ed210fc5490af2 0x1ed2081c1030436 0x40e081821b8a16 0xef2117c5270ee1)) (q (w 0x221424c42378fea 0x34432485011162 0x16541d1880f0f52 0x90411f87890c62) (w 0x37c3aa870d1292 0xd143dc877101b6 0x40c196862d017a 0x75c113423b8f6a))) (q (q (w 0xbc432885b0f12 0xc8406580c90eaa 0xc3408187b50c92 0x40462740cb8f4a) (w 0xd12080c7b501ca 0x89e1bc880f059e 0x223c11387f5076d 0x1dc408180cb0f52)) (q (w 0x27e04f83b88197 0xcb2113c23b0195 0x89e11380cb16ee 0x1ed408184d9029d) (w 0x8e440f8770829f 0x40c3c4834504ba 0xfba11dc14f044e 0x1ee42a4857b0dbe)))) (q (q (q (w 0x17415a80cb021a 0xd1410e824704aa 0xea411d824b0b2a 0x53c11381d30206) (w 0x18c44f9849f07fa 0x4241fc8136821b 0xfd41a283470486 0x27cc55f870d021a)) (q (w 0x27a086c14f044e 0x14843de809f8cf6 0x1edc3da8103121a 0x40c53780e5021a) (w 0x295a065c3470196 0x27e43dc410d8b3e 0x4343c4823d041a 0x28a43db89f30e1a))) (q (q (w 0x32c3d781d30f6a 0x89c55f834701ca 0x32e1a2821d029e 0xd1c06581010ea9) (w 0x40c33d852c8197 0x1ed2080c0cb0f7a 0x53c11381d3125a 0xd1a080c1010eaa)) (q (w 0x1e9404fca6f013e 0x40c06587bd0202 0x1d5406488808197 0x40c1a787a506ae) (w 0x4063da814f0196 0x1ba4544819b046d 0x79c0eb8449136e 0x86c10c8799093a))))) (q (q (q (q (w 0xd543c4888f0202 0x21d43d487710aae 0xd5c3aa80c9029e 0x32c3da834f0f4a) (w 0x105c496410d8206 0x1d541aa8789021a 0x40c1a787a506ae 0xdda086c7b50196)) (q (w 0x101400641378192 0x1d34333856d0d1a 0x237c28587bd078e 0x16ec2dc867b133e) (w 0x4341ca80c90c8a 0x1d5408081370b9a 0x1e241a787a506ae 0x53c065810306aa))) (q (q (w 0x143c524410d8f6a 0x4342c5856c8437 0x237c0e989ef078e 0x4dc10d87e50a26) (w 0x32451581010b9a 0xd5c3c487a50eaa 0x53c0658355069e 0x1e22065c1030f6a)) (q (w 0x162c2d7800d112a 0x18d445b81d30ada 0x16ec2e680cb0f4e 0x4062e787b90b72) (w 0x1ee4080862d0f49 0x48c45841018b9e 0x40e06587a707de 0x27e4208801f03e5)))) (q (q (q (w 0x8ac08183cd1212 0x17ac23a85790aee 0x1b1c378860d0c2a 0x4443d08789060a) (w 0x152406587a70c6a 0x40c2d981de8207 0xc1445785570cf6 0x40e08887a10f12)) (q (w 0x1bdc081840902cd 0x4443d085cd060a 0x40e3c4821b0fca 0x1ee431688630f49) (w 0x1ef2086c0cb0f4e 0x8bc3d041038206 0x267c42641238222 0x48c3d48ac1128a))) (q (q (w 0x18d4081821b0f7a 0x40e50c80cb0f4e 0x40608083c711bd 0x4060808a2b0205) (w 0xc5418b80dd0935 0xf42c440dd8c52 0x874110822b0f12 0x219c07980cb0f4e)) (q (w 0x12243db86b30f5e 0x1bdc1e683d50c52 0x237c4cb88b10fca 0x1e9c31a8a2b0436) (w 0x142c3de81010196 0x1bdc2ab81de8207 0x3ca091ca2b0436 0x44cb821d0912))))))) (q (q (q (w 0x1acc3aa8123094a 0x2d843d587e501ba 0x18d4515821b0dee 0x40c08080cb0f4e) (w 0x12240b2818c81bb 0x190c28589970e9a 0x18d42cd8a6b1456 0x3743c480cb0f4e)) (q (w 0x40c515821b0dee 0xc5c56440dd8202 0x18d42ca88948203 0x3742e7810c8207) (w 0x275c3de40dd9102 0x84c33d850b021b 0x2d1a091c35b0ee2 0xcb4387850b0b8a))) (q (q (w 0x92c05e87710c5a 0x37409187a106be 0xe3458886a88247 0x634053833d0716) (w 0x11243248023105a 0x197432c88fb13ca 0x25f42cd80dd123a 0x1eac06587a70c6a)) (w 0x4de55281230f12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523538487),(1,17181352020),(2,869289846576422965),(3,100616656592982),(4,224306412494893),(5,128657491853445),(6,15638241382),(7,6752319071829623316532),(8,58337349278959048456372376),(9,128657491853459),(10,128657491853475),(11,729666712316706840),(19,9371815286988483043454),(20,62870636617056572025176197),(23,106115154387097),(24,100617461948569),(25,76773541869103832089215041),(27,92365755416621),(28,35738289102901),(29,14362927207),(30,17114718310),(31,7416419875081774465177),(33,69824827285556),(35,12885426217),(37,120409073991839),(39,27808429977790580600766468),(41,144297005364057877162003069842875220213785),(46,468396903785332753),(47,70125113921492577663877265),(49,900803498022609028),(57,122609572970528),(58,121501739647029),(59,38085074491510944732348441),(60,222654191878160),(61,11954039653899547746308),(64,130857454583910),(65,3800358072196287201305),(67,11678236816),(73,28413151358205302831038488),(76,140749971292225),(79,1148524020201087157),(80,69218419655869044123377797),(81,8707732492637753712773),(86,14647264293610085326885),(88,3099291723202612600836),(89,119989208389033215431745559),(92,139650124816510),(93,55617339994323174164734099),(97,2048768509300675169246986050641941),(101,12282331180),(103,3099206139966084235268),(104,990894183341555753),(110,774667520123961364),(115,118781315487992128087465988),(118,968384432145981542),(120,100616656674969),(121,688330328327437770552456183826),(122,1744463027303781914697658664108048),(123,4353927053985891147849),(125,31435797966662797806305316),(128,4501537032622934777875),(129,495452590436704297),(130,4095654622005155168302),(132,968374536876777616),(133,1148518517139210280),(134,139649520205868),(135,1004420376862843026),(142,5704687661),(145,6678496066733404233772),(146,128106460422247),(147,32039854976030249744408606),(148,4649079464413601824814),(149,869282699281072168),(150,17047142519),(151,67076987887669),(152,572007186361393184),(154,14610298736321206034464),(155,58035117837526602592460844),(156,8412616112100734443564),(161,3800358068347996520473),(163,58035117770003944061804588),(170,35738087776309),(171,267426484283608803275528544274),(174,7084364962158684577836),(175,6494033124647932264501),(176,127556637737062),(177,824258249222332518),(179,9408902454660233035878),(184,70124486732196270763614341),(186,1787984580960264210),(187,4362559543),(188,572022027553349663),(189,7121222428106892681269),(190,257522056795314166892698214405),(191,217707664826409),(192,20272937941218943932754914324347396117),(193,571991241227755547),(195,314472436684776006897895997464),(199,869295894494970014),(201,160630559239894627827267003932194306654212),(206,1765446791144415257),(209,50583441154101),(213,27381415981),(216,106114751668377),(220,118210990227558),(225,19345137664825822487494672),(227,247727119315181573),(228,130857454321766),(229,20937125966416439450017518172783321113),(231,6789226047682825085001),(232,842269348928454819),(247,3837377677078271795236),(248,4630945797),(250,729663412841750553),(252,16322454126856882780053508),(256,12214337590),(257,1648386740300103745),(266,70730204146705235658997925),(268,414377898519330841),(269,490940743599890452),(271,35667370430758769629077551),(280,5704785945),(281,571992890361094169),(282,696373),(286,100616656707686),(290,100067035119783),(292,819750800901554279),(296,1783460091014864912),(313,3837377653436489867269),(314,571991241496305699),(315,454896001111892003),(317,534974393573084163096935488125231522005008),(321,51683221241873),(324,15772115119),(325,15772115107),(329,2398355985198087471120),(330,32439150157850),(331,6174646317),(334,842262201163087956),(336,1648378493828644910),(338,3837377684775725506565),(344,2474711493702299105891206469779481),(357,100616656592998),(358,131403519107230),(360,72242025639121463295713420),(375,11879686302),(396,131403183644839),(397,4501537032622934810643),(403,1153052362061488304),(405,101167217672229),(412,34088551759894),(420,828762947891437715),(434,4705994452035039537439940606623880),(439,2398355985198423097384),(456,571992890361061401),(457,15368618036),(458,974901),(462,572022027821768727),(465,842274297670336615),(474,3320567072149536391172),(481,108312768168068),(482,51682952486929),(484,8560181062994285076582),(491,32039855012065095822385156),(495,100067035111527),(497,31435465907229230712954897),(498,125358017413317),(499,13423386765),(503,179226167279687),(504,179227241021511),(505,179227241136199),(506,118210990497894),(507,14362935495),(508,15638012006),(509,1049464070926041191),(514,35667370430758769427734575),(515,572003885880107053),(516,15637749862),(519,8707894637617837539461),(522,1049460773397643367),(524,3320756242577218715693),(527,1044961020786090148),(531,8449581673792694001800),(532,15905841244),(536,112710814679172),(539,423386199433338905),(540,120407396073604),(542,56523665410635824920395908),(543,50583374045252),(554,224854490333217),(556,69218936178212807294337126),(558,995408229403304106),(561,869295345208991904),(562,26575978572),(564,1044953324540182630),(565,4649079464410648657936),(566,114912656949392),(567,16040452198),(569,572013781484757033),(584,8523522113),(592,130306759041108),(600,118210453495961),(602,972895730502123622),(610,7896071203610115440665),(626,1031442525658071142),(637,7969961783585560551479),(643,50033685340228),(644,8707705475438841536675),(649,46732801245204),(650,38083487868852574695440400),(651,140200686059680),(655,29140078239749),(659,140200686084253),(660,140203706245335),(661,35667149065308140458106903),(662,140750441865369),(664,139652943790294),(665,122610177982622),(666,139652943790238),(667,139652943757470),(669,3911115109378692669485),(681,454914145805574221),(690,2109620689267213691231374051262468),(695,140203303157862),(704,69217792367483099658092646),(705,8707894634869326946406),(706,109962437927015),(707,8781442908838841098342),(712,495452590638030889),(715,1148512474321395737),(721,57181383196717),(723,140203102093414),(725,129207046316134),(730,1071984269093052518),(738,12550643859),(739,15906726075),(740,531478638207057970),(752,549471593689333786),(760,1648378493627318318),(762,129205167038566),(764,17114341478),(765,999917328266346598),(767,94019519832167),(771,50583441154068),(772,69825297080375),(779,7563980316871830511749),(781,55531243479117),(796,572005537026719766),(797,38385571736290644273176597),(800,255046175499060118203006107657),(818,71939646448133430381445222),(821,69826371108926),(826,696379),(831,30224768984008544149979140),(832,213862125879372),(833,216056316706820),(834,486445941139087396),(835,905318643394617489),(837,220459195646028),(838,217706389553168),(839,884827),(840,10256772556582583205911),(843,3252489),(844,118780762189245011514826773),(845,22972247011919756517253124),(846,3350797),(848,215507366297616),(849,172883715516359266454563899264606765465604),(850,38083524784860919274651664),(851,4501537039771236974642),(852,224853215133712),(853,6899798442230055862412),(855,50583440711703),(856,828761848849571973),(857,3252503),(858,414379549934395411),(859,3350807),(860,3219739),(861,1783474932475453458),(863,3350811),(864,2361390425161636970512),(865,71333744642745472147267741),(869,3252519),(871,3350823),(873,3219755),(877,16624427273292065200537604),(882,3911092591379750338564),(885,178677753790540),(891,4021867644610805334060),(892,6789181034780523896965),(894,982955825293259964260374749202),(895,216061149134924),(896,486439343197167636),(900,70126146975197199670255779),(901,3726571101399275610120),(904,1144003375592931454),(908,1026909785281298532),(909,89070912028804),(911,101167216762901),(914,70126146975193350909665413),(918,89070240825428),(919,810737003167514676),(920,69826370822199),(921,3800475185030400983044),(922,140202162593894),(925,828762947018948710),(928,8559861274430962884663),(929,531478637602889783),(930,455616642335322652947054788693),(932,140199075274854),(933,140200014848102),(934,4686022498754126086175),(935,869294245697265817),(943,64987179224166896868991112),(945,131403183644834),(949,269902968419188923580549472274),(957,128657491853396),(962,70125113998057619821199513),(969,986391133604241540),(971,106115154255895),(972,414379549934166035),(982,1245273),(984,224304331923501),(985,8188166229),(989,46732801359917),(996,56631493304364),(997,1053962173263806516),(1001,9999671349),(1005,166077403320514069659184104464944715677700),(1006,12550774947),(1007,31435797948646747076239365),(1008,69822948237350),(1010,217710416576588),(1012,102815948316816),(1016,414379000178352148),(1018,12953460894),(1020,19647000130799861655388178),(1022,869295345007591577),(1024,14698373267),(1026,106114751766686),(1033,218256615301124),(1034,14698373277),(1035,7416383839136856023180),(1036,13423018073),(1037,981896881503576211),(1040,106114751733918),(1044,106114550341785),(1046,224307486343244),(1047,454914145805574217),(1051,69822948237334),(1052,69826907955262),(1062,3911115109377417396240),(1063,59380540940324),(1065,4058752127206357917737),(1067,95668317429913),(1068,1807988108998335512592),(1069,884795),(1071,224852409729028),(1072,3911115109376611991556),(1073,3691421716),(1074,3959857188),(1075,218255339962372),(1076,414379547518304273),(1077,3984965149814423920681),(1079,8707655931444088512657),(1080,4362584089),(1082,3959857172),(1083,125357748199465),(1084,8560118005452541993105),(1085,463904850171019305),(1086,140750441783456),(1090,67076987985997),(1091,29140413947945),(1093,15772115117),(1094,4058752127205888016406),(1096,3837170490052855488520),(1097,382835107532316680),(1099,572007736117223456),(1101,3911115109378692669488),(1102,833265447134036008),(1103,1049449226176331828),(1104,56221802935651837584375866),(1107,69218419556783805007446152),(1108,97318120980524),(1109,454914145604149284),(1114,828762948495548566),(1115,30240126828564),(1117,56631627382820),(1120,753723),(1121,8523653165),(1122,1153027619828277401),(1123,531485236082286662),(1124,8560118012050081652872),(1127,815246651652546713),(1128,3394597273063909433349),(1129,8560118009301034098824),(1130,6778748973),(1131,12550791341),(1132,12550676639),(1134,8117436689976502100125),(1135,48384216432660),(1136,140203101831270),(1139,1153027618821636249),(1142,1648386740300103743),(1144,26576109674),(1145,106115154387046),(1146,56631627259949),(1148,869294245227552870),(1150,35738289020969),(1153,4501537032623471943730),(1155,17281079596588255268336518619606491154),(1159,102816552386727),(1160,499958389490360388),(1161,999917878961684551),(1162,1040492),(1163,120960977158239),(1164,35737819275309),(1165,824258249222332564),(1166,745557),(1168,140750441873577),(1171,97318390276254),(1173,55617266162268547224084548),(1176,3800484172986323378212),(1177,59380608049188),(1179,869294245495906437),(1181,32439150157865),(1183,486445941139406884),(1184,26576109669),(1185,128655344099495),(1186,531457195314110505),(1187,8707786537483153735837),(1191,11073445941),(1193,118209782292633),(1195,3246955742287815188500),(1196,3911115112128210075664),(1197,217710550794285),(1198,454914145604149268),(1199,12483002452),(1200,139653345689652),(1204,125908443381812),(1205,4095668131704727093292),(1206,463906499706937385),(1209,8117409665079934427220),(1211,55529297059881),(1212,35737148137504),(1213,468429893161033796),(1214,7181475932),(1215,77378373718302819108585624),(1216,463926292795432998),(1219,257522660704686531363129729047),(1221,5704687641),(1224,3691421732),(1229,7248511027),(1231,396339308874858513),(1232,54429986775078),(1233,30240126844950),(1234,1031419433027993733),(1235,6862873371703391887384),(1236,139650124464228),(1243,213857293451268),(1245,3247009785483343634437),(1246,6899906541815251435560),(1249,6174449684),(1252,698235057715132394369278263314),(1255,35666558697448435058401305),(1256,463926291654434857),(1257,3837377677628765667349),(1258,396351403905458184),(1259,1040476),(1262,50581092016169),(1263,55529028624425),(1265,4353827965997123420182),(1266,50583441154116),(1267,30240126902313),(1268,101167351980185),(1269,102265856426024),(1270,463924643527991334),(1272,4362559519),(1273,118209849516179),(1274,101167352111273),(1277,1044961022464073892),(1279,572022031244836955),(1280,486439343197167684),(1281,14832853179),(1285,34088551882790),(1287,106114214789273),(1288,866596112168361791304782577694),(1289,5704687635),(1290,8523710556),(1291,463904850171043881),(1292,1040469),(1295,140200686059696),(1297,125355600715860),(1299,102266795630628),(1301,50033685340180),(1303,101553237231873261553582096),(1305,2474746156930573076588095393259541),(1306,69826907693087),(1307,3505034512886631948292),(1309,35738087710761),(1312,797194311400996900),(1315,3837233542096906035205),(1318,3556974611),(1322,423388398658166816),(1324,468400752277372933),(1327,32644834507276465109377092),(1329,4362469401),(1330,12349530135),(1331,99516003680280),(1332,869294244891959449),(1334,8117346603139205333137),(1336,4353697344013394501654),(1339,8707732492637753811089),(1340,468429893160771625),(1341,100617461899411),(1342,3837377657284981891077),(1345,69827176546391),(1346,30225064149928122012286980),(1349,31433584114150981452881941),(1355,396347005858947080),(1356,35736879570961),(1357,999509),(1359,55617339989819574940057736),(1360,905323042515001497),(1361,3246847647099859902472),(1362,99517345857580),(1363,14905257468874591666192),(1364,38387896044061079367925786),(1367,216057726263300),(1368,884821),(1370,2109588495269298967992738181750792),(1373,6778691657),(1374,12147982436),(1375,101167352029347),(1376,531457195313979417),(1377,486447590608248900),(1378,99516675170388),(1379,499956736397221924),(1384,128654404575399),(1387,3173164278886158188548),(1389,2393537275542229060697059556999172),(1391,4362526751),(1394,178672921362436),(1402,218256615219225),(1403,1067461420562292834),(1406,1026904284635504661),(1407,1810554),(1415,1044961021390299300),(1416,4362412049),(1422,91),(1423,1787984580960362514),(1424,14499672296930857369604),(1425,1769961385082691605),(1429,51682751021081),(1430,4381532824272802590414346522083366),(1434,876589),(1446,15302230123),(1451,6778429485),(1452,486444290798067732),(1453,57181383073837),(1454,876645),(1455,454892702174224403),(1456,8523358232),(1458,1787958192144269316),(1461,828762948428259472),(1473,3837319124235533295624),(1475,49515893028487522547644576202355933219),(1476,423386748383658001),(1478,70125077104573321095487640),(1480,70125113998062017867710609),(1482,1144042962843959422),(1484,6778363945),(1488,628911625031406149845175746576),(1490,463901001746030614),(1491,106115154256022),(1492,1787958191875989522),(1494,827469),(1495,56631627194409),(1496,531454995149824019),(1498,27808614557838352220102672),(1499,396339308874874897),(1500,572024230804963375),(1501,8707655931444424056965),(1505,4353679326865300561939),(1506,1941631),(1507,56631627194404),(1508,869294245496037524),(1509,8707655931444423991429),(1510,463904850170945558),(1514,4538430527368699109414),(1515,29140078370836),(1519,12080635956),(1527,218258830065735),(1528,35738087776304),(1530,15089675361768039424004),(1531,1044961021390069893),(1538,139646432878617),(1542,905319193217540233),(1544,65288783381671362860032133),(1545,100616656593040),(1546,70730204146695338711990296),(1549,974933),(1555,69218567076679453313663109),(1556,729669461565677652),(1570,55616823408919120069165201),(1574,69826908110910),(1589,842273746907742311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9432981010ac9 0x4da0a7c5490ac2 0x143c0a741378a16 0x37424a8aa5029f) (w 0x18d409187890b2a 0x2f0a0b2c0cb0f4e 0x8412b418d862e 0x19241d241df803a)) (q (w 0xcfc3158185058e 0x157c50a899b10f6 0x59409b83a90926 0x219c37185910a92) (w 0x6340ef8aa503b2 0x48c3c482290b2a 0x32c3d3863501ba 0x84e4bd856482cb))) (q (q (w 0x1b6437f8aaf0b91 0x17456385cf05d2 0xf4c0b28931109e 0x15242c882130926) (w 0x16540c681df154a 0x1e2406e86350452 0xea406587a70246 0x59c0864165826e)) (q (w 0x166c09b825505ae 0x37424a81230f12 0x155c09c83f90b9a 0x1cd43db410d82ca) (w 0xcd433389e30f7a 0xa841f8862b0662 0x218439186f50c8e 0x59431a886710be)))) (q (q (q (w 0x32c3d382250442 0x1ef20b2c1230f12 0x190c1ae81b50a2e 0x30408087550ee2) (w 0x173c2ac810d02ca 0x1e9c31a89d3026e 0x48c3c4859b0196 0xf341e980dd0046)) (q (w 0x125449f85570272 0x48c3c4859b01ba 0x32c28584968197 0x1e242cd80dd13a6) (w 0x122410940cb8246 0x29a43aa41018c4a 0x1594060c7710182 0x4dc08084970a1e))) (q (q (w 0x74c09187890b36 0x43606e80cb0042 0x4e632286470fc9 0x157c06088670cb6) (w 0x764086849507a6 0x37406581d30042 0x2a9409b81230f12 0x32e37583d88183)) (q (w 0x30606081a30f49 0x30206ec63b10c9 0x175441640c18a16 0x4ba086c97d0caa) (w 0x134406041238c92 0x60c292818a8183 0x2c7c5c3413781d2 0x1a8434686d30d06))))) (q (q (q (q (w 0xc2c4d18a0b030a 0x84e2e086a682cb 0x1f92060c0c10f69 0x275c056855b1206) (w 0x24542e785d5063e 0xc2c31a82278c86 0x13f40ca8532845f 0xcfc02e8192832b)) (q (w 0x1a0c55782c703b2 0x2ec41f786ef01ce 0x18d4114859113a2 0xe8409b40e78b36) (w 0x193c3a04137833e 0x8ee10e89a2846f 0x10e3df80430f9d 0x2bc27b81ed0769))) (q (q (w 0x9d43348a35063e 0xc2c1ca883706e2 0x24ec3fb40af8c9e 0x20f400087e2847f) (w 0x188c0f6831e8483 0x90e4ad865716ca 0x2182123c2c70809 0x97624b8489090e)) (q (w 0x15242cc85d70ac1 0x1a3c5a6812884bf 0xa442ab85d71186 0x6840d486a08253) (w 0x98e275854484c3 0x4a612f83cb0251 0x14fa135c51d13fd 0x8b2136c4f509de)))) (q (q (q (w 0x14fa0e2c1c5155e 0x1bfa13ac4f309da 0x1bfa136c26d0c8a 0x7143158275166a) (w 0x1004385857907a2 0x4a42bb83ff04da 0x16642a4825f0796 0x151a0e2c4db0c62)) (q (w 0x6a4346426384c6 0x2cd441682630342 0xf2c0e286cb0d9e 0x1524094857707fe) (w 0x18c42cc84db04be 0x10640ee822c8353 0x98413185d71266 0x100438581a90d92))) (q (q (w 0x4a42bb857907fe 0x15242cc863109b6 0xeb2094c25f0796 0x4a416d8549048e) (w 0x1d5a094c6310b32 0x84c37f41a9801e 0x18e20e8062838b 0x2482116c3e312b1)) (q (w 0x1a3c0ab425f86c2 0x1a320abc50b0f32 0xbfc060426d97de 0x1f7c080849684eb) (w 0x9e62ce84d7079a 0x1a82143c41f0181 0xa5a147cbb90506 0x2c7448c84190a1a)))))) (q (q (q (q (q (w 0x174c58e853a852f 0x2f52150cab10bb2 0x10e428842a38c62 0x82406042a58862) (w 0xade31f8b2c854f 0xa6c00d844d0d35 0x2444d401b8532 0x2659a81ab0c8e)) (q (w 0x20a20d5c2310ed1 0xa6e1ae83b711ae 0x2112160c3090c1d 0x166c2c5887708d2) (w 0x18b44c887c685ab 0x874272859f049a 0x26444b442d78452 0x87416a824d05ae))) (q (q (w 0x26444b042d58452 0x26443e642d78002 0xb5412682d685b7 0x8a410e858b0ade) (w 0x8a410e856e849b 0x442542d78b16 0x166c16a824d05ae 0x60c0bc818a849b)) (q (w 0x5e629283a10d5e 0x23742e686c302bd 0x1e120c1c0750f66 0x231a0c5c5b10412) (w 0x8c06542098c62 0x279430386450892 0x32e48e86590cba 0xa4a16ac5e50181)))) (q (q (q (w 0xfe42da429385c6 0x606286818085af 0xb8e189838306dd 0x299a173c2c30a29) (w 0x63456d42eb8b22 0xbfe0c680ce85e7 0x1f24067431783be 0x40c44381df0aa2)) (q (w 0x16545d28321014e 0x1d5c198c30b0452 0xaec36d42eb85d6 0x45408981df156a) (w 0x50c52c8ad68227 0xcd63e4883e8667 0xcd44c382e104d9 0x3ac07483330576))) (q (q (w 0x214c446857d0aa2 0x18d45d881030b22 0x54a136c2290b2a 0x9b417541538f26) (w 0x1aa40ef899e84db 0xcd637786f50d06 0x1ea19bc079154d 0x1bb436281f70192)) (q (w 0x10440ef885f136e 0x124048809512ae 0xcdc1d5895680f7 0x20c4c3807b0226) (w 0xaec07482290b2a 0x1040ef8aa280f7 0x1bbc37a86830d52 0xaec074807b07de))))) (q (q (q (q (w 0x1ee2ca82290666 0x8a42ca80eb1119 0x9b42ab807a8227 0x40c2a888530c3e) (w 0x44c26e857d1762 0x165444682eb0c6a 0x112c426407b8452 0x195c58e86591622)) (q (w 0x8a444681850716 0x214c081854f0c3e 0x74c52041138b2a 0x1e0c0fbca690e9e) (w 0x44c40683310fa2 0x8a42c8807b0222 0x2a6c1c9407b8b2a 0x1ee03d81030c3e))) (q (q (w 0xc7c0c68ba911e1 0x8a431a807b10c6 0x40c2a7861f0c4e 0x40e508854480f7) (w 0xbca001c0030f99 0xc2c18f886303ce 0x4ec05a813c8227 0x44c0eb831e8277)) (q (w 0x75c17f41138616 0x9b643a886503ce 0xaee02283c51569 0xbae4b6867b008d) (w 0x10ac32885c31391 0xaec350846b0d72 0x9ea179c3970626 0x1a8412c82570dba)))) (q (q (q (w 0x45e0d2811700f2 0xbac33b851905e6 0x1ec2f58bb109ba 0xcfc3f0894512da) (w 0x8a4189887b072e 0x96213dc6350b2a 0x22e360808b0122 0x19dc28c87ad0789)) (q (w 0x84c23540918cf6 0x94435987650d22 0x1ec2f582590122 0x9ec3ae833f0fc2) (w 0x2514189887b072e 0x1654114896d0c6a 0x16e4047846a8123 0x1d9428587b30a8e))) (q (q (w 0x18d43f089450c92 0x9ec04580910f5a 0xe5c4a2896d00f6 0x1654114831310f6) (w 0x165408b408f8c6a 0x2cc0e240918452 0x1c54389850d0a16 0x3ac081854704c6)) (q (w 0x11404a8ab48207 0x14e432a85b908d6 0x192404882f30206 0x23c3b68bb109ba) (w 0x1f844a2896d00f6 0xc4c43d8397067e 0x23e31a85950452 0x1f32048c96d008d))))))) (q (q (q (q (q (q (w 0x8a43bf81f704da 0x24408886350b2a 0x302047c675011e 0xb1c50540918552) (w 0x9fc0604095858a 0x45e0bd80c08207 0x2fd2057c399015d 0x21d43d881db03da)) (q (w 0x7c027417b863e 0x324289850b1126 0x13e186817a803f 0x4e20bdc5090181) (w 0x20ba0e2c5d916ca 0x275434641db89aa 0x2f3417082d910ce 0x261c0a1889103c6))) (q (q (w 0x20e11480490106 0x10dc33181890749 0x189c189857b07de 0xb1c37086ef0462) (w 0x1b6c170890683ef 0xb1c0fb833f01d2 0x8a45d881e30d06 0x3ac1f740e983aa)) (q (w 0x3a44d083390af6 0x78c0ea86830dde 0x7da074c2291762 0x64c5e6833f155e) (w 0x95c02e8ac70082 0x1ec26c808301d2 0x18d411485951762 0x9e41e6814e8107)))) (q (q (q (w 0x95456382e881d3 0x1b64111857900ba 0x18c42ca86ff10c2 0x13416e825a829f) (w 0x1bfc34b854704c2 0x11944ac855f07aa 0x19744f28b11123a 0x142c4be85531576)) (q (w 0x3ee28580fa809b 0x75607d871f11bd 0x2f3407289130a55 0xbf406041e390f6) (w 0x81610280c083ef 0x302109c2fb0181 0x844060422385f2 0x83e10780c08423))) (q (q (w 0x3020ffc1ff0181 0x179c0604207840e 0x9b62ef80c084c7 0x30213dc2b30181) (w 0x17a4060427f8556 0x1ae03580c08553 0x302038c0710181 0xab406042ab855e)) (q (w 0xa36148828c855b 0x30210bc291042d 0xa0406042af85ee 0x1b603680c08503) (w 0x302142c2850181 0xc0406042b385da 0xa7e14f80c085c3 0x30213ec27d0181))))) (q (q (q (q (w 0x1a4060406780ce 0xbae45380c080d3 0x302176c8c90181 0x235c06042f38fd2) (w 0xbe64a380c085ef 0x30217dc88b0181 0xa443b142ef85de 0x57e0af80c085fb)) (q (w 0x30217fc7fd0181 0x1174060430190de 0xce621e80c08663 0x3021a0c8050181) (w 0x29dc06043439036 0xd4643e80c08697 0x3021b1c29115a1 0x1f74060436f8df2))) (q (q (w 0xdde5fb80c086e3 0x3021c4cbcb0181 0x1a1c060438d9792 0xe5e4d280c0871f) (w 0xc621d3caa10181 0x185c06043198522 0xed65dd80c08757 0x3021e0c8cf0181)) (q (w 0x29b406043cb9236 0xf6e54f80c0879f 0x302002c0050181 0x160c06043e98bea) (w 0x856148821487db 0x3021f8c9270181 0x1ac406043ff926e 0xa4614885968807)))) (q (q (q (w 0x3020b1c1630181 0xb4406040a38146 0x101625080c085a3 0x302205c9730181) (w 0xfc0604027804e 0x5c60b880c0807f 0x30214dc29b0181 0x62c06041838306)) (q (w 0x5760ae87788183 0x19920c5c1ab1019 0x5a0d5c2ab05a2 0x2e009800b03ea) (w 0x20fa0bec3d502f9 0x8c43ac418b8316 0x29c20fac7d90fc6 0x58a208c3130d5e))) (q (q (w 0x51419c41638b1a 0xc042e283b506f2 0x54005430186f6 0x275454c80f48017) (w 0x10040fc83af023e 0x87c1048579033a 0x7bc10184df01ee 0x1b943418723019e)) (q (w 0x7c418780ab1026 0x22ec192831f0baa 0x2d742a48991109e 0x210a055c3950b1a) (w 0x219c12840f58cea 0x1d84118882281ef 0x676108872c823f 0x220f8c8c50775)))))) (q (q (q (q (q (w 0x2eb409c400988aa 0xc2c10041399282 0x5d409c41f98752 0xbec40a800a82eb) (w 0x5d652681748017 0x21d4460818110b5 0x80e186864910ca 0x1364421421f963a)) (q (w 0x78401387fe84a3 0x219219cc32510ea 0x216c32488c10302 0x7144784181861a) (w 0x90e1218b3516ca 0x3140c087ff004e 0xce652687870672 0x14340c481cb145d))) (q (q (w 0x2ed4346870702fe 0xb741728af5043e 0xce440883b110e2 0x210a0e5c251163a) (w 0x210a0e5c1cb003e 0x166c26e815782ae 0x72c3ea80b90f46 0x72c3ea89a90bae)) (q (w 0xb960e5896084a3 0x166c073822904e5 0x9c03881aa81cf 0x8c4408878704ea) (w 0xfd42d58843172a 0x1e8c41580e707f2 0x9440e587d50172 0x210a0d5c847065e)))) (q (q (q (w 0x212c2cd81ab0562 0x15042e6851b05ca 0x1e8c32385050d1e 0x13740e587d50172) (w 0x27cc38841ab89d2 0xd3c19681ff041e 0x8c45158811017a 0x150428d88471086)) (q (w 0x1f540d587eb0a0a 0x6ae12884dd0396 0x166c13c81d90459 0x19720ecc50b09ba) (w 0x1e6443081d90dee 0x210c4dd850b0a8e 0x94405c87a30356 0x6ae0e587d509ba))) (q (q (w 0x1f54285897d1351 0x210a0e5c8430396 0x110432a8621092e 0x13742868547088a) (w 0xce20d5c1cb0356 0x9dc5d041cb963a 0x22144be810d10be 0x210c28587df0f32)) (q (w 0x204401387ff0c92 0x7642eb815683b3 0x1a820abc59b09ba 0x95c591825b0572) (w 0x141c08c8a330abe 0x9c3ff88431456 0x55c323868f0bae 0x20443c3859b09ba))))) (q (q (q (q (w 0x6ac0cf81a5034e 0x67e13a83b682af 0x18640968a79069e 0x166c0e587d502ae) (w 0x6ac0d388110336 0x2c7c43287fe825b 0x29345ab8139004e 0x4b43d180b90faa)) (q (w 0x6ac3c381a71022 0x2e460287d4825b 0x1e8c0e5896082af 0x2044096884b02ae) (w 0x5fa096c1ab034e 0x11c11887cd15ea 0x340b341578c5a 0x1ec2f5867082cf))) (q (q (w 0x55c33d827502ce 0x25fa0abc12d05aa 0x59e197824b0222 0xba40c98b210db1) (w 0x95c02e82550082 0x16541148635158e 0x2f340c4864080bb 0x2a1419980eb0952)) (q (w 0x18a45d88041049e 0x8a4313857b062a 0xfbc0758bb68083 0x96415e8335066e) (w 0xc542bd8041152e 0x1061148bb10c4e 0x1a940cd85190575 0x61416383bd0cee)))) (q (q (q (w 0xea4020887b067e 0x59c18e85eb0452 0x1ec13a812d0cf6 0x137431a808f0b2a) (w 0xc9c044846c8083 0x2a5c15e83370c26 0xff4024814307f6 0x1262f582290496)) (q (w 0x1ec024804100b9 0x4b433d83a909ba 0x55c09685f904ea 0x14745dc81c28083) (w 0x61c43040499072 0x1dac10c86a280bb 0x13743a686ff051e 0x3ae3f28813072a))) (q (q (w 0x1c9c0b2822b0be1 0xa0c03c86830386 0x147413582c7051e 0x13743a680eb1072) (w 0x3bc1d24079872a 0x2e9450b80950226 0x3ae318807b0452 0xde41ab85ff0689)) (q (w 0xc7c5d486e281df 0x3bc3ba830b01d6 0x1dbc3bb83a90ea2 0x3ae33a8a131316) (w 0x1d42077c1110225 0x140cd80ef1656 0x1ec1148a170cc6 0x1dbc31887750002)))))))) (q (q (q (q (q (q (q (w 0x39463540ef81d6 0x1ddc002819b0236 0x32426c80ef0cea 0x142c26888968227) (w 0x12c417f87810336 0x3ac07781130ea2 0x286450f878681d7 0x3be07582af06c2)) (q (w 0x66c077801f0ea1 0x474075824b022e 0x3be041804081d7 0xd743b787750ea2) (w 0x3ac3b9835b069e 0x25c03184b88227 0x99413380b5024a 0x9ec1c483df0e36))) (q (q (w 0x1c043c085cd04fe 0xe3400880bd0fe2 0x3ac3b982af040a 0x44408984d10a16) (w 0x46077876f065e 0x1d12031c5d71579 0x18c31687830b1a 0x142c07587730022)) (q (w 0x1dd2008c11309a2 0x1dcc0088113013e 0x287a008c78701d6 0x44c3c385170362) (w 0x1dda008c0110ea2 0x29ec3ba84730536 0xcb43b781ff0e36 0x1dcc1ff8011071a)))) (q (q (q (w 0xf5402e409781d6 0x142c26881d50636 0x1c6c0de817b0eee 0xffc13a809701aa) (w 0x15242eb85cf0baa 0x44431687830b1a 0x3ac3b983a90c62 0x1762e680110c86)) (q (w 0x1ddc18981411551 0xdec3ba850b0e9a 0x29405a80b7068e 0x9ec138802b01c2) (w 0x28ac13a864304fe 0x25e3a884d9017a 0x1dbc07080a5029d 0x74c102820f02fa))) (q (q (w 0x28ac34586bd012e 0x3ac3b983a9017a 0x18c4008858d0a92 0x4c204bc75109b2) (w 0x2940a783b70336 0x83c0ff87df0e36 0xe34196876f03a6 0x173c2ea8275012e)) (q (w 0xea42c685490bae 0x173400880eb0ee6 0x2af402e875109b2 0x4202ec0eb0ee6) (w 0x39a02ec05d122a 0x196448e896b01d2 0x404184d9122a 0x1dd43a8859500f6))))) (q (q (q (q (w 0xd6c1a7835d0ede 0x1dcc008864300ba 0x54a008c63101d6 0x29ec1b8840313d2) (w 0x1763b9835306f6 0x8a43be83a70edd 0x1e0c053833f03b6 0x1ab431680cd0eea)) (q (w 0x1ddc345802300ba 0x191c32286070892 0x19644f286230c92 0x1d44318831d00c6) (w 0x142c00887790462 0x440d187728023 0x4655884d10a16 0x1760eb830f063d))) (q (q (w 0x132031c51b14a9 0x1362cd823109a2 0x8d43b9862d0f06 0x442fc40978ef2) (w 0x27c4eb8786813f 0x25e04b809f8a16 0x2d623781030b0d 0x7e00f819b02bd)) (q (w 0x102411e88791825 0x1c6c06a832c816f 0xa841098171040a 0x10243a480b70eea) (w 0x8c43a8835f0022 0x25c3b7809f0ef2 0x27c3bc84910f0e 0x4411a87728023)))) (q (q (q (w 0x25e15780c08023 0x1dfa04fcb1d024d 0x46406740118022 0x25e412d801d0622) (w 0x1740f08bd7110e 0x9ea02ec2df003b 0x21c1a183f100d6 0xdec0818151029a)) (q (w 0x2a6436d406b86f2 0xe2c0eb81e7062e 0x26441148039174a 0xe62ca863110c6) (w 0x9fa056c0ad03dd 0x2cd41eb40b78b9a 0x147c12140c1888e 0xc3411340cd949a))) (q (q (w 0x2e643d140cf8c5e 0x24206ac84b0172 0x1aac17780870206 0x1714388806d041e) (w 0x440a3838f06e2 0x1fac0bb87ff0752 0x210c118876d0066 0x1ffa019c0d50172)) (q (w 0x2044008802701ea 0x21ac30f87b2804f 0x1e8c013859b0bae 0xcc42588430172) (w 0x125c0f58100804f 0x1354019c50b01f6 0x166c013882b079a 0x210c05c87a31096)))))) (q (q (q (q (q (w 0x246416f8008804f 0x18b4013400992f2 0x1f5411a8842804f 0x2a2c4d14027804e) (w 0x2460eb8221116e 0x4205cc0010f39 0xa4c5f840d581b6 0x1e6a070c3130706)) (q (w 0x3ae3a980e98462 0x1e6c33a85270f1d 0x3ae07587910022 0x3a61a780e90f21) (w 0x20e40a086bf0219 0x190c18983991552 0x3bc179878e81df 0xd2c13a827f04e2))) (q (q (w 0x1ecc3cc85cd0bae 0x18bc008879b0a16 0x137409b879f0c86 0xca4074878d06d2) (w 0x1d4c07580270c5a 0x11e023879081d3 0x309a075c06d072d 0xa5c3f1406f80de)) (q (w 0x4cc257810e81df 0x91c33540f5827a 0x24c5dc85ef0c3e 0xc7c0f0879a8127) (w 0x24c3318a1681f7 0xa32049c17900f6 0xf543ed41018592 0x1e7a086c3cd07a6)))) (q (q (q (w 0x20fa087c58d0b2a 0xe6427d41138922 0xc2c06e8874822f 0x4660da801081bb) (w 0x11a208dc6431505 0x1f8442287fb121e 0x120416041258002 0x4b640a8010824f)) (q (w 0x7c2098c2030fed 0x5cc008413386ba 0x51e50c883e827b 0xea432181830021) (w 0x9c33d825e829b 0x54632487fa829f 0x3e445a80bb0021 0x16bc38487250e5a))) (q (q (w 0x19f400140bb86b2 0x2a001c3a90cbe 0xb54153821305f2 0x19f411980110132) (w 0x1e6c088865f0752 0x2e5b083930722 0x20fc5b081750005 0x2f41e540038016)) (q (w 0x2a64046879b0242 0x2d7458e8bad109a 0xe0c1c287e314c6 0x1f3426e81a7070e) (w 0x2e438883f02ea 0x1cb428881450755 0x102c2e28a0306f6 0x2c3fb809986e2))))) (q (q (q (q (w 0x20fc0ba87cd0022 0xdbc1ed872c8017 0x304c1a4807d00b6 0xb6a02dc359047a) (w 0x102413782ed03a6 0x48602d87e30426 0x4e64c88b1f0271 0x1f340a9c3c10021)) (q (w 0x1f8c052813902af 0x1d24396416580b6 0x9c090805502ca 0x29c11d41218006) (w 0x154103886304d2 0x10243a481390e5a 0x9c02d87e30426 0x4841af87cd0006))) (q (q (w 0x29e0058765107e 0x1f3405380a50271 0x16c3f1812106be 0x16e0058765107e) (w 0x1fdc052c5c50021 0x208a053c15702aa 0x8744c08011071e 0xd6400383491826)) (q (w 0x208a053c0a70fc6 0x99401f821d13da 0x3c43968055040e 0x84c2a48359000e) (w 0x6ec07a86788243 0x1014156806d0056 0xb4c4c0883d0a52 0x924411807f010a)))) (q (q (q (w 0x99401f821d07be 0x84c3968055040e 0x1f340aa87f68057 0xac00883c106e2) (w 0x9c05381210fc6 0xd2015c3a90006 0x81c03683b515ee 0xdc43968c2900aa)) (q (w 0x1f340aa87f70022 0x4843f1802b06be 0x16342a480a70426 0x20fc005876500b6) (w 0xc0f480aa8057 0x15604c87cc807f 0x173c51d89f1013d 0x1543fb885b0baa))) (q (q (w 0xac3cd883f007e 0x6cc57f83ce807f 0x16e06d83530e76 0x1f8c02d89770f99) (w 0x16e3fb81770c92 0x6419280b1063d 0xdc402a872d03d2 0x1d9401f805b0b8a)) (q (w 0xac3cd883f0016 0x94060400b8022 0x168c49988d5163a 0x2c2c681290bae) (w 0xc013874b107e 0x64077800a8033 0x2e005883f006e 0x94a00cc03d004d))))))) (q (q (q (q (q (q (w 0x2c4413881a70036 0x19e40ca83810762 0xb5c10e803d05be 0x9c0f088e1007a) (w 0x2c31687cd0006 0xb2c077401b87fa 0xc01382910eca 0x1d9200dc01b0f36)) (q (w 0xc01382910596 0x1f343fb81550fc6 0x1e6a012c00b0c5a 0x6c3fb80251276) (w 0x6e005862d0f9a 0x18b43e6859f00b9 0x6e00d88230016 0x246456f87f91321))) (q (q (w 0x238410e8321031a 0xb2c3f1830b072a 0x6c3cd82910eca 0x18b43e68003004e) (w 0x27417c401b8016 0x1dec39682a900de 0x205417d82f30b8a 0x17140ce402586e2)) (q (w 0x1f8a012c371004a 0x55443a81810216 0x1f340018027163a 0x1cb2015c00b0c5a) (w 0xdc429785c501d6 0x4401587f70cf2 0x6c2d383f7007a 0x6e0058003004e)))) (q (q (q (w 0x19e401bc19506f5 0xf416b802b0fee 0x6e00d8003004e 0xa44013402b8072) (w 0x4b43bd40398006 0x254c03e8532807b 0xa1401c87651826 0x17742fb85cb0cf2)) (q (w 0xc013800b0876 0xa9c1808010807f 0x178c05d87650072 0xf601f800b007a) (w 0xc1c60980390ec9 0x304201ec03d0426 0x284271801110ae 0x27d4003849f0076))) (q (q (w 0x2c00d8c1306b2 0x446148c44800f 0x1c078872d01f2 0x2e0a003c3591826) (w 0xa1c42c83c7011a 0xee12585930b5e 0x219201fc0df0021 0xc8406280bf0cfe)) (q (w 0x2c2ab87cd061a 0x245c1e240558fee 0x140442c877b027e 0x230458785e10b6e) (w 0x208c2d8864900ee 0x21941c281c10076 0x1541d889f1075e 0x92c00d80030f9a))))) (q (q (q (q (w 0x2c15381a70fee 0x1d9401e800b0c5a 0x1d9401c80070f5a 0x743e64003800e) (w 0x18b416f801b0b2a 0x1e001879b0016 0x2c3fb821f0725 0xe8a00ec0030f36)) (q (w 0xdc40128c2906d6 0x1c00e80110c5a 0x6c00583a90006 0x1cb2003c0ef0007) (w 0x84c1b885c5076a 0xac3cd800705aa 0x1f3400187e30016 0x18b400540078022))) (q (q (w 0x5dc3fb4007800e 0xe00187e3000e 0x1e19d82b904c1 0x8d43c581a90f7d) (w 0x1c118826105ba 0x11241d783ad0dfe 0x2ac44f286230c8a 0x142c2688659163a)) (q (w 0xb7c02686f6800f 0x134428589e50892 0x74c006856c8017 0x1bdc2cf82990546) (w 0x173402687d10196 0x181c0118065078e 0xb0c588882d0d3a 0xec413082c7057e)))) (q (q (q (w 0x279422486ff0016 0x2c7432c86451562 0xc00384d10a16 0x8c43ab800f0f16) (w 0x21a4354400b8006 0x2b7c1c5889b08aa 0x20b4003800b0f7e 0x2c7455889e50892)) (q (w 0x134428586590c8a 0x306c00182350006 0xc40440078006 0x3e24880028017) (w 0x2c3a00dc20d081d 0xbc5c6401d8b5a 0x9626b88d08047 0x78a015c4bf00c5))) (q (q (w 0x19ec01340398c7e 0xf62fe80268077 0x9a02ac677004d 0x19cc013405b8ce2) (w 0x9e33c802680bb 0x14c2031c65f0a6d 0x197c29a40658cbe 0x1de0a4801080df)) (q (w 0x4203ec1590021 0x56c008407f828a 0x2660a58010811b 0x42038c0710021) (w 0x34c008409d81ae 0x2860d98010813f 0x42053c1b70021 0x1b400840ab81b2)))))) (q (q (q (q (q (w 0x2c60b4801080db 0x42034c0690021 0x6b400840bb835e 0x32e0b680108183) (w 0x42069c16f0021 0xf402d401182d6 0x36603f819881af 0xfac1fa89cf1015)) (q (w 0x103206dc3f5098a 0x65c03740df822a 0xa7c1be406f8972 0x17ea075c07f01a6) (w 0x19a2077c51901ca 0x3c63278375146e 0x3d616289110209 0x644085c0a7010d))) (q (q (w 0x214146804a822b 0x269c3ab404b8876 0xec02d40858ea6 0x164400c41218032) (w 0x17ac118800f0ea6 0x4e626c87008253 0x4fe3f380091019 0x51618180a7076d)) (q (w 0x526184803b077d 0x28e10882a90145 0x116c228802904f5 0x6402d402980ce) (w 0x52e0bb87e680cf 0x3ca0aac5cd04f5 0x1bbc37a8aaf0d6e 0x189c2a88ada81e7)))) (q (q (q (w 0x77c07983ef0af6 0x3ce2ca8229031a 0xdea06cc0fd01b1 0x98c3e5415780fe) (w 0x3540c5415984da 0xf920b2c32d02b7 0x83c02880350052 0x4f440b80770e32)) (q (w 0x21c03480a10022 0x56c1b8815705de 0x62c0a587fb05ee 0x29ec38c40358752) (w 0xd4c201816503fe 0xd61d4818b006a 0xd12028cabf042d 0x52e01383790632))) (q (q (w 0x66c0a5875f006d 0x2a6c32483b10ff6 0xd4c16f80570006 0xd41d4879f027e) (w 0x15e0a88a9a806f 0xdc1a980510659 0x56c3cf8035027e 0xb9a01bc1130752)) (q (w 0x2c4412a81a10cea 0xb7c00183b111fa 0xdc43b80350012 0x4fc1a9832b0f3e) (w 0x1e7c1d4815b006a 0x29438c4003801e 0x1fec196820b03f6 0x92c0ad803501c2))))) (q (q (q (q (w 0x261d4800306be 0x1c62007c35f068d 0x3e4196820b03f6 0xd7c00487e7001e) (w 0x62c1d4815b0006 0x236408540038752 0x2ec3fa400985ee 0xc40683b90776)) (q (w 0xdec03f8086801f 0x20340a3803a806b 0x20fa007c00f0006 0x6201bc6430f66) (w 0x16c028c5eb00f6 0xc40680e18076 0xbd4184803481f3 0x14e26e80528227))) (q (q (w 0xb641128bb10df9 0x2c7431a87e500a6 0xdc2ec85d3026e 0x1f9c1ad879f01f2) (w 0xc406800f069e 0xdc4eb8040806f 0xd3c3f3835b0f3e 0xde001880d001e)) (q (w 0xde01b850b107d 0x93443b858b0249 0xd6c01b810f0f3e 0x2034007834f0fce) (w 0x43c09040418006 0x3c1ad80370082 0x4ca007c003101a 0x3c3b480378076)))) (q (q (q (w 0x2e9a001c003101a 0x51c001400f81fa 0x32c03f818e8007 0xd2020c3610232) (w 0x20341de81f70566 0x3e6157846280a7 0x2da07ec0bd0195 0x86409c810303a6)) (q (w 0x1da457e8341010e 0x14c08c80a70176 0x20fc28580030fa2 0xec41f8057101a) (w 0xa041524053901a 0x2ac04f82a480af 0xa0414f801101a6 0xedc1a0807f06fa))) (q (q (w 0xa402b40ab8232 0x26403b85110662 0x46034813d0022 0xa641f8a1900a5) (w 0xcc2029c2f7010d 0x1fc28880870206 0x1c01440578132 0x30402940298006)) (q (w 0x47401440538142 0xe41f80030fa2 0xa64fa81450069 0x7ca03fc2f70069) (w 0x153406186810d8a 0x15a42b08ac30042 0x13541e6859916b2 0x30605e813c816f))))))))) (q (q (q (q (q (q (q (q (w 0x141c05b850f1401 0xf3449540b7879a 0x191c43040c389aa 0x25f432a83d503ba) (w 0x175c3cc8a5f127e 0x722069c4d90c36 0x1f32087c019047a 0x1c023412593be)) (q (w 0xfc06a80168267 0xdc41708011013a 0xb8c3c7801780fe 0x2a01fc78d0542) (w 0x2c01f8003009a 0x1a01fc133008e 0x7fc450404d802e 0x13420180d5065a))) (q (q (w 0x1c33a8b9906a6 0x13400b875a809b 0xc0038b990cea 0x13601f80470016) (w 0x2764de86750f1d 0x27406ac5d71561 0x1343a9809d800e 0xfc023800b0006)) (q (w 0x1f5c0288026807f 0x19d406a80a100fe 0x142c26885410a32 0x3cc1fc404d8336) (w 0x47c307802b1456 0xb841e685cd12b2 0x18d401987450112 0x7d41b4812900fe)))) (q (q (q (w 0x151c23a804d0eb6 0x166c30d867512fa 0x142c06a800709a2 0xfc0cd80030016) (w 0xf4013402b808e 0x146401880a1010e 0x66c28584d10a82 0x2642308c148063)) (q (w 0x174300808d00ee 0xbec1bd8069078e 0x1fc1b88033004e 0x11d428c80310eb6) (w 0x166c33a85470a82 0x142c06a800709a2 0xfc001819b0016 0x1e3a013c02b008e))) (q (q (w 0x1e34150867500a6 0x1d4c04e87910016 0x2c01f80270f22 0x8c400540278006) (w 0x9e01380470057 0x1f0a018c01905ad 0x30c4014033846a 0xcc102889d074e)) (q (w 0x1d74005824b0a16 0xadc1f980de807f 0x202c0df86ef067e 0x10fc12e855b0dfe) (w 0x257401284e70a0e 0x4441fe83cd1156 0x142c26e897d0c36 0xdd2012c6350016))))) (q (q (q (q (w 0xfbc0a0820911da 0x20b437787210d7e 0x15243a184870dfe 0x192431a880b0062) (w 0x432018c8030626 0x121421b843f0a36 0xc4c20880250062 0x18d403f87ed0c92)) (q (w 0x9fc3ec806904e2 0x25f42e683cb04f6 0x197430d879902ba 0x1f0c102850b09ba) (w 0x92c00588a9003e 0x18d406d8080804b 0x16643ec80191006 0x942c581630b1a))) (q (q (w 0x2c454801f0f86 0x6600180270496 0xfa012c653025d 0x6601380030032) (w 0x142c268835f0e89 0x151a018c00b000e 0xfe044819b12b2 0x25f43ad807f002e)) (q (w 0x186c05b86750d1e 0x142c003824b0062 0xfa018c00b09a2 0x191403f80170c36) (w 0xb8c3d9875b0c8e 0x1c12581530eb2 0x16640b184d10a16 0x5e003800b0062)))) (q (q (q (w 0xc613d806900fd 0x84c33a81530eb6 0x1c00b85cd040a 0x6401380030016) (w 0x9e204810e802f 0x5e00c802b002d 0x5c00180d50015 0x5240078086802f)) (q (w 0xefa007c3571052 0x2d6c3c5401985ea 0x14b2015c58d029e 0x2ebc015403f8076) (w 0x5c01b80170006 0xef408a805c8057 0xb3201bc03b01ae 0x1741dd83b90322))) (q (q (w 0xc1401b404d80b6 0x2f1c0f2878b00a3 0x14e00b800311ea 0x34a02dc35b1241) (w 0x16c3a9879b0a16 0xac00b803b0b1a 0xc5d7800300a6 0x1e6c01787e28057)) (q (w 0xec015806680a7 0x2ec085402b802e 0x46401d835080b7 0x19e13a803680bb) (w 0x5a044c07d06f9 0x1e6a00bc02b00ce 0x7c2015c76502a6 0xd6c07440678076)))))) (q (q (q (q (q (w 0x27608983bc811b 0x2de00b88c30005 0xa2061c9f500b5 0x20e4082402986aa) (w 0x34e1cc89450e62 0x35630480ef106d 0x5a037c06f0965 0x46409d40d79432)) (q (w 0x13840b888d30e5a 0x2dc13a85b300c2 0x1fda030c00b06c2 0x18441181230156) (w 0x2c1b080b70006 0x18600b8001107a 0x14c030802b0f99 0x35c005879b0222))) (q (q (w 0x8bc001402b816e 0x17bc6264053802e 0x3c2030c62f0736 0x2ae41b8399073a) (w 0x22608180890555 0x4f4065806d0539 0x1f341b88ac500db 0x37e075834081b7)) (q (w 0xdea074c9d7002d 0x15e05b801100ae 0x1b403880990029 0xfa402b813d0196) (w 0x5605b80d704ea 0xc06b831d0249 0x1f341ae819e80af 0x46405b80d700ae)))) (q (q (q (w 0x35c3b283a90402 0x2d4043402b8056 0x1d92038c0bb014e 0xbfa015c0d70056) (w 0x35c3b280b58232 0x21a015c02b016e 0x2ec05383410112 0x2dc00480da8113)) (q (w 0xf4405540cb81ae 0x3d441182210b86 0x1cc406a87e101a6 0x143406587f70626) (w 0x15c07485010a0a 0x5c000883d0c5e 0x15e06b80030b36 0x139c28c86630071))) (q (q (w 0xff42f78337078a 0x8a407385910286 0x2dc001859b00ae 0x441e84dd0752) (w 0xac0888017026e 0x55450a403981ae 0x2dc00b85010162 0x35c3e987e280af)) (q (w 0x2ac03880148157 0x5c00180cf0fee 0xe405b879b055e 0x2b1200ac0d70fc6) (w 0x543e6838d11f2 0x1f8c01c879b016e 0x14c3f1401581ae 0x1054133405381ae))))) (q (q (q (q (w 0x182410e80e50a32 0x32c3fb87e1106e 0x2341c6820500ae 0xabc00a80530f9a) (w 0x441e80390f36 0x44405b80d70fc6 0x1e200ac02b002e 0x2dc50a897d0baa)) (q (w 0xc00b80cf0c86 0x14e05986ba8073 0x3e202bcb5d0005 0x1f92038c3550186) (w 0xc2e78025015a 0x141400b864301ae 0x166c0f486850a1a 0xae413940258006))) (q (q (w 0x1754024884d14fa 0x25f43a683e30072 0x2d7c43280250caa 0x2dc038402583d2) (w 0x29945db4039802a 0x21c15a8057109a 0x1fdc05d80a7146a 0x141428680cb01a2)) (q (w 0xac26e81110a02 0x1f341a780170c5e 0x1e6c00a80e901ae 0x288c01280d70072) (w 0x35c32180390f36 0xc00a832f0752 0xac26e80170c5e 0x155c001c0d70016)))) (q (q (q (w 0x5e3168002802b 0xa012c5b10005 0x16bc001402b87ba 0x12616a80028073) (w 0xa02bc56d0005 0x541ec40718bc6 0x2361f0800280f3 0xa053c5ad0005)) (q (w 0x83400140ab8ad6 0x2c60fe8002815b 0xa059c015113d 0xa1c00140b785d6) (w 0x32e00a86f68187 0xa067c3770005 0x109c001401b8036 0x36006800281a7))) (q (q (w 0xa06ac7090005 0x116400140d78b02 0x39e4fd800281b7 0xa00ac0150cfd) (w 0x25c00140e987da 0x3ae1538002812f 0xa077c2110005 0x28c001401d803a)) (q (w 0x28e58e80cc8007 0x1f0205cc0b90f19 0x1aa066c7bf022e 0x3b44a1843901d6) (w 0x9fc1f3802d0372 0x3ac15780e904f6 0x9d413f402d8876 0xfd40dc83c9048a))))))) (q (q (q (q (q (q (w 0xf9c13d406b87f2 0x289a078c0c301db 0x3413a80f103a6 0x4b403584e7019a) (w 0x104c05b402d805a 0xf9c096894302c2 0xabc074827b04fe 0x1ae21d840901d6)) (q (w 0xaac12280ab0391 0x13fc03e827b05a2 0x34405d834100c6 0xb403580b9025a) (w 0x101c3e040638876 0x1d92035c7cd0f7e 0x1ac03ec11d0146 0x2f14031812d00d7))) (q (q (w 0x2ae1b3819e80c7 0x2ac07582af0061 0x1d44af40318112 0xc401680430a02) (w 0x18a016c0630752 0x10a4016806b1406 0x8da016c0630a02 0xc63e087bf001a)) (q (w 0x3fc60680d3010d 0xfd40dc84b505a6 0x10e27083f90b6a 0x14078894f0fed) (w 0xc400682750232 0xc8c05e8010800b 0x9d407881d300fe 0x12031c30b001a)))) (q (q (q (w 0x10e0168043025a 0x10c035ca190481 0xc8428080fc8087 0x2643f1830b0cb2) (w 0x21e3218a190232 0x28643f180af0fed 0x10c09680ab8062 0x1f32057c0490087)) (q (w 0x2ac32180870f66 0xb402185cd015e 0xf0c1428012805b 0x3a400d827f0056) (w 0xdc406d80eb055e 0xabc07680e88027 0x2240cf404381d6 0xb4009804306ce))) (q (q (w 0x1f8c06e87f68087 0xc602180311432 0x9b450a850b0ef5 0xc4021c5cd04c6) (w 0x4640314031805a 0x4c5ef814d0fc6 0x1ba009c031005a 0x4c00284e107ea)) (q (w 0x10c0358031005a 0x1f43e64005805a 0xb60028a190027 0xc8428080bd0081) (w 0x28643f1830b13ae 0x28643f1830b01f6 0x2ac016800517be 0x2a002c017000a))))) (q (q (q (q (w 0x484002802d9432 0x28404d8364800b 0x1fb403f822302be 0x142c20480eb1182) (w 0xc2c00580470f76 0x1400387d90f86 0x39c2884005802e 0x1d406f815e8063)) (q (w 0x10e02480f08083 0x18e3e681310f35 0x18a035c29d06f5 0x3bc02b406f963a) (w 0xabc06b4075811a 0x13c11e835501d6 0x1f343fb876500c6 0x14016812d09d2))) (q (q (w 0xdc4035404f9432 0xbec3bd800d019e 0x286402787cd00fa 0x14479806e809f) (w 0xb650c804f005a 0x261d480090081 0x11a027c02d0241 0xb40028007004e)) (q (w 0x1e5c31c4027809e 0x46c2f5808107d6 0x12c4002883d0992 0x9c0068a19000a) (w 0x9c16581330242 0x38a002c017000a 0x1dc1a080110006 0xbdc1bd8157006a)))) (q (q (q (w 0x1e2c04787c08007 0x712006c0050f7e 0x19643a980bf018a 0x464ee89c30cba) (w 0x1fc1b8824900bd 0x9415780eb05ee 0x17b41d24027800a 0x6943708259026a)) (q (w 0x1b6c3418867008a 0x2e945d88095030a 0x244114807b142e 0x143188595038e) (w 0xb4013879a805b 0x1d9405183a906da 0x9e3f187cd0f5a 0x1d0c4d1805306e5))) (q (q (w 0x54399822b0382 0x2c7452680210a1a 0x21d4460808f1582 0x9c3fb8a270c92) (w 0x1f3405187e30616 0x5600286310eca 0x98c001c0890005 0x8609682fb0ef6)) (q (w 0x9e3b287cd0146 0x99c39682cf16d5 0x6c06a827f1722 0x6e01282af06aa) (w 0x173400d81810f35 0x21d442d8b1d03a6 0x5401387f710ca 0x5c3b287cd0146)))))) (q (q (q (q (q (w 0x56400187ca802b 0x5400482fb025a 0x261b1837e8007 0x74401a830300be) (w 0x6e04c843b004a 0x208402c800904d1 0x9400d804b0872 0x2604c88010876)) (q (w 0x2405880ad0871 0x17c01a40099002 0x943e582890492 0x30409c401b800a) (w 0xac02b85cd08be 0xbc41818034804f 0x6e004801d0036 0x16c013828b0f95))) (q (q (w 0x1f43ab801b03a2 0xc400480250a16 0x49a004c009004a 0x294397401b85fa) (w 0x2405680b100fa 0x1d5c041878a8013 0x42013c0050f7e 0x2401380118a16)) (q (w 0x15a004c003002a 0x171c03b872f011a 0x743e5837b0516 0x6c01a401d825a) (w 0xa2c14485c706f2 0xbf4080860e8037 0x1c423f8379039a 0x2cc00e801b042a)))) (q (q (q (w 0x24014812d0022 0x3da001c003002a 0xcfc19e82830456 0x12e425980e50a32) (w 0x106c20987cf018e 0xf1c05b843f11be 0x173413f805707be 0xc4c3cc86490f66)) (q (w 0x943df87570f82 0x142c268863101d6 0x7c3ad4009800a 0xea428580091182) (w 0x1e3a004c2af0496 0x23043eb875b005a 0x24268850b001a 0x2600180150752))) (q (q (w 0x188c32487bb0f81 0xc00a80091536 0x8e402d80f88013 0xabc075835504ce) (w 0x9f43974011804a 0x1f3c1a681070212 0xf1c2ff8069087e 0x30c13f827b00ea)) (q (w 0x140088275014e 0x1a8434c82548037 0xf8c0308a35066e 0x142c2ca84d10c62) (w 0xf402d401d800a 0x7e01d860d077a 0x86c52386ed00f1 0x7419b86a911be))))) (q (q (q (q (w 0xf8c00f8061146a 0x2cc13a801b03a6 0x165432487b30b9a 0xea43ab878b0f82) (w 0x1344285801107fa 0x1e200dc0050c62 0x86c0f381d715ca 0x32410c870111be)) (q (w 0x1ad4460875b0f1e 0x441fe850b0036 0x24001801509a2 0xc33a87c08013) (w 0x54004811d002a 0x261d9809c8007 0xa008c0370076 0x27c0364003802e))) (q (q (w 0x150c1b885010e5a 0x38423a808b0cc6 0x6142f587f70c1e 0x8a403d808f058e) (w 0x1e6c2ca8a17174a 0x29c10080750f9a 0x4441d4804904ea 0xbfc00280970232)) (q (w 0x46409540158232 0x8044f387cc8037 0x1fd200ec01b0752 0x4b403283b701b2) (w 0xd5c03381190962 0x7c11f87cc803f 0x5600a801d0036 0xea43c5804113d5)))) (q (q (q (w 0x3cc10d80ca8037 0x17b40008a15030e 0xea4100807b01c2 0x142c268801b0c62) (w 0x46400a8097000a 0xa000c3fd0222 0x60018001016a 0x464507811d0f15)) (q (w 0x4600880668037 0x92c4ee800d13ae 0x6200dc50b0036 0x28641ab800f0076) (w 0x5400081190036 0x283a000c0170006 0xe402140038232 0x4157800f81d6))) (q (q (w 0x540018012802b 0x2064047802c8007 0x1f343f1879b0eca 0x1400180010752) (w 0x22c5c4884c8027 0xe7c2f685050a1a 0x1ec04986630742 0x1e6c26d8a170452)) (q (w 0x16143e688230fc6 0xc31b80010752 0xe00280130222 0x1f343b280a3001d) (w 0xc000802f060a 0x1f4010806e801f 0x20f2007c00f0f9a 0x3c1ab81cf0962)))))))) (q (q (q (w 0x1400180011046 0x1cc02a40039432 0x66c02d803d0c22 0xec0248275077a) (w 0x1600180011032 0xec02883670099 0x2a414a400f8006 0xefc011805a8027)) (q (w 0x41aa8039060a 0xdc004804c8003 0x19d43e640098076 0x5600180090f82) (w 0x2400080a30109 0x1400a80030076 0xec4734001801e 0x14008800c800b))) (q (w 0x4c3c740098232 0x221c19081ed0486 0x14008831f163a 0x2402e81f90232) (w 0x401f80010006 0x2c000c0170006 0x400380328007 0x170006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h48 h56 h58 h60 h62 h64 h94 h95 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4066,(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,Z1822,(R u120 Z2887 120)⟩,⟨(R u71 Z327 71),Z1054,(R u120 Z2056 120),Z3318⟩,⟨Z529,(R u120 Z1224 120),Z2329,Z3670⟩,⟨(R u7 Z719 7),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R Z2641 u113 113) u123 123),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,Z1866,(R u57 Z2924 57)⟩,⟨(R u71 Z370 71),Z1108,Z2183,Z3384⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u48 Z2388 48),Z3820⟩,⟨(R u48 Z768 48),Z1572,(R u120 Z2674 120),Z3994⟩⟩,⟨⟨⟨Z155,(R Z4135 u106 106),Z155,Z155⟩,Z958,(R u37 Z1906 37),(R u57 Z3015 57)⟩,⟨Z444,(R u7 Z1145 7),Z2225,Z3469⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1366 u28 28) u155 155),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3916⟩,⟨(R u1 Z817 1),(R Z1658 u94 94),(R u37 Z2714 37),Z4018⟩⟩,⟨⟨Z187,Z1000,Z1957,Z3226⟩,⟨(R Z488 u106 106),Z1194,Z2258,Z3608⟩,⟨Z687,Z1437,(R (R Z2562 u58 58) u178 178),Z3948⟩,⟨Z875,Z1754,Z2786,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R Z1839 u164 164),(R u120 Z2904 120)⟩,⟨Z334,Z1064,(R u57 Z2074 57),Z3323⟩,⟨Z538,(R u120 Z1228 120),(R u48 Z2340 48),Z3694⟩,⟨(R u7 Z725 7),Z1557,(R Z2645 u123 123),Z3980⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4109,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1870,(R u57 Z2928 57)⟩,⟨(R u1 Z392 1),(R Z1123 u94 94),(R Z2193 u171 171),Z3390⟩,⟨Z579,(R u122 Z1329 122),Z2420,Z3825⟩,⟨(R u48 Z778 48),Z1606,(R u120 Z2680 120),Z4001⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z969,(R u37 Z1911 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z456,(R u71 Z1158 71),(R u60 (R u48 Z2229 48) 60),Z3500⟩,⟨Z631,(R (R Z1391 u89 89) u123 123),(R u57 Z2490 57),Z3924⟩,⟨(R Z833 u145 145),Z1723,(R u101 Z2742 101),Z4023⟩⟩,⟨⟨Z287,Z1019,(R u37 (R u7 Z1973 7) 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z499,(R Z1206 u56 56),Z2276,Z3632⟩,⟨Z696,(R Z1445 u124 124),(R (R Z2567 u58 58) u178 178),Z3954⟩,⟨Z879,(R Z1763 u106 106),Z2798,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R Z1844 u164 164),(R u120 Z2909 120)⟩,⟨(R u7 Z342 7),Z1076,Z2124,Z3328⟩,⟨Z546,(R u57 Z1245 57),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3706⟩,⟨(R u71 Z740 71),Z1562,Z2651,Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z942 u3 3),(R u101 Z1890 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z401 1),(R Z1127 u94 94),Z2214,Z3424⟩,⟨Z591,Z1352,(R Z2429 u112 112),Z3896⟩,⟨Z790,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2689,Z4006⟩⟩,⟨⟨Z178,Z983,(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨(R Z465 u14 14),(R u71 Z1171 71),(R u60 (R u48 Z2235 48) 60),Z3517⟩,⟨Z644,Z1422,(R u57 Z2503 57),(R Z3939 u14 14)⟩,⟨(R (R Z859 u89 89) u113 113),Z1728,Z2760,Z4028⟩⟩,⟨⟨Z293,Z1023,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1213,(R u37 Z2285 37),Z3645⟩,⟨(R Z703 u94 94),(R (R Z1470 u30 30) u157 157),Z2600,(R Z3961 u14 14)⟩,⟨Z884,(R (R Z1788 u3 3) u33 33),(R Z2829 u56 56),Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z914,Z1854,(R u57 Z2920 57)⟩,⟨(R u71 Z362 71),(R (R Z1097 u30 30) u150 150),(R (R Z2140 u58 58) u170 170),Z3359⟩,⟨Z557,(R u57 Z1253 57),Z2382,Z3756⟩,⟨(R Z754 u95 95),Z1566,(R u60 Z2661 60),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,(R u101 Z1898 101),(R u57 Z3011 57)⟩,⟨(R u65 Z424 65),(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3443⟩,⟨Z596,(R (R Z1362 u28 28) u155 155),(R u48 Z2437 48),Z3904⟩,⟨Z801,(R (R Z1654 u94 94) u95 95),(R u37 Z2703 37),Z4011⟩⟩,⟨⟨Z183,(R (R Z995 u28 28) u148 148),(R u101 Z1938 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z477,Z1183,(R u60 Z2239 60),Z3546⟩,⟨Z680,Z1428,Z2547,Z3943⟩,⟨Z868,(R Z1735 u33 33),(R u62 Z2773 62),Z4035⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1046 u5 5),(R u48 Z2026 48),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z522,Z1220,(R u101 Z2304 101),Z3663⟩,⟨(R u7 Z710 7),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R Z2616 u179 179),(R Z3965 u14 14)⟩,⟨Z891,Z1814,(R u120 Z2837 120),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4067,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z899,Z1830,(R u120 Z2890 120)⟩,⟨(R u71 Z328 71),Z1056,(R Z2059 u112 112),Z3319⟩,⟨Z531,Z1225,(R u48 Z2330 48),Z3689⟩,⟨(R u7 Z720 7),Z1554,(R (R Z2642 u113 113) u123 123),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4105 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,Z1867,(R u57 Z2925 57)⟩,⟨Z386,Z1109,Z2185,Z3385⟩,⟨Z575,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u48 Z2389 48),Z3821⟩,⟨Z775,Z1574,Z2676,Z3998⟩⟩,⟨⟨⟨Z157,(R Z4139 u106 106),Z157,Z157⟩,Z961,(R u37 Z1907 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z450,(R u7 Z1146 7),(R u60 Z2226 60),Z3471⟩,⟨Z626,(R (R Z1388 u89 89) u95 95),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3919⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z4019⟩⟩,⟨⟨Z189,Z1008,Z1958,Z3231⟩,⟨(R Z490 u106 106),Z1196,(R (R (R Z2270 u106 106) u112 112) u124 124),Z3609⟩,⟨Z689,(R Z1442 u124 124),(R (R Z2563 u58 58) u178 178),Z3950⟩,⟨Z876,Z1757,(R u120 Z2791 120),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R Z1841 u164 164),(R u120 Z2906 120)⟩,⟨(R u7 Z339 7),Z1067,(R u57 Z2076 57),Z3324⟩,⟨Z540,(R u57 Z1239 57),(R u62 (R u48 Z2341 48) 62),Z3696⟩,⟨(R Z728 u143 143),Z1558,Z2647,Z3981⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4113,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R u37 Z1885 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z395 1),(R Z1124 u94 94),(R Z2194 u171 171),Z3412⟩,⟨Z580,(R u122 Z1330 122),Z2421,Z3854⟩,⟨(R Z779 u14 14),Z1614,Z2683,Z4002⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4157,(R Z162 u3 3),(R Z162 u3 3)⟩,Z970,(R u37 Z1913 37),(R u57 Z3116 57)⟩,⟨Z460,(R u71 Z1161 71),(R u48 Z2230 48),Z3501⟩,⟨Z635,(R (R Z1392 u95 95) u123 123),(R u57 Z2493 57),Z3928⟩,⟨(R u65 Z840 65),Z1724,(R (R Z2748 u113 113) u125 125),Z4024⟩⟩,⟨⟨Z289,Z1020,(R u37 (R u7 Z1974 7) 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z503,Z1209,(R u37 Z2278 37),Z3635⟩,⟨(R Z699 u94 94),(R Z1446 u124 124),(R u122 Z2582 122),Z3955⟩,⟨Z880,Z1765,Z2806,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,Z1848,(R u120 Z2910 120)⟩,⟨(R u7 Z343 7),Z1080,Z2126,Z3351⟩,⟨Z547,(R u57 Z1248 57),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3752⟩,⟨(R u71 Z742 71),Z1563,(R u60 Z2655 60),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R u101 Z1891 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z402 1),(R Z1128 u94 94),(R (R Z2217 u105 105) u123 123),Z3425⟩,⟨Z593,Z1353,(R Z2430 u112 112),(R Z3898 u14 14)⟩,⟨Z795,Z1649,(R u120 Z2692 120),Z4007⟩⟩,⟨⟨Z179,(R (R Z991 u28 28) u148 148),(R u101 Z1934 101),(R u62 Z3166 62)⟩,⟨Z467,(R u71 Z1174 71),(R u48 Z2236 48),Z3519⟩,⟨(R Z647 u69 69),Z1423,(R u57 Z2506 57),Z3940⟩,⟨Z864,Z1729,(R u62 Z2762 62),Z4029⟩⟩,⟨⟨(R Z295 u69 69),Z1025,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R Z515 u3 3),(R u120 Z1215 120),(R u37 Z2287 37),Z3649⟩,⟨(R Z704 u94 94),(R (R Z1472 u30 30) u157 157),Z2606,(R Z3962 u14 14)⟩,⟨Z885,(R (R Z1791 u3 3) u33 33),(R Z2830 u56 56),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,Z915,Z1859,(R u57 Z2921 57)⟩,⟨(R u71 Z365 71),(R (R Z1098 u30 30) u150 150),(R (R Z2141 u58 58) u170 170),Z3373⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1254 57),(R u48 Z2383 48),Z3773⟩,⟨Z758,Z1568,(R u60 Z2662 60),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,(R u101 Z1901 101),(R u57 Z3012 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3445⟩,⟨Z597,(R (R Z1363 u28 28) u155 155),(R u48 Z2439 48),Z3906⟩,⟨(R Z808 u112 112),(R (R Z1655 u94 94) u95 95),(R u37 Z2706 37),Z4012⟩⟩,⟨⟨Z184,(R (R Z996 u28 28) u148 148),(R u101 Z1939 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z478,Z1184,(R u60 (R u48 Z2240 48) 60),Z3548⟩,⟨Z682,Z1431,Z2548,Z3944⟩,⟨Z869,(R Z1737 u33 33),(R Z2776 u56 56),Z4037⟩⟩,⟨⟨(R u71 Z319 71),(R Z1047 u5 5),(R u48 Z2029 48),(R u120 Z3299 120)⟩,⟨Z523,(R u120 Z1221 120),(R u101 Z2311 101),Z3665⟩,⟨(R u7 Z713 7),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z2618 u179 179),(R Z3967 u14 14)⟩,⟨Z892,Z1817,(R u120 Z2839 120),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1831,(R u120 Z2895 120)⟩,⟨(R u71 Z330 71),Z1058,(R u57 Z2067 57),Z3321⟩,⟨Z532,(R u120 Z1226 120),(R u62 (R u48 Z2332 48) 62),Z3690⟩,⟨(R u7 Z722 7),Z1555,(R Z2643 u113 113),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4106,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1868,(R u57 Z2926 57)⟩,⟨Z387,Z1112,Z2188,Z3386⟩,⟨Z576,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u48 Z2392 48),Z3823⟩,⟨(R u48 Z776 48),Z1577,Z2677,Z3999⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,Z964,(R u37 Z1908 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z454,(R u7 Z1148 7),Z2227,Z3488⟩,⟨Z628,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3920⟩,⟨(R u1 Z825 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z4021⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1017,(R u37 (R u7 Z1962 7) 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z493,Z1199,(R (R (R Z2272 u106 106) u112 112) u124 124),Z3610⟩,⟨Z691,(R Z1443 u124 124),(R (R Z2565 u58 58) u178 178),(R Z3951 u106 106)⟩,⟨Z877,(R Z1759 u106 106),(R u120 Z2792 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R Z1842 u164 164),(R u120 Z2907 120)⟩,⟨(R u7 Z340 7),(R Z1072 u69 69),(R u57 Z2080 57),Z3325⟩,⟨Z541,(R u57 Z1242 57),(R u62 (R u48 Z2343 48) 62),Z3701⟩,⟨(R u71 Z733 71),Z1559,(R u60 Z2649 60),Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4114 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u1 Z396 1),Z1125,(R Z2195 u171 171),Z3417⟩,⟨Z586,(R (R Z1335 u89 89) u94 94),Z2424,Z3866⟩,⟨Z785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2685 120),Z4004⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4161,(R Z163 u3 3),(R Z163 u3 3)⟩,Z974,(R u37 Z1915 37),(R u57 Z3117 57)⟩,⟨(R Z461 u14 14),(R u71 Z1165 71),(R u60 Z2231 60),Z3505⟩,⟨Z637,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u57 Z2497 57),Z3930⟩,⟨(R u65 Z843 65),Z1726,Z2753,(R Z4025 u106 106)⟩⟩,⟨⟨Z290,Z1021,(R u101 (R u71 Z1988 71) 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z509,Z1210,(R u37 Z2281 37),Z3641⟩,⟨(R Z701 u94 94),Z1447,(R Z2590 u113 113),Z3959⟩,⟨Z881,Z1773,Z2817,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,Z1852,(R u120 Z2911 120)⟩,⟨(R u7 Z344 7),Z1083,Z2135,Z3352⟩,⟨Z548,(R u57 Z1250 57),(R (R Z2380 u106 106) u126 126),Z3753⟩,⟨(R u71 Z746 71),Z1564,(R u60 Z2656 60),Z3987⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,Z945,(R u101 Z1892 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z415 65),Z1129,(R Z2218 u105 105),Z3427⟩,⟨Z594,Z1355,(R Z2432 u112 112),Z3900⟩,⟨Z796,Z1650,(R Z2697 u124 124),(R Z4008 u106 106)⟩⟩,⟨⟨Z181,(R (R Z992 u28 28) u148 148),(R u101 Z1936 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z469,(R Z1177 u95 95),(R u60 Z2237 60),Z3524⟩,⟨(R Z651 u69 69),Z1425,(R Z2511 u33 33),Z3941⟩,⟨Z865,Z1732,(R u62 Z2770 62),Z4033⟩⟩,⟨⟨(R Z296 u69 69),Z1028,Z2011,(R (R Z3261 u95 95) u125 125)⟩,⟨(R Z519 u3 3),(R u120 Z1217 120),(R u37 Z2290 37),Z3651⟩,⟨Z705,(R Z1473 u157 157),Z2613,(R Z3963 u14 14)⟩,⟨Z887,Z1799,(R u120 Z2833 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1864,(R u57 Z2922 57)⟩,⟨(R u71 Z366 71),Z1103,(R (R Z2143 u58 58) u170 170),Z3380⟩,⟨(R (R Z570 u28 28) u140 140),Z1288,(R u48 Z2385 48),Z3810⟩,⟨Z764,Z1569,Z2663,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4132 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,(R u101 (R Z1904 u69 69) 101),(R u57 Z3013 57)⟩,⟨Z440,(R u7 Z1139 7),Z2223,Z3446⟩,⟨Z598,(R (R Z1364 u28 28) u155 155),(R u48 Z2450 48),Z3908⟩,⟨Z811,(R (R Z1656 u94 94) u95 95),(R u37 Z2710 37),Z4016⟩⟩,⟨⟨Z185,Z997,(R u101 Z1940 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z480,Z1187,(R u60 (R u48 Z2242 48) 60),Z3550⟩,⟨Z683,Z1432,Z2553,Z3945⟩,⟨Z871,Z1750,(R u120 Z2780 120),Z4038⟩⟩,⟨⟨(R u71 Z320 71),Z1050,(R Z2034 u56 56),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨Z525,Z1222,(R u101 Z2317 101),Z3666⟩,⟨(R u7 Z714 7),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2619 u179 179),(R Z3968 u14 14)⟩,⟨Z894,Z1818,(R u120 Z2841 120),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,Z1834,(R u120 Z2896 120)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1060,(R u57 Z2070 57),Z3322⟩,⟨Z535,(R u120 Z1227 120),(R u62 Z2335 62),Z3691⟩,⟨(R u7 Z723 7),Z1556,(R (R Z2644 u113 113) u123 123),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1869,(R u57 Z2927 57)⟩,⟨(R u1 Z389 1),Z1114,(R Z2191 u171 171),Z3388⟩,⟨Z577,Z1328,Z2408,Z3824⟩,⟨(R u48 Z777 48),Z1579,(R u120 Z2679 120),Z4000⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,Z966,(R u37 Z1910 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z455,(R u7 Z1149 7),(R u48 Z2228 48),Z3491⟩,⟨Z629,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R u48 Z2461 48) u64 64) u176 176),(R Z3922 u106 106)⟩,⟨(R u1 Z828 1),Z1712,(R u101 Z2736 101),Z4022⟩⟩,⟨⟨Z285,Z1018,(R u37 (R u7 Z1971 7) 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z496,(R Z1205 u56 56),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3613⟩,⟨Z693,(R Z1444 u124 124),(R (R Z2566 u58 58) u178 178),Z3952⟩,⟨Z878,(R Z1760 u106 106),(R u120 Z2795 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,Z907,(R Z1843 u164 164),(R u120 Z2908 120)⟩,⟨(R u7 Z341 7),(R Z1075 u69 69),(R Z2086 u33 33),Z3327⟩,⟨Z545,(R u57 Z1244 57),(R u62 Z2346 62),Z3703⟩,⟨(R u71 Z736 71),Z1560,Z2650,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4115 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u3 3),(R u101 Z1889 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z398 1),(R Z1126 u94 94),Z2203,Z3420⟩,⟨Z588,Z1341,Z2427,Z3868⟩,⟨Z787,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2686 120),Z4005⟩⟩,⟨⟨(R Z164 u3 3),Z982,(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨(R Z462 u14 14),(R u71 Z1167 71),(R u48 Z2234 48),Z3506⟩,⟨Z641,Z1421,(R u57 Z2499 57),Z3938⟩,⟨(R u65 Z849 65),Z1727,(R u62 Z2758 62),Z4026⟩⟩,⟨⟨Z291,Z1022,(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z512,(R u120 Z1212 120),(R u37 Z2284 37),Z3644⟩,⟨(R Z702 u94 94),(R (R Z1469 u30 30) u157 157),Z2594,(R Z3960 u14 14)⟩,⟨Z882,(R (R Z1787 u3 3) u33 33),Z2824,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4086 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z913,Z1853,(R u57 Z2919 57)⟩,⟨(R u71 Z361 71),Z1089,(R (R Z2138 u58 58) u170 170),Z3353⟩,⟨Z551,(R u57 Z1251 57),(R (R (R Z2381 u106 106) u112 112) u126 126),Z3754⟩,⟨(R u71 Z749 71),Z1565,Z2657,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u101 Z1895 101),(R u57 Z3010 57)⟩,⟨(R u65 Z418 65),(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3430⟩,⟨Z595,Z1358,(R Z2433 u112 112),Z3902⟩,⟨Z798,(R (R Z1653 u94 94) u95 95),Z2700,Z4009⟩⟩,⟨⟨Z182,(R (R Z994 u28 28) u148 148),(R u101 Z1937 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z472,Z1182,Z2238,Z3545⟩,⟨Z679,Z1426,Z2541,Z3942⟩,⟨Z866,(R Z1734 u33 33),(R u62 Z2771 62),Z4034⟩⟩,⟨⟨(R u7 Z304 7),Z1034,(R u48 Z2022 48),(R (R Z3262 u95 95) u123 123)⟩,⟨Z520,Z1219,(R u37 Z2291 37),Z3661⟩,⟨(R u7 Z707 7),(R (R (R Z1494 u89 89) u94 94) u95 95),(R Z2615 u179 179),(R Z3964 u14 14)⟩,⟨Z889,Z1813,(R u120 Z2834 120),(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,Z918,Z1865,(R u57 Z2923 57)⟩,⟨(R u71 Z368 71),Z1105,Z2170,Z3382⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u48 Z2386 48),Z3813⟩,⟨(R u48 Z765 48),Z1571,(R u60 Z2667 60),Z3993⟩⟩,⟨⟨⟨Z141,(R Z4134 u106 106),Z141,Z141⟩,Z954,Z1905,(R u57 Z3014 57)⟩,⟨Z443,(R u7 Z1143 7),(R u48 Z2224 48),Z3449⟩,⟨Z599,(R (R Z1365 u28 28) u155 155),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3910⟩,⟨(R u1 Z814 1),(R Z1657 u95 95),(R u37 Z2712 37),Z4017⟩⟩,⟨⟨Z186,Z999,(R u101 Z1941 101),Z3211⟩,⟨Z483,Z1193,(R u60 Z2243 60),Z3551⟩,⟨Z685,Z1434,Z2560,Z3947⟩,⟨Z873,Z1751,(R u120 Z2783 120),Z4039⟩⟩,⟨⟨(R u71 Z321 71),Z1051,(R u120 Z2049 120),Z3317⟩,⟨Z526,(R u120 Z1223 120),(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨(R u7 Z716 7),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2620 u179 179),(R (R Z3971 u14 14) u106 106)⟩,⟨Z895,Z1819,Z2843,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
