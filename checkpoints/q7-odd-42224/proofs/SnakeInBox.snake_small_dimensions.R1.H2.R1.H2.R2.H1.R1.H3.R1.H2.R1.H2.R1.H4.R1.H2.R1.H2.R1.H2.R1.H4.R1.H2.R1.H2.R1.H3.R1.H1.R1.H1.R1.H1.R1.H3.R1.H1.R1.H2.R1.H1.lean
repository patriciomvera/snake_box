import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2461461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (lf 12550824099) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (lf 17114325179) (lf 1908841) (lf 3440961)) (node (lf 6644080675) (lf 1925325) (lf 69826572574823) (lf 3375473)) (node (lf 8560118009301034107016) (lf 121510599237829) (lf 140754200363192) (lf 10469343260))) (node (node (node (lf 11074117765) (lf 15033172032) (lf 11074117765) (lf 11074117765)) (lf 12416622761) (lf 53332689952801) (lf 3490073)) (node (node (lf 98966516703364) (lf 139654620758136) (lf 98966516703364) (lf 98966516703364)) (lf 1859779) (lf 136905372803303) (lf 3490121)) (node (lf 29140078338083) (lf 14027432133) (lf 8855513644349823500462) (lf 3539321)) (node (lf 3288702989) (lf 16711885013) (lf 17181941996) (lf 11274649640))) (node (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 4362559517) (lf 1859683) (lf 3309861)) (node (lf 121506840682651) (lf 1630279) (lf 1925227) (lf 3424597)) (node (lf 1368103) (lf 53331750395977) (lf 9445818464107209818288) (lf 360455)) (node (lf 1450033) (lf 14698569883) (lf 140754603065566) (lf 12080021548))) (node (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 8389042205) (lf 127558517031076) (lf 3309873)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 68727060930637) (lf 3514795)) (node (lf 57727112241161) (lf 8265082710607389065360) (lf 1728691) (lf 12080021528)) (node (lf 132503030800529) (lf 123709890978005) (lf 1157564759124410592) (lf 12080119860)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (lf 101716973625493) (lf 53332690034719) (lf 3195149)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 4362592305) (lf 66527500755017) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 1925315) (lf 69826438324271) (lf 3506545)) (node (lf 58826892337187) (lf 990909030104334484) (lf 1153058409375531192) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 16912449600) (lf 13221798021) (lf 13221798021)) (lf 136351858458792) (lf 1585320401457250336) (lf 3244315)) (node (lf 153933775577108) (lf 46734412128261) (lf 136904835915945) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 15906611405) (lf 62129856716849) (lf 3416479)) (node (lf 7449485359) (lf 123709622493385) (lf 2089087) (lf 11274838056))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 8389091381) (lf 13060772241828601151522) (lf 3375401)) (node (lf 990879889489084564) (lf 1035941177416278210) (lf 7449960547) (lf 3359067)) (node (lf 10846892702916925472774) (lf 53331750363153) (lf 974947) (lf 13422362631)) (node (lf 62126769446959) (lf 53332555816989) (lf 140203706269886) (lf 1597484))) (node (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 53330676293661) (lf 647245) (lf 13429788191944845393964) (lf 3506535)) (node (lf 10920688686960707141640) (lf 1745107) (lf 8523800679) (lf 1597464)) (node (lf 131953274978448) (lf 121510733455517) (lf 3162371) (lf 12080242740)))) (node (node (node (node (lf 1409359877) (lf 138550948364346) (lf 1409359877) (lf 1409359877)) (lf 99517749035156) (lf 15101321435) (lf 3244303)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 1597507) (lf 66528037642281) (lf 3342661)) (node (lf 15235063971) (lf 5436448837) (lf 132507192090855) (lf 3473779)) (node (lf 102816082649251) (lf 1827033) (lf 8523833403) (lf 13892812828))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 94905178124557991190806554) (lf 141302345474257) (lf 3359007)) (node (lf 1269787) (lf 13758963909) (lf 16175145129) (lf 3391821)) (node (lf 99517145063587) (lf 647239) (lf 13577312605488242360368) (lf 3408255)) (node (lf 7449600047) (lf 1794139) (lf 69826438225983) (lf 13892911144))) (node (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (lf 4362510381) (lf 15772475619) (lf 3506473)) (node (lf 4228128799) (lf 44535120437257) (lf 15906726059) (lf 3211615)) (node (lf 127004935774371) (lf 123709085556937) (lf 1007699) (lf 15435874311)) (node (lf 62126769446957) (lf 68725987057749) (lf 141304358969585) (lf 14227767340))) (node (node (node (lf 3288473609) (lf 16644694136) (lf 3288473609) (lf 3288473609)) (lf 69823350956079) (lf 128108608643239) (lf 3195197)) (node (lf 53330676293649) (lf 745551) (lf 16980517101) (lf 3178861)) (node (lf 10920940892388331913224) (lf 51132995624981) (lf 25233924214) (lf 14227767320)) (node (lf 3557187603) (lf 123709890928797) (lf 3252619) (lf 126455917625396)))) (node (node (node (node (lf 4630814725) (lf 13422362688) (lf 4630814725) (lf 4630814725)) (lf 1564857) (lf 1144037465621479630) (lf 3375385)) (node (node (lf 99516339626117) (lf 136355548954736) (lf 99516339626117) (lf 99516339626117)) (lf 811075) (lf 16175145191) (lf 3375433)) (node (lf 8338730055520019054755) (lf 6241755205) (lf 140203907735727) (lf 3424633)) (node (lf 128654538793122) (lf 1827015) (lf 8389501021) (lf 131951865233436))) (node (node (node (lf 40134926082057) (lf 15033983072) (lf 40134926082057) (lf 40134926082057)) (lf 102816283967642) (lf 9445746397716005191840) (lf 3522851)) (node (lf 120409073885339) (lf 13490495621) (lf 136905372803273) (lf 3244369)) (node (lf 12148088997) (lf 1695943) (lf 141303419363505) (lf 3539327)) (node (lf 12819226795) (lf 14967087323) (lf 14093884496544365527102) (lf 131952670539816))) (node (node (node (lf 647185) (lf 136352864600136) (lf 647185) (lf 647185)) (lf 8389140525) (lf 15906709701) (lf 3309867)) (node (lf 1318945) (lf 12101532530700077023240) (lf 1071986469458690218) (lf 3408225)) (node (lf 15503581351) (lf 132506252353737) (lf 679987) (lf 17046683655)) (node (lf 62126769446929) (lf 68725718556749) (lf 141304224751841) (lf 16643981356))) (node (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 11732417495893935505438) (lf 1071984270166999206) (lf 3309887)) (node (lf 15033704592) (lf 12175328519692063703106) (lf 1957999) (lf 3244399)) (node (lf 8560118009301034123428) (lf 1531270608053633044) (lf 141303956185273) (lf 16643981336)) (node (lf 12550840499) (lf 139103053717709) (lf 3350935) (lf 139650057355316))))) (node (node (node (node (node (lf 286739) (lf 12482895930) (lf 286739) (lf 286739)) (lf 1482805) (lf 8265136760400524181660) (lf 3178761)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 140200551866543) (lf 66528037642343) (lf 3473729)) (node (lf 2886000675) (lf 1794255) (lf 62129856897071) (lf 3441009)) (node (lf 1400875) (lf 990910679573217476) (lf 140754200232120) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 15435874368) (lf 13221601413) (lf 13221601413)) (lf 16711622837) (lf 53332555735073) (lf 3522841)) (node (node (lf 116558702747780) (lf 139654889193596) (lf 116558702747780) (lf 116558702747780)) (lf 1613893) (lf 132506789404873) (lf 3539273)) (node (lf 29140078370853) (lf 14832771277) (lf 9372026984762365821102) (lf 3187075)) (node (lf 7315267629) (lf 15101272265) (lf 17181941980) (lf 98967321215016))) (node (node (node (lf 92368641532036) (lf 16643981379) (lf 92368641532036) (lf 92368641532036)) (lf 8389140539) (lf 7181492323) (lf 3326245)) (node (lf 86322065875085) (lf 12027628456416746422278) (lf 7449976939) (lf 3473749)) (node (lf 25841275035683) (lf 62128917192781) (lf 9445818464106941382832) (lf 12080021511)) (node (lf 35737416622125) (lf 999920078253867162) (lf 140754603065534) (lf 12482723884))) (node (node (node (lf 1695889) (lf 15033172047) (lf 1695889) (lf 1695889)) (lf 8388976669) (lf 129757540286628) (lf 3375413)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 68727060930605) (lf 3539297)) (node (lf 26940786647049) (lf 1728595) (lf 15168323762) (lf 12482723864)) (node (lf 97318457376912) (lf 139103322218715) (lf 1157564759124345056) (lf 12080144436)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 101167217918116) (lf 69825498701855) (lf 3326221)) (node (node (lf 29138736029715) (lf 136354475212896) (lf 29138736029715) (lf 29138736029715)) (lf 4362592289) (lf 66527500754985) (lf 3178821)) (node (lf 11208532131) (lf 1925339) (lf 69826438291503) (lf 3539313)) (node (lf 58827831861283) (lf 990910679573102740) (lf 8523849851) (lf 13087506460))) (node (node (node (lf 73735) (lf 17046683712) (lf 73735) (lf 73735)) (lf 1531963) (lf 1585320401323032608) (lf 3277083)) (node (lf 153933305774088) (lf 11953832472922519257092) (lf 128108608430249) (lf 3260747)) (node (lf 10773096719422698307588) (lf 15906480269) (lf 13577312605488510992464) (lf 3441021)) (node (lf 7449468971) (lf 136904298930389) (lf 69827243663455) (lf 13087604776))) (node (node (node (lf 9887797112474236461060) (lf 17047249022) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959791645) (lf 1892579) (lf 3408169)) (node (lf 990879889489084556) (lf 1646665) (lf 7449960491) (lf 3244381)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 974931) (lf 1695751)) (node (lf 35737416605737) (lf 68725718605909) (lf 141304359002361) (lf 13422362668))) (node (node (node (lf 1140957193) (lf 16107044943) (lf 1140957193) (lf 1140957193)) (lf 35738356244527) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 35736342700049) (lf 630851) (lf 16175177963) (lf 3228009)) (node (lf 10920940892388331929636) (lf 14698586323) (lf 2039929) (lf 13422362648)) (node (lf 1466419) (lf 139103053766813) (lf 3187075) (lf 13893009460)))) (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 101167217803412) (lf 140202833862875) (lf 3260687)) (node (node (lf 29138736029701) (lf 136354877866086) (lf 29138736029701) (lf 29138736029701)) (lf 565315) (lf 62129453998121) (lf 3211591)) (node (lf 11476983971) (lf 6241787981) (lf 140203907735787) (lf 3252619)) (node (lf 129205167055019) (lf 1777863) (lf 8255266875) (lf 116558702215196))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 105015911211163) (lf 141302345441441) (lf 3178785)) (node (lf 50031738724379) (lf 112713432342661) (lf 16712016073) (lf 3457357)) (node (lf 11342749859) (lf 778319) (lf 13577312604388730732592) (lf 3441023)) (node (lf 11879702699) (lf 6376104027) (lf 14093884496544902529118) (lf 116559507521576))) (node (node (node (lf 112710479093893) (lf 123158724870216) (lf 112710479093893) (lf 112710479093893)) (lf 4362510365) (lf 15504007331) (lf 3522857)) (node (lf 6375612447) (lf 57729796874249) (lf 16040943843) (lf 3277151)) (node (lf 11745435815) (lf 114912724066449) (lf 1007667) (lf 16107044871)) (node (lf 35737416572945) (lf 53332555767837) (lf 141304358969569) (lf 15033172012))) (node (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 69823350956063) (lf 131407143526599) (lf 3277117)) (node (lf 87046201075363972919820304) (lf 876623) (lf 16175177933) (lf 3244397)) (node (lf 101716705222823) (lf 51132995510293) (lf 206716307161192) (lf 15033171992)) (node (lf 3959840803) (lf 139103322218701) (lf 3285391) (lf 131953475846196)))) (node (node (node (node (lf 10000343173) (lf 647232) (lf 10000343173) (lf 10000343173)) (lf 1515687) (lf 1843297) (lf 3408153)) (node (node (lf 117108525670533) (lf 138554572243056) (lf 117108525670533) (lf 117108525670533)) (lf 1614019) (lf 16712016103) (lf 3408201)) (node (lf 1351717) (lf 7315497029) (lf 140203773485287) (lf 3449251)) (node (lf 128655344124075) (lf 122060287918278) (lf 1711436586065690716) (lf 136349911810076))) (node (node (node (lf 79791760605864921497911300) (lf 15435874371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 855786745484361882) (lf 9445746397716005126304) (lf 3178789)) (node (lf 14631010459) (lf 14295867589) (lf 136905372803241) (lf 3342673)) (node (lf 11342749829) (lf 1827023) (lf 9445818464107210014928) (lf 196615)) (node (lf 16040452267) (lf 14832853147) (lf 14093884494345342271550) (lf 136350717116456))) (node (node (node (lf 647199) (lf 138551887888456) (lf 647199) (lf 647199)) (lf 8389140509) (lf 15906414757) (lf 3391789)) (node (lf 35736342749209) (lf 12101532530700077006856) (lf 1941613) (lf 3440993)) (node (lf 1035923583082487970) (lf 123709085524113) (lf 13651140118577370775602) (lf 10469212184)) (node (lf 91882494582086001678942224) (lf 68725718556701) (lf 141304224686305) (lf 16912449580))) (node (node (node (lf 10805715081) (lf 123159530176596) (lf 10805715081) (lf 10805715081)) (lf 11732696719620923834398) (lf 1044962122311188646) (lf 3350935)) (node (lf 1335331) (lf 1695949) (lf 62129856929895) (lf 3285391)) (node (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 141303956054201) (lf 16912449560)) (node (lf 12148170915) (lf 121510330736797) (lf 3449251) (lf 12482773050))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557072917) (lf 1826911) (lf 3326217)) (node (node (lf 14027202705) (lf 139652204838996) (lf 14027202705) (lf 14027202705)) (lf 17114325167) (lf 62129454243913) (lf 3506497)) (node (lf 3422871587) (lf 1925327) (lf 69826572574767) (lf 3457393)) (node (lf 25841543503907) (lf 990910679573217428) (lf 136904768684216) (lf 102265050841116))) (node (node (node (lf 11074183301) (lf 16107044928) (lf 11074183301) (lf 11074183301)) (lf 16711622825) (lf 1585320401457348688) (lf 3162395)) (node (lf 116560313360516) (lf 46734412161093) (lf 132506789404841) (lf 3162443)) (node (lf 24741763391493) (lf 14832738501) (lf 1974385) (lf 3219847)) (node (lf 7315234853) (lf 16711950553) (lf 16980476124) (lf 102265856147496))) (node (node (node (lf 109960827576452) (lf 16644595832) (lf 109960827576452) (lf 109960827576452)) (lf 3959857197) (lf 6913024035) (lf 3211559)) (node (lf 121506572230805) (lf 12027736546106338197510) (lf 7315742819) (lf 3490133)) (node (lf 56627600613411) (lf 53331750395921) (lf 9445818463007429755056) (lf 12482723847)) (node (lf 35737416622121) (lf 1810525) (lf 140754602934462) (lf 524332))) (node (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 11658900732827557789724) (lf 129757942939812) (lf 3391797)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 62129722466349) (lf 3228003)) (node (lf 57727112224777) (lf 6107603027) (lf 8523817079) (lf 524312)) (node (lf 131953275027624) (lf 123709890977949) (lf 1157564758855909600) (lf 13087703092)))) (node (node (node (node (lf 13020446852) (lf 131953878499386) (lf 13020446852) (lf 13020446852)) (lf 101167217918100) (lf 12913153249393756454942) (lf 3162383)) (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 4362477601) (lf 57731273269289) (lf 3195205)) (node (lf 11476967587) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 3359091)) (node (lf 10994736881380318609451) (lf 14564352199) (lf 8523833451) (lf 109961632350236))) (node (node (node (lf 319495) (lf 1695811) (lf 319495) (lf 319495)) (lf 4228341811) (lf 141302345490653) (lf 3326235)) (node (lf 153933775577096) (lf 11953868503918561476612) (lf 16712081641) (lf 3293515)) (node (lf 10773132750418740527108) (lf 1695823) (lf 13577312605488510992432) (lf 3359103)) (node (lf 4228243495) (lf 136903762026697) (lf 69826975227967) (lf 109962437656616))) (node (node (node (lf 9887797121270329483268) (lf 13422420040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8389091373) (lf 1925347) (lf 3424553)) (node (lf 990878240020267148) (lf 40136939708425) (lf 109412288176133265261609002) (lf 3277149)) (node (lf 10847144907794593103878) (lf 101553310987325458780586000) (lf 974899) (lf 14227767303)) (node (lf 62125695672361) (lf 51133398294557) (lf 141304359002353) (lf 647212))) (node (node (node (lf 5435957261) (lf 16107823216) (lf 5435957261) (lf 5435957261)) (lf 35738356244511) (lf 108203214755541699262988326) (lf 3359035)) (node (lf 53328528744465) (lf 745549) (lf 139104396091627) (lf 3391851)) (node (lf 10920940888539839889416) (lf 1794259) (lf 206716307161192) (lf 647192)) (node (lf 3959857203) (lf 123709890928845) (lf 3195139) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 548928) (lf 4630585349) (lf 4630585349)) (lf 12819308723) (lf 17114603743) (lf 3293455)) (node (node (lf 46730922074117) (lf 138553901154406) (lf 46730922074117) (lf 46730922074117)) (lf 581699) (lf 66527500509225) (lf 3227975)) (node (lf 15235080355) (lf 7315529805) (lf 140203907735783) (lf 3375481)) (node (lf 129205167022243) (lf 1827027) (lf 8255135803) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 14228676692) (lf 22541666230281) (lf 22541666230281)) (lf 104466155454634) (lf 9445746397716005191888) (lf 3391779)) (node (lf 10404368998033204142098) (lf 14295834821) (lf 16712016041) (lf 3178833)) (node (lf 12148056227) (lf 909391) (lf 132507192107241) (lf 3473791)) (node (lf 16040468655) (lf 6241869851) (lf 14093884496544902529086) (lf 123156577386536))) (node (node (node (lf 112159850864772) (lf 126457259802696) (lf 112159850864772) (lf 112159850864772)) (lf 8389140533) (lf 15772442787) (lf 3195179)) (node (lf 6375858207) (lf 12101532530700077023300) (lf 16040943787) (lf 3318163)) (node (lf 15503532199) (lf 132506252353741) (lf 811091) (lf 16643981319)) (node (lf 62126769446953) (lf 53332555702301) (lf 141304358904033) (lf 15435874348))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 69823216705583) (lf 131407143526567) (lf 3326269)) (node (lf 123705863938193) (lf 745539) (lf 139104396091597) (lf 3309933)) (node (lf 101716168335497) (lf 1531274456545771588) (lf 25233924200) (lf 15435874328)) (node (lf 3959840787) (lf 123709890863261) (lf 3293443) (lf 136351522422836)))) (node (node (node (node (lf 11074084997) (lf 1695808) (lf 11074084997) (lf 11074084997)) (lf 1564839) (lf 53332690051153) (lf 3424537)) (node (node (lf 117110136348821) (lf 139654083887216) (lf 117110136348821) (lf 117110136348821)) (lf 1630403) (lf 15638257865) (lf 3424585)) (node (lf 24741763391523) (lf 5167947789) (lf 140203773485231) (lf 3473785)) (node (lf 3020251173) (lf 15101272277) (lf 141304224653533) (lf 138548935098396))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 4362559541) (lf 9445746397715736690848) (lf 3195173)) (node (lf 1286173) (lf 14295801989) (lf 132506789159081) (lf 3375445)) (node (lf 12148056197) (lf 1958095) (lf 9445818464107210014896) (lf 10469212167)) (node (lf 16040452263) (lf 14967070931) (lf 141304358887615) (lf 138549740404776))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 3557138461) (lf 129757943185604) (lf 3522861)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 68727060930667) (lf 3473761)) (node (lf 1384489) (lf 132505178546321) (lf 1859795) (lf 11274616856)) (node (lf 91882494649641645491191824) (lf 105181121531399715726917660) (lf 141303956250849) (lf 17046683692))) (node (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (lf 11732696719070832476190) (lf 1071984270166769830) (lf 3375425)) (node (lf 2617548835) (lf 1679555) (lf 69826572574827) (lf 3309935)) (node (lf 8560118005452542083208) (lf 1531274456545656852) (lf 136904835801273) (lf 17046683672)) (node (lf 1532083) (lf 139103053717661) (lf 3482023) (lf 12482797626))))) (node (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 1387137825643986964) (lf 69825498701915) (lf 3178765)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139650796044462) (lf 62129454243881) (lf 3522881)) (node (lf 6644097059) (lf 1794243) (lf 69826438324327) (lf 3482023)) (node (lf 32438613270563) (lf 972894631594852500) (lf 1153058409375531192) (lf 10469507100))) (node (node (node (lf 13221666949) (lf 16643981376) (lf 13221666949) (lf 13221666949)) (lf 136901614280873) (lf 1585320401457348640) (lf 3195163)) (node (lf 18143619751945) (lf 46734143692805) (lf 136904835915977) (lf 3195211)) (node (lf 29139809902597) (lf 15906480325) (lf 62129856946257) (lf 3391869)) (node (lf 90673421184014633310388236) (lf 16711885001) (lf 140754468831452) (lf 11274813480))) (node (node (node (lf 109962438189188) (lf 16912449603) (lf 109962438189188) (lf 109962438189188)) (lf 3959857181) (lf 7181459491) (lf 3227943)) (node (lf 121506572230797) (lf 15503794375) (lf 7315742763) (lf 3539285)) (node (lf 56628003282983) (lf 62128917192777) (lf 1007735) (lf 524295)) (node (lf 62125695688745) (lf 53332555817045) (lf 1153061708313116862) (lf 548908))) (node (node (node (lf 13825851536) (lf 15435874383) (lf 13825851536) (lf 13825851536)) (lf 11658900736126092673052) (lf 1892455) (lf 3473717)) (node (lf 35736342732817) (lf 8560262142083443753096) (lf 13429734148749316948012) (lf 3359079)) (node (lf 57727649128457) (lf 5704933395) (lf 8121147495) (lf 548888)) (node (lf 131953275027600) (lf 139103053766869) (lf 1157563659344281824) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 136351925076026) (lf 1089541) (lf 1089541)) (lf 828761849185206420) (lf 12913288357382577569822) (lf 3211535)) (node (node (lf 29139004497941) (lf 139653010145376) (lf 29139004497941) (lf 29139004497941)) (lf 1441187619047604256) (lf 66528037642313) (lf 3227973)) (node (lf 12013838499) (lf 1679437) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 10994736881380318601250) (lf 1777875) (lf 8523833435) (lf 10469629980))) (node (node (node (lf 581639) (lf 1597519) (lf 581639) (lf 581639)) (lf 8254906427) (lf 141302345490649) (lf 3522845)) (node (lf 1261025489527668744) (lf 117111747322053) (lf 16175145161) (lf 3342667)) (node (lf 10773132750418941878276) (lf 663631) (lf 13577312605488510795824) (lf 3383707)) (node (lf 7449468967) (lf 136904298930377) (lf 69826975096895) (lf 11274936360))) (node (node (node (lf 86321394720901) (lf 13893173320) (lf 86321394720901) (lf 86321394720901)) (lf 8389091357) (lf 1859747) (lf 3457321)) (node (lf 990879889489035404) (lf 44535120453641) (lf 16040960235) (lf 3162463)) (node (lf 11342766243) (lf 101553901283135817486237712) (lf 1007715) (lf 15033171975)) (node (lf 35737416605713) (lf 53332555767885) (lf 141304359002337) (lf 1695788))) (node (node (node (lf 2214731785) (lf 16643981391) (lf 2214731785) (lf 2214731785)) (lf 69823350956091) (lf 108203214782563847118569510) (lf 3178813)) (node (lf 53330676293657) (lf 876621) (lf 16980484331) (lf 3457387)) (node (lf 10920940892388331929608) (lf 1744981) (lf 206716307161192) (lf 1695768)) (node (lf 3557187619) (lf 139103322218709) (lf 3227907) (lf 123157382692916)))) (node (node (node (node (lf 4630618117) (lf 1597504) (lf 4630618117) (lf 4630618117)) (lf 1515699) (lf 17114587355) (lf 3326223)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 680003) (lf 13282196226605859799080) (lf 3342663)) (node (lf 15235113123) (lf 5436448781) (lf 132507192058031) (lf 3408249)) (node (lf 102266259726498) (lf 1728711) (lf 2072701) (lf 126454307012636))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 104466155454618) (lf 8302034753247350751392) (lf 3457315)) (node (lf 10404369013426366930962) (lf 117111478853765) (lf 15638012073) (lf 3211601)) (node (lf 99517145063557) (lf 1712335) (lf 141303419363565) (lf 3506559)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 14093884496544902398014) (lf 126455112319016))) (node (node (node (lf 253969) (lf 131954818023496) (lf 253969) (lf 253969)) (lf 4362444829) (lf 15906709731) (lf 3244331)) (node (lf 10551960982613844549658) (lf 12101532526851584983048) (lf 15772442795) (lf 3375457)) (node (lf 15503515811) (lf 123709085556881) (lf 811059) (lf 16912449543)) (node (lf 62125695639569) (lf 68725987057693) (lf 141304224751857) (lf 16107044908))) (node (node (node (lf 5436219409) (lf 17046683727) (lf 5436219409) (lf 5436219409)) (lf 69823216705567) (lf 1071984270166999238) (lf 3277119)) (node (lf 10805805200) (lf 876635) (lf 16980484301) (lf 3211631)) (node (lf 128105521160359) (lf 1531274456545771540) (lf 141303956185305) (lf 16107044888)) (node (lf 1482931) (lf 139103322218653) (lf 3326211) (lf 138550545711156)))) (node (node (node (node (lf 13221568645) (lf 14227767360) (lf 13221568645) (lf 13221568645)) (lf 104465954128038) (lf 53332690051105) (lf 3473689)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 1728707) (lf 15638257833) (lf 3457353)) (node (lf 29139809902627) (lf 100344827939109294114897932) (lf 140203773452463) (lf 3506553)) (node (lf 3288703013) (lf 14564368585) (lf 140754468831452) (lf 139648446742556))) (node (node (node (lf 110510650499205) (lf 16107044931) (lf 110510650499205) (lf 110510650499205)) (lf 4362559533) (lf 9445746396616225063072) (lf 3227941)) (node (lf 85837127537679366701088780) (lf 7822338331541218279556) (lf 136904835670185) (lf 3391829)) (node (lf 810740302977712260) (lf 1712209) (lf 8892402629997261095088) (lf 11274616839)) (node (lf 16040583343) (lf 14967070875) (lf 141304358756543) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8389042221) (lf 129757943185572) (lf 3178801)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 62129722712109) (lf 3490145)) (node (lf 26940786663433) (lf 132506252353681) (lf 1859763) (lf 360472)) (node (lf 132503030849705) (lf 105181121517887267174711324) (lf 1157564759124410608) (lf 102266661453876))) (node (node (node (lf 14026940553) (lf 131955623329876) (lf 14026940553) (lf 14026940553)) (lf 12819325103) (lf 1071983720075411622) (lf 3408193)) (node (lf 3422855203) (lf 1794253) (lf 62129856929839) (lf 3342703)) (node (lf 8560118009301034123400) (lf 121510330785989) (lf 140754200363224) (lf 92369446043676)) (node (lf 1466531) (lf 139103053652125) (lf 3514795) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p2461461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc3864a3f85460dd21adc35b086d1a9e17c850d0d4e1c9437b4a3d91de1c5251dc25f0f8928e61dc85c4946f10542e44a358baa251a46ac80500cd22ce2c5895f1166166a332c0970cca1ca438b85710a9a152c46a82069467159c48f4a2f945e017a518c44b08fd28be30687230c6528b627c85308c7b1914392863c8d4b1a9417c46fb930a1f5233bc67700bd184e37d861294570ca42004a21877608da2a1ca210a8528a6163839a8a8b0cf419c847c8a87150c2a28329099e0c3244bc565112d289e192832305b928960ca823894470a8c16e4a1f943e125424487b694430a6c14e82dc943f1eb42458854943b0a140334a1b867a0cdc2a14a1983fa08da50bc55106e92856185840094270d1c2994a11892215ba507c4af08b925fe020897e941b05544c24a0188962802505c4d50331282609d845e940f162c2db45e98e4617a4002468f8e261a3a502c5310e331c6438d87029407127423b4a018a2a11da4ffc4530ac527f611382128c93231432448d591aa0dda4fdc3fd13f30da41c4492f84aa20aa357c6af05f11886310892f0ae127de2c285830972178a458c4db0b491c9e39388b10ae127d626a853e93e70e1c2b0821093e3083c2b083868bf70d1c2ba85fb0e3127be36d842a93db025c057458789720ebc2c349eb8aa20dda4f4c34705b51afe15184db08c5199633286bf125b081c2ac83768c9f24b432749e7874a160a236c14508d922b6456805e8c3b1c6c30e49e58e42188e05786018c02188a4f1c3a10709183e307805e8bfb05c432785fd0c3e02b24f0c3a10afd277e044899493bb027410649339266193a4edc5fd0c9d273e4e7820c93b3050410f49d780be1ad4391860c93ab12fc1d3858493a708844e8c155043d22a642588a8939f009405149cd81120dda4e5c3a70b05193638d864c939304e44dc49c78932117a4e2c0911351270e47a842a8bff0504310816f0bfe1942466c5d7119922fe0b8828f117e19324e0c34701de0b6c14789bf917e1a724dec34708551aa635482f8937712042ba49b98442082a4dbc64f0e0e187a46bc8d70d7d26d608d820a9367025c4d8c0ef015126be1d3857e935b039405449ab896a08942c049a981ca267a4d3c2a306f926961d2857e93470ebc4d0c4b30afd267e01c80ae912f159c44b499d893e117a4cdc09706f1266625e85448d57053c10f4125824a05c22f9c2f90be61aaa4cbc0390aea26464c880aa932b15d44c9c0a913231c7c4c7c6e10c41263615c846092db112c24f896c931725d409d817d08be1184193801f057d26262498987868e0b624c2c44b058e127423d497987ce25e24c1c3bb017526060fc820a84fb017c13e86778c261bec33b497f827605f24bec08100cd25ee15d838292f30dac1c4497788960ad424e846092eb04ec15e846092e7159c2b849718aca15c24b7c41106da0e6a4b6c13308bd077e0ef806692d713ac4b4c44d08b9258e4b489630f3125a62ba84810922120c247877f0f2e1e3422582c702aa11ea4b1c57512c61e342b884810aca159c3cf879712cf14544b2c2c7089611da4b1c57509021254244877f0f2e15c422585650f3e258628a815508f1257e2b2856e8d4b0aac35287230d1517ae2f586a505f125760ec834b0a6516ee2678523037e06ec11a406f80e201bc14743bf877e10622dcc5bb0a8e16e24adc54d0aa616da4acc4950ae906d60de81b502fd1b0638d86c092af0ad422e4955889e117a4a9c6a705f125462e585a2929f08fc408494d911a09643e9494b8506019a4a4c5cf128f10542e24945858e1fc24a1c3fd06d20e12484c251047a1f0a373c9090dcd250646a8378927f172c2bf493d84a209543ed493b8896117249cc4f108bd24de19383250b3d24d628a85c2926717f438e4931856a1182497c5ff0e3d24b62fe86668c5f1804317492192422492495c131041524a60fd820a8bf710ac2fd86da924f2304147492587a60df2313c7250c4d196e394865a924324842b946558e4a1952491c379124322f438b4835906a003248fc4830add24762ae83828fff1ffc006491b8b9e208248cc2230b05245e24d857e8b13089c25a8588922b1a042fd861d0151244e1b68562922323bc36b490f83ee082a486c1f70421242e22a856292131cbc38049078a0613ec482c05f05f2183c481c7250d4d240611188ff8742160a47ec3f1070923ee256857e91f30ff42d148f787de0e1247ac6850dbf1b8436f48dd91de1c02396c8dd0e5923ce25a845e91e30f4c074842691df1cbc39648a99152082a476c71b0e3123ae225849f08f123a6462871491cf0da42b148e587fa1692471c3a10b0923861b5856291bf136c2d048dd8e5e19f2335c6010cd5236e1b4839a91b3199446bc7290c35235636286688e1b1c342ad48d380be00ec30687230c05234604e82108c2f1a5c2fcc05f0bf2185a467c2a306f11b162ff86c4919b12ec46348cb8e521c9a464c2230b01231e1138580918b1cbc37348c389761602460c719117f1c6c34045f1800a017c2f687250c1d17be00285f10bdd1a1e3008686917b1ca435f48bb86ee22e60448210916f001417c85ef0e261aa245ac0b9047122ce39388b18e521c5a457c7290cc922b630687230cbd22ae07a8066915304c409b800c914f04340cc8309861200321eac34307aa10aa452c2b50705) (q (ReplayFast.packedGroup 6 0x2424563cabf0ff52b1630080aa958719a4560c98f01512afe12287c4957b19f447785b8957709c413985f48e5b1cb42d14ab98ca618045584ab78856188e31186e2956b0e9c4004ab389ee13bc531c7eb14c52ac60fb81710236083c04480aa955f133c2904a8181de038c3ca4a4f847e1f02422c1d501de293c147472d950217642e585d70e5a2034412889d04de211442b87f3155b088c5434845911203bc3f981f704460834044899f131e1a14422472d95021cb43ef87fb0bb22024077822303aa172c4098aad1016121c2808a55150e200252ac3470a621c2c38187090c022952556c7fb101203bc0fb822303aa29e44008a4f051e09a410f890f041a055c01287fe8e5b1cb455487e0955710641cd4aa9954a243a553c6df0e112a9609a813d0dd929fe04883d306ed1cb63968a8094f7112c24d845e9383088c2c2472d93821cb41118a7f150e29ea551c6810c3a26c253fc72d14fe2a8608d890e953f164453b472d8b961fe439687f094f7172c42a885d0e5b15a4280859104de16d43968a7a949f1a1436f86810d3a18745274a9d843611ea54dc089136129fe0ea85cb0bb200e424981710ca2276c4c786a10dbe1a0c53d826f149e223a53dc5d70bb221124e0c5cb0bb2112c24d8a9914fe29ec08d84610546243c3f787f904de270254cca79152f086c4c24a958572117253fc49b0fce088c53f490f8446243a53dc49b03aa175c2e585d90072124c0b8865113b6193435086830e0629ec1a3888f04de2112546c47708f606f42914a818ec62a345404a8f8d3e2a3a549c3c7079e1aba548c4f10b4d2a3e27c852c951b08f43b24a818ec22a042d14a8b867e10ea544c349068229c2540c7630b961d943be859104de175c2e585d915021d943bb81d50efa1dcc1118501090e29dc39a869f0a620d1c3b58a87874e2a16259858495032a043ba4a8389fa1ab2540c223093629fe2c283930936112c2eb85cb03ee11ec23b856302ae0564291829f099e04f422f4a7b889629ea53ec44b0c721a7c53dc5330a62136c27c845d08ee0a8c16082d494f30e9c253858494ef15a428085b494eb1a743814a73874e268241ec00910791f9600487e494e3101c205890494df00d407680ae94db00e4249817094d72224394888694d31f3c3eb84f513df00244f74a6786ce0dda532c5cb1055298e00580090dd5298600580090dd9265e41183a7058e129c4cb4a5f879e10aa52ec0990ddd270601c81d50926270252dc5910b6a08c40d584cb14b3017c37e850c94af0d0c4824a558d3a294e36f884a94a3175c2508580949f03bc42549ef80161b224cbc47712a715741cd484b8072124c1a3899f06e70b6c1b9842a9093136c2994845847e1f4c3eb80ef03aa0a3a420c11b11711e2e07283d30f16271241ec00b0ffd20e600586e0906300e44c4482f801620d240bc6d308191f9600586ee8f93176441047ab86fa10ac151833f05cd1e2e1a3861d13dd1da60e68532858b0cc430b82c48e5f1cbc3c0823f0f091cbe12082570f851ca62eb84a10afd1c9628d84768be31ebc3d485f083e311342b141ef83de07c42f7472383fa0a0411a471b840208e2389c56107111c4614d8388861b12544cb42c986720b22162c33105890b0e19882c2858b0a5416242c3852a0b0a005c00b06190026004830c801b2104006470f90720032383c84900191c163b4800c8ddf211400646ed902e0032375c7e500191b9641e800c8dc31e2c00646d590960032367c7ab00191b263e4800c8d6720c4006467b905e0032183c30700190a7614e800c85230a44006429f853e003217ec2fd00190a6e14d800c85430a8400645f78cf617da33ac67b0ce9190e33d86428c5b19ec316460b8cf6182a302c67b0c090be636a82f880bf1b5402f40058daa0012224c71308911ac638986ea8c8f1c4c323463f8e2618fa34ac7130d291ab639289528bdb1c942f6468d8e4a1a32338c7250ce1182639286088c1b1c8c30646258e461892344c7230d9d042634481088ca71a24329465d8d12197234ec71b0d3918de39486368c6b1ca431a46318e5218c2308c7290c211a8637086a0899b1c1c266431f8e0e0c7a30ac7070c291a7e38387048c731c1c34f43b78e5e0eda06bc72f01ad156e388855a8c6f1c3c2ad44cd8dde133231ac6ed099911263728448876f1b241db431f8d660c7a318c6b1063d0be635682f8821318e408446158c6e0422308c6350211035e31880d680bf185402f460d8c1a017a2fac61100bd00162fa80048bef17dc0024a1b8896158a2a1ca1b0a85262e004898a8d4f0cd435345fb891e17ea2ddc33d0b75234e01588d2829b00b40a64149805a05220a5c02d0295112614c8448869f0cbc1a742ab85260aaa286c3350a19143e19a850e881f0ccc207440d86661032156c293055900ee015803a858b00bc16242c3805e0b0a1a6c32f0699293614085c88b0f17742c342bf85360afa1b0c33706c1148619e852088330cec20c4523867a148a164c29d0591282e0dd8a0a930703144c143bf86760efa525c2c708ed292626185b28c27184c02f46778b6a14b40e385b30a5a03540eb82798cee09e2481c40d05f2240c36845ed8bda0012523c52b0a6613f40eb89048e4f0f44393466d8e5e19b2522c58b0aca1c9e393859a948712542b94a41882a0d641d184348e1b) (ReplayFast.packedGroup 6 0x2c62153c0dd04da062c133c23f0fba17343eb418b89220754493857482cf21dc40d85cd01de21ac07984910db623b42ba40018002152c18c837915ca062c0778b210556059c01982a7015e263c30e86850db6099a155c7590b9a1d4a0b3c0ef02ce263c30e86850e3e1b6c4ac826682cf03bc4cf80af081a15d40b38b1d055609ac345868d051e1a2435b8685081e0d3c36f8428881b1c8438f86870dbe099e32f860d0c261ad4369834f081e10a20e3c29f0542158a0c5c0010a960c641bc8567163212442ba87210ca618040c58449054e071c58e418b892215d438e869f0e3e1a84390860104ce10340e3818a881b2b3430682c50d160aac01c898684cf12442ba87210c022b345728a490d5a17ac307868b081a0aaa000c5710e4218045688000830f19d42fb818704cd000631980008cbf0714135828e8c6715c4314c7210b2718044d840f3865e0ccc21440018ae21c7434f8ae51492080c40d8b19092203cc0e3818b00021ab41a183cf0a6609ee18d837c800315c4248840d0002154413d440d838e1c7434f87210ca600e41a3816f035e14c213dcae514920c642f5868b06f215c439086530922071c001c4490555000636881c7092215c43908601159a1c7c36f865315ca00041b3840f158a10340198002831713fc0a1c8b10a59000e5728a490d5e17ac3458675149217dc0a1816f02d600e41558921160d00060e387210c022b3438e869f0ca61c545728a4906f20c64000844900061c340f985ef0bd21aa434584ff04f5000e0e3871d0d3e1c84329800303151126019801902e1000e0a1810102d500060e3871d0d3e1c54001800103ea1c340c5c18b09921314296418b838e1c7434f85eb0d521a2c0c5827b8a620d1c155418b8a061122079c5710e4218045668ae51492183c07985510b260c6435640f38ae21c843008acd0c261b4c307805f0cf21834345866f0922194c52480f3031615640f9837914fe17b400c803302e20734133418b8ae21c843008a490e3e1b7c572840f081a1ab458d86270e4218045668ae5149217b40c5827b138a0aac492427b8e2a19b405a827b046110361a183cf084903ce001800103ea2c5a059c5650b2215c438a87210e2e19b447786870c0222f45818acd16262924059826f0b6e16d45878241076603cc4d882750a16142420686d10c4e1ab418c855906ce2c5218cc37706320de2312c5f30d9a0f7213ac3b3161503ce2b28591160616a42b5852515fa1794309841b102d02ce05985650ae21c843008b04816702cc07981dd9042176c41240f38aca15c43908601015215942b88717117a2b94524871511de1c843008b13159a1644581865d0cda080c07280f304ea16dc2da841f0a1606ac28481a906fa0ddc2ac836714b602d4314862b0c4a17cc33782a9063a0c6c13385ef023a069a079c5650ae21c5c45e8a490e2a23bc390860116262b342c88b030c1e03cc2ac81f303ea0ddc1bc85ed079e0a9c58e40f38aca15c438a88ef0e421804589859116062b34307860d0cde197c0728717117a292410180f30aaa0d9c18680ab006617b4583881903ba058430881870f890776583865303ba04240a08145130a208a0eec187020607740b543b7804a0032079cae5149223bc58183770e1a0f3c20f86ad099216ca059c491148e26542b285710e2a23bc3908601162616445818acd15fa184c369860d0c6603cc2b285910ae21c5438b88bd0e42180447780b31626280a059c36501660f341d983b6940715942b8871511de103418685b3103213e4280882308960b1c5014aff87661032523c5650ae21c843008a470151292614b829306f1291e07282030aca15c43908601159a1c544778b130b222c0c57e860d0cde1c7434f8717117a2b94248860f148e0a5c57f8266948f2b94581837706f20f3c211841f0526291c52486ac964312444ca4b1f90c6176c4354b1d959a183434582ab163700cc0554b19905617344124b178ae21c5c45e871516021c843008acd061a034a58ac0b514b52c4e2c880d101512afe55f8b11847e08f43e04b0f83a603ac1474b0d81b602a2585c613102d0ece1b283b306ed2c2601a80ed01592c1e08e8266960b00d405540d38c1a183c34585ed06ce0ddc1bc83190555034606880d30b6d28be51780f296070cd419985b296030a5c14c870c95c716442058ae2957f2afc3f04aff839a2a0c26f84e50d592a0e299852d06862a0a57ec59104ea14142da472d8e5a2bea57bc7b115ed2bee3d287a715f308fc3d04af78012002c3674a9f84de2a7a396c72d15e32bc44084af5897226ba579c3a511192bc64148aef847e1f6a576c20d021600943834add827a04d4383472d8e5a2b72575c5010ad216ca574c0e515812b0e561820695cf10a429485b895cb0d941e38376884314c421085b895c709dc2db4ae1848a1f62507c2b1141d2b7e20b85c095bb2b544134adb8dbe194256cc2b1093a117256bc09113612b56407823f0fb12b2627785a4956304f409a86ee8e5b1cb44038ab115921fb2417c009105d2b2611e881e95631dc440385a3044617642e585d7103e21ec442887f01de09bc0ea828f0cfa1a04477861d0c9a2a7c43e8a7910a200e42498ab08e5b2b243964ad3807202aa568c0dd01512b3e12287fa94c320745304839801220e2566c02b01552b2e0918a6c9593))) (q (ReplayFast.packedGroup 6 0x16cc46e852a9677088c4f34b3986fa2b941528904966f235c055443f8bba0d641d7843e966b0244071899e966704f436446e58f2e026437249078a6614b41a58343120d06f6163847708f62aac0de830b0a452cc63f384a70fe12cbe2b2889710ba0d641d18985058e055c17282dd003e0a6a596c2c710a5259e4298967110d2cae4c288008c6f009418441f583ea0d9c31b463b835e06a40b545e98bd218ea433c5130b811d6619a83310882112c3ac886696531cf43c489048d531aa434a82c296372c6c5918ac4964f128c592c45302ae11e2591c7fb163b09643e146f58416084c0fd82aa89cf02241be4249848609243f042f989ce0be437a45098a1216d258dcac504862c0258bc40509aa172258ac79501321c3a589c03905b12c3e1ec84e10b352c2e09e81350d912c1e197833308492c1614b829306e92c0612687c4934f136c2cc89a708c52bee225849d08bd2bc65668a491209233e04488ce95a304d43674ac580022bea55fcac908962614163847702b2148a541c4fb08d1049601981248c7718ec0964a4781d617d2501c44f0541279625782be93af03944c3c091132903f60b880fd02dd246e0b180ac9097072c3ed482f81ca265240bc14d02dd00060008af08eb3159c234472d93ae0d32344c87500160024383400180021a2237ec4050b6d1bee27c8a4a8d131a2440346d184821e4a344c7d1047e207a33cc861105d000600085a28cdf298427a882481c300d407080ae8cbf13c427b886d00160024006465789e21fca316c4f10fad189601a8170831f07340ea87c480031cb4000818f0ff50aae04c87fe84ef03744ca418f8ec6200c3fe8745031e25c439087170d0e180433588bd04ee1f7c04b84cb055620342ed880901de02bc4cf80330c4a09c41398abb03de081c08f80d28c4b02bc01984cb051e07140b1820703de2c342fa42ab812e0aaa13bc763031e25c439086530d0e18940448091011a02544868785019e008413b822d101909de08d88030ffa1d1424881d502d609dc0b881ad04e600d430785ed01f61ffa312c9710e421804155880d0bb626c440442ab92e21c8430084cb0e3a1a7c38b88bd0e2a23bc2d488030ffa1d142b58525092207542f2841b0556062c06d88b10aca14cc296823109fa141430782750d5a163c2db42ab892225c4390860109961c7434f8717117a194c4018745116209c40ea85330a5a08c428082aa899700d407580ae855709cc0ea8abb0bf2191c35d834d007229b4155816e831f1d8c40985cf0b9a202440680ef0922063c3ef81dd812e26520c7c763092215d438e869f0e42194c32e81d501de062c3fe87450b4a136c29681b1132a0224048808d012a24343c2811b019e05ac02487c3034e040c26585ef0cae063a000c00103b9165605e80a28a1f14cc541834b0c1d13fe085821e881305c40b78647055703f40a642a787660ddc117c3190c4907763b281ab847e1d7a059c0990e0900063968abf00020224048808d012a02cc11785650ae21c5439088ef0ca606ac153823f03b90a9e3e985db0fad09de0b880a7051d06ae044849104ee00d40eb81aa84ef159457e84910b222c0c04482a70f8a07342c88787102a24343a380cf023600840b582ab0bda1914307814d04ee29da155c0fb0dd90a9e248808904de0754486818b0236029c0b8422f881e1244224857503aa0aac390871d0ca61a7c15380cf0b4a2434117832b004201a402a42a78f2a173c3cf422f8b4a243426d811b0a6614b4536817102d60cbc0d7802b0c1e183402f86b50dfa0d3417582ef0bda051428740b3883608bc0594267835216d2117c5a90ad61794116c4f10b49061e1e3842682cf00ac05640b381662c6424885750e3a1a7c2d284db0f8a0734299834b012202cc58c84910aea1c843298167012a02340448187014e06aa0c3cb19092215d438e869f0e3e1b7c39086530cba169426d85330a5a0d0c26d82030e8e1e1c40a890d019e046c024816b0f8a06bc0d384cb030e040c35785ef078e17d420484268167059c04a808d011202cc13341ab82e2041e08d890c816703bc24881d50556062c2ba826b045e1c54390871f0e3a08fc11686530c021a8436f869f0b4a212c26d895d121a046c0b5802d0282183c0598b010bda041c0a2870d0faa0d8c0fb8a1a8167159c37d87ca80032afc39680b3000200d40d5840f092211242ba80eb13c906ae537898f054d0006000840f092215d438b88bd0356112648d882a881f103444e85db111d10362e785cd111106ae24881d50aea1c7434f82ab03560ed619783350a610aae13680db031506ae24885750e3a1a7c0ea81ab0b4a136c299823186260c441be41ab892215d43908601159a1c7434f86530e2a19b40ea8a49081a038c1da85590aa20d941b382ab04d6169426d852d09fe06ac35782310c5a02d2155c1d5092215d43908601159a1c7434f860d061a0aaa1dac0e30cda0754524837706f2112420782f70b2a0ed4145823f0b4a136c296865f035606bc118816f03e607d401c85e90555197e22482030c1a017c31d82ab0dfa00e4536850f02de0514096440f83aa050c1ee86cd0c2613fc2f9440d892215d43908601159a1c7434f81d5133e062c135860d0557169435a84db069a14ca000c0010d8a0a9e38f85750922099c58c400182ce000406e82a71642) (q (ReplayFast.packedGroup 6 0x8da3c8c79110712f260fe844b093611ec546847702ae133c2b18a7b08ba00a414f4bc7895216125e2c87109de13dc3f24bc390e213d427687e48dfb0d8c2a886fd078524a609a8928978300240504bbf93d6166a1e4c3c9080e109a5dec50108d52eee04789ac977305ac49985729327264c2b84b95806e15d44074b698c8e17d249ac5cd12692d6e24c893a96ab0ffc27a85a4900314442288a4a887f00dc407843f0ace15944058813059a203428a844b090200dc4078a4b08f220040aa84950f490b3601b880f09220b345b44b23900a0fac5dd46f584421bd221fc7fb164620445de8717117a120401b880f087e1e94248848b092a2034405880109e2112c4ab845d100e0a8c15c85a5078a0dd41b184e79686158a21fc48109ce20345ca8037101e120c405844b091e200409c8bb90e5e10fc10882ab02a22612273c4f112121f7c09c8b550b4a11942af844d078a2d6c151821109ce201a5b4c037101e123c59546f596d21bd25dec0370ae2203a5ddc3ff10792ee601b880f0902123c23082b91001280624c8a00976f10542ea85c0976b159c245856e93c70ea458d47ff86d2278a2a1c11b08c110fe0fd87fe887b03bc03dc3d1084d007e1d785dd06b20b74172801f008601ec03e843f087a0ee42a149118b6e24442134bb38772106247ec09d11f92ebe04480ae9753023404a85ec973b12d42c24b998936161201bc0370ff5230e11288c2972f08945cf4b71897e2dae1d6858496c7141427e89049583006c012817c956b12a423e42878b7a06fc14349af935e1b6201bc037163a204246fc0891581231e13489d902dd1c2e1a38428806f2e7401b47018a52295c2c685b48d07112c18084ef0ab729ec46f845c859b05543d24037972e2ad401b88c7172e15dc2eb880d090a124c16687a486e70a3c5a8852e859b202c225815502930e4c23d4037918e2e5c2bb8b6b0ff6175c2e58813101a202401b8b9902920d1c55a42c58b1a2ea20a4c4290dc61b74329869f029213e4280880b058a05040aa87a503aa05ac299811b09b629ea162c44b08f10526214855b0db900de4638b970aee2dac3fd85d70b96204c40688090e8a1ff440183a707421d8c400880701de0d1c01b8b6302920a8c162880b0896117423084db16a614ac1b683730ac600e408787a502761ffa162c2a510061ff43a28b6b1012231c2eb880d0b96204c3fd80ef006e2d8c1a3856917661c043858373118a1a1c1668bb108d2110c538414990061ff43a28b6b1012231c2eb880d0b96204c5cb83a710020e8440387fb0ec603bc2bb803716c60d1c203840b058a2dc40a4855b8d3e2eca0a4c569068e03bc3a287fd10061a0c36e8bb1085617d430783cf0c8e1ab42c68443029211ac46287011765052630f8149020a156c1b880a88d33231434c42c590061ff43a28b63068e102c5d7868317620b1416a869d0e062ece29881d10f852ec613881c9051d2ebe31c869f05aa14c40e482c496c70d1c20585010a0a13f41628a71079e0a942158b6305a900de1a380ef03b200dc1b985310a0216c4405828f14fa1a0a1b9c70b0e061c24300869d0dbe0dcc0574b978b0a2e5c2c28baf0936202a5d7c2cb118e172c40987fb16d6175c2c2880d1012119c1648bb1080a2d34403876316e22eba5d8c501068e12d43d281d517361c2436f8b9908512ebe25a87a4975b0da41c14bab8a0229dc2dc858d14e12ea62c78904974f183c3388264974b11442b14ba387ce0e125d0c58f0b65295e1a58a56918f231c4068b9d095a16025cec223173a1f7a46fc029057d231e46f87a5173a1f7c25a88c6973f12a42c04b9d92121fea373c6e70a6123d62e085c3080a09a421488f5051d2e6e1a384930a612e66077876291bf1fec46f848111922e5648487de935f22f41bb48df91be1fec5b5880917321d8c5ca89af10012e663b187fb16d620245ca8b97896620025cac0ef03aa0d1c01c853317271c2c5c8c60101592e3e077828e971b03bc5c5c03901591b9e3738468971306fc2904b6b96d61fec5c3c3f70e5d2e162ec89e69707175c25688c897030af4012846496ff0e7c4524b6787a60d1c0748b6696fb1c8430089a896f703bc0ea8039068e124c057861f0c3a1a7c34086db0a620a3c2d8842896f3009c1504b5b900a0f9c5ad4b778bae23225bac4f10b412dce192846496e3121c0ea80ef108a295413484f90a02204c2e585c296df12d42c04b6d87de2dae2ec85a296d304dc09887fe96cf10ac553853296cb07dc111820c96c718e436e4b6183aa29b25afc3a1070d2d4e40284ef09ee20f24f8c20f13e207ec5a94b5d889611ea5adc3f910792d661cf838696af0e2422d85a496ab12c449c4b53857a0a6a58ec24316392d4634f868296032c043fd4b4f827211825a6c3a111b51a4e34982c2969706dc5a5494181262504057861b115e22f4103801913352506009801512812d2e089819883bf07840ef4b498bba15fc25084b905911e2e11289e68af31e2c2bc88291692094c3fb4b4986de02f44e7c1f7139e243a4a0c941040d1e2e5a4878a8c13094c414404d809a18243074b499052094c59d87f68c2f11ac23481470c2d2d1e2a58a7e8f17223425684b3096a226c42d878b0f79185e30b82c2968b065408c4b4383fe0a6a59fc2b5167e11825a0c41511b52cfe2ae8386967b) (ReplayFast.packedGroup 6 0x1a1c43281d506760cf43b78b8f04d21724359887100c6075424888650ede03bc2ba87210d0e2e3c134852506060c1417d88790bca09bc41e88f30fd6094c3c888f903ba2182479c9830b451ace35987eb156a23cc43285d9188d23ce40e876f06720cec5a6886108362ad435987eb189a21e404b8b5100c61494181833d03aa2dec2f1884f074e2aac2ae83631362311430d861f10d222f434f84870a0223cc0a14c4d8b96311e628887496a30bec18183050f221acc3f5825310392ae609a813d053d1ace11186b3121d2ad655c886500c620740ea87cf0fd60ce419d833d169a218448c83a7109e1dbc2498039108a03bc1348a550b8e21e42d8870b04462ad255cc7cf16761faa55acab90dc51f3e3e7881c90db2d4429847cf84a21f3a031c86d00c60cf419b8c4d095a14ec40e85d7189e21d2359c929027a1aca031c063188d26e65d4860e80c721c455a8c4d10da0cdc19e853f0a7617342ed886510f220740e08063100a09bc3b7897103c723045c7406390e22ad4626886d066e0cf429f853b0b9a176c4328879103a07043b780ef12e21c84343828f04d207f411a881d00ca018c18287cf03c60664128810d13712ad662c8875156a31344368c4b8bb6168255ac871090220744368c5910ea2ad42b687210d0e21946268303060a0bec3e782510fd608fc41e85a50ede03bc4c18269051e072c62587b0930707e40328305046a08dc0cc8983021a084262ec33906760e7446d4c5b92a611fa62ccc4f1039315e0d2817098ab087423f4ab58aca2ad2629c8ed0ae1314612a881c956b2ad443c4c4f84b21f3a626cc4d188f1f3c6238874989b0c0c182865e956b173455a4c4b844207dc106892b0416009435949b993721faa623c25910392f361ff83eb001523ce1e283fd18462182052cbcd014a113c47940a5814a1494032814f044a311a624c5d91841029660184ef0149300e1ff88e189ee1692052cc430402001c00580b907d608e402a811711c202925e6c44f040208940a7821f050214940038133096a2dbc5ce845f08c22f342f183271805311e09984b502f123ce09988f2988b129c5254c43844e24aa620c28b015130fe3df87b70f721eec280895f0e3214b261ec03902de26de4db80aa9877029406644218d021c0c210828e987312442ba4c37913e09544134c3584aa208a619c7bd04aa1e9a618c7f303aa1e8a617c7610fe61f9c53687a2985b1fcc53b87f0985709543b04c2980520a6a5cfc227173d28562e580798b420ca42d140558192033403c805486030c0450a4c2783f20832612c3ad1149308e04b837694cf023453345278b1e101c2d98527084924ce2488575126629b2610c3f70b4505d6227813302ea046238dc1950e35307e476856c983b11344984c1b917a232c5df4c19917a24b24f2c46308be0c944f24c1789d6117a60ac0b9046d304e2688234982313b42d04c0f890e2a6443e4c0d824e047c2f74bcb89e613ac3444a538e421c7c30086a114a52de64958bdb0e0d2d1605c80cc878702e41e14b3987ce167a380c32f0e010a9e52482a68d530a54354439389520e4a2dec3690b7907a622a8b4483cb079403081e88cef2c0c33b40d39492034a1bdc37b167109d61998274920f0ed448342a786660a9a52ac49314a91bf62a586fc95130ccc5444b63866a2d8a52bc32f14ad29c61998a708d530ccc3544b298aba2de24c5c78f165100060ae80008be31cfc2f8497f92fe262a1c9c225072512e624f8bca803f12e400f4c0b844a2f1a2a2c2250a89271e22589c6968b08045a24ad988962b62507c4f3141d30261218aee9003128c4004b5b89e22d6a602c4ef0cbd1c96228872493df1f3c4f7483d900a20f23f2c8710fc9203e01b880e950721e40048c048d2f09443ee436786ca0d9c2fb869682b7044c0ad46978d2e1abc1618a8280ff121c0ea816a808701fc0214c0787c20fb40054c0590f2002c36a4c0387560afa600c681051d2ffe4958bdb0da90e661b4888085bf0e641c882de97fb05545ae46a9880e1aa24bfc4b712fd2fee0aa84ab08f12fe625b845c97ef12dc4b44bf5813627ea4ecc1fd13b12d7624f8b5c8ab72d0c470417d89de168203ec44b08ee2a3418084cf0ab5011603e804502f9054e0fe815304fe087a5bcc38316f20e125f9c4b511c52fc6229815108f10e4e1c9858486930d24078842a97df0a042e14bed826204dc3834beb8502251a5f4c09f0e092f9e10e85c897cb25d415e8be5089a0fec1f4800883cf04c409b800c82f305e403e81e68d5707fc3554be592ea026c2ae838897c7066445a4be18bae230a5efc56904e2142c2da49af81d20f4c4d74bdd826204dc382492b83f624aa5edc099026e27f249cc13912712f661e285a297af220c2eb887e97ab1f6c2e587dc97a720942eb882897a30b1c1714bcf8b9616024d7c9af084d2f362c28581075e178a55ac33d067617021bdc29705260dea47bc0ef133d16f61ce88f68a73104c2e2447383fe0a7203ec17900fa05f20bfc0bb047100f65cf8155095211cc2de803d0a7205fa304c2610c1115162548585036b0e4c5cf81550a8a05fc0da853902aa05242dec55f08a2087c2de8522872705541c98ab49797112c09d8133053a11ea2a2c4a90b0a0e4c01ec1550952151455a847b0abe114c10f81c7037e00f4033483983f2)))) (q (q (ReplayFast.packedGroup 6 0xcee24d844b103e025c292854b0a9a2a6440c807d00720b044c486a30d3619ac45e833a86a30a8404582f5904a28ec5e98b7510510bae51d88288543022c2b288268117095404541098436018c1d282c712de129c23e847b09a6114c150800905660d4416e40b7858e007a045c08b0ad215942d480b70212227c4468895037a156c44d82eb05ea193c42d823d101e0b1c5e442f58112025c17a42eb82461f6a084c0b7011615a42d782eb110e17644d28109134612b442a88910c9e048c3ea41098112025c08442eb811615a42f682eb175a1acc43d8a6b012e2e6454b844b09361184429811b0c9d1ace04582eb0ca9193e2a682070c9e2d822f6c08b05d61ca4151808b0ad216a42f6865514d62a641b7854b10a600e4249899b0896126c34186c3151a18e416082d68cb308f440745ed811617b432ac5d9122d17b643d83690ffe009c2f6870e8ca308f440445ed83fe27fa2d7c56505db09443ec40b78116159405b81bd0b5e222c1fb82ec8b5f022c175c3a5031906f6579889e816f0f142b48565037a0bac44f889504a61e741f8888317322a5c42d8039016d156e2ee88fa85d70fdc2b4856505d60bb6129879a85d7176448b820584a61e5a0dec08b031b09443e940d780522d0a05bc54b012e2cdc61140938ac60e0c1c280271685022e04582550125022e04581230aca1f62049c0b70126022c091856901ae225443e810906d20224612885516f60baa06bc0b70126022c2b481230236126c2258a7b08c20c9c0b080d709de1f444f782bd0ab5035e17a80d701122dea0b0c62d0fb504263ff887c816f024c045812304aa02dc0ea818c816f03bc04b891501de095404b80930116047c0938123051e09c413980b70dc61b6436e8601117a1a7c0b388f7015e29bc0b280d3076a063205bc0ef051e16bc13982710b5a02dc1e7856504aa025c049808b023e049c091856901e610a40b086c70d86180434f810882c3025c2b4856502c2063617587da82c329541a580d30eaa1d4454c8748821303bc0b388f7015e29bc30681650d6a0d3c29684db0b4a035c44f40b781de152c61186c70d821a1c36d82ec8127022c077854b078a094c049809718461b1c36086870c021b6c057842702c60632049c255011615a42b280930c4e08145bd81bc8127022c09185690aca024a045c5690aca04240448097011e0954128808b0bda024e31387db0fa20ff43cb879907421ca2045c0ef012602dc12a8109011e025c04485690aca022c5b081610c4e06f606b81bd07fa1e343cb84a7152e2daa176c427031b16bc1474161883615a42b285a916c206340a081610ffe06f643e8a9910a10586449898510b1022e084808b011e025c0778093016e192c328864d131e1b7c3408703047a03cc14782550b5e109c214834b02c106362928b6102d612040c687ff181e21420c6c8930732220442c839f0a8606f2084c0ef05d9035e44a8a9910b5024e2a68033012602bc46c8206816f074c0ea81c5039603bc2b4856502120954129823d051202dc20280d706820bb404480970bda0634313c8810f360ff444f42ed8a9a2b0a0c6c18d0c5a16845eb85d707fa1e620c6c8951106216c1638b4c81af03bc0e581c503aa074c084825504a608f414480b708161534561856505d2022404b808b0bda0f1421586e30c02059c02f860f0cb206340af80ac816f0bbc17682e90ad2153418986d70dc623bc33586010b72081c0b3850d01161bdc37f86270bf202dc06b4313884e0c4c214454997160d3a084c1d303aa07140e580ef0a9a0954129823d05122b0c2b285690a9215340448097011617b41e286b309821dbc3a684270dae1b8c47786010b72059c056850d02be1be437b85ef0caa04223a6c407081629c44c5875707fa1d323b7c8430f1220cc42383a112851ace359874b91061e741fd83e90d111ace3e8864187fa0f9c1fc87908bdb1f6417a85a30ffe2f5a17ac7ff11050bae31685a4831b15242a682eb05de17b4084c18d02110586189827304e216b407781670a921534309860d00be183c36686b50de219641ef80ad05ea0bdc01c85ed031a0d3c308816109d214b22a1c4530aba0b1c1cf88db15560ee4594433d8e2e22f4390866b0a96153404b833b9336081c15185428673224c25d8890866f08942c2432d90da0a3a0eec1dd0855018e3e787eb00c60c1611081f70272082a181c097188104a600988d2800b0014320812885f7088410940638f622074627806283bb0f14458406380c62072032c4db034d018e43a80630d6621c42488303060a0bec0ea81dd065a09a4432887904de20f40fe82350ede15d438e869f05160cdc3f5898300c90cde359887100c612444ca8c5d012e2182032c06300ca0c142d284db0a5a1404434819906720cf408b811308fd0cb643a81dd08361acc438806303aa1244416832d06060c1419b833b05f60cf44028a4d10f215943b7857503161c54390871d01b2036c07580e311de194c34f879107ee10dc1d1884f007205bc07e874b0b6a14b429885b911e716342c7831512051d2e031874b065a14042828b6902992016402887503ba1acc4388063092205741818305066e0cec17d857503161c8406c8653047a09043f5879103ee0fdc21b89e3109e1dbc0008b6102362342432c33b067a17220eec6b310e2018c24885750e42) (q (ReplayFast.packedGroup 6 0x24d641689351156260c19e808b941a022a4c4c7fb048e1e1a19ec08b10e226244128819091e15d424f844b0679262611e808b02aa21c424f844b16ba0cf42ba843f072e085a4c1c81f12ff09443e8497d87d60ffc3f2496789de118a455c8ab011621c42b3882306d21d2a4a5c3f90d9522ae438856704a222ac3ea474b893e112c4ba856302aa11cc5ae464186de19043a5492f85761182481cb4311ef158c227829a91af0fac2d148ab8896022c0aa849f16ba0da44ba84730ac51dbe1f6839d0ede002414e88da90f31d341c34869873a0aec5d647cf87da2eb2379c0890619024e1f78369073a024a365c00900161c3a346ca7f11ae271215dc2bd05761536005829a8a870da410b43dd87f213dc2cf42eb8e3e1b7c2124205889e158a045c2050f4e0954102808b105a1e9c3de85cf0a86251a102c08b105a081417584150b9e171414087fb048e30843c342f78b9e1532102c2550116106c438820505ee20b42b384e707ba2dd4328889487bb139c4a38281047a203217bc0970a96075424882530aea1c8438b871d04aa09443008653117a1a7c2658c2313360c6418680030d1a1a3c35b86cb0de60d341ee853305ee13a2328c515176d15361f785a289cf173c2ea889a840b0954438808b105a094c10285cf04a21f44124c8f90f0108162b388830ca2225200dc01b0141022e0458109831a2082066c49112ce2222045c871040a033440f87a705d6022c0848575012e1534390866b040e059609187c48213124458c8b7510490336066816501de21c42b38205105a0954084824911060b1c04b8a011642226a0b2c871040a20b407785670a96094c12887d509ce1f3c1e287d10cca308c36388bd0c021c5c4f681650ae91f3e07787d10b4a1f2c3168a5312b1139e225849d09ce0f143e7833d0cca15d408d84910c5a2bea3e7c793058e0ffc1f587250cf1139e3e885a5067a30e4316424984aa21a442d420589ce08142b38203127a20a4411844b06d2085c12487fa8ca3112c1b48255047a085c40844e7840a139c61b420589ce08143d386510f75150e14085428ca30da42b387b70896158c0fe8542840b1944102882d10e2159c50f88551046221c43c80ef112225642e68721152218041fe87ce8ca30814328882c8cdf2094276866e8ca3112c455882106d2158c0fe86509157112c45583690ac607f40ff87fb0dda0af41238bf50f0d22ae225887106d2158c45588d98b9a2dd2455c8750aea1c84300887910ae23dc0ff8089011e00343cc82bd13f521e62ba871d0d3e03bc0ea825304a221e41e283fd0bf61e3243cc5a509b6284c3e54875892a124442b487189ce209c27382ec8c6f173454842058c6e159c438882306d22dfc1fe820490e320b41cf8203058e236c20b82c7073e0da415a8b7f093a0e1c1fc83fd0e4a1d3231bc4e706d20e7c15a8b7f070e0fe41f387e5178a11340f8846303fe18da416c08b105a20aa436cb2f113921a624a8575007221965c887208df31be42e1851900cd218643d83f70f25213e44783f70f3d20f612887d6905b022c34b481d84a22f52402c25514751fae1fc8a608f9f21543cb808f133d1f261c0846508ba04442af844d0012071a1f8c3f10f630da45bf406380c62f323b7c063180d1d46031897c8e9b018c5e0474980c62f920efc06303bd002603180088017018c00546f980c6287237bc0631295019e03180668d87018c45546b38896117a351c04105662f42341c20113fd139e2738655927a0baa304c6090f3a09543c34585925e228a25cc063144212e2273c08b09ce16122f6cc490f0116162b5882b14ca28542d185a10b0a298426887c50e460914407458594720fac1408787048e203a273c5970ad6022c128823d101e2f543ee85a300f216841408723147213444f744b98012071a23ec3fd0f010ce600d838a8477127c11d408b81161594176882685430e0c0138384836b0f9c1fc87e4811715a404580d7904609443ea408b81ae022c11284a9036900f60aa8225072612a40a9803d029108ee22584b912fe0112045c08b0f4e022c066c2510f41008e0138023019908662258ac91519042661a889481af15a406b808b0bd9035e06b808b0211035e06b86550116302c61940d78116035c60587b30f6a08641e287a70a96308c363821b8c0226ca10cc49b0116302c06b85250b5215fc2c287a70bc608f43d281fd0432112c2b1836d0d06238457b421983fa0b1c150855d08a20e6c10d8219077e11f411d81bb0a45035e06b808b0ad2159427387b706720cda273c08b01ae042660587b90e5230ca06bc4e70ad2022c1b485a902120b2c06b87b7059208945a688ff077210b455540d789ce022c60580d707e21e9c129877e81af16a4273852506d2126c2bf85e30b3a112c53d893b01ae158a34dc2550f79139e2b4808b09ce1edc327c22517e5150e11e87a489cf1ffc1b48383004e112c27341098d36150c32788e3066e04243d6469b8f6e21541128b708c9f150c471833706a21eb22f6c7b7044a2e722a1c4a9094e1eb21a8c54305430b1c54e408b8aca0a84407808b15c10cee01286ee854315a42b2808b1126112c150836f0732085e0fe85628117022c15085691046112c24d88e306d2085c2b142a186a20a8404585690b52208c24d833b104226943e482ea8b5f0f94269c36d0785) (ReplayFast.packedGroup 6 0x141427e841d14ae206421580ed06f5154e3d3876510420dcc04b820703d6154c2ac81ed0ff608940a9841f0e6222f460c8a7f078a1e1c2d280a509532b2427b8be314c1107e2da8a7709f20e4c411404980be1d94410881f06e6012438088248093017c3b28821103e0dcc04b8747102a206c3e2825d048a07343c387fb0092081c33186690cce23bc4c786c513b629bc5728a6d103210741e785930aa212a44a080dd083e2e6a2c9c5b5190616da254c5510b1a1a944cd441d86ee0d8c2a885b714ee0e9c2028a291045012602f881f03fa07343b2882106e6025c101841d0cb630641e285a509b62b2427b8a61017208dc11c827f030606640d38007009230ea20ec5530c961cc4536895b0b6a29dc40c840509f2265a1b9c097104e15c433287150e4223bc3358601040e256c20f80a8806700cc057405f80be1952192cabd052f121c628405f80be25fa0edca91064a2d6a093c5a300f2049a02fc05f0319047e009809706ee0df42a883650b6a14145b18c7b054a234a02fc05f04d220cc11e803704a6094408f878103fa08dc3eb80b90bae2d5460889ee823f22ac04b811f18ed049e5108402823f094412987810e8220cc455823d006e017c13488bd052e047c1a5809703fa08dc05c812701de10ac2c986e2824f0f142d28c1309ee27ba08fc26904e209cc11e8037117a025c3e685f903fa08d40c181db023e1e84052822502a6066426089d515260dec3e5411f812e2dec093811e83b722f457288af1832081c1e283cf1526154c2ab85a516c6136c31a405f84a6094402f8780839322b40ed405f9066017c4554181879e0d0c215405f84a231141288c8700bd05e65b18c5d03922e6a02fc7a10a4a1d043e380ef047a00dc04b822502a6019c034805f117a24b408d81790faa0dcc39c86870c020a3c05781c1006212d40c043738f9a1d043e380ef14be0f141e785a509b60dca0bcc225095205540bc43738a022eac2dc81c9839210741b94ae797620a3c62e840b15cd297e1bb855114ee16d463e87d480bf1f343a087c70cfe1b643988bb1051e061c573840b18ba017c52f492d812e22bc45e892d0b261ce2643c097190b0754551caa3171d24b65728207125a154c4ad83cf0b6a320e2058b62990302e451d4c7f87fe0fac51d4c7d89f20e4a60cc8af183131ee0098097006a00e408fc11f01a531e60aa88ea98ef186c4d8483390660bb263acc670b6920ce419818c98e716e4153c5510b1a0a9a4d9c071015920ce12887d10ae20944390860113661d7a14bc297052620cc4cd87669723163c2038b910b6d086e10d8720857312cc232845f0572280a4f9c2b513e62ae41c34967889a259a504c44d09de28225d1c36b174531c66138b1c98df04e41074939894a24e2636c089042531ae4ea87e69273112c49c4c69889a13bc22f4ae188162b82633c28f085606a402f40f181e20a3c03b842a976704dc10947ff866a0ccc2dc46ff8ffe0e1c15a82c917662d32353cac913dd14361008562868b295c28686a70dfe0d142fc4c658fb6090c3e14c6387ce0aea630c3eb04ba1e1a575c50115d5317e2d083eb0cdd31765b18c59858a16d25cdc5b90b6e163c5b14aa783aa2e6c55389bc98a314040ea840b051e0cb433e834706960d0c46288ef0c2e153c5db4abd83aa140455e828e989f175c47d4c4d8b4601e42d083eb09da19e253ec7f10fce126c2498a7c8e531fc439487f2988f175c5aa85a30b420fac2768a62988b1f5c2eb85a30b420fac2768a688e03175c5ba4661878a0f44619405f80ee017c380866103b530e65e185e4986f03c40e7828e986b01cc215494b87ce252a073c1d301ce0a3a619cb7f1051303e1098929165d302e2c58b0f16c5301e1888374966f02e459b4bf583f2158a5f9c5a300f216841f584ed15ed2b4609e8ad097cb2a941084bd783961f6216bc2d70c7318e438e4aeb918a23bc235854f15d52f462d185a1182625f2474c8e90ad91926324846e89b3113426c4bcd9616243a3f5c3e70fd52f2615a84af05b92f0619f842a830f101c0c34a9d89762a72388c29f0e212ede2da8bdf0a0e29c2444c54f0b5611aa365c079111213b41f586ca836f13b44c1415b83fa08d410f81b702b52e765038b918516109a5bfc5a50b4613c42f24b7796d22dae3e082570f052da61288b5184a61e0259bc3eb01912cbe09e87069653109c18983c70d592ad62fa8abb038a0a3a192c325156924f649e8af38fee293e12c87c08d371a6c3d149099212293c3ef405387fe014c0674ae181be109a55acb5b09e20afc01489c680fb126c03e4a9d8bae160254bc36b07852a3609881370ddd0cee495820d0676082a4d2c453134929ee00e802905c1250e04e89428b5b03bc04587a30fe630c442285ad14a912862508b7694d7027c0e34a6587f228ea529c051019d28ee004800b0e092876013846288ff114c23f4a13878a28fa4ffc23d0ec5278e20b85c8938b228c2b488948df32f1457d453d8df214ec042c0850a7926960ab847a934707c415d498983aa2e6a4c1c3eb1505254e2548337874a0cda49ac77d0ad21dd2045c08b0eca22ae128875e90e3173c2e0476f87c21dba416c3a309560b1c4a9847a867b173c61040d79312094c11e8784811721c42b380d70caa22ac41689350502260c04588d90679260e40f823d100d))) (q (q (ReplayFast.packedGroup 6 0xd0432b84b10a7e1f0427c81c318b10eee1dd8023002610843c187010fde03bc0ae83d3083e30c404884b30fe61fbc1d38a990fe2121c2fe80a90062186c30e88bd0db61eaa14bc013052e1fba210c3bb0046004c3f78c4708420f14254826904de00dc266c5a503fa08dc05c8ab289530f143f980ef0fd21f8c3a188450fce0c943f88b31157d108600987ef004603bc0ae83bb188e107c14b826904de00dc0fe8237046a02e415cc4b31566169415c83ff021a298c37584d71529107e3f98c310fce30bc56d89bc852f1fcc0ae8c3101de1fa43f18743171e211433e867f0d0a1f9c47788bd0dbe061c2158427067e0d0c1a582970b261fc45988551074e0b1c51183748777008c00987ef0fea0eec20ec5710e42180456b43d5812202a21ddc0130fde008c3fa815d04520eea1e4c06101f10eee2b887210d0e057407783bb18621fcc147849104d209bc5dc89d90fbd0eee07787830e4218040ae83bb04d209bc3ef81fd046e2d540ad80b914c602b440080390fcd0eee3908687171e072c3e0431d925202ca036c92b0165008e01187770e0201b218dc4f50b4d0aa60fb822117ba082a0f6c75b01660676110892a81db0884613406d8ee61de42b8871f0dbe1c5c45e87210c5e008c3bb80130ec203b40f6826904de09cc138876303ee08d441c80b1033a0136044873b0eda0df41bb836317ea045c05987050eb6003c07480bf04ae10ac18e806d009907b607687730ef2008c009876103da09e61e28b7e83db15c438b88bd0e3e1b7c39086870e2a23bc3bb80f101a702241bb85510b6e0df41518ae10e761d9c3b68b5b0eea2edc5ef82a504620aa421580d301d203ec059875a81db004c0768760833b0f141e985a50eb613b427a8c8082cb008453d80cf06ba03e2076c0ed1219047e1528c5c8047047c009802300261d8448781350ebe02cc12b875a823f004c0118b650ec103b609e805f826a1c12011c5250ee61d842f2805f17b2008a02fc26904de1d8c0fe88390b42168c03c83bb182628ea011c7790ae21c7434f871f0dbe1c5c45e87210ca61a1c38a88ef11da1cec3b380f100be2b941bb837d0aa216d453b859309f21dd418d82a500461dac2258bfb0eb9017e04487790ae21c7c36f87210d0e03c4570871d0d3e194c38a88ef11da1cec3b3805f0922075401184210a4e2d8c272875e80bf1d843ae813900931d7417d876080472b8424881d502d6108429981af09fa2e4452b40138026195200cc81b04f1004e02f85970046012402f8821103e07b401180130eca047c3308821012e1c5c45e871f0dbe1c84300837d003203b208fc05f02ca004a011c01300be008c08f80d702ca067208fc11f06e71e1c0f5c25d0f89047e0b283730f4d008e02f8013103e14942f28bd90eca208404b81ed0e2e22f4390860106fa154c0f5837b16fd004e2cb805f103e004c412811f0f4e10740118820823f017c0098821103e1d941e4811f0f0d0f264128597012e0f4c60c861b0e2e26a440c81ed17a62bd20f6c571104d047e009859700be047c5e98c5f0b45047e02f8821103e008e3b288270cc21992009c05f103e2084011811f07a61e1c009819d87921e9a009c05f103e208401183d30f0e0f1400985970eca025c0ce87fb000207b406c8ac2833b2b24134819c8047017c0098821103e1d9404b8c190c36008c3d381eb0eca199441383c9958e0dce25a80a50dda282409d837b083d008e40f8765012e208460c861b004607ae4d687868047207c3b28665104e09a45638765012e306432583730d8e19ac10381eb046a08dc05c802306f623845304023831e29b440c84ef0046064c15c8029114d0dce3b2837d0546008c1bd819d8b4a13dc53080b91431008e277844d08ba063c2598a6d1031004e2cb805f0026008c024cbd306e5008e02f881f0092004c08f87651042025c41385710e2e22f438f86df0e42180438a88ef104a0ddc1be8a670aa20a8c00c85b50b6e102c01180ed82420394076878682430df421580af00e608c4168834f0076181435d40ed96fe154c1bd40238e8e205440d8a6f181a17d45ad850b1045004e076805f0092207c0b287a7158e208400983d30f0e0f1408d85a5014a008a009cac70eca20840b287a7012e1d1c40a881b02421af436386c111de180436d819d0f0e03941e480af08560f54009834b068e164c01d858d0bd6180a0cec11b014a067420fc5a5004712d427784f714c202e4376841f0abe008c230441f89de13dc53080b9047212a40dc8236833b046c1bd84b518d104863b2882102ca1e9c04b8ae506ee0df453385510aaa0a8c00c841f0e6e1cd42a9812115d21e1a090c82106f6169426d869f02361d1c40a881b096a118422587c51046067c0ce81210a0214bc26685f706861aba2a9c2a30236259a20fc3770aa2107a1bdc3ff07d62982076c05f1042207c3b28049104e15c4076811f8cc22082076c0970e2e22f4572871f0dbe1c84300871511de1d1c40a881b06ee15442db85b514ee102c28284fd068a10ac076811f01550dce2d185a10f8a3184337404980be1d94410881f06e6165c02487a706f6209420ecbd311850dee3d3876510420dcc04b85530cc619a447786c50dbe0dec1e98787078a23bc112841f0b2216943fd81fd014a054c254437b95ca1d1c40a881b06ee15442db85b50816) (ReplayFast.packedGroup 6 0x22f439086010d0e2c141778ae1085603c40488925046202bc16881f281db008c00980ed0bca0c4443788430eaa22643ec81d1017a03bc1478bd901de1a1436f8181030e19fc45e865b0cfa23bc0e88ae108560d2c62e85930aa2163453385a106ee1abc26d80950c1617dc0258185034d0c462f280ef01762f6407785710e421a1c147871f0dbe1c5c45e871511de02f42cb8b05084e10ac20282ef0396074411f81c30692203454484a90982197c2d042ef8ae21c7c36f80ef08562b8438b88bd160a1c8434380f1030e0a3c38a88ef0ffe0c7c2da852918ce06a455a869505de00e42fe42ef8ae21c5447787ff0c1e1c5c45e8b0503e60bbc1888345058611b218fcb050aa2301c28441f584420cea076c0ed03430f1411640ed804603bc05d81f50a4a02940d087390e621cdc3998687117a1b7c476828f01e203cc5708427085625c418f87d9047e070c407860d0d6a0d3c076808904610c7e42184050c0a1f620d0c02301de02ec0fa815d0a4a02943ff831f083e1b5c37186d90db6231434388bd11da0a3c4b881c110b212f43ec8c37047e06840d181c3101e07e45aa84d70aa6101420585f50d2a1ac425482c317861f944008893092e16d427c853f067e18c41518bf6892f153c2d5849708d1154e2db85510c6a0c6226bc84301de02ec26b8911080a29c426084a90fc9135e2a8837709930224076441f81de14940c38ae10856107c33f8681117a187447689710fb2135c118808901da132226bc8430ffe03bc05d81f300e701cc056441f81de10ac19f8427080a2b840c387ff01760574292828f01e207041a4884310b207cc25e830f0fb208fc40781f909522f0c3f285a509ae08e4062862a869303c4077828f08562b840c387ff0ae21c8438b8601117a2c140f9831104620dd404a85510b6a06a446980ac863f008c07780bb03ea02941a486e30db21b6c36e8687117a23b414789710fb206840d18c37047e203c0fc86611222198c1a082a5063d0d2601180ef017607d40ae80a50026061c213842b06920d042a9841f0cfe22f43ec84c90cc7210c0fc8661176e24e444946618aa20ddc31ac0890c572a34108441f81de109c421842b068210143ff80bd0b2e0a3c20f8605847e070c4078a89095213045aa87e48aa710ac1a0833f06922b843ff815d0a4a02f42cb85710e421c5c34388bd051e2c140e0826703860b142da84f909e212c429f41f5804603bc0fa87bb0ae21c5439087170e3e23bc34388bd0dbe154c13c860484cf142413381c88c0b1eb414781c1030e1ea439f87af0a4a2b8421580f1067e07cc18883750aa216d427c84f1095e14fa2a9c02301de07d43dd85710e3e1b7c0c387210d0e1c54477801304f20a3c3d4873f0f5e02f42cb8427085610141a0841f047e070c3d28a89095213045aa8af6883f2b8463385090b6907d601180ef03ea1b8c36d868711da107c14745098b2216342c782650cea1aba0fac27903e90eee4218525077610142d28bc30fb212a4264c23f101d0eee07984290b6e0d3c2c68b290d6d07d601183bb0d0223b44b880ef08562b84052867d11de18745c688430cfe22f40c380f3017614940fa8b0903e507d61188089156224320f9c34f0d6e1ad4356860d0b1a142205ac5710e42180438a866d0e2e16d407780f30816184c315860f030e29c45db84c903ea02d452d81f3175202a21ddc013004609e4077828f03a607140e580f3017602f42cb8ae1084e10ac309833f0ce609942c883bb0aa511b62b8848b0e2a1c5c46288bd06fa0dd45d4855508d9154e0e581c109e21f2c257853f09f2154c2da43bb8b220cfc01c8341077517f64328570877703bc14781d3038213c41dd85538e6623b420fc97117ad0eee07780bb0b6a13e429f8499015a263c38f897110862edc44940bb8eaa18840b340a5883e004c1dd87a317c21fcc2a9826904de00dc11281fd046a054c3558237077e029405d830b0331154e009855316d517ee1e985fa8aa7004c3f7802307761e8c20f8be10fe603bc2fe801307761e8c20f86050aa512fe3d184bf0fde1fcc07785270f820744147867d11de16e42808abf0fe1181600987ef00460eec3d1841f17c21fcc077870b0a4f10143f987a31212029625a80a50952149a2fec6e30d0e0a3c0e887c08bf703bc2d3c9bd0aa708946354527956616941ff8a6314121baa20fc0130fde008c07787f512e21c7c36f81870e421a1c38a88ef07761fa43f18743083e1fcc0c0850b04f2004613980ef12e21c843438bb10e3e1b7c300842b0bf60d2c05680a90022234a285c28f03b22b9a20fc0130fde008c3fa89710e3e1b7c38b88bd0e4218041dd80ef0a4a107c3c1809107a6108649280af002a048220fc0130fde008c3fa89710e3e1b7c38b88bd0e421a1c38a88ef07761e8c077841f0fce1084134826f0fbe07f411a8237077e077c1e284b909da16920efc1df097a10ac19f84b909af13b44fa44218fce09e43f7828f03821e8c215833f084112e62548b5514c512a61f584d2884312f42788b7f0a7e0ffc1f584f914c616d45fb8551147d107e3f787f512e21c7c36f80ef083e09a413782710fbe09e40fe87e30e861fbc213842b151213045bf806316aa12e220fc7ef0fea25c438f86df0e421a1c38a88ef01de0a3c13c81c10a4a1fbc3f487e30e862b842158349067e)) (q (ReplayFast.packedGroup 6 0x162c1e8857112221c54390871f080e23bc34386df00e102d617780ef016a19f433f86810d0a23bc46588ed0dbe1ffc4b881871086227c2c583d10b6a166c21584c3062a0be205ac2ef171e07040e981c5067602d439988ed12e2227c18bc243101d02d607780bb0ffe0c442da84f9016a090c4078317101902d607780bb0ffe0c442db840b0c2619cc423889f030a09944b883cf0e3e1b7c05a433b86761ccc476834192e21f6219dc22b171e07140e981c101de02ec3ff83110b6a16dc27c840b0c2619cc132833b10860c5c41f433b87a216dc2da8b8f038a074c07780bb067622642b887270e3e130c36f8a71062a10aa19dc0ef171e16d427c81c10fb20c5e1e885710e4e1c7c26d86df17821502188c58b108e227c0c283cf0a110bbe07780bb05de1ef43dd87a90f5e162c1e885710e4e244438a87210e3e138420388ef0d0e1b7c28542ef81de02ec0c581d51086227c5c7858b07a219f433f8911023e23bc4658407161e164a155c77b014b09643af407195c231d2025c0a50046012c05e8223139d012e02580a500462d9448781351629008e025802300e2222c152c97105271c840fac0e30c020f52038c04b004602940fa888b12e21c8430081f702d201c411f8269101208d462080890422043409e870e82d307dc110892b162a0832038c88b12e21c5c45e87210ca61a1c38a88ef0e9e20dc43185970f6a072c14780eb01b6099c0b480a7007209d415385b517be13e403888870902112c596847682d31ed4445816902e2050424084950916221c2258b2d08f5099e2db85b90aa216342c78267014e08be11789ea84cf05a40b881af0922122c52c41f580961f4a038c1710c76029c13a404b8096008c0528071020a095c5b28267121e00940fa8c43119a00320fac08901de07d4148c1cb0365099e5b2808901de07440d941038d0a1b7c07781a9020507d63dc877f0bae2fca038c04b014a01c4082c26904de00dc0fc823516ca243c012810d038d03c60778a6f03a6187460040ed851e1a0430e80ed015101c60098023014a012c03880f10209073e3ff826683931e2404c8290820b0f142d185d7020a1f5a0e1c0990019041607781050f4207540d9c915051d03c605280ed009501c6077807101da06cc037862301e106ce34086850c3a1b7c61a80ae823f07641a589c3051d00ee149801503aa2d8c152803a80e301c4082c1051886243c01286c880e301c401b80ef023e0a3c57c81d5121e2d9411181f7036604443eb85630bae0e3c2c141b3804a071a08fc5911222102c34286df01da040a082cc4313fa01de09b86c880e303bc08280ed03521d0408f807700e22ada0d4c40b15c2244436c8183917a27aa08fc10503f22d944878025023e310c0e3411f96ca243c01280ed01de06cc36b86e30db223bc30088bd0ffe02bc1be89eb0526005448885b5080e060c0d488d3023e07220d9cb65121e009407780f30f42060e1158597038a184c339859504c9040e21581870cfa19fc34088ef117a1874081410581de0a3c33e867f0d021a1447788bd0c3a1b7c570842b00e610ac0c380ed0207059c3ff80af06fa27ac1188293039d03b60448b64809703b41378269004603bc05280bb0386040c1e283d30096203c3cd81f710722f442d280b91871012e144804a80d707dc032c2210419012e2b887210cba18041e2826f04d203bc0258105011229bc057806b00ca1cbc155819d0f490416390865304de09a40778105087e07dc10682210c4a1e92082c7210cba1804032806b0159012e07785710e3e1b7c07987210cba180438a83c7079e0f4c054827304e21834303860f0bf20f141378269011202541b8804b00ca10fc3fe81f70d5e0b145d4820d088e088438687a5020a2ee2032c1f9046a16940c180648207070c01180ed04de09a40528103101e07dc0d941f383ee07d20d9c2351072095c3cd8bd1017217945aa8bc30fca16940ca80c50dde069e09e8210820703bc05d85710e421c7c30086df085601cc0814189836614fa081c0ef0ae21c7c36f84270b6210ac0798717117a2c1439086010e2a231438e827104e62aec3078647136202b404a8ba90206072c46982d115120b3c16983750312111c0f9410381de15c438f86df01e609cc138860f0e2e22f458287210c02109c55d89b11752025404880ad0c1a181c2fc86bb0c8e16c4215865d0e2a231438e826f04d20bbc1a08317062a234c0d3818302062ee421f81f904690bbe5828a710096062422381a709be0d3c01c82d1059e0b4c1ba81f388d215640a58614838709e401180ef017603b42cb80130fb2068607785710e4218041ea80ef0ae21c7c36f842b0e42180403980ef0ae21c7c36f80f304e209cc1378ba681db03b40d0879b04ae070a0e7c2d10b2607ca0e1c7d9034303b401180ef0b2e004c2b880bb0e2a1c8438f88ef0d0e1b7c14781a10386061412b81d10f31070e0c387ff07a60f3c3c4850b0f31061607785710e3e1b7c0c3871511de1ffc38b88bd0e421a1c582842b030a0d0c28541a1804603bc2b887210d0e0a3c05d80ed014a0bbc12b81c3039e072c0d0877f0f1214942b8871511de1ffc38f86df0e421a1c0778ae1084e10ac1a48341058a24e45db879685df149401180ef017603b42cb8013030a0f4c3c0418581de15c438f86df030e1c5447787ff0e2e) (ReplayFast.packedGroup 6 0x1bc048808d012a01c400283cf06e203fc08085090e19004602485a906de004c05a87f7007609a413787df0ec21fa400787f50ae21c84300862f0e2e22f438f86df03fa08dc05880170f060efc13c87a304d209bc3ef81fd046a09c407787e90fc61d0c008842708561fcc0ef87e71512130425c401781de02441e980bf124a005c090403b8b520dbc00980490ec2003c3fa85710e42180434380ef00e600ec48d828e807716a41b78013016a01243b0800f0fea15c439080ef083a180401987e90fc61d0c039826f04e209cc319808d16122aec30785ef0ce20474132400f8b520dbc00980490ec203bc05a87f700e6003c05d87a317c21fcc06980e90d0a1b7c2d383c5116216a41b7801300921d8407780b500e61fdc00780bb0f462f843f980d301d21a1436f803b0f06039c1a585270851039e2d4836f002601243b080ef016a01cc3fb800f01761e8c5f087f301a603a433e86850dbe169c1e28181030e23bc01d87830fd21f8c3a1817908161c2c25f87e681a701242d4836f00261f0201dc7a301de1fa43f1874301220f4c2fd81a90db2060c01d40bb809216a41b78013016a1fdc3b08073001e02ec3c180ef0fd21f8c3a18c470fe6211419287e70fe22cc414b83c5157d02ee05e8b76801f1d8405d87a3044a2a743f9826f0fbe07f4134821f02aa1fc428086ab02a609cc138876101de1fa43f18743046a019c0348c6b157617e41a384850c7e003c0e881990a6213043848a930dbe26f2007c7a3044a1aac375800f025d02ee13787df03fa09a40778237046a1f040e587010fe6095c3c180b915660ae42d283c505a101363478002809301cc08d890d0b520dbc0098073016a0134188804901a603bc05d808901ce01be2b887150e421c5c4778687117a1ffc0748a4900dd039e073831101a61eec3cd819d14b903a6077819f051d039e044804901de0c4402680d30176095c1e980e901ce15c2074c311015f095c3ec40718e3e1b7c38b88bd00e20c7c215406f81de1c7c36f81870e421a1c14786010e2a23bc057806f01ce0f4c1e785090a1616dc20581ce81cf1c5c45e89eb00e1034e039804d062201242d4811b016a034c486808901ce0f3c1e983c501e203bc2d185e501d219f4340868511de187447686df133e25c41dd879a81d302240778b8f033e058c3ec8621015d039e07880ef0522040c0578b8f131e067c38f834081a7227c2b887210d0e2e3c0cf87da809301cc08d85a906de004c0698049009a0c443bc80d30eba07b42d485710e2e22f439d807302360dbc00980e907a6095c0388049011227aa069c5a906221de405a877b009a01cc08d890d01a61d6c05981ab03f61d8c3bd8b7f018a289403140d38ae21c7c36f8717117a1c84343871511de03a41e980e70316034c3bb403b81de047c0818bb10c1a180c1478911080e04a436b86e30db223bc30088bd0b6a02bc01d837c825303bc08f8103176226f40c0850b0e72180409480ae86232a8403942ef85de1e72026c073023609bc0268763101e07dc188433b81722bda090c0ef00220482169c2210f7901362d48073016a09a4138827305a601340fc811b067608440448633023607e410888390fb2095c3cd80c516fd0cee0fc811b113e0c4645c8632809b07e408d877b0ef220e42b88211016208d439087170e3e18bc45e86df04f20132169c26f006e088c0fc89b485a31f9c4de8347154e1b742808a7c816b02d4167c597127902d605280b500e6088c08d8259121a022431485710fb10a46078816302062e3a05ac0730236260458e40738b520dbc009804b00e62bcc11185a906de012c05a82910f7a01cc0098af30fb62de412b879c852316a41b7804b016a01cc1488aef006d0a462d4836f0096004c57980b50ef60b3c07781f9041a022414887da859f09a4137881103f2087c0c2c1f915da082a0a5c25918e2082c3d08025029502d62d4836f00e6004c0258af30ad60964121880f03f202d4585820a829724ac36440b58b520dbc009804b00e6088c5794033812a00ca039c013009624f405a818504d201cc0d08259113e25c4390860104421aac4d8870701122eca039c75f01de02ec3ed87d907a2162c0ae85710e4e1c5439087170e3e231447786010dbe2c0c5ce80110b6203bc2158315030e22f458282f9098a131c03988bd160a03bc13882731576183430786470d6a0d3c05689b105a20b4c1678ba906ea11a42ac814b0c210bbe04c8706830b061412c823f1022074e0fc89c8834309643bd418582ba1d7c07780bb030a162c1e8834100e3244420383330e2a1c8438b871f11de1a1c45e86df160a01c20c2c0ef017605744238873113e06144b883d3079e0f1c38a87210e3e0c4447786870c021b7c2db828f0a16102c4d981ce816b004c025893d016a0aac0e981a083c709643de41d384b2227c4b887210c022a6c56e890c838b00e424a817083431e840e283d304b603bc05d81a1113d071607780bb038a1f641e8858b01de09c413985710e4e1c5439087170e3e23bc30088bd0dbe2c0c582818708560c540e98b0904e209cc2fc86bb0a91074e26e8a56838b03bc05d827104e609bc439889f12e21c8430082650ce62c2430940b58026012c2f082ab016a096444f87bd12e2072c0f140b581de02ec0e280b507a6096c0c2889e838b1ef43dd87a90f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x7641fb85bb0b49099660186a6845f2acc2d2420f892207be3bf83f7046e300c564833a83bf15bc019c483006500b6015802d0e7e0754248816e805f123c01741538a5a14c418a834c829b095c3af400f80c6001420d814d0eae211c439889f1136077c2b887150e421c5c47786870c0222f4007809702a606f412980a702032c34080415380c6227c04b85710e421804620400f829a1fdc007814d1136077c0a981ef112a05541078063113e15c43908687051e036c44a871d0d3e1c54477800504ca08bc2dc4265912a21cc423841b080a20b442d848f04ca16d429688f30a61099644a822f89f223aa107c1d10fb507be007814d1136077c0a98063113e15c438b88bd0e42180438a88ef000a106c28080730b7208840f682a70112303a0f6c0e307a9054e031889f0ae21c5c45e871502ba001420d826904de09c4139881105a607e44e888950906274444a8501118a21cc423875702a6087c033814100d211ac57586130c1e11143698ba915fd077e3bd814d817e09540a641d998f21dd20a6c58b001e05340ef85710e2a23bc2da84f903b231e461641d984b2319405281df0ae21c843008717117a162c38a88ef1606053450388cb161e16d427e85050d0e06f40ec808904b2003c0ae8221004607e410741d9961a0ecc57841bd81d60764147414d84de09643e1800f03be0964134814d0906123c0de87f1141a1f9a0dec1f9044227443ea414d801e02940ef82590f820964145815d044226540118c6c8207090c3b14033859a202a017c775141a1daa007c063000a106c007802f0f7a1d5c4238873113e226c0ea84910ade1c54390871711de1a1c12988bd00660a3c3bd809701b603ac08080a78b1a163c05341018b6a16dc2828274814f154411740338eae21cc42386010cd609c4139877b012e132c1458abb006627b40f78c7b040d00be12a800f80c6001420d802f001e1ef44238873113e226c0ea84910ade1c5439087170e3a23bc3438653117a1a7c0808103051e038c0a685050a5a16d429885b9062a0a9c28480a718ad05363de8757108e21cc031889f020612442b787210d0e075414780eb01b6038c002841b0242191c3ed812d892215bc38e869f0e2e22f439086530e2a23bc08f811d014e14cc13a81a504cd040e031889f092215bc38e869f0e4218040ea87f7112a0a2c056803910b6112c24e810309b62bec00b8b2e820700e442d84910df614b2080c77b001f02fc08080a50b1600bc2d480630bbe001420d81d503be284424887150e421c5c38e80f111de1a1c3008653117a232c34f812d031616d42db80d9080a06f42cc8b050206141407580db03aa003c60583b3014e03f45d4412d84b212440ea827104e60a2c0b3803303da05bc0b880fd025a18f40a641ed8b162c3c0ea8035007203fc55a85330a621a3c2cc8003160a0dd41b28c0a83bf018c0e7c2590fb106f64598533078a2a2a0d4c0630ef100be031800508360aac01787bd0eae211c439889f11361fdc24381d5176a140438a87210e3a231434386530d3e14c42968315030e153c2c6858f08d61ab42f58147001e1bc414784e904e6069403f41878a02121c0ea8bb50e3a1a7c2968531062a1c8432986010e2a23bc0398bdf04e603fc03f811b05162ebc486402f817e0404280858b00c6001420d848703aa00bc12c80f10fb2284403987150e421c5c38e827104e623143008653117a232c34f8071161e14c429680ff00fe03f414585990066299c2f44183983e1cca031c063096a0cdc00241818bb21e2a0bcc4bb0bba23243f885dd172d003e06d800e80c70014031812f02f102ae61080aa82f3018c00281630bb230845b541638bb22cea097c25304a217b2055c5a10b4601e427783e30f22095c4f74063800a02ac03181298ad6106c0de855a80c70954031401f875e2d2400f4063949e0014055822300c5048606d8a46823f03f440b410184b21e8205ac2550fd102ae0558005020202d208ec02b014e08c407f4103805600b40b740ab81560406111893c80ff121c0ea807f02e2051c07fc03500721cb2078cb0311ba0ed2017c02f005600b4324816e81d307e4105820d12520eda055c0ab0f7a1a6c0fb814a815702ac44a80e784b21f52055c0ab017e226a069c23f0fad02fe12c87d681570aac002841b03aa121c2808c09006e07f405f80e70fee025c069885b0072182405e8c3d0156050430c861b043e23bc45e826918e629da073c56b083606f44e08579181e24a417740bf800a09645e680d304aa121c2c581fd03aa1d0c3f187e90fce00e405f80e7185a1ce43438653051e05bc07e80db01d6051c4dc40e784d20a2c10f85ff0159034e1d78a84817f00e405586190c3e23bc4ed88c7185902ee35586ee808b2b0402240b5874a2e62058c5a307c62f0c2d0407797ea05fc1e0823880e729dc51e8a3280e30a5414c846880df2fd44c08c27004a0a7a031c5dd13cd012e54687ba809304e456840238f4204c403b401184ae1e52007c0eb0c1d00162d4800506de004c3f7800f0022096411f8257111a20243ca80230236243458a8b7f00c600ee062871a801f00142d4836f00261fbc550800e802f04d44aa4011800a1f4a007c0050b520dbc025894c800b16a41b7801300e602d402487610e861f8c3f4800f0fea00ec00885710e421a1c38a80ef01d2) (q (ReplayFast.packedGroup 6 0xaac3b082230eee294449a402d8002242400080e700da00b401e85650ae200143908687009a03b404480970f060fdc3e081d1051e036459b822e809b00f42b2806d0ae21c843008303007a00040738565000a00b43c183f704d2133201ec001009a022c2b487f50fe20254112803d178d0256036804d01160004073802d0f061fd462487ef0ad21fc429285ad15321f9a026c0630002008a016c06d0122038c0168565132500b6000802d00c6022c12b87c0805b094c3fa402385da1fd2000c02d012a0134000802301da0224035402384de1bd43c24001809a025401685650ae21c8434380050002039c2cb836f0efe1e941fb826f158a03b406c8089051e24340e88022812b00b4026812d012a1324076c56500da15c438b88bd0e4218045668a4902010256036802d0aca15c43908687025a06f402680ed01ce07e438e869f000a000429285a90e7e1ea43bf83f70b4a136c2dd81010112023404a890d0f42074414780d902a6033c28280210a5a1b3c2408b2482a7036406d80cf0be2008407d86ce820301b42b285710e421a1c0de871511de1ffc38b88bd0c02001420d80a7020104b602680ed01ce07e40168565000a000413489d303f207ba076c0e703f200b42b285710e2e22f438a88ef000a106c000804d025a1ffc0768221041a24ac04486e50392029c03940ed8ad614942d487b70efe120c076412d83f216a413489c903f215ac292877f041e03b61fb85a50f42136c0e88c3e809b01b4152802d805a00040f987ba805b0004024890e80030754073806d0a4a16a407680010a9615a42b28893005a01344458845171e216433f82c7117a29fc3cd849d04320fac090404d805a03b400085650ad2224c2d4806d01ce013456a412195621be2026c1f703aa14940a9402d800215940768569112616a40fb80e70a4a0dbc134826f101e09e42f28bd1024d0006073836f000a0134000818b01b200b45c382cc805b001420d800109220134036818b0ae21c843298717117a1c7434f871511de1ffc0ae802d025a119c09084db01c607dc07385a5078a0fdc1f983e302fe1e440ca8ba50dc20d8c09e88ba824301b406d81d50a6614b42828121023a1022096c06d02ba15c43908653005a1c5447787ff0e3a1a7c462818b01d6036c0718491000a106c0ea80e7025a0fdc1f983e30f2e1e442808187098214b429885b90b1e0a9c18a8147131504b60ea806d0ae21c840ae8653005a1c5447787ff0e3a1a7c0c580eb01b6038c24880050836039c2cb85a509b614b4280850510761f54090864702590006026800501da01b40ea80e70b2e0dbc13881df101e1644139879b07ee000406c86c3051e056433e868111de187432685b70b6a101427c829310b2267c53681078112041a149c2c70746316a139c1df0482203a0a9c27902a609fc05e80e3051e1a0430e8b3510b20b1c1d1896f02fe09cc2d283f30fca114426a8c5484e716ec2688b4b08fe0662138c04d000a03b40ea80e70b2e0dbc44981df101e2a7c39c82410d0e1e6c14783f701b200020efc0ed000a039c05781538f360fdc2d28bc5029b1044254407f92ce009c108404d800a01b40ea80e70b2e0dbc138826f00fe119c026880f0e8a200c0ef84910e421804329831f00720a4c3c283f7000203d446a81590299013603f846704e209cc1348005083603b40fb806d03aa0574073823504f212442b887210e2e1c743008653117a1a7c01683b5063e00e401a860d0d6a054c27c844b17ea0d8c0268089121a046c086813d17720a740a08a30863f02b408f864702410a4e03682930ae109e60fb836f089609e45588bf504220db40518bc5143901fe137831f101e1d1403f880a863f09a400280ed03ee01b40ae80e7063e15c439086010ca607b4016807f0f2e0fdc192cc1518062b24162c0090016071a026c4cb06f20c640268aba80ff12440ea806d0ae21c7434f83b50e42194c3008715118a09c41398005083607dc28080710a5a14c40c3831500fe0b1408d88b909950c7e0738279062302bc3cd427987ee30546018ac90fc903b603681d501ce15ac03182230ad209e4407826f06222e1453c831f10a603bc076431f8446039c5c2856b00da018c2b48279101e09bc422831d847e1f4a188cb85110e2114543885484f3088c0ea815d184e022413c806f889624a4037427982b62e141348aa3110d039e292800f01162bcc0738525001e15940d5c1cf113d039e0fb85250b52088c13c80e70356052c3de42d19812203a13cc0e700da088c53c890f16ca046c13c885b04b21f2a13cc089007226dc5b041d984b21e02073c525001e15a42d480e7138901b6036808b0ec215943bc822303b2203c120875b063a2d920eccc27063a309c4c0802506de028a0d5c9530bc62e7a0a6cb2b1015035e06b878280db01b40d5876280db018c3bc8525001e00142d4814d00da120c0ec826680db1494007814d00da09e203fc32f00fd00ae197802a81ff152c1b340a78b16029a015c02b01fd01de0fc8076859b057458d40b18bb602c215cc8f918990a9e2a38888853312ac351429787de252a14ac4f1179501b63ad806d052322ac3b0406d844201b4613427983fa018c00287790eb61d741fb81d50ade1c7434f875b0b4a136c29685010eea300c564844b122628ea133c77909221d720ecc1fd0eb6) (ReplayFast.packedGroup 6 0x10145b280cf087a1f642f3875101061b6c29f88ed137504be0fc8235032204a608286c8816f096400287dd04d2096412d878104b21f4c12c8597000a02da085c4f9149902de0fc8c15046a042c05b841503762932085c94d082a17240dd86c2820f02640e340b783f21f4c05b8525082a172403380c909aa282c10f89ef000e08841fa835700a20794023c437010e0e8c02341058132069a075c5710aea225c24089d30f7e12444ac886c819b15c42ba85670902221c4e987b512b20332074c0990da9034e012810b0da9032626a8b4a816f1f743e98a350fad02ae581858b10e500b609b82fa801f09a450c4005805a24f4016800500fa003c0fc814b04b208843d0400f83a61ef2002c0130aca15c4390860103da004c2b2802d001e15c438b88bd0e42194c343871511de001420d80ab016e09640e58873108e1d5c064885b092a00e406981c502de0a3c08d80db01d6243404480a70b6a16dc0d7827481931e740fc84af01d20a5427583e50172305411c826903721bf40cc86c3089e04d406488cf08c103a6257801705de2cbc48640b7815607e40098565005a003c2b8871711961c5447787db0f02162c05b84db09e613ac2cd89ef078a305413485b7080a134a05bc0130aca00b400780e9095e1e0405581f9002e02dc1348c15166612bc04a8465056227ba074c02d0fb6162c3c080ab0026159400785710e2e232c38a88ef0f96034c2db80b7080a136c27984eb0b3627bc1e284d281a7004c2b285710e42194c300828905160714083899e816f2c2c01687db0b16004c2b285710e2a23bc2db85b50f9a1f1c3a08781001e1c5c46588bd0e42180448689c7011202643ea84cb161a0ecc3648bdf0a0e113c48289a707b22efa055c02d00fb319412c894e805b004c2b28005005a02ac03e80b184ae1f5a03ec0130aca0014055802d0f3201f4057c0d3101902ae2ed80aa80fb0fdc2d2814d180900f601680230eee0aac2788c4a8047004c2b280050ee1004e00980230026013403e836f03ee00f40da839903e100f601e87b100fb004c440802d1132013401e80b70fea07dc05880050ad2224c25182c710022694057807d0f3502de00982ec80fb25f452e821102ca1bba031c091135d006e15a84b70272118400d8b3e809b004c44f8013039d006e2278a6a8027004c01e80630b52006c0268a788037004c1b4803d075a018c00d85a9096629cc3d8820d0dfe27041fc83e707fa16745c0874d08e607c2009c063003600f41d380b700fa004a05fc5d715e902de556803c80c7006c01e83af0bb22db448c812f00c5024e1508383003f0abc2a6401b8036007c037c6550fed007e01e83a70b5201bc00d803d074e04a4441836902a5006e49e801b007a0e9c2d4806e803700f400f80e906d20e9c2598a73056a1ec41f883870862006c173401f807a024c01e801f017e00b406c4093874e12cc5438a730f6227cc216876f04123072037c22313ed018e031803c803f161c113801e80c71fb401680630fe615a43f88179016d00f601e87d9007a01bc12887f480df00f403781490b52024c082880f04820dbc2cb862716fd04161b481f916fe07c40da4093807a01bc0a48881005a001444c8569112613c455889c680df052401e80b1113200b4440839907de0e74076844f012500f601e864f007a05240c0803d0292089c4d581390bae2604407806f0da204065ed8c43106901be01680630ad207dc448839313a60a1c5cf403d829216a401e806f0f6604043d181bd0cb104060a4803d00de058c3d9406f80c609e404587a2807b04140a4803d0b5201bc1d081c916da06f4106880f058209c462781ef020209ba0e4c14900de058e2d48b6d0742088c1068b99059101be0a4806f039101f6016827300c501be0a48b83007a05240b181050b520864037880f052621fc43d81d509260d1c08080ef065a0b04280807d10f90a4e016824104461e645b28929038501be01c81f900de21fc43d81d509262dec0778841117d01be01680630ad2088c037889084f300b403187b90ad212843db40138fda022c0094273811615a43944271847a1f9a137c23d0fdd0866428802d10ad083e1c0896883e70eac2ad40138b52004c3f641ef847a1fca082c14904de203c2d48105039206f61b483a103fa158c22582c903de0fbc0de41c98392022c2b487ed0fe200b43f985d703b5072603181ab92fe1fb20c0c5a90356022c0c0801283571fb4112802d153a1fca0c3c1f911a106160f987f4829306ac0c381c905a207f4107844b0292239c44141498896126c031808b0fee088c4e081850291083e2d489c500c6220c1d081ee8393061c09488830756302440781fd041e0724164420f86d225bc0de83ed03e21a22094c02d0252226a106c369169a2aac1dc8bad0542240a0f7c36903fa0b245a68aab07722eb415088f683bf110c23441c98896239a0dec36912de07c443441a98116004a0c3c259179a24f2074c31704aa0e942ad80e9005a1fb412c8bcc81d31fcc11180e882a723f4096c79d04ae1f6a080c1d5106226fc5c740ed87060a8414d40e7813e003206cc2590fa102562268c1680db07f43ef403d807a0a42026c4a706a100f601e82230ef100f6101803d014a1dc43bc877b03ee0e841b489430eb609043b18981184e158c0888a6a807b1de40d4802d0b52))) (q (q (ReplayFast.packedGroup 6 0xa0411a890f16ca043408340cd85a61ef45f6820a816f05a43da40b18f720884035892b038500ce0fb8221115100360068005008200140068033009f02c43cf4033800a003401981f700da0034002804f114609a460a8c1318062a0a019c00d000a0104006800504d200cc0fb8223121e2d94069821e80670014006804f114602dc2d280b1000a003402788a30066106c2f2879f16aa0fac541806d03ee09a411a8195020a1b5205bc0ad0163095c3ee40ad909e1692019c00d000a00cc020c6970ff100ce002800d009e228c1b78269008200cc036c813047e1f72020c00d000a2cec450800d000a013c4518c210f3e07dc006800504d207d439080ea806707e441c8127017201e42d08c131505003600680410ad6196413480330082172c031c1fd035d012e49b84f712750106145800d012e022c12889930fb100ce32a800c805717342d185a107d62f0a006c00d16220034036800d16d60034588800d04d200ac025828b05121f7c60a82350fea25243f781630fe600cc0a4871f0e3a1b7c34f80630b4a136c609852d0a66298c27c833f068e0c9c2e487e7169607bc10f86eb05be01041144063878a0ffc2138b1714c5012e2e581ae806712042418491091e1fc43d187e7058e2acc225896d141611da006c1f7001a00cc115872e806709a4015800d009606bc2e6828b00c61e144068033130d018e134802b139200340258949019a0a2c03480b100c6095c054c09101522652031c28b04d200ac034800513920a244b1877f0e3a124434f80630f0209a44e4877f12c61c8430084910ca602b401c878d00621c7434f873d01e608d405b827d01aa09dc214842701120cfc1e282110b4a043450585c908b60b7a05bc1b1035a14b40d2816a8163012c134894905161e543da8091164101a60d785cd01621e62025c269035e172c188400d84d200ac4a4828b0512003411f826b04da07dc134804b139201a405485750e3e1c7436f869f0fa6018c4e480a90aea1c84300871d0d3e0ed40b3860f0f8e26545d480fb025102a624887a080d3058c3eb404b836a172c3ec400d800a09a4015894905160a240fb8163001a203c40488030e8a20344e480330f4a15d4390871f0e3a194c36f869f00c6012c13e81b1035a14b40b581a50f85012e40785750e3e1b7c38e869f04d2035421383c50b4a136c29684f913c62d4a006c26903ee3054015823512920a2c14489c90392012c00681b1035a01a402485750e3e1c7436f869f0a5a136c2d283c507fe109c58b82c480d307dc4e48c1502c61ee402985750e42194c0b5811b03790036134800503ee272411a800d009215d4390871f0e3a180436f869f02ce03cc031827d04ee0354044842704220f1408685a5038e304c01081b903310126240848309221edc0bc80490d65003613481f7139230540b1875310d60034034827d01aa014c2ba871f0dbe109c1e285a51826197a029c16518060b12006c1f7182a08d40b180f900ce064c0c882c5016e014c006404b84d207dc0da85cb00962ac4108404b83ee06d42e58c1502c6226402581211072022408380c5015207bc458861f151e1722090c4870926224c0908858839307dc4e481b50b96103444587b50922052c0dec9df0421052e0fb8235021a04143874063869607744ae402b809e06f4015879d00c6090440882690fee07e4048856b051627243de814b0bce03340e485c90a2a2254245899482972c840a541c9880a1054478888c80c7013c13489470b8a223420288f100c61b6c2a58c52805706f402787f7039215ac1458289009e09a40fb89c90f7a07b429284910bce15d420d84150e421c742e486010d3e13e405685310a5a00e426d831510b6077c408826b04da00aa0f6c89b09ce223403e81f713921ef411a81ed1416145408688950422122c4ef41ed83ee27243de80bd0b9210140f687210e3e194c36f8429067e07bc17781c704220074014811b038a0b7c42d41ef846a045c1ca856283db15d44ac8bb50902216c4b28894839306f402787f704d2013c2e184f9128e22341458289039207dc4e487bd14aa124442d85750e3a1a7c29684db00fa077e292823509aa06ec5058521021a2bea0e4c269009e170c27c85c5082e10144a3888d108e21cc44d85150a32144c44a80670d12159c034830f0ae21c54390871f118a180436f842708520f1c0fb89c90f7a122c0568039069e1ae435b86950d5a0b0c0ef41bd809e227c3fb812d04d202f40fb890f16ca088c27f82ee83730f2406741af8b86168c51c8079035e16820dac5c30b4601e42d083eb035f133c16241a789aa06ec290418186ca0dda0bcc4830f6e300c277844b12260b12066c6d90db622f447680cc82cb1ee4240848b10ea2244226851b1495058e2e68b550c6e170c51c8513058903364b181f7019a2d1c2b84153882e12a20a6c11b1265052e2738946809f013c16741498aea28cc248848f0fe21e8c3f3894517f9013e0278b1c817717141c8891880971eec02582210426026405d41138322065400586c300ce0fd4529404f84b200143ee825904b6013c3c040b783f2041a027c1f904d208d405b82590516013c0868113022e243c10f87d9121a04be11087a10112265410b848109160e5c4d287d4809f07e40978067046a106c2cb836f14161b240cc8a4d0b8602640278c130602) (ReplayFast.packedGroup 6 0x44a03bc93f00ee2db408b811280ef01dc2ae844d0fd6309203bc2b512ae24c427780770fd60e2a08bc3a106d203ac29289170896126c10685e30ac611cc15082bd0b3a1172089c2c9041904462ec85cb01f1043e1d083a501f103ae41284ad01d50106256804111f5041e2e580ac81d703ac17a810682171e1c276837a820f23243f041018b2e02a207cc1a9105503ae5e987c501d6098c3c3822316ca026449486ec81d71f8441285d70ca9011e077804681d300f43b840d381a62e2429c40e387ce299206dc1870eb5034e2098870819b04d40fd821081970fbc04040c58f8a063c56540c3832a08d205bc013110a00143be40b1875a2682057cb1911f102b62d185a100f20f9c2778a6080ef01dc01281330dd901de03b87e1004a02b405783fd06e502be3f08ac90b4a1f1409f84f7048a0974086810f14c21fec45a8786815b01dc054c6550fc1026e045856e80ef0094376810d02221f1404e878700ee092c3fd408784c620a2040c39d175901f604d86ec80f712944b0400f8fa20ff405e80ef0b2e15943e687c712e21c5438f823d11de1b7c3e185a502ca0ec41b580b907861014213831307be1b342f9858d001e16da032c0130f8900a60fb8029089e239a014c36900ca02741c481f700f600a4108407b80ca0274388406d80fa2c04414406983ee071a032c1f707f60da41f481f1058901864bb8135027a0a72006c415001a219c3b780eb0ca20b22029c5d111f501461f48b44805700ac028877f04ae1e82028c02b00a201840298545044a2dc41648b4d0b7e1aac5bb81f714d631ba030c05100a600ac47f822316ed014e01580050f26095c3e8405180560c42023c347145a23d2020c3dd09e218dc59c87c88057001402080470b96018c0158908808f011c00280410fa224f43d0822503ee2772023c04703c5013e2a786e6809317441d088fa808f24f40208225008e07dc04e8c6e808f001412c88828083034c3dd403383fa0a04192402b8b460ff408087b2801b0e745a04005800a00ac0208005005601b40158005009e00ac00287dd000a00ac02388a300661efc024856b001a072c028888f01de2e3c0c58681113a23b45aa857112b2225c42e880113062dfa028c0050056011c45180330f7e072c02480bd03f221dc006841b184202b420784db0316124406d85750e421c5c38e8653117a1a7c299852d00a6084408d805102e1014e002802b008e03a445183f718062b242278a8306da2fd2028c63b0239011e002802b008d0126002802b001a2284024812718921efc4478051113a2114556885c80a3175c5aa85a3036e1682024c02b000a228c023c2590fb900ae024872f009224240248047067a00ac077831d101100ae024802b001a01440c580530f420884035892b01321b22028c047009201440574053847e074421f828f11822e52028c5cd0c6e16841f584ed02ca08fc591404980a203bc0248281008e25240c687ee80a301245bb800d00560124029804700c20a044a487d30f82022c028406184a20744493814880a7012402381fd0502058c0324049808e07f41408237005606bc2e7804901c603bc1468a81016e018424885750e3a1a7c0a5890d018a2c5445881ef021614b2024c04703a600ac006804900a601ec054878080a70034015804703fa0a04034804983fa2724029818b00921e842ba81d1124d014e0fe8281139230540d785cd0162014c2ba87210d0e0a3c0e587d680f7095c0e8892712c5018620680610b45019641e87f280c31b2c2d04047808e04b412d81d8808f011c03e4051843615c2023c93d008e253401581f90ad60dbc028890d05021c8c60a810d038e282c01085c30b92179c20280650aea120403080cf06021004515819906460622030ca0b01f2018404180810332304c29f406581de0034390871f0d0e1b7c147807b10960332028c94d01de0a0405e8099019602240fc802b001a08d40868117041604bc0d9825903960332023c05103f2019402383f507ca021c162406583f20a043918c150226282c51b4047813207e40e38281082a019436185af128e08d411b85d5032a030c0f282c500ce0d5c02340cb81460bba028c1f900a20fd41f282c5010e084409b81310611021e0fc8099018a1c6c0e3405197d60dbc0fc841500a20194361810700cd0196141823503761722028c4150b5e17540fc812905061bdc3618051058a01940fc8099057e071c098892b08aa07a40bb846080a307e41ab8051019e032c04c8233038e04c4495844f02ea04640b98086825310542d782350b9206ec06484d514161b0c03382c50a420d5c3418437071a2d72051c2590d9100ae0a9872f014600ac2e585a307d631242d083c5142a04a40068153101e08fc3d087d301de05940ea828f0d0a1b7c21384050b82133c4f7416594d213b43eb415381460594015c31102a604a404b87bb0146003419e802b1116321444c415395aa028c0a987f503f20cf444580ef02521eec0158899001a075414786850dbe300c1628169078a109c202872309aa29320b4c5a509a21c8a0b2c5cb00c504a605180d30b9626aa069c2ed0309028e49e836f0252227c604890f16ca203c01280d3014504a612d82590486203c0e780d30f01049e1138bfe82430d744cc410787460d6a031c28100c503ee19f808681d7175452040d383ee)) (q (ReplayFast.packedGroup 6 0x1ee0c3807a835321dc0f987af002a06a442f81b7030e25d4230827d826619ea103c27d0ed9026e028809b10dd03ce07982d4835307cc3d7805110de005404581b7030e06a443981ff040e21ac381848f183d06a6028886f03e61ebc00a808b03521b6c476817700f621aa103c187066a0cbc0ff845d10d6136c247852a83e701444378331065e022c0d2876c83530f4458341a5892a00e416c80f38c7215ca028c015037201443b6881b000a278442f40518ad603cc028828a82d70ccc19a832f0b162cf20afcbcf0b021764007410f874a004200ac289002903ce43785d3029621da00ac0150505034e07c881a802b0054437887301e600440a5887707de17641d581f307ba0694069810e8297004c40d40f381e61b7434f86db0d3a1b5c462801510de21cc20d80510116052c1d08877066a0cc4197857f090211bc02089a1096a21ac42687af0a62057c16c414b883604ae2d4800e81e721cc079801510de106c02888f90f1e03943b640518b96003a00ac33306620cbc045814b0aae11140288877035200440b5884d091215cc390871f0cd61a8436f82d505b200544398425078a18dc143886a802b005415182e906660cbc21283c507a2217c15683690d220e2432180890eda081c01c825f025505ae0d4801106660cbc045816b10be0a3443983d105d615c2146c28710d6014446c8876850f0cd4197848314661c7434f85310f9a074440d416b8296110419a832f056a05ac435848314661c7434f85310a56136c5fc87af039a1f320b5c16b09e20a2a141c2870ed906a60288877050621ac2ea81a90f990a2e439828984aa206a141c335065e022c241881b123e1c7434f8531041b07443e641a984be09744398c210f1d0146045814b0a9e2c0c39988ed00a1052e0a5886b0116120c02a88c50e2a08320a5c1a90f5e022c0288715118a0154244884d00a21c7c36f84b104060a0c3b6814b050f217c002881a850700443b6881b04fb03bc079414b82960ad41d487ce82970ad41d4896b06d21ec41f8814a8353022c245816f91d20152083c85f01f300143b640b189160cd419781d5140a2ed202ac331066a11a2007c00f00aa004c45080b104aa2072058c00f00aa004c05b82530f3e23e42c24055820e003c41380eb0a4a178c07c80b102de0152083c00f104e03e4415810700ed003e0088805001e20a43b2882b01f225c4390860103520ff45dd87868353003c2b588051865008e4b887210c022eea007cb6904a220143ed869704a2004401181a9000a15ac00785250bca23e2011c8050ad61dec3be802304a61d6c1fe8b7e84f3165c304411982ae046213bc195061109d648982ba841b022c48f416f830a05ba015c15d00550046008882082a7124401c8152802300443e94109924615ca008c01102121fbc014820c84e706442e04093852e024a0b2c1bb02c90696277859e833f06940cf852c84e328f448f420d90f600143b9416f874208320b6c16d033e05ba051c39f0735023e37680818e0a01a617e83070612028c383806901021f92034c005106a028c383829f053615ac00986d500d2023c1fe80a116bd02060348080811f0bf41838309011e07dc162408f8102254437740818dd61bb412985970dda001441a829b0612190404780810e1d023e04586ed000a20d42b887210c02165c4d883090112023c3208710834f159400940d388ce034a08bc467034d015608b8054825304a402a406180c2015203dc07b00a909be2338aae8097012c02a426d97e20152135c9d300a9092e5fe805483b7076c02a415b88ce056a11ecba500a908ee475805484731d2c02a4233934a0152115c29900a9089e3418054843f08ec02a421b973e015210cca4b00a9082e49d80548413200402a41ff96b601520faca0100a907be56c805483db2c9c02a41e38e4a01520efc467143d077650d805483b325dc02a41d3930a01520acc15900a905460a8805482af055c02a41cf858e01520e4c51700a9071e28f80548387146c02a41bd8a2201520ddc45300a905560aa80548373126c02a41b7893e01520dac4ab00a906ce24e80548363128c02a41af88f201520ccc47b00a9064628a8054831b11d402a418b88e201520c4c45100a9061e2258054830b119c1644181893201520bcc3cb030100f6002803c82ef123c2b640d38616034a0bac08f105d05960ff856280ab1f540b287f104a2208a028c08b0ae1008617f80510172008402a41738b9a167a0b5c4af12ad05a62718768824b073409241659046059443e80290f2e095c3ea4165904600143ba416395920af44bc800882a726444af414b87c221e20a4c5db057104be0a48829025e207c1e886550fc2052c2a385710e2e306c044812c82970f44522882b0e4e166c2b3872b104623b44ac8575103212441638a011049052641486550fc2136c3e284e3104a052440c84af002e01b40fc81050dd9052624a87c50eca15d43908653026f068c0d281c482630ad45ac412f8caa1f8404e812d954a2432094c44b1339001e003813513c9007e15b801e823b16f408e82f7024f1fe434b882a823b0fbc08e85cf0b4504761d483ef013e1b5408e836903f60e0c157890b021d04761f783a902270dac452410f8016002414d829f0705041e2d4810e815b140c0a3846e80ef01dc2ec80ac80ef041c03b849b0966) (ReplayFast.packedGroup 6 0x21cc17982f105d2017402d8059001a022c3f480291316096c40d40158362064410c400d801a1fa4000828a801b009400684810036157c00a813d08c1006e021884d0902006c04f813d073e2cfa00dc043109a013424587af073e006a026c04f03b1010e2408489092a061c5a787ae801b0004439800d06660cbc2b6871f0dbe10941e283d70f1e02744fc402586620cbc15182b5057a213400a80f3056a21342448042802b07ec33d400d800221cc00682f305e20ba402e805b00b2206c0128877051221ac00a87e900520182021c369047a061c13a40259036000443980b5009a0034012809300861eba049c22105e6016402e805b05d20bc4000887318e20274030c25b13150136000800d01420096000886f03520132006c025001a21ac03080a30126026c426813f056a02ac00a87e9000221cc1b487b105320e1c14a8877013e04740b5867b089a136c09a8462814700940008299009b206c0268876813700543f48093014604e419a8331065e15b438a871f0e3a2314350869f0eb20b5435f852a801b0094058884d001a21bc0f7809a816304fc15a84af12d602ac08e8295123a283a055c3b9077a0e0a006c02501260034051c7af0eda0cc419781a48127159414c8876801b0ab42588093001a08843f44093801a1fa409c82cb066a0cc419789f1013e011433d8141022a05442308567091211bc151869905a90096055884d001a00943f4404f826a19ea012c025055a026c04980a310ee013c433811c809f0dac15782c3070a013c04e80f681570094156809305360ad425782bf12d60abc08e40a3800215940558c530e65010e24584950086213204dc8fb10dd024e14b8295057d010e0d9804280c300543f480610906121c43787af03de1622030c481002a1fa4021884d0926123c3d7821b10dd010e09f8061056a076417182dd027204f4021401580a2003400a886f109a024c04d848109221ebc0c3814881370cd419780cb0135024e006884d002a136c02ac1b3030e255a012c0930fd20ab41b488db004a06143d882b5052a0abc1c3811d013e19ec0fd81f0804b21ac012805501261fa41568369039e213405182a3017d028e1c38383013e0a54157867b023a07ec11e40a190e60ccc19a858b01a5024e1b4800d002a2134041c1cf01450156241848f039e2132027c2c301060afa012c86f00a205bc47f4001804a00543f480550142000443781b51231000640d8055000221ac58f8093041a013c09588770532219a049c055103602c414c88770256015405882bb00022c7c43580a1004a0da45d682a30126213424480be8127024c276859e817f0cc419782870ae902c602a8001163e028401280150fd20b0c15f80830506250c07b40a1903601541568106809f015414682ea8003009440d80550a4a000443b81f3053217142e081bf04de167c106810680030094241881b0ace015400a87e90002217c1b4820d055a03b402781d5033a1eba027c33506620cbc02780f080ab206c02a80a1002621dc015876c814302844b9802480ab1ebc07c881b004a159c05f805506660cd419785750e2a1c7c47786df0b66109443b83c5016218dc43540f98f5e206c01280bf10de03e443582c7066a0cbc00981d510ee14c453a814a858f00540b7c2230fd103e64378025002a2e0c3f440bf804a122c246848710de213405f886a80ab015443780250a9e151c0b74055804a153c2a380550dd21a8400a87e901f221dc111814b8b960cc419789cb109a2c4c3b640f98ad6052a012c025109a00343f481f7103603e442f818711cd060e0ea893281a715940c185b2804b206c06987e901f20092069c1b310360bb4069885f073e16a40e7836911b61db4163809f046601a2163cba3070a0b1c10642ed9036041c43b839f039e0da411981f711b6078c0768a6b0772007c1c342eb85620472173c2990b810b7e10685a280430fa40104093827e024a056c487015901062eb804085b30fa454b42d3841a2182168c41b08050b3e20d85e4859b106c2f342c988360d82163c41b0831004621d8010858710e400842bf886a004215dc41100210ade1f2801085630f8c00842af87c20042156c39d00210a9e2198010854b0d7c008429b86b2004214cc41500210a5e1aa8010852b0fb4008429387ea0042146c3f300210a262ea801081eb03d4008427d87ee0042115c42f002108361f78010840f176c00841f38b9e00420f7c3ab002106d62ec80108353174c008413f87520042013c32916e5009642f800d109a00540c381b3004e0092007c5cd0bb6003a013c4ef12ad0096013800d109a005410181a903b20ad408e897906d600940b2813e835313dc0f7414983b225d413e412b807a217a08ec00b001219ea013c02700220144437808b103615c4050c71f0dbe081a013c015001a21340da805110de022c01389710e2a23bc581859102aa200c0fe81cf074602844b78233031219ec11582c481971c6429540a1839e0662013c00d109a0474141400d90360144437800d091e022c2b7871d0d3e08341da400d82560044435802710ee206c2ea800d020d009e435812b00220144437808b040615c438a88ef0156206c3b6800510be052406585bd004e0282095c41b025601444378331065e022c0d482a303e621ac24780f283e721dc0f987af002a01ea143c63905a9)))) (q (q (ReplayFast.packedGroup 6 0x1c1201dc56703a500be2b3856b00761ddc0178266807715943be8567032200ec0e7876b092a01643ae403b8aca1df42b381f480371d6c39087170e3a1a1c34f80db0ec607e400d821103f2017c3ad401b917a02743b8801b034202743b8808915ca006c05980210efa15ac39d876701d21ddc0e8828f01be00ec458813b044e0d8c1bb84230a6614bc24084f904da099a01dc03b18fd03a631b85cd182231fa06dc23f00c900860b1877b022603a41b780130ad616a40328251047e095c3b087630eb6036c47c809d0042239416784ed09ea013a0b1c25900c9044e03281a1052203a4041816301d208340b587770026069c26d84ef09ee019402781d102261dac247856d0e3a1a7c296850101d206fe0c381ee82e70dac05a416b840e2a420b1c0e906de058a0b2c25100c903fe1b4823881c7168c0be80e2810708342d2407b82ca1f8200fc1c101fe120402987f512e21fe40b9856700f61f9c0418945073e105c0f1823314c6007c3758a27067205aa03dc0530fea123c24a87f300f61e8a0b9c0530ae21fd207fc0530aea1fd2056c3f902e502862438501068e0d0c46288ef01fe02842d9854f0b1a11a402e86928143121c280834706960d0c20580a1088629c435480ac834707fc5488c6303b505ee0058009053900de01b82430ef50516271852c821f11140a28bbc80a715ac01581be808f055410f402b8ec21f840ec87e1034605ec16580530fc215ac0158c310f4600143f687f30afe06e40c2810f0072124c0778b93008d014e02987e103b30e840e0c1650fd906fe3f080130ff105ee2b587e100261fe40bd81a38b9624f20bdc9a10fcd0596002876082c70ab43b840ff880e2e82067c1910a79021604282c8806300c440c881f07fa1ec203ec4e50a5500c640f806501da1f84018807d07fa03fc227836b037d00c607687e10116033c1fe806513f60a8c1b4838511ca23e426d8327001e068c4128827068e123c2b9871f0e3a1a8434f82db0a6600c40e081cd0f4e058c5ab845902f6053c37640ff98062b2453040ed87fa02744fc809d121a116c47240cf87fa2b2447283fd01fe23e406787e100ca29841b5816501da113c0dfc2450a1a1fea0b2c22b05b22b3a067c8f911ca0ff404e80cf14c20dac5ab890c819f0c9c195838b054e033a061c201018505861b482ad0709032e09f80ca8277120c483413384fa06fa08ac1f307b903e6227850c81e32ae410840b987b209ea032c75f00ca1f5c0ec87c5000a04ca032c0b90f8a01940ec808b040612440c78a110e421c74343869f04a619544848b7703fa300c3af801b01f21f4414780f104d230544f740f99806001407787d1022a0b4c07c88e50fba1a9c26d836b05b214b4115850102c904ce101865516ee003c15c40ff864e0ab45d640b9803607643e280b90caa003c15c8b508173006c3e88369041e07f40f880b881e3195427788e481731f5c3e2806501e216a400d87d1041e1e840ec808b040602e4134827f0a46016448f850101fe1c543ed88ef0b7210141298b770c820f0c13240b980361f4410781fd03b208dc3e2820304a619545bb8c0308fa02e435340f1827603c403287a1041e1f7400d87d1047207f40f88133050215ac3648117149a2fbc4f182990722002416683f90541045e08b82348277006c1b487d08267113c2a140f180361f4410787a1096204ec2278133042e0dac078413b83b2006c3e887a10ebe04ec03487c4827712c4292813b0e920af43c0846504c20582107c1d9040624243e241d980361f441b487c103ee006c3e88563089e2c2c0ec420583ee07720f7c1f711cd0766535821082cb059407681ef0f020fe41f389ef031208f405a81fd03b21f020f7c16505421b22076c3fd01d90196032801b0fa1019603287db0fb207bc11181f713ba1e0412d87c483df019449e87c483d730a4389406583d61f043e2859700ca006c3e88253049107ae2cb806500361f4448087d883b3091c3e1410f86d2043a032c7d900ca2f520dfc1f30b4506d60c2811d855a0da408e41a9850230520d2c777000a21fa02fc10500bd04be097878681b7036c3b841a38aee15ec0af40af8a4a02bc3be419d8a62068c2954095827202520b7c20d0b3d05ae172832105c5043e14c810f0735054615280668297207c3e88259110601e42d084ef0cf2095c46b8792829303d4033412b851a167a08ec299073504560f980f8820f09dc33c40ff8b1609c453b40f985a6168a07bc2b1051a013a079c4f90431001e227800681e3025449740cb86d60abc45240af81e21fe40658885113a0274057890d16aa239427687dd1506008411f881281e3032c442889d001e03c447c879e81e32274007825d0c5a1682065c89d000a02fe58c8b74816b07dc2b1408386d2020a058c4e3116502ae0558077903e0e8403b40ab8fc207ac3f0836f022202ac277878706f6168a055c0ab02221682055c0770af615f42cf820f0fd5000600088b6814f000405340a3800203fa050c0010c2d026e000850e81270004517408f80020be2030c0010bd5017600086ac80b70004307405982aa08ea028c013104d013e0058009011d01360488b7d0ad9010e14c827280530ef42b1402583f6081200dc75f000a1f12000c001050500361d089c08003003443780510fd20004439881b04b600a43c7400d8002) (q (ReplayFast.packedGroup 6 0x2161b78030809703b40d184f10302012c0de8084824f0dac10b40eb800e09640e882570fee03ac2964123801e168a08bc82501da20a2015c02b0375044601f818e814b00fc08b8077807e0292015c02b00ed03ae0d088b081570674093402b80562aa43f0836f0caa044405584570b4100ae0da881901d62aa40d587a70fc200ac3e280df0246071c5368764838f2aa43f087c506de06ec088864b117a09143fd81fd0ac60d8c3b281c397b2308a0dacaa90fc2195425981b482b700fc0ad41c1831603ec0c941bb90522aa408041b5955202ac3f041ab896a2aa43f080ab0ca9069e04c86ec824f049c53040f5834e2982020c041034a004205ec0bd05a1010607a8040835309f402041a7852601020d2c2b70081026604c804083430ff4020419d87fe01020cac5a9059d02962e480a48327170405241918b8a02920c7c5c3014906362e380a48317070c052417f8a3a02920b7c285014905b60e380a482d71464052415f8a2602920a7c5cd0149028e2aa80a2814315a4050404d892a0132062c1650189052e24789e8821f15a408740f18ac203c20a4c58b0b6904ee0c3813a812b12c404a412183c20482016c09f005900f601e80068287001c40f413f89de1362083c0ed008504160a4804081ef07cc05240db904e00143bc407f800e01fc06d40bb800e01fc05d40c18182001a05dc0c10175036e002877a81b313ec2818a5680ff001c0028c2a800f1f4400380a5047e036412b8251100e220c02087ed03fa1c8c0d48c03020a041a00ac015014900fe14080a4800f019412c81ab1106004c06d88070ad616a40a581f9000e0b3c03f85a5159213dc33c803f020a0204227836d042d01fe0fc80f7056209f40bf8195106a04f403f400781b6201c0fc888309e208b40038081020a00fe01f804082670a240524115819604fc15a829b095e0da45e4896b022a05ea017c02f014904c627e8144810b021429d412f982a0102055c2030156057a093c3eb00810476076885a808b053c0224115852a25ea089c159035d040e05d882881f70a6405240ed840e03b415885a281db081c076804f01ee0c6a076c207182103a63d380050f65039e158828d14c102ce059881881c7014c3fa40df8396063c41240d7904e033e09787a6813b027402040c791a20102057c0af0f65030e08e80a4816f0da409840af8f4e00143ae403184a209740188040814b049c05288a302c620aa052c77d10560014442806501da095c02040498e3a1a7c24783470339010603280410f361e1c4b187210c020294024808913621d6a024c0c70f0607dc10880c700921e0a052c787016e1e1c05780a500821e6c169816b0f32120c0e880c30f3e14044b1871d0d3e050a061c0af014a1e4c061811509de1e4406581b4818f09443c340c383e605ba057c787015e2dda05bc2590f3902be05287930f0e019411f8785015e07e40318211027a0a7c0ee40af83f606ec05288e70f25018e04f806917d1012609a813d0dc1010602080a50f25010602488ff00c61e742b585cb00810296052878680c709e40298bcd04b21e1a024c0490446014c30485cb00c6035a024c56b00831e7c0098786805700ac2b5852501d6004c024879f0082094c029404184460102024c041044600ac2b5852501d6004c057858500a5010629280eb005615ac25688e3016d00ae29280eb0082012405d825504b22f3401540c1800a0022020c52501d617440048041000a052a05dc77b000a220a059c76b000a2142056c0370f7101e62d1807902fa0ac453040a5800a1d6a02fc03902d9010e0d28824806f209441e87f30eee001443f82211256039c01b403b8fe620f4412403783ce084a019c4db031e14b200ec2a3021100263b280090ef200cc00e88ab0ec206e446440338b96006c3be401d8eca0074004877900421df445587611192246405d83910b8214d401b401d80121de400e876500421df4111876100c627fa00ec01d0eba1ddc24380090ef21604259876b003a1d7401d80e30b4605f42d0877118fe019426d875b039a2d9c3b2401d80121de4112801b0efa172c5b7401b80421d92004c765052200fc1548009008607dc010877d00761d6c2b8871f00361b7c13480db0ec61c8c11b81e5003a31fc019401d8076134406184d50326169438280b30b92019c1e280c1018e2434202801d01f61092021c0210efa03a43ad803f84ae019201dc043007e1df42d085a30076133c173404383e61df401fc1130ec900de2d08765050200da01dc2b1051a28ea004c08b0aca159c3b0877d03ee00243bb819100761dec2e68adf00861dac01f877106d208f451d84f50159010e0c885cd15be06c410480cf09ea28ea01fc5650efa17342b3836f0596076a01dc0a50ec900be14480428013002401d808b0ec20e5405a400981161d842b2877d005e002413482810ec61d9401f877b0aea09043ad801b026500fe2b2877d00121d941408102801315943be85c901161d840fb856704d61d74004876b09f200fc3b289590e32262201fc5650efa159c27c808b0ec207dc135875d005e17140f9877b0eca15d40ea871d0d3e0514032403b8ace061a004c5650efa159c0e7805f007605640d08189031a062c5f3841700ce002401f82b301bd06862b3805f01161d8409dc13d0366263206fc35305c1017e2b381d302ae) (ReplayFast.packedGroup 6 0x95c04e890d0093033409e80688087010c0078829045a1fac22681ee8087058c2cb8013001e008c00bc017019d008e0328263031d003e0118143007a01ec080800f00dd008e021806f09e2008c0d580648047010c03780ed00261f8409180230341010e0f18064804322f410880890132280c0104041815a03b43de403f826e291201ac23100f900be2d180e90b41007600084830a02159c07285750e2a1c8438e88c50c021a7c03881670141005646f80b6801b000438e869f0906067c332400b8002159c2b88717117a084404d809914050006006800100160304015400b801a050c000800b00550006006800101b62202000c02f013e00540008035001a041c00e8143001202bc0598007007e03dc02081c101cd010601a8001005e00340a18015003a041c04f8009015e02cc01f80f703ee167c0548084807f02440a94035800200bc00a801d013e0034102836302860024057868d0165007604f800d028608141b181f7001202bc05989590e2e1c7445e869f008200740d48034803b00340218495030e019406f814d02950056017809f000208141b1800d030e06cc00e8015020e00fc151800d028600240578091092204242b280f703a608740c8403f9572118200ac01d005e000404f800d028608141b18009015e001c53f88bd0e2e25c400a849103b500760d9802f013e00041028363001a050c0fb8187001202bc01f800703aa041c07b84910aca2f9455c8089003a118201fc00d000200bc0a181b3013e08141b18009015e001c0238049007e005404984910aea1c5c45e804b078a16741ba82a30415012e09d820503ee061c0288ac9060e066c55c811880930034000802f028608141b18971032a1c5c45e8040808f01fc2d1404183fe284c116402f801a02ec3f0802f04ba0192017c08b0002002400680410166012c02181770e42194c032802f018a1e9c0aa8059036e092c023818909f2012407b819101fe0854054817a808301940178acf007f06cc0c381fd007e08d410c80c903a500be000802f035209143fd81fd006b07741b68050805f00340a1800112e21c5c12288bd0ff607f40ee800f06c606540e14001801a040c00b80008043269c60d401784c60192000c00100aa00340a18103002e0084005809f001a02bc01780430166256438e869f092200a603280df028a093427c87fb01f601da010c00d00aa000400b8103005e010c0d9800d013e02bc24881870aea1c7434f806501be03cc0a2401780aa027c006814301ae002e00282aa8003159402a800d007a050c081801b102a1d1c2c58053013e00842b887150e421c5c38e88ef0c02194c465869f001602cc24a8039002e010c587806501be02c4092813101fa0f2c000808d15a5005e24a858b0aca061c0c0806500be05040cc81af058213e40dc8149054606b4230811b00e9002e2b2800d0286040c00d809f0ae21c7434f871711961c84329871511de00842c5803d0e8e2054165800b00861244587812703460f2c032824d01be05a433b81310a0a018402e86b5006a015c1a6400b827606cc0fb818705360564507806d01c604d40ab81ed002e07a4005853700ce00a4020409f82aa074c04f4053801a014c0814093830e05b408940758aca07145c5807501a2024a093c4e300c9047e38e869f006503fe27b812a81d30ac455940818102069a071c00d007a1bb2010c7a701d20082054c36d03b900560068187002a010a04dc46108be0a8c26d83d1142e1c9a03fc17d0155003e0078b7480a7015400681430aca162c39384db00a60194131818a80ab003403f80a880a704e409440518b4a2b2427b82c4809f13dc277804e8097003c025400d80a200340294051823e01441b7803100c90146028811f039e01540df80e2810b13dc27782c480ab047c0c3812700a2047c00480ff030e01540df81d70fce07243d187e10fe60a8c0f2818280a3014408f8065037e02143f1405180a2047c1b780650062047c0c3809b0106049e27b84ef009e0dac0b981dd036a1f8204dc11f00ca061c0f384f709de07c404d81f702e60b1204dc4db0aca1d0c32b8ab3039a12441d881270aea1f7c38a871d11de1a7c57e8ae3013507c627784f701fe061c3d1817315ed079e03281bf0fc206ae12b81aa83cb046c231411f8caa047a0ebc14f0095052e1a3814b039a0a8c424846283931e8c3b087e702961fca0dcca43092a00e416b4185896200da029c053005500360dc800c823f06fc08f40c784ae046c063409f8442011a031c09f00c5047e3fb81630fc101ce585809d1219016e1348072806b191402d803503ae047a0acc159039206120b0c6f302c1047608e885680c7018c37641e384b2071e12f87e08027004c0e341e1812203941e989710e421c5c38f8601117a1b7c210418b84b2035a011c023003506260c4818b035d076e04880e5132a071a0eccb8b103106c607283d4831b00fc097410b904a2c642d1810b0b41014e0b28052830b06c40d7416f82d605ba0bfc17f0309020604c808082df05bc0c641d58352168a0e7c0f705bd071e01588268143028429841bd890614045198719028906ee1bf82bd1686268a0c8c0fb032106d60fb81fd1211052e01c814b0c7225620d5c1a10b49063e04e806a800f0014003418582de063a061c1850185068e00d8005148a20a20cec1330325))) (q (q (ReplayFast.packedGroup 5 0x12240c9881902d6048403340139632021a003c00f028600140328007001700ac005810b01ad002e000802b104e159c0c28013021604e441485710e2e22f404d855f0015004e41281c7017e01ba007c001104a0014007800500ca00644148263002500664128b1909e22a4459c87eb0376057c0bf8967022204fc0868196802701940158827000a00644148013019d00664128b1903422a42009c18f038d003e08a80c2800b0014032825700020194002800f0036004c2b488150e8e2094280848300321e9c13180df105200740108143012215c438a87210e2e1c7446286010ca622f434f810f01c20494298852d006a137c1868001069a028c35b8377079a0172010c0010026120c28080830066013c38180cb11da256440c401980ca00141828257000f09743f04005801e006c0328021000a0064025800680330004009856b0ad220943d385010906037c00c8829008e06540d485a5023e15c2011c09d034208442d280f108b60e2200cc001037a004a002c00100260084032800f003600ec28084830046001400c40238002004c01d81e300de120c280856b0f4e2ed438e869f006616942d081950351008618280010026003c01b850100ca15ac00d81e300de00840a1803d00f6205451980970e2e003412288bd078a1fec2d185a5032a07f402780a700b604ba010c0010026003c01b84830a0201941b78017003305942ba871d0d3e03aa00bc1e300de0dbc01887e0801f000400d80130ad214940118143007a20543a38017022e162c01080af09162ed438a87210e2e23144778601117a003c04883db049e03840bc8a4506ee098c05c808f0aaa141c069846b029203540a38018801f008c0098021015e006c00780b30de600e2007c0010046050c0098021015e003c00b8bb50e2e22f407684af00720224040844f026a1184151837900da0d8c07c4039801e008c01e812c80430c1400740178002008c0098143003600e4057848b13ae0004011803d0286004c01c80af176a1c5c45e80170206003c010822d089a0f1405a8363139a03c201cc023002e040c009803d0286006c007852502ba02540f08021815608b200bc023007a004c2cb80170046050c007813900ca004c13183d10b2e25c438b806d03f20082011c001001e149400d80130086045401181b5007e077c2ba87210ca6011408e8041007201940e580c702e1011601182590046003c12d8072807f010c08a800f0a4a04e40c282210089008e00080130036010c08a80ed0ad220a440c84890ada1c8432980230f4e019401f83c502c1008e02180ed1052008c007404580d60114031404380ca010c007804b8036) (ReplayFast.packedGroup 4 0x1a7c014400d860a0032007c44903a9003600180050fc2019412f800b9052112403c4003800200ac413800709061d942ba87210c02002c0a181b10016050c3b28007000a00345528001000a205400581430056209c00787a70eca001c24185750e2e22f406b800d00ca149406f871d0d3e1c843298567121a02240408ae5089e00940a5836306ee042418c83c500061694345803309f60182006c00d00c9003e00581430eca001c0028065060a0036000802b104e120c2ba871f0dbe1c5c45e85250e8e20543f081c7012e20a457282450ff607f40c680a500a210141e28425084e003406e80d8801700043b2802b104e001c24185750e3e1c84300800b01ca003c3d3801503b1003e00787e103ee00b41b48a030ac5003e000802b104e120c0ba400b8056002c06b80650342003c04e8023121a03340f5400f800200ac00287e1045209140ad87fa801701940c78016800f0194003811704c620940028007026603ec0b781050016003c0a88010801f069407a400b82be0672003c001001e050c03288250056209c2b38765000a002c0488263105213c400387a70916013412e892110321f8415184af154a1192003c001104a00143b28065001e050c00580130056209c1318829152213c40488567030a001c09c8465004e0a8c05e89210772)) (q (ReplayFast.packedGroup 2 0x405d8003000e0004002806f02ca03dc017400780ca000412b800300de000403280050342001c01d800903a205940da80ef003e1c84343823f051e1f7c134812f045d001e0a78a908007058c000c005000600043e282630015000600080030056209c00384830a4a159c002800d0f4e003c4148a110e3a) (ReplayFast.packedGroup 1 0x280010006040a000c00101820016000800500120aaa002c00100ca095c00081b5000a02740248210800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461461 : (runProg 6 (evenMask 217) (s2461461,get4 s2461461 0) p2461461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h64 h75 h86 h91 h96 h107 h114 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2461461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1279 121),Z2376,Z3339⟩,⟨⟨(R u71 Z368 71),Z4137,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1592 91),Z2647,Z3616⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),Z2811,Z3826⟩,⟨Z1022,Z2154,(R (R Z3100 u122 122) u123 123),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4072 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1422 91),Z2444,Z3437⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4166,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2678,Z3658⟩,⟨Z869,(R u101 Z1932 101),Z2855,Z3864⟩,⟨(R u30 Z1090 30),(R u107 Z2252 107),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z3980 u86 86)⟩⟩,⟨⟨⟨Z183,Z4096,Z183,Z183⟩,(R u30 Z1503 30),Z2488,Z3495⟩,⟨Z682,Z1765,Z2700,Z3710⟩,⟨Z917,Z2022,Z2909,(R Z3901 u86 86)⟩,⟨Z1182,(R u101 Z2320 101),(R (R Z3258 u123 123) u125 125),(R Z3999 u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1519 30),(R (R u114 Z2591 114) u122 122),Z3550⟩,⟨Z769,Z1867,Z2767,Z3763⟩,⟨Z980,Z2059,(R u121 Z2944 121),(R Z3942 u76 76)⟩,⟨Z1227,Z2356,(R Z3313 u96 96),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1328,Z2386,Z3373⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,(R u30 Z1608 30),Z2655,Z3620⟩,⟨Z833,(R u101 Z1899 101),Z2821,Z3831⟩,⟨Z1030,(R Z2168 u122 122),(R Z3104 u122 122),Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4077 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1446 u76 76) u96 96),(R (R Z2460 u44 44) u64 64),Z3445⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1730,Z2682,Z3665⟩,⟨Z885,(R u101 Z1939 101),Z2869,Z3875⟩,⟨(R u7 Z1139 7),Z2260,Z3211,Z3985⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,(R u30 Z1507 30),(R Z2511 u50 50),Z3508⟩,⟨(R Z701 u94 94),(R Z1814 u67 67),(R u37 Z2712 37),Z3733⟩,⟨(R Z938 u27 27),Z2029,(R u57 Z2920 57),Z3915⟩,⟨Z1191,Z2333,(R (R Z3263 u123 123) u125 125),(R Z4004 u86 86)⟩⟩,⟨⟨⟨Z334,Z4123,Z334,Z334⟩,Z1553,Z2615,Z3569⟩,⟨Z774,(R u37 Z1873 37),(R Z2778 u50 50),Z3791⟩,⟨(R Z991 u28 28),(R u121 (R u107 Z2093 107) 121),(R u57 Z3010 57),(R Z3947 u76 76)⟩,⟨(R (R Z1234 u86 86) u96 96),Z2362,Z3317,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1339 u94 94) u122 122),(R u107 Z2409 107),Z3385⟩,⟨⟨Z453,Z4158,Z453,Z453⟩,Z1659,Z2665,Z3641⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),Z2833,Z3839⟩,⟨Z1060,(R u107 (R u75 Z2203 75) 107),(R u57 Z3118 57),Z3970⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1473,Z2475,Z3460⟩,⟨Z599,(R u114 Z1750 114),(R u114 Z2686 114),Z3672⟩,⟨Z892,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),Z3882⟩,⟨(R u7 Z1149 7),Z2276,Z3231,Z3989⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,(R u30 Z1511 30),(R u121 Z2525 121),Z3514⟩,⟨(R u7 Z713 7),Z1831,(R u101 Z2736 101),Z3752⟩,⟨Z947,Z2048,(R u57 Z2924 57),Z3929⟩,⟨Z1197,Z2341,Z3295,(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4127,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1562,Z2624,Z3599⟩,⟨Z778,(R u37 Z1879 37),(R u114 Z2790 114),Z3810⟩,⟨(R Z996 u28 28),Z2124,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3951 u76 76)⟩,⟨(R u57 Z1245 57),Z2368,Z3322,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4067 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 (R u75 Z1373 75) 91),(R Z2432 u79 79),Z3432⟩,⟨⟨Z483,Z4162,Z483,Z483⟩,(R u37 (R u1 Z1678 1) 37),(R u114 Z2674 114),Z3652⟩,⟨Z859,(R u37 Z1910 37),Z2841,Z3860⟩,⟨(R (R Z1072 u69 69) u86 86),(R u107 (R u75 Z2214 75) 107),(R u30 Z3178 30),Z3976⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,(R (R Z1498 u94 94) u125 125),Z2484,Z3486⟩,⟨Z635,(R u114 Z1754 114),Z2690,Z3691⟩,⟨(R u114 Z905 114),(R u101 (R u71 Z1997 71) 101),Z2894,Z3886⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),(R Z3235 u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4111,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1515 30),(R u114 Z2579 114),Z3524⟩,⟨Z758,(R Z1843 u44 44),(R Z2748 u125 125),Z3759⟩,⟨(R u91 Z961 91),Z2054,(R u57 Z2928 57),Z3937⟩,⟨Z1202,Z2346,Z3302,(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1574 u27 27),(R Z2642 u123 123),Z3611⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u37 (R Z1888 u5 5) 37),Z2806,Z3821⟩,⟨Z1018,(R (R Z2141 u44 44) u58 58),Z3096,(R Z3957 u76 76)⟩,⟨(R u121 Z1268 121),Z2372,Z3328,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1288,Z2377,Z3351⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1594,Z2652,Z3617⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2813,Z3828⟩,⟨Z1023,(R Z2164 u122 122),(R (R Z3101 u122 122) u123 123),Z3962⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4074 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1424 91),Z2450,Z3439⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4167,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1712,Z2679,Z3660⟩,⟨Z875,(R u101 Z1933 101),Z2856,Z3866⟩,⟨(R u30 Z1091 30),(R u107 Z2254 107),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3981⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4097,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u30 Z1504 30),(R u57 Z2499 57),Z3496⟩,⟨Z683,(R Z1787 u43 43),(R u37 Z2703 37),Z3712⟩,⟨Z918,Z2025,Z2910,Z3903⟩,⟨Z1184,(R Z2325 u125 125),(R (R Z3259 u123 123) u125 125),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4118,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1520 30),(R (R u114 Z2592 114) u122 122),Z3563⟩,⟨Z770,Z1868,Z2768,Z3764⟩,⟨Z982,Z2064,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z3944 u76 76)⟩,⟨(R (R Z1229 u86 86) u96 96),Z2358,(R Z3314 u96 96),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1336 u94 94) u122 122),Z2392,Z3380⟩,⟨⟨Z443,Z4150,Z443,Z443⟩,(R u30 Z1609 30),Z2656,Z3632⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2824,Z3832⟩,⟨Z1041,(R Z2169 u122 122),(R u57 Z3106 57),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4078 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1447,(R (R Z2461 u44 44) u64 64),Z3446⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z1735 u50 50),Z2683,Z3666⟩,⟨(R Z887 u50 50),(R u101 Z1941 101),(R Z2880 u64 64),Z3876⟩,⟨(R u7 Z1145 7),Z2261,Z3225,Z3986⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4102,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1508 30),(R u121 (R u114 Z2516 114) 121),Z3509⟩,⟨(R Z702 u94 94),Z1818,(R u37 Z2716 37),Z3745⟩,⟨(R Z942 u27 27),Z2031,(R u57 Z2921 57),Z3918⟩,⟨Z1193,Z2335,Z3291,(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4124,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1555,Z2616,Z3570⟩,⟨Z775,(R u37 Z1874 37),(R u114 Z2780 114),Z3795⟩,⟨(R Z992 u28 28),(R u121 Z2096 121),Z3052,(R Z3948 u76 76)⟩,⟨Z1235,Z2365,Z3318,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1340 u94 94) u122 122),Z2411,Z3386⟩,⟨⟨Z454,Z4159,Z454,Z454⟩,(R u37 (R u1 Z1666 1) 37),Z2666,Z3644⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2834,Z3854⟩,⟨Z1064,(R u107 (R u75 Z2205 75) 107),(R u57 Z3123 57),Z3971⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,Z1487,Z2480,Z3469⟩,⟨Z609,Z1751,(R u114 Z2687 114),Z3675⟩,⟨(R u114 Z894 114),(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64),Z3883⟩,⟨(R u71 Z1158 71),(R u37 Z2278 37),(R Z3232 u64 64),Z3990⟩⟩,⟨⟨⟨Z291,Z4107,Z291,Z291⟩,(R u30 Z1512 30),(R u121 Z2529 121),Z3515⟩,⟨(R u7 Z714 7),Z1837,(R u101 Z2738 101),Z3754⟩,⟨(R u91 Z948 91),Z2050,(R u57 Z2925 57),Z3931⟩,⟨Z1199,Z2342,Z3296,(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1563,Z2632,Z3602⟩,⟨Z782,(R u37 Z1880 37),(R u114 Z2791 114),Z3813⟩,⟨Z1001,Z2135,(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3953 u76 76)⟩,⟨(R u57 Z1253 57),Z2369,Z3324,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4068 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 (R u75 Z1375 75) 91),Z2435,Z3433⟩,⟨⟨Z484,Z4163,Z484,Z484⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2675 114),Z3653⟩,⟨Z864,(R u37 Z1911 37),Z2843,Z3861⟩,⟨(R (R Z1073 u69 69) u86 86),(R (R u107 Z2217 107) u123 123),(R (R Z3179 u58 58) u64 64),Z3977⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,(R Z1499 u125 125),Z2485,Z3488⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u114 Z1755 114),Z2691,Z3696⟩,⟨(R u114 Z906 114),(R u101 (R u71 Z1999 71) 101),Z2906,(R Z3895 u76 76)⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),(R Z3236 u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 Z1516 30),(R u114 Z2586 114),Z3528⟩,⟨Z764,(R Z1844 u44 44),Z2753,Z3760⟩,⟨(R Z966 u67 67),Z2055,(R (R u57 Z2929 57) u58 58),(R Z3939 u76 76)⟩,⟨Z1205,Z2348,Z3304,(R Z4015 u86 86)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4133,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1578 u27 27),(R Z2644 u123 123),Z3613⟩,⟨Z811,(R u101 Z1889 101),Z2807,Z3823⟩,⟨Z1019,(R Z2142 u58 58),Z3097,(R Z3958 u76 76)⟩,⟨(R u121 Z1270 121),Z2373,Z3333,(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 Z1305 30),Z2382,Z3359⟩,⟨⟨(R u71 Z370 71),Z4139,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u91 Z1597 91),Z2653,Z3618⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),Z2815,Z3829⟩,⟨Z1024,(R Z2166 u122 122),(R (R Z3102 u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4075 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1429 91),(R (R Z2456 u44 44) u64 64),Z3441⟩,⟨(R (R Z490 u73 73) u76 76),Z1723,Z2680,Z3661⟩,⟨Z876,(R u101 Z1936 101),Z2859,Z3868⟩,⟨(R u30 Z1094 30),(R u107 Z2255 107),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3983⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4098,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u30 Z1505 30),(R u57 Z2503 57),Z3500⟩,⟨Z685,(R Z1791 u43 43),(R u37 Z2706 37),Z3713⟩,⟨Z921,Z2026,Z2911,Z3907⟩,⟨Z1187,Z2329,(R (R Z3260 u123 123) u125 125),(R (R Z4002 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1525 30),(R (R u114 Z2593 114) u122 122),Z3564⟩,⟨Z771,Z1869,Z2769,Z3769⟩,⟨Z986,(R u57 Z2070 57),(R u57 Z3000 57),(R (R Z3945 u76 76) u96 96)⟩,⟨(R (R Z1230 u86 86) u96 96),Z2359,(R Z3315 u96 96),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4061,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R (R Z1337 u94 94) u122 122),(R Z2404 u43 43),Z3382⟩,⟨⟨Z444,Z4151,Z444,Z444⟩,(R u30 Z1620 30),Z2657,Z3633⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),Z2829,Z3833⟩,⟨(R Z1047 u5 5),(R u107 Z2198 107),(R u57 Z3116 57),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1448 30),Z2464,Z3449⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z1737 u50 50),(R u114 Z2684 114),Z3668⟩,⟨(R Z889 u50 50),Z1958,(R Z2881 u64 64),Z3880⟩,⟨(R u7 Z1146 7),Z2263,Z3229,Z3987⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4103,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u30 Z1509 30),(R u121 (R u114 Z2519 114) 121),Z3510⟩,⟨(R Z703 u94 94),Z1822,Z2722,Z3746⟩,⟨(R Z943 u27 27),Z2033,(R u57 Z2922 57),Z3921⟩,⟨Z1195,Z2336,Z3292,(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4125,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1556,Z2618,Z3589⟩,⟨Z776,(R u37 Z1875 37),Z2781,Z3803⟩,⟨(R Z994 u28 28),(R u121 (R u107 Z2102 107) 121),(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z3949 u76 76)⟩,⟨(R u57 Z1242 57),Z2366,Z3319,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4065 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1368 91),(R u107 Z2414 107),Z3388⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u37 (R u1 Z1672 1) 37),Z2667,Z3645⟩,⟨(R u65 Z853 65),(R u37 Z1908 37),Z2837,Z3858⟩,⟨Z1067,(R u107 (R u75 Z2209 75) 107),(R u57 Z3124 57),Z3973⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R (R Z1495 u94 94) u125 125),Z2482,Z3479⟩,⟨(R Z621 u5 5),(R u114 Z1752 114),(R u114 Z2688 114),Z3689⟩,⟨(R u114 Z899 114),(R u37 (R u7 Z1974 7) 37),Z2886,Z3884⟩,⟨(R u71 Z1165 71),(R u37 Z2285 37),(R Z3233 u64 64),Z3992⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4109,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u30 Z1513 30),(R u121 Z2532 121),Z3519⟩,⟨(R u7 Z725 7),(R Z1839 u44 44),(R u101 Z2742 101),Z3756⟩,⟨(R u91 Z952 91),Z2051,(R u57 Z2926 57),Z3933⟩,⟨Z1200,Z2344,Z3298,(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1568,Z2633,Z3604⟩,⟨Z799,(R u37 Z1882 37),Z2793,Z3816⟩,⟨Z1004,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3955 u76 76)⟩,⟨(R u57 Z1254 57),Z2370,Z3325,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4069 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 (R u75 Z1384 75) 91),Z2437,Z3434⟩,⟨⟨Z485,Z4164,Z485,Z485⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2676 114),Z3654⟩,⟨Z865,(R u37 Z1912 37),Z2847,Z3862⟩,⟨(R u30 Z1081 30),(R u107 Z2250 107),Z3198,Z3978⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,(R u30 Z1501 30),Z2486,Z3489⟩,⟨Z652,(R u114 Z1758 114),Z2692,Z3707⟩,⟨(R u114 Z910 114),(R u101 (R u71 Z2000 71) 101),Z2907,Z3897⟩,⟨(R u71 Z1174 71),(R u101 Z2313 101),Z3246,Z3997⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1517 30),(R (R u114 Z2588 114) u122 122),Z3534⟩,⟨Z765,Z1865,Z2755,Z3761⟩,⟨Z970,Z2056,(R u121 Z2942 121),(R Z3940 u76 76)⟩,⟨Z1206,Z2353,Z3307,(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4135,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1579 u27 27),(R Z2645 u123 123),Z3614⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),Z2808,Z3824⟩,⟨Z1020,(R (R Z2143 u44 44) u58 58),Z3098,(R Z3959 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2374,Z3335,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1312 u28 28) u58 58),Z2385,Z3372⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,(R (R Z1603 u79 79) u96 96),Z2654,Z3619⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),Z2817,Z3830⟩,⟨Z1028,(R Z2167 u122 122),(R Z3103 u123 123),(R Z3965 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4076 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1435,(R (R Z2458 u44 44) u64 64),Z3443⟩,⟨Z557,Z1727,Z2681,Z3663⟩,⟨Z878,(R u101 Z1937 101),Z2862,Z3874⟩,⟨Z1099,(R u107 Z2257 107),(R (R Z3210 u94 94) u122 122),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4099,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u30 Z1506 30),(R u57 Z2506 57),Z3501⟩,⟨Z687,(R u107 Z1799 107),(R u37 Z2710 37),Z3715⟩,⟨Z924,Z2028,(R u57 Z2919 57),(R Z3909 u96 96)⟩,⟨Z1189,Z2330,(R Z3262 u123 123),(R Z4003 u86 86)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4122,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u30 Z1526 30),Z2594,Z3568⟩,⟨Z772,Z1870,(R Z2776 u50 50),Z3784⟩,⟨Z989,(R u57 Z2074 57),(R u57 Z3001 57),(R Z3946 u76 76)⟩,⟨(R (R Z1232 u86 86) u96 96),Z2361,(R Z3316 u96 96),Z4022⟩⟩⟩,⟨⟨⟨⟨Z35,Z4062,Z35,Z35⟩,(R Z1338 u122 122),(R Z2408 u43 43),Z3384⟩,⟨⟨Z452,Z4152,Z452,Z452⟩,(R (R Z1631 u28 28) u64 64),Z2664,Z3635⟩,⟨(R u65 Z845 65),Z1905,Z2832,Z3835⟩,⟨(R Z1049 u5 5),(R u107 (R u75 Z2200 75) 107),(R u57 Z3117 57),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1451 30),Z2467,Z3458⟩,⟨(R (R Z572 u28 28) u44 44),Z1749,(R u114 Z2685 114),Z3670⟩,⟨(R Z890 u50 50),(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64),Z3881⟩,⟨(R u7 Z1148 7),Z2266,Z3230,Z3988⟩⟩,⟨⟨⟨Z284,Z4104,Z284,Z284⟩,(R u30 Z1510 30),(R u121 (R u114 Z2523 114) 121),Z3512⟩,⟨(R Z704 u94 94),Z1825,(R u101 Z2729 101),Z3750⟩,⟨(R u91 Z945 91),Z2034,(R u57 Z2923 57),Z3925⟩,⟨Z1196,Z2340,Z3293,(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4126,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1557,Z2619,Z3598⟩,⟨Z777,(R u37 Z1876 37),(R u114 Z2784 114),Z3806⟩,⟨(R Z995 u28 28),Z2117,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z3950 u76 76)⟩,⟨(R u57 Z1244 57),Z2367,Z3321,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4066 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 (R u75 Z1370 75) 91),(R u107 Z2420 107),Z3390⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,(R u37 (R u1 Z1677 1) 37),(R Z2673 u50 50),Z3651⟩,⟨(R u65 Z856 65),(R u37 Z1909 37),Z2839,Z3859⟩,⟨(R (R Z1070 u69 69) u86 86),(R u107 (R u75 Z2211 75) 107),Z3158,Z3975⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R (R Z1496 u94 94) u125 125),Z2483,Z3483⟩,⟨(R Z624 u5 5),Z1753,(R u114 Z2689 114),Z3690⟩,⟨Z904,(R u101 (R u71 Z1988 71) 101),Z2887,Z3885⟩,⟨(R u71 Z1167 71),Z2299,(R Z3234 u64 64),Z3994⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4110,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1514 30),(R u114 Z2568 114),Z3521⟩,⟨(R Z728 u11 11),(R Z1842 u44 44),(R u101 Z2745 101),Z3758⟩,⟨(R u91 Z958 91),Z2052,(R u57 Z2927 57),Z3935⟩,⟨Z1201,Z2345,Z3301,(R Z4013 u86 86)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4130,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1569,(R Z2641 u123 123),Z3610⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R u37 Z1885 37),(R u114 Z2796 114),Z3820⟩,⟨Z1005,(R (R Z2140 u44 44) u58 58),Z3095,(R Z3956 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2371,Z3327,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4070 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u91 Z1389 91) u123 123),Z2439,Z3436⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R u101 (R u65 Z1703 65) 101),(R u114 Z2677 114),Z3656⟩,⟨Z866,Z1931,Z2850,Z3863⟩,⟨(R u30 Z1087 30),(R u107 Z2251 107),(R (R Z3205 u122 122) u125 125),Z3979⟩⟩,⟨⟨⟨Z180,Z4095,Z180,Z180⟩,(R u30 Z1502 30),Z2487,Z3491⟩,⟨Z674,Z1760,Z2693,Z3708⟩,⟨(R Z911 u86 86),Z2011,Z2908,Z3899⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3247,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1518 30),(R (R u114 Z2589 114) u122 122),Z3545⟩,⟨Z768,Z1866,Z2757,Z3762⟩,⟨Z976,Z2057,(R u121 Z2943 121),(R (R Z3941 u76 76) u86 86)⟩,⟨Z1215,Z2354,(R Z3312 u96 96),Z4018⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4136,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1590 91),(R Z2646 u123 123),Z3615⟩,⟨(R u1 Z819 1),(R u101 Z1891 101),Z2810,Z3825⟩,⟨Z1021,Z2148,(R (R Z3099 u122 122) u123 123),Z3960⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2375,Z3337,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461461 ok2461461)
