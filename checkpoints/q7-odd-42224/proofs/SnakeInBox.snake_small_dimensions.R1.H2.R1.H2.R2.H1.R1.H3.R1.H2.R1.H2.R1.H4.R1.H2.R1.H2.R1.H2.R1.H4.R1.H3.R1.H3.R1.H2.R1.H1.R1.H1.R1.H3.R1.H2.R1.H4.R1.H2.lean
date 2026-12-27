import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14027432133) (lf 12483354682) (lf 9518817198302440767492)) (node (lf 10805829783) (lf 123710025212065) (lf 12885426228) (lf 10805829783)) (node (lf 837765199746654370) (lf 16040943847) (lf 17047388286) (lf 837765199746654370)) (node (lf 12953542813) (lf 3350935) (lf 12953542813) (lf 12953542813))) (node (node (lf 92919001391241) (lf 1008921229322190992) (lf 1245236) (lf 92919001391241)) (node (lf 7084274890716363292816) (lf 1876069) (lf 15033876534) (lf 7084274890716363292816)) (node (lf 106114751783085) (lf 130857723297968) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115691405487) (lf 3457321) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 14027202705) (lf 6241869851) (lf 100066027552796) (lf 14027202705)) (node (lf 15302230184) (lf 1071984270166999206) (lf 13893107776) (lf 15302230184)) (node (lf 3959840803) (lf 16980549845) (lf 3959840803) (lf 3959840803)) (node (lf 12953575601) (lf 3195211) (lf 12953575601) (lf 12953575601))) (node (node (lf 118209782145171) (lf 139103053717709) (lf 15033761832) (lf 118209782145171)) (node (lf 1384489) (lf 68726792429613) (lf 17047249022) (lf 1384489)) (node (lf 1396149973036613654) (lf 16980599005) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 963883583311200390) (lf 3359091) (lf 963883583311200390) (lf 963883583311200390)))) (node (node (node (lf 106663500726406) (lf 15906480325) (lf 1736839) (lf 106663500726406)) (node (lf 14966841503) (lf 1013431976714698912) (lf 1736756) (lf 14966841503)) (node (lf 7449485359) (lf 16040911023) (lf 16913186940) (lf 7449485359)) (node (lf 16980123821) (lf 3514795) (lf 16980123821) (lf 16980123821))) (node (node (lf 9961593105864873607174) (lf 14698586323) (lf 1597592) (lf 9961593105864873607174)) (node (lf 1466531) (lf 195720318328900) (lf 105565599039546) (lf 1466531)) (node (lf 12953460911) (lf 1007715) (lf 12953460911) (lf 12953460911)) (node (lf 106115691372703) (lf 3391797) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1237139) (lf 14967070931) (lf 14228357148) (lf 1237139)) (node (lf 56628540153895) (lf 128108608659625) (lf 125357211287616) (lf 56628540153895)) (node (lf 12550824099) (lf 17114833147) (lf 12550824099) (lf 12550824099)) (node (lf 680003) (lf 3195219) (lf 680003) (lf 680003))) (node (node (lf 32437673631771) (lf 9298154428528259072156) (lf 11543150636) (lf 32437673631771)) (node (lf 11879653543) (lf 15906726061) (lf 1835087) (lf 11879653543)) (node (lf 855785096552530086) (lf 8523735103) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 581641) (lf 3416479) (lf 581641) (lf 581641)))) (node (node (node (lf 1122439) (lf 909391) (lf 15301927012) (lf 1122439)) (node (lf 123705863954585) (lf 6913040483) (lf 16912449588) (lf 123705863954585)) (node (lf 12819226791) (lf 140203773452463) (lf 16913268860) (lf 12819226791)) (node (lf 138550948757660) (lf 3260687) (lf 138550948757660) (lf 138550948757660))) (node (node (lf 1302663) (lf 14698569875) (lf 1753240) (lf 1302663)) (node (lf 12013887651) (lf 1612349146651181126) (lf 14228602938) (lf 12013887651)) (node (lf 11879686289) (lf 2056437) (lf 11879686289) (lf 11879686289)) (node (lf 140200551866551) (lf 3522869) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 14228357266) (lf 68725718491165) (lf 139648446742556) (lf 14228357266)) (node (lf 127005338443943) (lf 7315742763) (lf 1736899) (lf 127005338443943)) (node (lf 20669964338) (lf 17114816747) (lf 20669964338) (lf 20669964338)) (node (lf 1728707) (lf 3457381) (lf 1728707) (lf 1728707))) (node (node (lf 837756402579759250) (lf 140202833862871) (lf 13892943916) (lf 837756402579759250)) (node (lf 32438747504683) (lf 15906676909) (lf 16913129596) (lf 32438747504683)) (node (lf 106115288719529) (lf 140204511576254) (lf 106115288719529) (lf 106115288719529)) (node (lf 12175328519692063703106) (lf 3342721) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 1122313) (lf 1958095) (lf 17046757502) (lf 1122313)) (node (lf 106113677861009) (lf 15369789603) (lf 12214460470) (lf 106113677861009)) (node (lf 26941189365801) (lf 16040927441) (lf 138553901154406) (lf 26941189365801)) (node (lf 34638576148527) (lf 3277083) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 3288473609) (lf 122060220809414) (lf 16912679036) (lf 3288473609)) (node (lf 15369347241) (lf 131407277777095) (lf 138550948364346) (lf 15369347241)) (node (lf 12953460881) (lf 2056371) (lf 12953460881) (lf 12953460881)) (node (lf 140200551833759) (lf 3522871) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 118207768879251) (lf 123709890928845) (lf 11274936360) (lf 118207768879251)) (node (lf 127005875364007) (lf 16846266603) (lf 15302418532) (lf 127005875364007)) (node (lf 1499191) (lf 16846119099) (lf 1499191) (lf 1499191)) (node (lf 125908377247941) (lf 3539303) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1319069) (lf 140202699579551) (lf 138550008840236) (lf 1319069)) (node (lf 129204361732267) (lf 139104127590605) (lf 1835220) (lf 129204361732267)) (node (lf 11585104751532957909034) (lf 1024065) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925315) (lf 11543830572) (lf 1925315) (lf 1925315))))) (node (node (node (node (lf 1335443) (lf 14832771277) (lf 12886007872) (lf 1335443)) (node (lf 12819112095) (lf 123710025113761) (lf 1597492) (lf 12819112095)) (node (lf 1417261) (lf 17114718443) (lf 1835222) (lf 1417261)) (node (lf 16980123835) (lf 3416479) (lf 16980123835) (lf 16980123835))) (node (node (lf 92368641532038) (lf 1728595) (lf 12215058486) (lf 92368641532038)) (node (lf 2886000675) (lf 1603340847750594628) (lf 125356540198966) (lf 2886000675)) (node (lf 11879702701) (lf 130857723101360) (lf 11879702701) (lf 11879702701)) (node (lf 106115691405471) (lf 3309867) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 7674638256168252833928) (lf 6107586587) (lf 105563585773596) (lf 7674638256168252833928)) (node (lf 1368103) (lf 1044962122311188646) (lf 14228652096) (lf 1368103)) (node (lf 12550856883) (lf 16443547861) (lf 12550856883) (lf 12550856883)) (node (lf 12953575585) (lf 3244363) (lf 12953575585) (lf 12953575585))) (node (node (lf 10805780631) (lf 139103053717661) (lf 125355600674856) (lf 10805780631)) (node (lf 162730942472230) (lf 59930162339885) (lf 1736783) (lf 162730942472230)) (node (lf 105015777091763) (lf 16980484317) (lf 105015777091763) (lf 105015777091763)) (node (lf 1035941177349128326) (lf 3391859) (lf 1035941177349128326) (lf 1035941177349128326)))) (node (node (node (lf 4630585349) (lf 15906611405) (lf 1753223) (lf 4630585349)) (node (lf 1297071879269629968) (lf 123709957996704) (lf 1753140) (lf 1297071879269629968)) (node (lf 12819243183) (lf 17114718383) (lf 17047404670) (lf 12819243183)) (node (lf 16980123805) (lf 3547567) (lf 16980123805) (lf 16980123805))) (node (node (lf 1187975) (lf 14295916691) (lf 1245263) (lf 1187975)) (node (lf 1859747) (lf 15638241477) (lf 13087752250) (lf 1859747)) (node (lf 11879686313) (lf 1007667) (lf 11879686313) (lf 11879686313)) (node (lf 140200686117047) (lf 3424565) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 14295441555) (lf 16846151899) (lf 14362574876) (lf 14295441555)) (node (lf 56628540203047) (lf 15638257833) (lf 126456722931776) (lf 56628540203047)) (node (lf 12550824083) (lf 16980599019) (lf 12550824083) (lf 12550824083)) (node (lf 811075) (lf 3318163) (lf 811075) (lf 811075))) (node (node (lf 32437539397651) (lf 123710025195735) (lf 105564659515436) (lf 32437539397651)) (node (lf 11342766217) (lf 139104127639781) (lf 1835215) (lf 11342766217)) (node (lf 855785096552530070) (lf 140203773386943) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 565257) (lf 3441021) (lf 565257) (lf 565257)))) (node (node (node (lf 1237127) (lf 1712335) (lf 15436144742) (lf 1237127)) (node (lf 123708011454623) (lf 7181475939) (lf 17046683700) (lf 123708011454623)) (node (lf 16040583343) (lf 9372022478413690945710) (lf 17047486590) (lf 16040583343)) (node (lf 138551351410844) (lf 3293455) (lf 138551351410844) (lf 138551351410844))) (node (node (lf 1433735) (lf 14832804051) (lf 1835160) (lf 1433735)) (node (lf 11611218083) (lf 1612349146651181094) (lf 14362820666) (lf 11611218083)) (node (lf 106114751733905) (lf 2007267) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551866543) (lf 3359031) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 14228357272) (lf 123709890978005) (lf 11274715176) (lf 14228357272)) (node (lf 127005875314855) (lf 7449960547) (lf 1753283) (lf 127005875314855)) (node (lf 20669964338) (lf 17114816731) (lf 20669964338) (lf 20669964338)) (node (lf 1613893) (lf 3359079) (lf 1613893) (lf 1613893))) (node (node (lf 1286173) (lf 123710025162911) (lf 14228488236) (lf 1286173)) (node (lf 32438613270563) (lf 16980484301) (lf 17046683727) (lf 32438613270563)) (node (lf 106115288719513) (lf 140203706269886) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794253) (lf 1245319) (lf 1794253) (lf 1794253)))) (node (node (node (lf 1140924421) (lf 15101206733) (lf 10470227996) (lf 1140924421)) (node (lf 123705863905425) (lf 15772475619) (lf 13893025846) (lf 123705863905425)) (node (lf 35737416605737) (lf 15906709713) (lf 139653412798566) (lf 35737416605737)) (node (lf 34638576148511) (lf 3326235) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 14026940553) (lf 122060220809366) (lf 17046896766) (lf 14026940553)) (node (lf 11544101026) (lf 131407277777063) (lf 139650460008506) (lf 11544101026)) (node (lf 3691421747) (lf 1728691) (lf 3691421747) (lf 3691421747)) (node (lf 7084410014100092207262) (lf 3359035) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 100615985504407) (lf 139103322218709) (lf 13892911144) (lf 100615985504407)) (node (lf 6715398561535624495238) (lf 9224444023324234498218) (lf 15436636262) (lf 6715398561535624495238)) (node (lf 1396149973036711974) (lf 2072701) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 116561924366530) (lf 3285391) (lf 116561924366530) (lf 116561924366530))) (node (node (lf 1810589) (lf 8265145767599913156766) (lf 139649520484396) (lf 1810589)) (node (lf 129204227498147) (lf 9298226494919463764140) (lf 15302557796) (lf 129204227498147)) (node (lf 11585104751532957909018) (lf 211114689265728) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1053962173398220994) (lf 1105972) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 1597587) (lf 15906513101) (lf 1597575) (lf 1597587)) (node (lf 14966595743) (lf 123709958095056) (lf 647220) (lf 14966595743)) (node (lf 1450157) (lf 16040943791) (lf 15302574180) (lf 1450157)) (node (lf 16980074669) (lf 3449251) (lf 16980074669) (lf 16980074669))) (node (node (lf 24740957888517) (lf 1522266157645053970) (lf 12483493946) (lf 24740957888517)) (node (lf 1368227) (lf 195720318328930) (lf 138550679928886) (lf 1368227)) (node (lf 106114751783081) (lf 130857454665904) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200686117051) (lf 3309873) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1812127763) (lf 14967087323) (lf 13087506460) (lf 1812127763)) (node (lf 30239321546787) (lf 1071983720075411622) (lf 14362869824) (lf 30239321546787)) (node (lf 12282388643) (lf 8389615675) (lf 12282388643) (lf 12282388643)) (node (lf 869299194036617376) (lf 3293515) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 10268893321) (lf 139103053652125) (lf 138549740404776) (lf 10268893321)) (node (lf 162730472685576) (lf 15906726117) (lf 1736911) (lf 162730472685576)) (node (lf 105015642841239) (lf 1139548161054703836) (lf 105015642841239) (lf 105015642841239)) (node (lf 581701) (lf 3252619) (lf 581701) (lf 581701)))) (node (node (node (lf 188423) (lf 14832738445) (lf 1835015) (lf 188423)) (node (lf 123705863954589) (lf 123709823778976) (lf 1835060) (lf 123705863954589)) (node (lf 11745452199) (lf 140203773485287) (lf 15302656100) (lf 11745452199)) (node (lf 16979959965) (lf 3383707) (lf 16979959965) (lf 16979959965))) (node (node (lf 1302673) (lf 14698602707) (lf 1695896) (lf 1302673)) (node (lf 11476983971) (lf 9003074085041039229124) (lf 12482895930) (lf 11476983971)) (node (lf 106114751766673) (lf 811059) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200686117039) (lf 3473717) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 14295474329) (lf 9224371956933029675162) (lf 15033663516) (lf 14295474329)) (node (lf 127004935774371) (lf 15638241449) (lf 138551351017536) (lf 127004935774371)) (node (lf 837769598262853778) (lf 16980599003) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1614019) (lf 3514795) (lf 1614019) (lf 1614019))) (node (node (lf 50031738724379) (lf 140202833862875) (lf 13087637548) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 16980484325) (lf 15301640271) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 140204511707358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1477224662940811272) (lf 3473789) (lf 1477224662940811272) (lf 1477224662940811272)))) (node (node (node (lf 1368199) (lf 1695943) (lf 16912449543) (lf 1368199)) (node (lf 123705863938201) (lf 15504023779) (lf 102266795671606) (lf 123705863938201)) (node (lf 8781505959783715651750) (lf 16040960233) (lf 138553766936676) (lf 8781505959783715651750)) (node (lf 1564735) (lf 3326223) (lf 1564735) (lf 1564735))) (node (node (lf 927837191354318982) (lf 14832804037) (lf 15302066276) (lf 927837191354318982)) (node (lf 15369314467) (lf 1612345298024710182) (lf 15033909306) (lf 15369314467)) (node (lf 12953460905) (lf 2056419) (lf 12953460905) (lf 12953460905)) (node (lf 140200551866527) (lf 3408183) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1237015) (lf 139103322218715) (lf 105564391079976) (lf 1237015)) (node (lf 127005338427555) (lf 8255299691) (lf 1835075) (lf 127005338427555)) (node (lf 20669964338) (lf 17114816699) (lf 20669964338) (lf 20669964338)) (node (lf 6778626117) (lf 3408231) (lf 6778626117) (lf 6778626117))) (node (node (lf 1279072873855819802) (lf 140202833862815) (lf 14362705964) (lf 1279072873855819802)) (node (lf 58827831877675) (lf 16980484269) (lf 17047347326) (lf 58827831877675)) (node (lf 101717107875993) (lf 1040509) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925325) (lf 10470088732) (lf 1925325) (lf 1925325)))) (node (node (node (lf 2751537157) (lf 14027432081) (lf 11275534376) (lf 2751537157)) (node (lf 123708011454617) (lf 15504007331) (lf 14228570166) (lf 123708011454617)) (node (lf 26941055115281) (lf 15638077617) (lf 139654889193596) (lf 26941055115281)) (node (lf 69823216705591) (lf 3490077) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 11879587985) (lf 118211594469526) (lf 92369446043676) (lf 11879587985)) (node (lf 15302197410) (lf 128108608413863) (lf 13087801408) (lf 15302197410)) (node (lf 3959857203) (lf 1126034062429536434) (lf 3959857203) (lf 3959857203)) (node (lf 9371806279240076607646) (lf 3350935) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 118208171548823) (lf 123709890928797) (lf 14228455464) (lf 118208171548823)) (node (lf 8486285992611741450374) (lf 1941613) (lf 16912449603) (lf 8486285992611741450374)) (node (lf 1396149973036711958) (lf 1711436586065690716) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 125358017388738) (lf 3309935) (lf 125358017388738) (lf 125358017388738))) (node (node (lf 2080595991) (lf 9371950412022486253726) (lf 12214255668) (lf 2080595991)) (node (lf 129205167038635) (lf 1957999) (lf 15436775526) (lf 129205167038635)) (node (lf 12819325099) (lf 3195139) (lf 12819325099) (lf 12819325099)) (node (lf 1679437) (lf 12214255623) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1597603) (lf 14832738501) (lf 1695879) (lf 1597603)) (node (lf 12819095703) (lf 123709958095008) (lf 1695796) (lf 12819095703)) (node (lf 1941677) (lf 17114718439) (lf 15436791910) (lf 1941677)) (node (lf 12953428125) (lf 3482023) (lf 12953428125) (lf 12953428125))) (node (node (lf 112161730035853) (lf 14430150867) (lf 12886147136) (lf 112161730035853)) (node (lf 1400995) (lf 195719848542276) (lf 139650191573046) (lf 1400995)) (node (lf 11879702697) (lf 129757943038128) (lf 11879702697) (lf 11879702697)) (node (lf 106115691372719) (lf 3375413) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 5570224147) (lf 16846135515) (lf 13892812828) (lf 5570224147)) (node (lf 30239724216359) (lf 15638257893) (lf 15033958464) (lf 30239724216359)) (node (lf 12282388627) (lf 8523833403) (lf 12282388627) (lf 12282388627)) (node (lf 565315) (lf 3342667) (lf 565315) (lf 565315))) (node (node (lf 828750302635278472) (lf 9298167940976811278492) (lf 139649252048936) (lf 828750302635278472)) (node (lf 162730942472200) (lf 16980484331) (lf 1753167) (lf 162730942472200)) (node (lf 105015642742935) (lf 2089087) (lf 105015642742935) (lf 105015642742935)) (node (lf 4765294601) (lf 3219847) (lf 4765294601) (lf 4765294601)))) (node (node (node (lf 319495) (lf 647239) (lf 1835143) (lf 319495)) (node (lf 106113677910169) (lf 1859683) (lf 15301640244) (lf 106113677910169)) (node (lf 12819226795) (lf 140203773485231) (lf 15436873830) (lf 12819226795)) (node (lf 105565599924380) (lf 3211535) (lf 105565599924380) (lf 105565599924380))) (node (node (lf 1433745) (lf 14430134419) (lf 1736856) (lf 1433745)) (node (lf 12013854883) (lf 1892455) (lf 13893058618) (lf 12013854883)) (node (lf 12953460909) (lf 1666398938913718322) (lf 12953460909) (lf 12953460909)) (node (lf 140200686117023) (lf 3506485) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 10470228114) (lf 1810525) (lf 138548935098396) (lf 10470228114)) (node (lf 100617059377319) (lf 128108541542568) (lf 139650862661696) (lf 100617059377319)) (node (lf 20669964338) (lf 16980598971) (lf 20669964338) (lf 20669964338)) (node (lf 1630403) (lf 3391845) (lf 1630403) (lf 1630403))) (node (node (lf 10404368998033204142098) (lf 123710025195679) (lf 11543371820) (lf 10404368998033204142098)) (node (lf 1400875) (lf 15906676941) (lf 16912449615) (lf 1400875)) (node (lf 855785096552431766) (lf 140204511707326) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 876635) (lf 3383707) (lf 876635) (lf 876635)))) (node (node (node (lf 1630343) (lf 1827023) (lf 16912539772) (lf 1630343)) (node (lf 123705863938193) (lf 15772459235) (lf 13087719478) (lf 123705863938193)) (node (lf 1450033) (lf 16040960209) (lf 139653278580836) (lf 1450033)) (node (lf 35738356244535) (lf 3211543) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1187857) (lf 1098999269653364932) (lf 15436284006) (lf 1187857)) (node (lf 15369347235) (lf 1612349146650951718) (lf 126456320278586) (lf 15369347235)) (node (lf 11879653521) (lf 2056403) (lf 11879653521) (lf 11879653521)) (node (lf 140200551833775) (lf 3473719) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1252017190627065862) (lf 139103053766869) (lf 13087604776) (lf 1252017190627065862)) (node (lf 127005875298467) (lf 16040960235) (lf 1835203) (lf 127005875298467)) (node (lf 2523189) (lf 16846250171) (lf 2523189) (lf 2523189)) (node (lf 6778560517) (lf 3457383) (lf 6778560517) (lf 6778560517))) (node (node (lf 1279072873855819788) (lf 140202699612375) (lf 15033794604) (lf 1279072873855819788)) (node (lf 10994736874783114616866) (lf 15906480301) (lf 1753300) (lf 10994736874783114616866)) (node (lf 106115288604825) (lf 1040449) (lf 106115288604825) (lf 106115288604825)) (node (lf 1794243) (lf 11275395112) (lf 1794243) (lf 1794243)))) (node (node (node (lf 2751602697) (lf 15101206673) (lf 11543969836) (lf 2751602697)) (node (lf 123708011454609) (lf 15772442787) (lf 14362787894) (lf 123708011454609)) (node (lf 11215908654132681342992) (lf 130857723298000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 106115691405495) (lf 3277089) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 14027071633) (lf 122060220711062) (lf 10469408796) (lf 14027071633)) (node (lf 15302230178) (lf 1071984270166999238) (lf 12885549120) (lf 15302230178)) (node (lf 3959873587) (lf 16980549861) (lf 3959873587) (lf 3959873587)) (node (lf 1581121) (lf 3490121) (lf 1581121) (lf 1581121))) (node (node (lf 118209782161559) (lf 139103322218701) (lf 14362673192) (lf 118209782161559)) (node (lf 8486322024707295297670) (lf 68726792478821) (lf 16913031292) (lf 8486322024707295297670)) (node (lf 1396146124410372118) (lf 16980599021) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279))) (node (node (lf 4228112407) (lf 123710025212113) (lf 12482723892) (lf 4228112407)) (node (lf 129205167055019) (lf 13503584176538449985582) (lf 16913170556) (lf 129205167055019)) (node (lf 12953542829) (lf 3227907) (lf 12953542829) (lf 12953542829)) (node (lf 7315529805) (lf 12214919222) (lf 7315529805) (lf 7315529805))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc3c1b7439b829e0eb42ba8522854b0b8415242d182f601140bc817b05a201bc1cd83a085a70b4c1e9444f89d2113a151c2930545066609f819888b70c0c1a8836c88af0a7406b82c0874b04fc2aa411f874a047a227c40d09aa0f0221fc07d02f510f62788007000a0fca1ebc4e507ad072e19f82ed06c907260e481cb07a510a622d8007000a0ef220cc18b0879105e0c3844e880f130420343df890e0f7a1f3c49b000e00141f34411814a036a207c0ab067910260c5843e87bf001c00283de880f001c00283e2842b00140038214880b001c002853e87af001c1eb43ff861a0a6c16d438d82760e341fc43fb8a420ed21fcc13b02b90fde09d815a87af00141eb4009881e00221f9c41708510fa61f983e887cf0ffc1f343e388060f8a1efc3fb07bd0f5e20484d0879b102c1eb43cb88260f321e4c41107950f1620c83c8877b0fdc1e2421587f20ef20fdc40703f5073e00b81ce83c308540f041e3842a078a0fdc40503f5001e00381fa800b00140fd400989ae0022214c4df00110fa6214800887cf125c00443e3897a00221efc48300110f5e2698008879b136c00443cb89b200221e4c4e100110f1622b8008877b11b400441f783ee00220e7c1cf001107460e88008839b0734004439b877a0e6a0f8c3cb03e100a61e58028844b0f9c112432f87d20cba1dfc3cd077d0e4e1ef83d6865f0f8c1974225879208920f8c3c503e100a61c98028865705d4195439582ee0e52297c13f0ad908960e4822485ff084417f4057801a015a0edc2cb0a5d008e0e681da8023004401142218426088206ec01501b9036e00a80da81bf005406f41dd839a077213ec21704f909ee10b827a83c3073c0f0431384320c4a0f1c1cf03c50ace14882b28b2306ac0e2458f84e20a1a1c8c3910051163602a823c87df05ec1d383bb87de0eea2c5c33505810f4e1f783d28b1304c409180348b0f091c12283708b0b0c2c191458380be08fa2c0c20304160c8a057c0af067915fe18383208afb0c341b743db842e084c145415182a214cc09d849487230f6c1c84579827615522b4c2f7064509a603982688ac30c0c17483228a5b0654296412d8192054c09680e28a9704b40a9454580b208ea195c16b02d2016c2b0420d8656083401341a78352069c01a41b985c20552099c181088104960998124836f06dc0dc803486570084021415586520cac0aa451f826a0712255c3550956147a297c33301a20c2416043d185e60d921e3c1710a950e861e381f086bb04ec0af432b86560cb41ae83d1054904b62a283a0824304b4090803487db0ac417e832287a30fb41e842b986920ae421d438f871e00a21c3c54705490ae61a484f506961384280852f0ad20ae426783870a25150e14882b0870f02742bc42b9869206fc1c382b90a2d0e1e1a484e10a0210641a7804d0096150c0c742b98692124c0df84f506961384280852f0ad20d3c25d8419069a0cdc1988533075a0e1c1e8835f0a26086c2bc8285046e01e403183e10122074c0c7812304fa15441938323047a0ae428d457b809a14022bcc33706620a342bbc201046d15d61c383a08ae7017c11e43eb84360a321d5c05f02d50e1610083268333031c0cc815a86530eac1d68385070e0fac1e8835d06520a921f0c09107c115c602f816c8aab03240ad45298192038a291c0c901c9114604c813302ee0712225c27106d9112618182e7063d111e02d8034888b09b41b64127824e00d2221c2e5052e0ab220dc3490aa90fd61fa845106ee0dd4221844d089e14a422384450892112c20d834104b6089c135809d046e148c1468201069607ea294c44904b615c414343f587ea112a292c139025200d2291c34104b60d94173852287eb0fd4226452385e607ea1fac271088e11141fa852508860de4227834906da0dc418583030a520a1c14280830a451496223844507ea15cc28f836d06e20c2c0d78525006915ce10d828b0ae3027420d456f868e05e22b6c19d02b90e7608880ec87130e241ce41b586920dc20d9c1b3036a00d22b5c2ed099115360d0854c8ad30d2c1a681fa8acf06b40d780348acb02940764563833e05aa2b0c0cf0069157e153855d87a20e1c1d681568ab70a541564559849e0d92103c209040e0d921c1c13b0705155e1a483648aa70bb42a94555860e0dba2a9c349067e0d9205fc003017d0fb61ef83ec8aa30a4415345478a8e0f422a7c1530a6a0a9a2a6c1a30069152e06781a702dd152609e83828a8f05542a2c387075904960928034879f0fa41e74543816e0022268c4d10011150620484e5006914fe2558401001114f609a83208a770d241b643c1805207c41c783e707810ee6113823c87170e2c1dc42c9852a0b24160453982a20ec61c583b08a6f089c11c43e1813600d21e9c3e1065d0e5609a808f03890e06014838107290ece049809f00690e361d9838d074e053a1bec21f051108c6118833c80ef0fbc1e9407587de0eca012c07700ea0094035806900030004014837d07ce0e3a29ac3ad07530f7c1e8438387060ea40a74533827a053a298c13b02a114be12b826103f514b602a815c8a5706ac0d8818e8a53095412f81fa87cb00b401781ba87870a44152437f800207c41bf83e50785149e12d83648a4b087c04f828a8a47087c01a452187d20ea228fc35106a607ea0fcc1f90011) (ReplayFast.packedGroup 6 0x146a05ec25504da02f4185831704320a220b8c4db09f902661f08098802b05c409a859108a2023c19c8014858709c40c684a8847b04f41a383d280b308bc02c823c856b080c11042a786a20c3a0fdc1fb000e00140e681d1046d079e1b7810f821e0b6a0c6c27108b502fe29883ad075215d414882b50a46079c153404f817e013a082c353088902f6136853a815705f4087810081530e8405582c30992030405e84bb020a041c05484810806131c0c68375099a096c26d833706960d3426f84070522087410d84cb04320c2419142c387420b0c1ba84c7099a0f0e12d859c8587109c025804d07c60a6405b80a703260ae426782a10ad60e6c2a285a9080d0636027818d089d02ae24083dd016a02cc264846b0156131c0ab83ad0752103c16584ca815712041ee80b5015602cc05283a10aba131c213804d0326063c1a7825b09920d9416e83c30996081c11382c287bb0f8c025842687430d04266833106ea131c26784c5074211b40f140a9899e125c02784c7098a02a4113827107ba08ec031821c892f0134213444b859612c2207c5510786074c16e82e1099a0d0412d84db066e08da0cbc19707490f762c4840e85ff0d4424b4169814a05a2068c21107ba0bfa040c271044e08ec26083a108b612a42c782850102078c10f80d1089516be17783268b3307642cc45ad80aa0e322d5c227040d16a618182da8b4f0b9c1ff459785e6165a24ac13b027a12522d2c2e70abd168e04181ba8b430d441ef459f896a065c250426585e609942ab414186920d5425c40f3828203cc2b7459d839615b619b834b069a15b20a5c14b039d166e0ec855f0b330bbc156456d83b208da00fc4790166012c1f9401d803a007a103c341040d00560ba8014896f05cc2b6448784b6121a255c2f5096d043617684aa81b7043406d459784be0d922cac2dd0785018611780610475007e00f80008acf077424d404180820c8211fc05d047d08c60a582308a9315241da42b381920aca1cbc0c902b5015e1cb8056890f095c2b34161801a003c0b0444f86ea1332128c251089d0cee19d84870ae511c6263843f86ee144a011c02308e10b4621f82d0813302641b84417882e11e22c9c48708090fa600383e88b17086c142458986a20d4c003457d86f210e213cc3510af9026613c8034811f026404780348adb017c0a144d38596134a13bc35304ee0db2020c04104410346068803487d300141f443c9800a001c1e4432b863e01041904015802a06dc195456986f21462225c3070596112a254c2530951112e2c5844a83af075c252456784c2157a254c259095200140e785368ac7001400383cc8abf001400380088a9b001c05d41d983b207ec002800703990f2e0028007079515161a1826105f2155a024c049009d14961bc846489eb0de428844f18a220de426344eb828a051c00444e586f21472260c013002e08f2258c3070581070e02a83b8824b070c09244a983861392216c1c3096103660e180d8824f070c093400583860012090c1c30241001e0e18006834f070c0d341b7838606da0d9c1c303650f860e185668657070c19543db83861622125c1c30a4908660e183e0842f070c2a64035838600d2103c237040e0772109c24b067903f614d835701f9036e05680da8387084c0e184a909e1056e09f815a84271304275842d013a0f6a0e1c213042e08641bc8375098213d4275837303860a2a254c377095213d229fc5310a7e0eb229ac5350a65056e0ce815a86730ce426b4205864a0814190453f87520f0a1eec02907b914e6117854489570bbc172843c82d705cc0b542b5852204ec06484ab056912de17b82e9087903f607e82e906020b6a1cdc2b90682095c1b241d582760e6a0e3c1c703a90006007800088e30bb425b43ff86a20ffa10ac4710429078e00b81e28a4f091413e438387060ed2272c25304b2001a234c4f5000e00141e244418882124220cc41908c90b0e16181e1802e0782220c18908d1075e0c58440819b0a7406682c083ab07540eb837e84f70d540d8836e82db0dbc1b6808904f50056009801502d9135e0d684d689b3051406b816c8023004403344bb800602f21f5c2270682096c1f544b3827a0d141f7814e896307ec002800703a2073c26c83cc89530d2410c821706d9109602d816e880b017c1dc437d884a12c425d84a906fa12d425c809d080a12ca270c311035a0dba25dc073096212ec25a44df846e074c2af44bb837e063c1bc8377097212ec1a482f509b70d0429344d984e208e225bc2c7052a12be19f82ac88db0c1c225440186020a6c16043b3860e0db4044836e86fb0dd425d8379095212d425784010962136425b830709be06b42b383b309b60df4236836c89bf0c1c1b984db84e212ca26cc401096a0dd425d84b1055e12cc13881e30a6d135e185836e89a704ac1904001818e031400044d183a608da255c53907b111b612c84aa880b089c1a084af04b60a1c146823704d608042028365040e11b40ee44bd80460ab224dc227046d125e14d833c890f051c0a281ce8907021413e412d827604b2202c34b080905a60a2816883f302dc0fc446d895e0bac17c8404826f0ae40e54127826e049a0a1c1430ac5111e298849087d7077411b421d84b20faa06cc173034e05a40b580d9088d04c6098821d0ad10e861388536861f)) (q (ReplayFast.packedGroup 6 0x940ca8119008a143208cc477004a065409581190066006c27c83430a060dd4289829504f209dc2cd41198a620e9c03a813b023105462008502825714c41d3807502760114286801702330324015850309f2032e0e1815e808b006c29883750a260eb41d482e101e20aa40dc808b03a6093c1988337046e13e2012c47702760e0c0ae83f7004a032c02240f5854e0c2c102855e81e7135c01a40f185c214fa065c0550a0600ac1dc84f8808b030c00d804501630dd428940458276006c05883ff0a1a0a3c1708386804b0e0c1fb80c30276006c23b84610a6215541d683a906ea144c14a80b10a1a0b841948045049e0dbc27c8331066e0092058c01700660f8a045c29506dd011600d835b09ea131c1ba8513034a06bc12583e102b2065402283b50a420542022c037096a006c1ba85130276056423b815d07ee022c022807d0965011600d84b5068a01140a8824107dd022e061801b06b6031c065846107fe0b1414a82c903c601be186820505f5011600d84b5068a13a42068391073205441d383bb02f205ec07a804504a201ba020c05b0021006e00d848c80770a541b6401b8a2213e401d801b098e08a412b834d06820d940e5818305ba143425a8533075a0ea4012c4d10551006e219812b08ee00ec263851109f20d0420684d509d2006c20583a7075e0eec1c484eb008206540d5819f034e144c25a8037068e04f40bd817901e6062c07880f5089a01a4036839107820e7c0fe808b0abe1694012834b0ab101060b983ab0a05006e250813b029e144427c803b0082118400d82f30b49006e1d380750a2213e401d84c70232060c25a8199025611dc1d68575077604ec20684d509d202c40ad852f033a0d1c062856f02f603bc07a804500fa058c2af81fd03161134036837f0782006c08e80e682c70d2c0f182c705b502c61a085130572155c19c8295090e05b40f18307013202c40804119827604ac23b803b098e144420684e90192152c071811d0232053c1d380750aaa057c03f838107e2103c1bd4041898e01040e981630abe076410482010a1a04d41938183058a12d429a855082c7010411a834b03ea0d040c24041898e058c0be8041094207940ca82210056140c113858d071908860dd848683cb121c0f281bb858a06ea0f2c48702c60104250813b0442012c2988009074e01dc22882b5016a1434148854f03ca04d41f6422185ba0bac29f850c837704d417382c70641010611984870682012c004829f008105f60b1834102fa06162d2836482fb058c1a083d082cb023c033416386820cdc1a58487046d04ae01d84c703121442020c145067900ee27c851100820d0401d82dd05da0b9c17985a50a1a121c02cc229046e137c0e9832d0a8e0aa201dc461037e0d0402c803b06ee144c1888557090e098c0c7817d07b900ee2308059037e0d040c283770a260d2414a8311061e155c1cd816d07b6121c130822706460bfc110803b07ca00fc219816302ca019a02cc3770682144c1a485570736121c181805902da00ac202843280b301640c284b50a92100a02cc1bf068211dc08d83770a26155c02c8487031e0c0c13d812d0941010627c851103760104226843f00b3098c1a085570aa609942d2850d04520a4426f4041825606fc039818f037e0d04219847106ce0104286829100b2121c2ab82f30b4a08a426f4059837e11c41a782e7060600ac1b7817d05b60a7c28180590011010628982ed059a154c2a2848708920c0c020412b830a04ac17a81bf068210fc1b383490aae0e6c24382610ac20c0c015822102da10cc1b7840507c906ee28884f906560d040dd8557087d06ee19581bf090e0d2c0dd843e86570bcc2d2843f052a09dc28141bb852a0b141b7836d06420cac04481b3021606dc0dd401583560052209c05900a1102e299840a881f056c205c1830969100e250859f0af1100601583b88133089c19e40138026026200ac0130029023e009808e824b004c09241f9802607e206cc01301b1049e00981268243004c09041cd802607320fbc01303ed074600981d0834f004c0d341b7802606da0d9c01303650f8600983e087b7004c1ed424b8026092a10bc013042d00d60098034820b0c2c0d68372817b041405e43ff889602f217fc2ff01790f8e25880bc87bb169c05e40cd819a02f2011c02301790f2e26c80bc85930b2405e43b389a602f213cc27901790e862ad80bc81fb03f405e433989c202f2189c40101790c4620d80bc861f0ecc05e40d981b202f2186c57f01790c2622b80bc860f0ffc05e41db83b602f206ac0d501790af615e80bc81af035c05e4301861202f215dc2bb01790b3e18880bc85970c3405e42c7860202f214ec29d0179034e06980bc858b0b2c05e42af855e0b3a06ec2af01b9037e15780de85830b1405e42bf858202f214dc2bf01790a5618380bc83c70a6c05e4033852a02f2018c2af062500ae15781e2802f0b1c05e4013806600c401580170026102c1dc854085870b9418f4105860e04120b8c135059a0c9a05ec50702e2143c21b80bd0996027427e82c3086e143c05e84cb013a0d0412d828d093608041f541718a0e13f421b850f017a132c04e8171058714641ba851b0586163a0b8c3430786143a05ec569017a143c1bb82b902e108661bb82b8817b10dc287841305ce0bcc1e580bd06ee) (q (ReplayFast.packedGroup 6 0x56074817504e2049404e801504df09bc131827d048a059e0d381658256058a074c0e902ea033c047816702ea033c0b2427183521092106c175041909be04e826301aa069a106c3c702c9059e0b381c482df058c03d820c81d705d40758021034e05ba0f5c22703d5024604d8091006908ae11581d08327040c0c941b3817e0db401f81b302d9028603c80a0836f0db41b881b3836e06cc08985a284db01d42bc4083810600d2135c4090901099e23f81830901099623f81830921098e04e81c484bf0bc41d9425d80b2124a12dc059099d076e0ed8034826f14cc1be4059826e016428b42598a02142c00d85aa80b30de428e850105720d0400d836505ba0bcc173805908d104de1bc851d026e006c28042558682006c1b242538206063a012c025006909461568201063d09260ae808107ad090604980ef001107ae04b823883ab0f6c19141cd8126027c01a40fd803a072a06ac12b001102fe04b83708177049c192404382ba020410e404186ee130a001c033058e110c172835705b603f400180a7039900b601680408033006421d850b0a02017c202802b00860de4267404382e60f2c02583c48033129c05d80190a2e02fc2494019887602ec1bc84cf0056140428580d500320aac1a1849b004f03c429b4019899e02742538163001201bc045815101de11a412582e506460c1401a804b03f2124c01380430032075206ac09d01aa058c004808b02a203bc234824b05ca0c9a06ac343013a04ac0f5816d0936057c07781d9049600d417280d483d704ac04a822702a203c4234823b05ca017412581b9806a03561828320817710ec0708379099e142c280809d037207ac05d81eb02560d0c00b816d0096126c0af80ef078a076401a80d5062502ee04a801702a203c42348539062607e405d41eb802e058c12082508373142c280809d094e145c0f584930492058c004824f01160544077846904960b1c19181b905d211ea124c09d0926145c253835b0636025418c812b063a094c0b680ef049200d2129c227049e05440788469047614dc02a805d057a00d409d814f03720e9c23d807501f20fe40ca8114849302540af80f108d2159c0f1833105b603fc07c804d032107ae28b850b013a1404124816302da02540af80ef08d2092c16383130642030c24982dd0276053c1d68575075203940f582a88493089c04e824f0116054423482c704a603c411d805d04960924190425380120c94077824a833f027c049819e84a3022c0a8846884930ba423d81b90925090616382c28437022c0a883e6843302c40fd418d852e12f200ec18d0432086c2614013802600720e3c013038d00060098000846b004c16841f1802607c210fc013071d00a60098028831b087c1a5834d01c206240c6854c8177029405d418d84360d840c6842e844302540b1421f843e086c22e4003800602ea10fc21f06be0cd41668135070a12ba10fc35f069a0d2c19a833f000a001c21481cd059a0ab210ec377080d086e19f801b0ad9063604a818c842709241094211812600d2107c095011605a20fec12b07c100fe0b6803f02d1079604b845a83a7006c0b481c3862e0db2009c0130909067e01a824b06020c920c6c09d02c506160f9859880130a2c004417d851200220b6c287001105a6142800882c70a34004409b8136002204fc09f001102360468008812302440044093812600220afc26b0011057612a800882a3094c004409d813a0022095c21f00110466141800881eb0a0400440f184fe0022077c2730011032e13a8008817b09bc00440b184da002204bc2710011025610d800881170964004408184be0022037c25d0011011604a8008804b025c004401b84b60022009c42b0026002427184e7004a006c279402586ee0dd425f84ef013a0d0412d821d0b3a0faa00dc4e704e202f40c6842d0952162a009c013065a009422c814f074e01d400d402580260a4403784ec8027009400984bf06f20ddc27780090572138c1a0859707d6139a009c08b0102004c1ec83b10089022e01284ed00260f541e783d90762022c27780b1054a11ba058c53302fe12b2045c02509da004c27183d5079e002415c859509b50096012806f08b102061ba84ee80df002427184e7068602042798375078613ba022c1830a6612b2012c01307b20e2c00dc42b09c6139c0158405093204ec06480ca8027083c10882b08013002403784b480131234004813d003614cc1ba851309f20a54022802506f2131c09783a707760d14281843304ee013407880b106620ce40458013032a04c40bc855f01de0c1a058c0f1064613e405885810aed02c605884f900360d6c0ee8267093503c601282e905ee157a058c00909f20094178801706860e8405b81cd009610ca004c43309f202c4012804b016e0022058c48d0a1a02c423080bf094213e40a8850300be10ca058c02501660024078843280df0094037817f098d01be00d835b09e90096012848c808b0cdc113822902d9009600d80b100360d6c2788025094210cc0b981ab002a05a405d402589f20114230806f059a00940ca84330a060464219801b06ea0de428984c70b0e04d41ca845101ea00d208cc227068608dc02580b5039903c602584f880df01142308477004a065400d835b0a1a03c4162837906ea131c2898135052a09e4037404588ee) (ReplayFast.packedGroup 6 0x8e05380190036057407e80eb0081006e0538019004609dc024801b011a02540218063007a01340b48085014101360318043014e00640118277009209541a7804d0122094c0914063814e006401182770092006c110808c8087029c00c802304ee012400d808d012a010c191830104560092024c0a70032008c0204043814e0064011804306ee0932021c02b0046029c00c8081043a010c179804104aa0cdc08583b9044201e4031804882170d0405381dc8103029c00c81f505ce02340204023804a0204085802281b30cec06c40238376081c173834b03ea095401180c0821702040c582e706960954085802b0825042e04082e70696095427b410582ae0e9c1b4826c81e70c1408740ab8406098a040c0ab0102088404e802481570f5c00d834103f5029e05380f305e606dc08580ab020a07f40da410b86c603ce0558349021604ac1f081b5019603ca085c0ab06920954053810b039a09240b1410b82521612055c3490366049c0408095044202ac0858097012210c2093c0a7069206cc12a812707ad042e185810b064502ae1a480aa824f0d2409341b385e6029c0d981b7812e02c42b141b3814e0d240e98249036613da093c0b102ba02ae0b6803f036d029e1a4830306da0d2417383030196070c2248323024e029c1ee82db052e0aba053c0cb06060b9c0e1834903aa0dbc05380aa8387032c173834901e204ac2ab80350666079a0c6c2570921061e125826280b30a5402c414f82a210a2081c0e1018102ce0f883a2808b01141fa405982c6149c004403b830e0fd200cc019087500760ae804e8033140401d801d0182006428e849300b2040a00ec0190a3a00741a0849300b2006c2858255099e126c175809d009e076200cc03b0032119a01dc4930076027412d403b8076133c0c684e4807705dc09a81c5092600ec09d814f032a05dc249818d00760e9c03a83f900aa019c2808217009a012c0c780b3078906360c682b904b1063600e833f0396070c17682cd02ba02040c68468830306041fa4183809a0fd2037c06f07e900ee249825b0076119c2538015087500ee253849300b2133c01d820700321472081c207099d00ee21d803b0af60fd201dc25d099e01cc21d850102e6038401d818f096e040a01dc17301c20ae400d8341007608442b3810280770ae400d82550096060c17c82eb078a001c01d850a840705dc22941f9812a07520f9c241049507ae04a85ae828305040a74133827604cc24a41dd846e07740f98095041e120c0b14103813a00b4125826e81f703ec02583bc81db009421c40df81be03b207dc29f01f60b6a067c103019d05be12f816e83ab07540b741e982061532055c10301550796255816e832f07e40b74121824205ba07cc0f902dd048e091816e81f703ec0b7419182060bea080c1030201030608180c0831f040c0c8415f85d205ba083c10702dd05061d3807506b902ce059816e81a3047406840bf83d2079415983d9071602fc249837706ea0e5c0c740bf83ca0acc1ec838b03d2057c11680bf09020de40cb84910282080c0d940bf813a02fa0f2c1e9045a032424781e5076e0e4c15b81df041a124c0f58488841b0dd424880fd0407006c24441e583d2123c0f2848102be027411680bf09260dd41cb8264817f025c0b68009040602fc0ca81a5042902fe05f85870b4107960f4822d06ee0de4249849103ca03f4040820c849b03f400d84c2845b122c0f4c13b0192053c1d383ad00ee15d415b81e901c908ae048822083870bb412a411f8052047a0c4c08b0879057e012843906ea034e141843a80e308ac0a3833c809f057c0b6403b82be08b4030824d02da024c0384025804a10ec1bb8427050a062407e818b009d0096140802504f21124078845a804b0a1c17982e707d202c40e18105084e034c1a482f50076108c1b683710616009429541c385e60b9c1f480b10692070a143c349050d0a061a4828106da0c54143c255085d00ee1bb843b05ce0bcc1f482ed086a0b741a480b1007614fc210427982ba09e2142c01b085d0a0e015843103d610ba140c097086109fe00b825185de094213dc379084d09e604083e8826304c40b7427785ce0bcc10e427585e205ba0d9c097036509ce1ba851484cf0ddc266419f833e0c9c0be80bd049502de05b816e84c3001c00281ce840308040b740b9817205ba06fc56501bd095e1bc848084330dd42484215874a11fa097c12f02dd084613083d082ff05fc0b7420d82ba0f7a085c10b06dd061e0c3816e840f06240b7420182fe062425c418f84ce1242046c25506960d3410e82b8804b0234012417585aa0b4a0b7c16f08e5052614c8149067905be23a841f044e05d40b784790682013424d80fd0ace081c100834f02c602740c74175803611e40b7c16f08e611d420f80970a6e00ac04b8175059e0b2c048816d0116054410a4175844e025c11d827706da0d4410a808b00c605b20b7c37508f5041608281cd02f903ae12b834d0452081a074c0e904220712074c09f0389034e058815d02f9033e04d816e80cb03a4032805f02ea0cec2b880cf01a6019c01a80890056160a033c0210136019a074c06502ea0cec1d5406581d2005403284c481d3005426283770a1501961bc8509069213dc1a0825500360bcc173821903a5005600a806501d5005600a805f0419)))) (q (q (ReplayFast.packedGroup 6 0x1d403b8575033203fc02e800b018603240cf81e1066a0b02005c159001e0fdc07180e5033600e2000c1bf032a05740c281bd024200dc04f8083027604dc1be83a7075a0d140428075077615d41d4817b02f205841fb83f9033201ac03e80a30052000408f83a301ce03dc0058026811b1174046809a81b70274217409b81fe063c04084f6811b00640c281bd0242027c217803f825600fc04080d8810703fc0958131010603d405883de807300e408f40658076006600d81af0afa0064046807900ca1292046c1af012e00f40c6853102760e9c03a807706f2142402ec1b10a5a023201fc09b01a9009e16f82a28033009c06d8019004f06bc08881af00f2025c00d8027094a045428440278036124407f8531075a15d402e811b0a52009c2848081007e03ca02ec01b0a12048c04081bb066e043c11d81e502be01740fc41238216051c0dd4113866e06ea088c37901d9036e00d846480f30de40d7403d807a01e426480db01e200ac0e584fa81b7044c00d811101b6056c091843502e6061c053805b0285048e08880db02b604bc21a811782e6098a06dc4a308c613ec07f80da822b017c0d84113822610d2078c135058a03c2089c18309f5044603c84c881b303640b14101824e05f207ac17d01ea0c8a07fc2fd017e04f2079c081041e159a06dc5050102036c0dd40f1827a0c94102812b0171024604880d50069036e10781a680930ddc02440d7831e020424540cf82b6067a038c297016e01c40cb40b9827a06f4059c1b500c502b6065823e811b02040e4818f03be0bf42a1813c811305440c44087853606ec0f0407b82720712031c13d033d01660ad81c480a3002402c80ba80130274046801b026a05dc0e2800902e204ac10b807b014e02e2004c051003602740bb8135038a065400a84a5076a02ec27f822709220fe402a823b01e203bc00440518176006c28a809d02ee04d40e280630112021c056823b0166089c117805080c7006c28a8015094a02740bb8135038a023400480f1025600d40de8217022612e4190813f068e0b14148802b065e088c11c4059830e00c4004812b0036085c25c81bd013a129400880550a5e0ed4290801b088d00260c3824b013a006c0468009064e0c8c04082fd022600d40d6817f019e070403780170a2900c604e808d002a017c19d8571005a004402c83ab0222092c09580d702b6018c19181f50062005a06cc08d00120c8c12281ab024d02ee00d8508815b0274037813502ee071400d81a3036d016604e808d005a092c0c380d700c6160415782bb0ae20162037c2a10181009e00d84ff011a006c0458151087a0b1c0f18027021602ec0cf819305b603cc06d80ad02460402013c01b0116054421e82c7011a0ddc2668169003602340458151087a0b1c1bb84cd00de10e42848227092205541d383ad00ea15d401380d903e60c8a06cc313058e006c18e80f1025608ec06c805500ba129429780350972068407f8114804f023406180e3022e0c8419182bd004d05a623282c50a79041625281050385023600d808d01ea079400284ff00de05a40c88135087205dc13180a7042e04ac06741918036099a0b4c08d01ea079408680c082ab14c409b84b7094903d61ba8004811b00141ba8151011900661bc8454800f07340b480f4800b082c0aa82e50032001c00281d10ac6057e1308081047100660af8245048e00620afc155062e055c09e802b05ca082c0af81d307ad057e1228151012e0734004415582aa10bc27b8097013a02040048317025606f40c741558036082c0a88155087a0b6416b81bb0a1105560af801b0416064416b82d905ba093c00c808102aa14120afc15f0416054413081d3800e00140e483cc83970724282415582aa122a0e4c0810a6d06ee040801881eb03d40dd81cc83870dd40e0c465017e12920dec18502d200d205dc2c50032067c0788089017506ee0ab818e8353006c24841a7821e042c1e440d7813a006c0d3812b0012091403d8269046602740ad81a7035204ac00481ab0b2615cc2b8804b0056035c0e741b7814e01ea0d2c15b034906d619a810f0216098414d40af853a02ba0d9c01b099906c61138081047506be05480968247048c0cf419383c6062c00c82c101020782041c15f03a900fe1988019007e06940b68157010501ce039819280a301cc028407b80f60fd20d6c367037900c61b3803083570d9c13e401986da00620d2c3710031067e1b78018831f0dcc00c40cb819600620c5c2cb003106160d7801882d306b400c415d834a00620adc1ab0031055e1858018828f0c0c00c413d852a0062093c36b0031048e0d88018821f0d4c00c410b86a2006207ec3550031014e0a3805280b30c6402c40d182120342001c017000503e6019827e81d70d6411840bd82e609c2059c207082d025e04b84c2816302c400c40a780e6063a050c34303ea0612007c00d001e0d741fe409786f2023600d84fe810b0d1409e81c88103025c00c407980360de428a4063834e0704095832680c314c41fd815a80a7084c030404d86860e8418082c7039a07640a8819f025600d405e816c8093006c227404380360862020c37509fd00f600d8272804705e40bd80f700da02ca00ec0f905b5006e00e803d0036014a00ec18b0045006e00d8023007a027400e84f6807b006c0ae80fd01d5) (ReplayFast.packedGroup 5 0x15c18981e902a2013c284403b809600ec1f9405b86ea10e2024c35900910006038800080af0284000405582e20002028c1eb0001013607c800080930524000404584a20002021c16f0001000e0018000806700cc0004017802e000201fc1d9000100f60868000807702dc0004039816a0002017c2ad000100b614b800080470b34000401f8686000200cc001002e09d4097804d0641004e0008033002e028409e80b9057e00bc20840018002004c020803900920002009c045007e006401d800106ea0064097805b013a007c070801302e600b408b805102cd004e00c801b09ba105400f8441007a0004252813b00ae0df409b8347033a0e9c1d783ad00c201d41dd83bf0752031406383f902f61424021805500d601b403482930772071c009802303be0aa40ff81ec80b7000402cc37501d9015e00c817e808704fc03a83bb07a60fe40bd804700da01a41128056803f00041ba801b0032119400f80ec80730064103401182ca004200cc00100860114076804500020ddc0d980390182005409a8177003612940538263032a006410b4039808a00e4000837704d6124201cc039008b0dd40004039820603b4000837700b2011400d84cd08ca00240b1822102da142427f812b00710166000803d052200fc02c813303ae006c26e8465026a05dc0c081530a7e098c25c83a705c606541a3823d00ea0eec1fc817b048608d202cc015083100fe0c880008073159c07781da806f04a40e2400782e6056c047807b000e00d2014c39d01bd000600d8000803316b403340018052000400c8135007203a41318036807300e4000403782ae00dc0c74039803205dc06980f0805300a400c81bd013e0352014c019037a00040c281250102027c09580d8800300f40378000800f016c05e80dd028a05aa000c001003200a4211815b0072024c0e680db000e055c067818f06620cdc087810b023208dc1f4820903a900e600c815b006e063c0d2816d028e10bc087808b07d100de040843080530064005809d005200dc0c7816d007205cc09780588073051c10d4037813a032c0408121038a05cc24f4029893a04bc08b400181820002005c1850496003a000c01900021194076809d0922019401484ff037e080429883a7075a01d42ba8199007200dc064800a807300e4044816c8073020428440378216062c0cf4029892206540ae8137074e01d41fc805509fe06c4284400180320234000841d013a04bc00780270052063c0b68147029d00a601380b10852042c0a3819e804f022c110400f813a061401f81bc800300f40328019011a000400780ff01ad003e0bf81bf027604dc1be83a7075a)) (q (ReplayFast.packedGroup 4 0x42c07d4005813a008c0bb80050a3d002e23e801108a603fc24580810016063a008c09d01c2008c09a80050155002600380d30001001609a81bd0256015419280050201001e003805906ea06a4070801b002205cc00485088023000407081048013027402f80310021001e00d8059000e006c00983750002027409a8177038a008c00a80290042014400d8009009e05b401e843d01de06e2009c37508c9001e1ba8508800700040ad8173002a00dc00340018036000400b8003066200cc09e80450369000e019813d010d0006020801b002600040128073030500060018019003e00cc09e801700ae041c184829b036a000401781ce80270064001815b006604f400b80570165000e00c803b00260064001403b804a007c019813d002e015c14d82bf036a07841138099015e012c0a6400381fa00cc09e801700760124001403b80660a6c00f80cd007e0782009c0250076006400980788093007c11480eb009207da021c0b102a205b201fc14b0131000e00f8033002e015c0014025804a0164021801f087209ec0ad813d002e018c02681b4805f007c019802f007e0782001c00303d100fe029803e8087006c02d8438802704f4021801280b70d6c00c807901e2004a00cc01906ea099a00cc03300b60dd404e801900960fcc01c80a5002e) (q (ReplayFast.packedGroup 3 0x1c025800900720fca004c3790009001e08880050007000c04b40058152000e0038009013a000c002400b800202fc17e80bb0102044c11c40058012001c002849f000200ac0e4849c800b002c002800f00020034015845d0392117a006c001027614c409680c9017e0e9c084811d028201d4006857900fe034410f81ef02ea011c112400f80220614090800e802300040158011002a04bc00980170102127a00bc157093e02b40484013820e063c19180b1019604ac04a83e7002600d200ac001017e0bf40c780b10102032c08381d50256025401a8563002700b4085801c8023001404e810708ba010c0138429028e) (ReplayFast.packedGroup 1 0x180070002001400d802b00120de425284050a110026000802b001200141bc83770015002600d80050a4a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 5 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h60 h64 h74 h82 h94 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u36 Z2231 36) 44) 60)
  have u42 := (R u60 (R u44 (R u36 Z2237 36) 44) 60)
  have u48 := (R u60 (R u44 (R u36 Z2240 36) 44) 60)
  have u12 := (R u60 (R u44 (R u36 Z2243 36) 44) 60)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1932 101),Z3908,(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z736 71),Z2465,(R Z4019 u90 90),(R u71 Z736 71)⟩,⟨(R Z1070 u69 69),(R u120 Z2833 120),(R Z4139 u42 42),(R Z1070 u69 69)⟩,⟨(R u94 Z1529 94),Z3328,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨Z184,(R Z2059 u100 100),(R (R Z3942 u12 12) u90 90),Z184⟩,⟨Z805,Z2541,(R Z4043 u48 48),Z805⟩,⟨Z1210,(R (R u120 Z2907 120) u128 128),Z1210,Z1210⟩,⟨Z1581,Z3512,Z1581,Z1581⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z2285 37),Z3963,(R u71 Z370 71)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2642 u123 123),Z4069,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u57 Z1253 57),(R u121 Z2978 121),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u94 Z1634 94),Z3663,(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩,⟨⟨Z535,Z2372,(R Z3992 u48 48),Z535⟩,⟨Z970,Z2771,Z4102,Z970⟩,⟨(R (R Z1366 u28 28) u59 59),(R u94 Z3194 94),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R Z1813 u100 100),Z3833,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u101 Z1937 101),(R Z3922 u42 42),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u71 Z751 71),(R Z2485 u128 128),(R (R Z4025 u42 42) u90 90),(R u71 Z751 71)⟩,⟨(R u7 Z1139 7),(R u120 Z2839 120),(R Z4145 u43 43),(R u7 Z1139 7)⟩,⟨(R u94 Z1541 94),Z3337,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z2096 121),(R Z3947 u12 12),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z2567 u18 18) u52 52) u58 58),Z4050,(R u82 (R u65 Z845 65) 82)⟩,⟨(R u120 Z1217 120),(R u57 Z2923 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1585,Z3564,Z1585,Z1585⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 Z2313 101),(R Z3971 u42 42),(R u74 (R u65 Z415 65) 74)⟩,⟨Z926,Z2677,Z4073,Z926⟩,⟨(R u121 Z1279 121),(R u121 Z3132 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3699,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z602,Z2380,(R Z3999 u90 90),Z602⟩,⟨(R u82 Z997 82),(R u120 Z2783 120),(R Z4118 u48 48),(R u82 Z997 82)⟩,⟨(R Z1389 u123 123),(R u64 Z3220 64),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z3875,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u7 Z1974 7) 37),Z3928,(R u71 (R u65 Z115 65) 71)⟩,⟨Z791,(R u57 Z2490 57),(R Z4032 u90 90),Z791⟩,⟨(R u71 Z1172 71),Z2850,(R Z4151 u48 48),(R u71 Z1172 71)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z3386,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2109 121),(R (R Z3952 u12 12) u43 43),(R u71 Z327 71)⟩,⟨(R u65 Z854 65),(R (R Z2615 u52 52) u59 59),(R Z4056 u42 42),(R u65 Z854 65)⟩,⟨(R u120 Z1224 120),(R u121 Z2931 121),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1592,Z3570,Z1592,Z1592⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z2349,Z3979,(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z950,(R u37 Z2710 37),(R Z4086 u42 42),Z950⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u121 Z3142 121),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3780,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R Z646 u69 69),Z2414,Z4007,(R Z646 u69 69)⟩,⟨Z1025,(R u120 Z2792 120),Z4129,Z1025⟩,⟨Z1425,(R (R Z3260 u123 123) u128 128),Z1425,Z1425⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3892,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨Z141,(R u101 (R u71 Z2000 71) 101),Z3938,Z141⟩,⟨Z801,(R u121 Z2523 121),Z4039,Z801⟩,⟨Z1183,(R u120 Z2891 120),Z4160,Z1183⟩,⟨Z1564,Z3446,Z1564,Z1564⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2217 u108 108) u123 123),(R Z3958 u12 12),(R u7 Z340 7)⟩,⟨(R u82 Z903 82),Z2626,Z4063,(R u82 Z903 82)⟩,⟨(R u120 Z1228 120),(R u121 Z2941 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1598,Z3579,Z1598,Z1598⟩⟩,⟨⟨Z523,Z2366,Z3988,Z523⟩,⟨Z961,(R u101 Z2734 101),Z4092,Z961⟩,⟨Z1341,(R u121 Z3150 121),Z1341,Z1341⟩,⟨Z1755,Z3792,Z1755,Z1755⟩⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z2427,Z4015,(R u94 (R u74 Z690 74) 94)⟩,⟨Z1053,Z2796,(R (R Z4133 u42 42) u48 48),Z1053⟩,⟨(R Z1469 u30 30),(R u64 (R u60 Z3277 60) 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1899 101),Z3902,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u101 Z1933 101),Z3910,(R u65 Z31 65)⟩,⟨(R u71 Z739 71),Z2470,(R Z4021 u90 90),(R u71 Z739 71)⟩,⟨Z1076,(R u120 Z2834 120),(R (R Z4140 u43 43) u48 48),Z1076⟩,⟨(R u94 Z1530 94),Z3331,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z2064,(R Z3943 u12 12),(R (R Z190 u66 66) u100 100)⟩,⟨(R u1 Z823 1),(R (R Z2562 u52 52) u58 58),Z4044,(R u1 Z823 1)⟩,⟨(R u120 Z1212 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1582,Z3524,Z1582,Z1582⟩⟩,⟨⟨Z386,(R u37 Z2294 37),Z3965,Z386⟩,⟨Z917,(R Z2644 u123 123),(R Z4070 u42 42),Z917⟩,⟨(R u121 Z1274 121),(R u121 Z2980 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u94 Z1635 94),Z3665,(R u94 Z1635 94),(R u94 Z1635 94)⟩⟩,⟨⟨(R u74 Z573 74),Z2374,Z3993,(R u74 Z573 74)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z2772,(R Z4114 u42 42),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1368,(R u94 Z3204 94),Z1368,Z1368⟩,⟨(R Z1814 u100 100),Z3835,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1939 101),(R Z3924 u43 43),(R u1 Z39 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R Z2486 u108 108) u128 128),(R (R Z4026 u43 43) u90 90),(R (R Z783 u12 12) u48 48)⟩,⟨(R u71 Z1163 71),(R u120 Z2841 120),(R Z4146 u43 43),(R u71 Z1163 71)⟩,⟨(R u94 Z1542 94),Z3339,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z2100 121),(R Z3949 u12 12),(R u71 Z319 71)⟩,⟨(R u82 (R u65 Z847 65) 82),(R u82 Z2583 82),Z4052,(R u82 (R u65 Z847 65) 82)⟩,⟨(R u120 Z1221 120),(R u57 Z2925 57),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1586,Z3566,Z1586,Z1586⟩⟩,⟨⟨(R u74 Z470 74),(R u101 Z2316 101),(R Z3972 u43 43),(R u74 Z470 74)⟩,⟨Z935,(R u120 Z2680 120),Z4074,Z935⟩,⟨(R u121 Z1280 121),(R u121 Z3136 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3756,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z605,Z2409,Z4002,Z605⟩,⟨(R u82 Z999 82),Z2784,(R Z4119 u48 48),(R u82 Z999 82)⟩,⟨(R Z1390 u123 123),Z3257,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z3876,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u71 Z1988 71) 101),Z3930,(R u71 (R u65 Z125 65) 71)⟩,⟨Z794,(R u57 Z2493 57),(R Z4033 u90 90),Z794⟩,⟨(R u71 Z1175 71),Z2858,(R Z4152 u48 48),(R u71 Z1175 71)⟩,⟨(R u94 (R Z1552 u90 90) 94),Z3388,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u74 Z2150 74),(R (R Z3953 u12 12) u48 48),(R u71 Z328 71)⟩,⟨(R u82 Z891 82),(R (R Z2616 u52 52) u59 59),(R Z4057 u43 43),(R u82 Z891 82)⟩,⟨Z1225,(R u121 Z2932 121),Z1225,Z1225⟩,⟨Z1594,Z3572,Z1594,Z1594⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z2356,(R Z3981 u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨Z952,(R u37 Z2712 37),(R Z4088 u43 43),Z952⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u121 Z3143 121),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58)⟩,⟨Z1712,Z3784,Z1712,Z1712⟩⟩,⟨⟨Z652,Z2415,(R Z4008 u42 42),Z652⟩,⟨Z1028,(R u120 Z2793 120),Z4130,Z1028⟩,⟨Z1426,(R (R Z3262 u123 123) u128 128),Z1426,Z1426⟩,⟨(R u101 Z1891 101),(R Z3896 u12 12),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R u120 Z2051 120),(R Z3939 u12 12),(R u36 Z154 36)⟩,⟨Z802,(R u121 Z2525 121),Z4040,Z802⟩,⟨Z1193,(R u120 Z2897 120),Z4161,Z1193⟩,⟨Z1565,Z3449,Z1565,Z1565⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2219 u108 108) u123 123),(R Z3959 u12 12),(R u71 Z367 71)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2627,Z4064,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u57 Z1239 57),(R u121 Z2944 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1600,Z3589,Z1600,Z1600⟩⟩,⟨⟨Z525,Z2367,Z3989,Z525⟩,⟨Z964,Z2748,Z4094,Z964⟩,⟨(R (R Z1363 u28 28) u59 59),Z3158,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z1760 u66 66) u100 100),Z3823,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z2430,Z4016,(R u94 (R u74 Z697 74) 94)⟩,⟨Z1056,Z2804,(R Z4134 u42 42),Z1056⟩,⟨(R Z1470 u30 30),(R u64 (R (R Z3288 u48 48) u56 56) 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z3904 u90 90),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u101 Z1934 101),Z3914,(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R (R Z2482 u108 108) u128 128),(R Z4023 u90 90),(R u71 Z740 71)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u120 Z2836 120),(R Z4141 u43 43),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u94 Z1535 94),Z3333,(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨Z264,(R (R Z2086 u42 42) u43 43),(R Z3944 u12 12),Z264⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2563 u18 18) u52 52) u58 58),Z4048,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1213,(R (R u120 Z2910 120) u128 128),Z1213,Z1213⟩,⟨Z1583,Z3550,Z1583,Z1583⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z2304 101),Z3967,(R u1 Z398 1)⟩,⟨Z919,(R Z2646 u123 123),(R Z4071 u43 43),Z919⟩,⟨(R u121 Z1276 121),(R u57 Z3112 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1657 u128 128),Z3668,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨(R u74 Z574 74),Z2375,Z3997,(R u74 Z574 74)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R u120 Z2780 120),(R Z4115 u42 42),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1379,(R Z3205 u128 128),Z1379,Z1379⟩,⟨(R u44 (R u36 Z1820 36) 44),Z3854,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1940 101),(R Z3925 u48 48),(R u7 (R u1 Z99 1) 7)⟩,⟨Z788,(R (R Z2487 u108 108) u128 128),(R (R Z4027 u48 48) u90 90),Z788⟩,⟨(R u71 Z1167 71),Z2843,(R Z4147 u48 48),(R u71 Z1167 71)⟩,⟨(R u94 Z1546 94),Z3341,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2102 121),(R Z3950 u12 12),(R u71 Z320 71)⟩,⟨(R u65 Z849 65),Z2588,Z4054,(R u65 Z849 65)⟩,⟨Z1222,(R u57 Z2927 57),Z1222,Z1222⟩,⟨Z1588,Z3568,Z1588,Z1588⟩⟩,⟨⟨(R u74 Z479 74),Z2325,(R Z3973 u48 48),(R u74 Z479 74)⟩,⟨Z947,(R u120 Z2686 120),Z4077,Z947⟩,⟨(R Z1282 u90 90),(R u121 Z3137 121),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3763,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z609,Z2411,Z4004,Z609⟩,⟨Z1021,(R u120 Z2790 120),Z4120,Z1021⟩,⟨(R Z1391 u123 123),(R (R Z3258 u123 123) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u36 Z1841 36) u52 52),Z3877,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u71 Z1997 71) 101),Z3935,(R u71 (R u65 Z126 65) 71)⟩,⟨Z797,(R u121 Z2516 121),Z4034,Z797⟩,⟨Z1177,(R u120 Z2886 120),Z4156,Z1177⟩,⟨Z1553,Z3390,Z1553,Z1553⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u74 Z2161 74),(R Z3954 u12 12),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u82 Z894 82),(R (R Z2618 u52 52) u59 59),(R Z4058 u48 48),(R u82 Z894 82)⟩,⟨(R u120 Z1226 120),(R u121 Z2939 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1595,Z3574,Z1595,Z1595⟩⟩,⟨⟨Z493,Z2358,Z3984,Z493⟩,⟨Z956,(R u37 Z2714 37),(R Z4089 u48 48),Z956⟩,⟨(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R u121 Z3144 121),(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58)⟩,⟨(R u36 Z1724 36),Z3786,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z2418,(R Z4009 u43 43),(R (R Z675 u10 10) u30 30)⟩,⟨Z1032,(R u120 Z2794 120),Z4131,Z1032⟩,⟨Z1428,(R u64 (R u60 Z3265 60) 64),Z1428,Z1428⟩,⟨(R u101 Z1892 101),Z3898,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R u120 Z2053 120),(R Z3940 u12 12),(R u36 Z157 36)⟩,⟨Z803,(R u121 Z2529 121),(R Z4041 u42 42),Z803⟩,⟨Z1194,(R u120 Z2904 120),Z4167,Z1194⟩,⟨Z1566,Z3456,Z1566,Z1566⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2220 u108 108) u123 123),Z3960,(R u71 Z368 71)⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2630,Z4066,(R (R u82 (R Z914 u66 66) 82) u90 90)⟩,⟨(R u57 Z1242 57),(R (R u121 Z2945 121) u123 123),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1605,Z3613,Z1605,Z1605⟩⟩,⟨⟨Z526,Z2368,(R Z3990 u42 42),Z526⟩,⟨Z966,Z2753,Z4099,Z966⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z3183 u30 30) u58 58),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z1761 u66 66) u100 100),Z3824,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩⟩,⟨⟨(R u7 Z716 7),Z2434,(R Z4017 u90 90),(R u7 Z716 7)⟩,⟨Z1058,Z2806,(R Z4135 u42 42),Z1058⟩,⟨(R u94 Z1475 94),Z3319,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z1905,Z3905,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u101 Z1936 101),Z3920,(R u65 Z33 65)⟩,⟨(R u71 Z748 71),(R (R Z2484 u108 108) u128 128),(R Z4024 u90 90),(R u71 Z748 71)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u120 Z2837 120),(R Z4142 u43 43),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1540 94),Z3335,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u121 Z2093 121),(R Z3945 u12 12),(R (R Z298 u66 66) u69 69)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z2565 u18 18) u52 52) u58 58),Z4049,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u120 Z1215 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1584,Z3563,Z1584,Z1584⟩⟩,⟨⟨(R u1 Z402 1),(R u101 Z2310 101),Z3970,(R u1 Z402 1)⟩,⟨Z922,(R u120 Z2674 120),(R Z4072 u48 48),Z922⟩,⟨(R u121 Z1277 121),(R u57 Z3118 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3670,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R Z597 u108 108),Z2379,Z3998,(R Z597 u108 108)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u120 Z2781 120),(R Z4116 u43 43),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1384,Z3211,Z1384,Z1384⟩,⟨(R u36 Z1822 36),Z3868,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u7 Z1971 7) 37),(R Z3926 u48 48),(R u7 (R u1 Z100 1) 7)⟩,⟨Z790,Z2488,(R Z4028 u90 90),Z790⟩,⟨(R u71 Z1169 71),Z2847,(R Z4148 u48 48),(R u71 Z1169 71)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z3384,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z2106 121),(R (R Z3951 u12 12) u42 42),(R u71 Z321 71)⟩,⟨(R u65 Z851 65),Z2594,Z4055,(R u65 Z851 65)⟩,⟨(R u120 Z1223 120),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1589,Z3569,Z1589,Z1589⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z2329,Z3978,(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z948,(R (R Z2697 u100 100) u124 124),Z4078,Z948⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u121 Z3138 121),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3776,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z621 u5 5),Z2412,Z4006,(R Z621 u5 5)⟩,⟨Z1023,(R u120 Z2791 120),Z4128,Z1023⟩,⟨(R Z1392 u123 123),(R (R Z3259 u123 123) u128 128),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u37 Z1885 37),Z3881,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u71 Z1999 71) 101),Z3936,(R u71 (R u65 Z127 65) 71)⟩,⟨Z799,(R u121 Z2519 121),Z4037,Z799⟩,⟨Z1182,(R u120 Z2888 120),Z4157,Z1182⟩,⟨Z1554,Z3424,Z1554,Z1554⟩⟩,⟨⟨Z334,(R Z2164 u108 108),(R Z3955 u12 12),Z334⟩,⟨(R u82 Z897 82),(R (R Z2619 u52 52) u59 59),Z4060,(R u82 Z897 82)⟩,⟨(R u120 Z1227 120),(R u121 Z2940 121),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1597,Z3577,Z1597,Z1597⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z2361,Z3986,(R (R Z515 u12 12) u43 43)⟩,⟨Z958,(R u101 Z2729 101),(R Z4090 u48 48),Z958⟩,⟨(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R u121 Z3149 121),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u36 Z1728 36),Z3789,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z2420,(R Z4010 u48 48),(R (R Z678 u10 10) u30 30)⟩,⟨(R Z1046 u5 5),(R u120 Z2795 120),(R (R Z4132 u42 42) u43 43),(R Z1046 u5 5)⟩,⟨Z1437,(R u64 (R u60 Z3271 60) 64),Z1437,Z1437⟩,⟨(R u101 Z1898 101),Z3900,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u120 Z2057 120),(R Z3941 u12 12),(R u36 Z160 36)⟩,⟨Z804,(R u121 Z2532 121),(R Z4042 u43 43),Z804⟩,⟨(R Z1206 u56 56),(R (R u120 Z2906 120) u128 128),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1580,Z3472,Z1580,Z1580⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2221 u108 108) u123 123),(R Z3962 u90 90),(R u71 Z369 71)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2641 u123 123),Z4068,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R u57 Z1248 57),(R u121 Z2977 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1606,Z3658,Z1606,Z1606⟩⟩,⟨⟨Z529,Z2369,(R Z3991 u43 43),Z529⟩,⟨Z969,Z2758,Z4100,Z969⟩,⟨(R (R Z1365 u28 28) u59 59),(R u94 Z3193 94),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z1765,Z3830,Z1765,Z1765⟩⟩,⟨⟨(R u7 Z722 7),Z2463,(R Z4018 u90 90),(R u7 Z722 7)⟩,⟨Z1064,(R Z2830 u56 56),(R Z4138 u42 42),Z1064⟩,⟨(R u94 Z1528 94),Z3321,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u37 Z1908 37),Z3906,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2472822 ok2472822)
