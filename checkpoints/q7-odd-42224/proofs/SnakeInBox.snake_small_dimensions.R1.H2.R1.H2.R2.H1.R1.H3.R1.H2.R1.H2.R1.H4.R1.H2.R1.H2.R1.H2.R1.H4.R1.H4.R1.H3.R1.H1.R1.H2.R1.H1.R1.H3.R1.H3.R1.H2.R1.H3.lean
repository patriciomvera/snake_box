import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326235) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 12986944728738600517664)) (node (node (lf 42333143932933) (lf 3293515) (lf 42333143932933) (lf 42333143932933)) (lf 57727649128457) (lf 114912455614601) (lf 1117024664621465768)) (node (node (lf 1677893637) (lf 3539315) (lf 1677893637) (lf 1677893637)) (lf 4228243495) (lf 132506252353737) (lf 111225344864161882050265136)) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 136903761928345) (lf 1720442135784570974))) (node (node (node (lf 4630618117) (lf 3506473) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 2031683) (lf 123705863938201) (lf 123705863938201)) (lf 12953575585) (lf 811043)) (node (node (lf 385055) (lf 3473751) (lf 385055) (lf 385055)) (lf 58826892337187) (lf 1925315) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 3473791) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688749) (lf 6241804309) (lf 1007735)) (node (node (lf 10478164980977407000588) (lf 109962437656616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16711688361) (lf 8389369947) (lf 1157563659344150720))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 93469629776035) (lf 15435874383) (lf 93469629776035) (lf 93469629776035)) (lf 598085) (lf 108203214755541699262988326)) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 14027432077) (lf 139104127639725)) (node (node (lf 118209782210711) (lf 13422878792) (lf 118209782210711) (lf 118209782210711)) (lf 91882494649641645491191824) (lf 103367511405016791359471638) (lf 7986798679)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 3473729) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7896134315035445444742) (lf 62129454243881)) (node (node (lf 1812127763) (lf 3195245) (lf 1812127763) (lf 1812127763)) (lf 130304007577765) (lf 1958095) (lf 132507192090799)) (node (node (lf 10805780631) (lf 94568200896536) (lf 10805780631) (lf 10805780631)) (lf 8855301943827497287824) (lf 53332287348761) (lf 8255266875)) (node (node (lf 14966579355) (lf 105565599039546) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 123710025195679) (lf 3457297)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 16644571200) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309487) (lf 123710025212121)) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1333122667058085896) (lf 7969930299079227113608) (lf 7315742819)) (node (node (lf 1946329093) (lf 3219847) (lf 1946329093) (lf 1946329093)) (lf 11879702695) (lf 8855446076609906966728) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 117658213859356) (lf 102815008776339) (lf 102815008776339)) (lf 11437512780695877238806) (lf 1794139) (lf 1720439936224313406))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 13422420040) (lf 106113677861009) (lf 106113677861009)) (lf 12953460897) (lf 7315726405)) (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 5436448837) (lf 8389533805)) (node (node (lf 30238650327059) (lf 10201653272) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605737) (lf 5973254165) (lf 1007715)) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (lf 136352328237224) (lf 8389402717) (lf 3195139))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 92370051022980) (lf 2031695) (lf 92370051022980) (lf 92370051022980)) (lf 5167947781) (lf 131407143297191)) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (lf 1351106279510458380) (lf 15906611405) (lf 139104127393965)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 122609976533143) (lf 2105593)) (node (node (lf 6375612447) (lf 105565330604086) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 1135030266232520908) (lf 3211529))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875314855) (lf 16644964464) (lf 127005875314855) (lf 127005875314855)) (lf 44535120453701) (lf 7047028777)) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 53331750395921) (lf 1080995317913600174)) (node (node (lf 14563877013) (lf 10201096216) (lf 14563877013) (lf 14563877013)) (lf 417811) (lf 5973286937) (lf 208915598884972)) (node (node (lf 1318945) (lf 13893058618) (lf 1318945) (lf 1318945)) (lf 4362592311) (lf 1008928926440472734) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 1695811) (lf 88521357631641) (lf 88521357631641)) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 8560262142083443753096) (lf 7181459499)) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 712787) (lf 132507191877809)) (node (node (lf 981871590655615122) (lf 16644276252) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 14967087323) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 126457259802696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 581699) (lf 195720318304324)) (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361732267) (lf 7315497029) (lf 68727060930605)) (node (node (lf 84023517438318590189256710) (lf 12214255623) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446957) (lf 1531272257321074708) (lf 811059)) (node (node (lf 121506840682637) (lf 138549740404776) (lf 121506840682637) (lf 121506840682637)) (lf 11585104751532957909034) (lf 68725987057693) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 3359035) (lf 40133852209157) (lf 40133852209157)) (node (lf 56627600613411) (lf 123159664394326) (lf 56627600613411) (lf 56627600613411)) (lf 109964384813188) (lf 127558852591782)) (node (node (lf 14026940553) (lf 3359079) (lf 14026940553) (lf 14026940553)) (lf 1351139265060642828) (lf 1695823) (lf 7584211051)) (node (node (lf 18143619751945) (lf 16107044871) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 118761685827734) (lf 16712016089)) (node (node (lf 6375596055) (lf 12214460470) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 6510338139) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 99135754527527676485877828) (lf 132506789404841)) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 13892780056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 136904298930391) (lf 16980484317)) (node (node (lf 35736342749209) (lf 131953878499386) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148511) (lf 53332690051105) (lf 3408153)))) (node (node (node (node (lf 873787397950718084) (lf 3375401) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 175926223028256) (lf 9445746397715736690848)) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 1925325) (lf 16040943787)) (node (node (lf 85772108734596) (lf 3359103) (lf 85772108734596) (lf 85772108734596)) (lf 16040583343) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 51129237069837) (lf 102265856147496) (lf 51129237069837) (lf 51129237069837)) (lf 12282306713) (lf 1810525) (lf 141303956250817))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10699552943005631823907) (lf 14362001487) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1630403) (lf 61029808365607)) (node (node (lf 2214731785) (lf 3408225) (lf 2214731785) (lf 2214731785)) (lf 102816082649251) (lf 100344827939109294114897932) (lf 7315497005)) (node (node (lf 118208171548823) (lf 12885426183) (lf 118208171548823) (lf 118208171548823)) (lf 62125695639569) (lf 52232775720983) (lf 2064632)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 105181121531399715726917660) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724199971) (lf 138552827412566) (lf 30239724199971) (lf 30239724199971)) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 7674638256168252833928) (lf 3506535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304007577771) (lf 909391) (lf 7449960551)) (node (node (lf 10330573011789929414664) (lf 16912449543) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132504104607913) (lf 6510288983) (lf 8389615675)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 139100905906333) (lf 6376087639) (lf 3260687))) (node (node (node (lf 24740152582149) (lf 3162443) (lf 24740152582149) (lf 24740152582149)) (lf 1384489) (lf 99135754527527676485877768) (lf 136905372803273)) (node (node (lf 1946329107) (lf 3482023) (lf 1946329107) (lf 1946329107)) (lf 7449485359) (lf 132505178579145) (lf 62129722499121)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 20669939732) (lf 136903762043033) (lf 8255299679)) (node (node (lf 35736342732825) (lf 13087801408) (lf 35736342732825) (lf 35736342732825)) (lf 4228309039) (lf 53332555800609) (lf 3522841))))) (node (node (node (node (node (lf 286739) (lf 3391773) (lf 286739) (lf 286739)) (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405471) (lf 12986944728738600452128)) (node (node (lf 42334217674757) (lf 3342667) (lf 42334217674757) (lf 42334217674757)) (lf 1333091880732508168) (lf 128107668906183) (lf 1117024664621220008)) (node (node (lf 1677893637) (lf 3252619) (lf 1677893637) (lf 1677893637)) (lf 7449468967) (lf 123709085524113) (lf 13577312605488510795824)) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 1117015867454570696) (lf 1720442135784570942))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 2031811) (lf 106113677893777) (lf 106113677893777)) (lf 17248559295) (lf 7181492323)) (node (node (lf 9961593105864873607174) (lf 3490135) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831877675) (lf 1925339) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 5570600981) (lf 974947)) (node (node (lf 10478164982626875768844) (lf 11274936360) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16711688345) (lf 6241869853) (lf 1157561459784024256))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 15436734566) (lf 95119098552483) (lf 95119098552483)) (lf 4899512325) (lf 108203214782563847118569510)) (node (node (lf 5436219409) (lf 3539297) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 14832738501) (lf 139104396091597)) (node (node (lf 6715326495144419672198) (lf 1695751) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 103367511432038939215052822) (lf 7986798647)) (node (node (lf 2214846491) (lf 16644407340) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 123709890863261) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 131956831289446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (lf 130304007577741) (lf 1712209) (lf 132507192058031)) (node (node (lf 14563877015) (lf 100065759117336) (lf 14563877015) (lf 14563877015)) (lf 450611) (lf 48934106505241) (lf 8255135803)) (node (node (lf 12819095703) (lf 12482797626) (lf 12819095703) (lf 12819095703)) (lf 4362592315) (lf 123710025162911) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 138551351017536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911309471) (lf 123710025212113)) (node (node (lf 9887797121271134814221) (lf 3293521) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 7315742763)) (node (node (lf 237589) (lf 3375485) (lf 237589) (lf 237589)) (lf 12819243183) (lf 8265082710607389065360) (lf 141303419363565)) (node (node (lf 120407194820755) (lf 123155772080156) (lf 120407194820755) (lf 120407194820755)) (lf 12819292327) (lf 6376104027) (lf 14093861976347205419070))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 13893173320) (lf 123705863905425) (lf 123705863905425)) (lf 17248559265) (lf 1603340847951921220)) (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 6241787981) (lf 7584194637)) (node (node (lf 47832446984211) (lf 11274616839) (lf 47832446984211) (lf 47832446984211)) (lf 26941055115281) (lf 6241689621) (lf 1007699)) (node (node (lf 121506572230805) (lf 126455112319016) (lf 121506572230805) (lf 121506572230805)) (lf 136352328237208) (lf 6510321693) (lf 3227907))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 94569275629700) (lf 2031823) (lf 94569275629700) (lf 94569275629700)) (lf 565253) (lf 130857454854342)) (node (node (lf 14026940557) (lf 3457381) (lf 14026940557) (lf 14026940557)) (lf 1351139265060642858) (lf 14832738445) (lf 1080994218401956012)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 122060287959238) (lf 2040041)) (node (node (lf 2080595991) (lf 12214362166) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 1008927827197264028) (lf 3227913))) (node (node (node (lf 110512261111941) (lf 3260743) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059360931) (lf 138554572243056) (lf 100617059360931) (lf 100617059360931)) (lf 40136939708425) (lf 62129453998121)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486540) (lf 62128917192777) (lf 1080995317645164718)) (node (node (lf 10805780617) (lf 13087473688) (lf 10805780617) (lf 10805780617)) (lf 3959873587) (lf 53332287234073) (lf 208915598884956)) (node (node (lf 18144022470681) (lf 117660227125306) (lf 18144022470681) (lf 18144022470681)) (lf 4362592303) (lf 1004422578034032798) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 112710479126669) (lf 3424597) (lf 112710479126669) (lf 112710479126669)) (lf 11342766217) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 85772108734610) (lf 3473789) (lf 85772108734610) (lf 85772108734610)) (lf 16040452267) (lf 745555) (lf 132507057856721)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953510057) (lf 14832853147) (lf 141304224686273))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (lf 680003) (lf 195720318353476)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 5167947789) (lf 62129722466349)) (node (node (lf 84023517546408279848181766) (lf 12214919222) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 62125695672337) (lf 1531274456344330260) (lf 679987)) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (lf 11585104751532957909018) (lf 8389369933) (lf 3293443))) (node (node (node (lf 40134925950981) (lf 3391803) (lf 40134925950981) (lf 40134925950981)) (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 112163408068740) (lf 1071984270166769830)) (node (node (lf 11879587985) (lf 3408231) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 663631) (lf 7584211047)) (node (node (lf 48930482233353) (lf 16107233392) (lf 48930482233353) (lf 48930482233353)) (lf 106114751766673) (lf 999917878962077846) (lf 1024123)) (node (node (lf 6375858207) (lf 13893025846) (lf 6375858207) (lf 6375858207)) (lf 106115557073053) (lf 6510338135) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6715398561535624495238) (lf 99135164195684672269221896) (lf 136904835915977)) (node (node (lf 1677893651) (lf 3408241) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 101553310987325458780586000) (lf 62129856913489)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 20669939732) (lf 123709622509721) (lf 16980484285)) (node (node (lf 53328528793625) (lf 16644522042) (lf 53328528793625) (lf 53328528793625)) (lf 4228341815) (lf 53332690018385) (lf 3424537)))) (node (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 15435874371) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047604256) (lf 9445746396616225063072)) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 1794255) (lf 130857723322538)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 6241853523) (lf 9445818464107209818288)) (node (node (lf 10477894764999764770828) (lf 105564391079976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 16711606441) (lf 6510321755) (lf 141303956119745))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 11208532131) (lf 14362992726) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 61029808136231)) (node (node (lf 3288473609) (lf 3440993) (lf 3288473609) (lf 3288473609)) (lf 129205167055019) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 118209782161559) (lf 12886007872) (lf 118209782161559) (lf 118209782161559)) (lf 62126769446929) (lf 52232641372183) (lf 974951)) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 855787295844155546) (lf 139103322218715) (lf 3424517))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 98531217785703672605851654) (lf 7047274569)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 103915460059301) (lf 1712335) (lf 7449927727)) (node (node (lf 10330573015638421454856) (lf 16912539772) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 132503030800529) (lf 5973401673) (lf 1007723)) (node (node (lf 14966595743) (lf 131953610063926) (lf 14966595743) (lf 14966595743)) (lf 864795044787617948) (lf 6376054815) (lf 3293455))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 99135754527527676485861384) (lf 136905372803241)) (node (node (lf 172051) (lf 3539313) (lf 172051) (lf 172051)) (lf 3154468903) (lf 114912724066449) (lf 62129454063665)) (node (node (lf 50029859659795) (lf 16644243480) (lf 50029859659795) (lf 50029859659795)) (lf 20669939732) (lf 136904298930377) (lf 8255168575)) (node (node (lf 53328528777241) (lf 109964048269376) (lf 53328528777241) (lf 53328528777241)) (lf 4228309023) (lf 53332555735073) (lf 3195163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528744465) (lf 126456722931776) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 12986944728738332016672)) (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (lf 1333122667527872550) (lf 128106595147913) (lf 1925227)) (node (node (lf 204821) (lf 3449251) (lf 204821) (lf 204821)) (lf 7449600047) (lf 132505178546321) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 105563585773596) (lf 102814874558611) (lf 102814874558611)) (lf 11437512784544503578662) (lf 1117015867454570648) (lf 1720442135784439870))) (node (node (node (lf 9592613174099549683717) (lf 3195179) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 123705863938193) (lf 16912449603) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744801) (lf 6913024035)) (node (node (lf 1187975) (lf 3539287) (lf 1187975) (lf 1187975)) (lf 58827831861283) (lf 1053962173398220994) (lf 8389501035)) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 6241853509) (lf 974931)) (node (node (lf 88521223397525) (lf 13892911144) (lf 88521223397525) (lf 88521223397525)) (lf 16711491737) (lf 68725718605853) (lf 3162371))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 95119098552453) (lf 16107044943) (lf 95119098552453) (lf 95119098552453)) (lf 630853) (lf 108203214782563297027211302)) (node (node (lf 82209907429036952849055752) (lf 3375461) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 15906480325) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 103367511432038389123694614) (lf 7986667575)) (node (node (lf 2214846487) (lf 138550008840236) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 139103322218653) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 127004935774371) (lf 16644882534) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 7584161865)) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739076749) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 10805780629) (lf 102264782405656) (lf 10805780629) (lf 10805780629)) (lf 483379) (lf 6510288969) (lf 2072701)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 122610245099679) (lf 3490067)))) (node (node (node (node (lf 1597573) (lf 3359011) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 13422362691) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 864796144030826654) (lf 123710025212065)) (node (node (lf 86321394720901) (lf 3342673) (lf 86321394720901) (lf 86321394720901)) (lf 1333122667527872520) (lf 8560262138234951729288) (lf 7449960547)) (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (lf 16040468655) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 126454307012636) (lf 120409073901723) (lf 120409073901723)) (lf 12819292311) (lf 6376087579) (lf 141304224751857))) (node (node (node (lf 10000375941) (lf 3440941) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595480224) (lf 195720318353506)) (node (node (lf 1433735) (lf 3277149) (lf 1433735) (lf 1433735)) (lf 96218878664867) (lf 7315529805) (lf 7584194605)) (node (node (lf 47832447049751) (lf 11275395112) (lf 47832447049751) (lf 47832447049751)) (lf 62125695672361) (lf 1531274456747098180) (lf 1007667)) (node (node (lf 121506572230797) (lf 131952670539816) (lf 121506572230797) (lf 121506572230797)) (lf 136351657033880) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 3506487) (lf 22541129293829) (lf 22541129293829)) (node (lf 1368103) (lf 16912449615) (lf 1368103) (lf 1368103)) (lf 112713432342661) (lf 130857454854310)) (node (node (lf 10805715081) (lf 3506533) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292748) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 13745439023113) (lf 15435874311) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 999917878962077846) (lf 2040025)) (node (node (lf 6375596059) (lf 13087719478) (lf 6375596059) (lf 6375596059)) (lf 103916399599773) (lf 1135028616763637916) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005338427555) (lf 16913465468) (lf 127005338427555) (lf 127005338427555)) (lf 44535120453641) (lf 136905372803303)) (node (node (lf 84672462880915) (lf 3309935) (lf 84672462880915) (lf 84672462880915)) (lf 8707709974640019669132) (lf 53331750363153) (lf 1076488969238724782)) (node (node (lf 14563942553) (lf 109961363914776) (lf 14563942553) (lf 14563942553)) (lf 3691405347) (lf 12691792317210438467608) (lf 1711436586065690716)) (node (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (lf 4362592287) (lf 1843297) (lf 3326231)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047604256) (lf 9445746397716005191840)) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (lf 15637749925) (lf 1695949) (lf 16040960235)) (node (node (lf 83572884127876) (lf 3506557) (lf 83572884127876) (lf 83572884127876)) (lf 12819226791) (lf 679955) (lf 9445818464107210014928)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (lf 12953510041) (lf 14967070875) (lf 141304224555201))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 16644636744) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 1892455)) (node (node (lf 2214731789) (lf 3342687) (lf 2214731789) (lf 2214731789)) (lf 129204227498147) (lf 7315628109) (lf 8389501005)) (node (node (lf 84023517546408279781031942) (lf 12482723847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 1531274456746983444) (lf 13651140118577370775602)) (node (node (lf 6936696433977169445004) (lf 102266124582956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11585104749883086422042) (lf 6241755165) (lf 3326211))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 130857387475110)) (node (node (lf 14027071633) (lf 3424615) (lf 14027071633) (lf 14027071633)) (lf 103915728511147) (lf 647239) (lf 62129856897071)) (node (node (lf 10330320810210796666888) (lf 2031623) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607917) (lf 122060220711062) (lf 8389615723)) (node (node (lf 86441664369572614550798358) (lf 117659958689846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472877) (lf 53332690001951) (lf 3211535))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 99135754491495030974873608) (lf 136904835915945)) (node (node (lf 1677893651) (lf 3441009) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 101553901283135817486237712) (lf 62129856913457)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 2523186) (lf 136903762043081) (lf 16980353213)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 4228341807) (lf 53332690018337) (lf 3473689)))) (node (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 16107044931) (lf 88521223381137) (lf 88521223381137)) (lf 175926222913568) (lf 843875)) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 1925327) (lf 1941613)) (node (node (lf 17044108140563) (lf 3408255) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 5973368901) (lf 9445818464106941382832)) (node (node (lf 85837127537679366701088780) (lf 11274838056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16711606425) (lf 68725987057755) (lf 141303419248833))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 11476967587) (lf 15033172047) (lf 11476967587) (lf 11476967587)) (lf 5167980613) (lf 108203214782563847118798918)) (node (node (lf 5435957257) (lf 3473761) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 14832771277) (lf 139104396091627)) (node (node (lf 118208171532435) (lf 1105987) (lf 118208171532435) (lf 118208171532435)) (lf 91880723694654925561987088) (lf 103367511432038939215151174) (lf 974935)) (node (node (lf 8117414155484147122316) (lf 123156845821996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 104466222637226) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 98531217821735768159698950) (lf 7047274537)) (node (node (lf 1812111379) (lf 3359083) (lf 1812111379) (lf 1812111379)) (lf 130303739125925) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 10330573015638421438472) (lf 85772107743256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 132504104607889) (lf 5973401625) (lf 1007707)) (node (node (lf 10671579287) (lf 16644489270) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 105784551419033653416149022) (lf 3326223))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 42334217707533) (lf 42334217707533)) (lf 57727649128487) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 1946361877) (lf 3359091) (lf 1946361877) (lf 1946361877)) (lf 4228243499) (lf 132506252353741) (lf 13577312605488510992464)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2523156) (lf 123709622395033) (lf 7986733119)) (node (node (lf 35736342732817) (lf 12885549120) (lf 35736342732817) (lf 35736342732817)) (lf 96111964126363120197550110) (lf 53332287299617) (lf 3244315))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 131954281152576) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 12986944727638820388896)) (node (node (lf 9887797112474236461060) (lf 3539277) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 7449976939)) (node (node (lf 1946329093) (lf 3187075) (lf 1946329093) (lf 1946329093)) (lf 11879702699) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 120409073885339) (lf 109961632350236) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578646) (lf 1117012018962432152) (lf 1720442135247568958))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 16913031292) (lf 123708011454621) (lf 123708011454621)) (lf 12953559217) (lf 7047241797)) (node (node (lf 1302673) (lf 3227993) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 1679437) (lf 7315742765)) (node (node (lf 47832447000599) (lf 10200743943) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446959) (lf 6241853461) (lf 974899)) (node (node (lf 88521223397517) (lf 117659019165736) (lf 88521223397517) (lf 88521223397517)) (lf 105565331456152) (lf 6510321741) (lf 3187075))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 94569275629730) (lf 16107823216) (lf 94569275629730) (lf 94569275629730)) (lf 5167947781) (lf 131407277777095)) (node (node (lf 9731940489) (lf 3391845) (lf 9731940489) (lf 9731940489)) (lf 59926403964941) (lf 13758931085) (lf 132507057627309)) (node (node (lf 7896026205551489900678) (lf 14362402902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132503030849709) (lf 122610110881991) (lf 17249018073)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 1646665) (lf 7584161833)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 62128917192781) (lf 1080995317913796814)) (node (node (lf 10268876937) (lf 105563317338136) (lf 10268876937) (lf 10268876937)) (lf 417827) (lf 6510288921) (lf 1711436586065690716)) (node (node (lf 14966841503) (lf 12482895930) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 1008928926708908190) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 13423370312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 860289795624386718) (lf 141302345474257)) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (lf 11342766245) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 120409073868947) (lf 131951865233436) (lf 120409073868947) (lf 120409073868947)) (lf 12282290327) (lf 104576584825608357357961242) (lf 141304224751809))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 565315) (lf 195720049868868)) (node (node (lf 1433759) (lf 3211615) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 6241755205) (lf 68727060930637)) (node (node (lf 84022336846697872777953286) (lf 11543085063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605713) (lf 1531274456747098132) (lf 811091)) (node (node (lf 103914654638221) (lf 16644374568) (lf 103914654638221) (lf 103914654638221)) (lf 136352328122520) (lf 53332555702301) (lf 3260675))) (node (node (node (lf 22541666164741) (lf 3522871) (lf 22541666164741) (lf 22541666164741)) (node (lf 30239321546787) (lf 16913129596) (lf 30239321546787) (lf 30239321546787)) (lf 112163609419970) (lf 1071984270166769830)) (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (lf 1351139264859291660) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 18143619768329) (lf 15436144742) (lf 18143619768329) (lf 18143619768329)) (lf 97318390276241) (lf 122060287959190) (lf 17249018089)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 1826911) (lf 3195149))) (node (node (node (lf 110512261177481) (lf 3375433) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 57729796874249) (lf 132506789404873)) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 62127843385361) (lf 1974385)) (node (node (lf 14563877001) (lf 10201194520) (lf 14563877001) (lf 14563877001)) (lf 3691405331) (lf 123709622509769) (lf 208915598770268)) (node (node (lf 53328528793629) (lf 126456320278586) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148527) (lf 53332690051153) (lf 3375385)))) (node (node (node (node (lf 1597603) (lf 3326247) (lf 1597603) (lf 1597603)) (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 175926223028272) (lf 9445746397716005126304)) (node (node (lf 112710479093893) (lf 3490133) (lf 112710479093893) (lf 112710479093893)) (lf 11879653513) (lf 1794253) (lf 15906726059)) (node (node (lf 85771907383428) (lf 3539325) (lf 85771907383428) (lf 85771907383428)) (lf 16040452263) (lf 6107619411) (lf 9445818464107210014896)) (node (node (lf 15944730714125) (lf 100066832859176) (lf 15944730714125) (lf 15944730714125)) (lf 16711688375) (lf 122060556427418) (lf 141303956250849))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (node (lf 6644097059) (lf 138551887888456) (lf 6644097059) (lf 6644097059)) (lf 1614019) (lf 61029942616103)) (node (node (lf 5435957261) (lf 3375457) (lf 5435957261) (lf 5435957261)) (lf 129205167038635) (lf 7315496973) (lf 8389500973)) (node (node (lf 118207768879251) (lf 12483354682) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 1761367) (lf 2072825)) (node (node (lf 8117288054694580748428) (lf 105564659515436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124557991190806554) (lf 8389369885) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3277119) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540153895) (lf 16644751446) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 1908841)) (node (node (lf 14027202705) (lf 3457383) (lf 14027202705) (lf 14027202705)) (lf 97318390292621) (lf 778319) (lf 7584210991)) (node (node (lf 10330573015638421454868) (lf 2031751) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 132503030833297) (lf 1777753) (lf 8389615707)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 6510338079) (lf 3244303))) (node (node (node (lf 1155085) (lf 3490121) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 99135754527523827993837576) (lf 128108608430249)) (node (node (lf 1946329107) (lf 3457393) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 123709085556937) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 20669939732) (lf 119311441666201) (lf 1153060608667254972)) (node (node (lf 18143888220177) (lf 12885450816) (lf 18143888220177) (lf 18143888220177)) (lf 4228341791) (lf 53332689952801) (lf 3490073)))) (node (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 16107724912) (lf 106113677893785) (lf 106113677893785)) (lf 12953575601) (lf 876643)) (node (node (lf 253969) (lf 3424599) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 1794243) (lf 7584194667)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622125) (lf 6241804357) (lf 9445818463007429755056)) (node (node (lf 10478164982626875818004) (lf 13087604776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953395353) (lf 53332555816989) (lf 1157563659344281824))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 15034081376) (lf 11476983971) (lf 11476983971)) (lf 5167980613) (lf 108203214782563847118798886)) (node (node (lf 3288604689) (lf 3490145) (lf 3288604689) (lf 3288604689)) (lf 837765199746654370) (lf 15906513101) (lf 132507057873069)) (node (node (lf 118209782145171) (lf 13422362631) (lf 118209782145171) (lf 118209782145171)) (lf 91882494582086001678942224) (lf 103367511432038939215151126) (lf 974903)) (node (node (lf 8117414157133615890572) (lf 126455380754476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104466222637210) (lf 139103053766813) (lf 3457285))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 16644833376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 3422724115) (lf 3441003) (lf 3422724115) (lf 3422724115)) (lf 130303739125901) (lf 1827023) (lf 132507192090855)) (node (node (lf 10268893333) (lf 92369177608216) (lf 10268893333) (lf 10268893333)) (lf 7084346957107568115856) (lf 53332287348809) (lf 1007675)) (node (node (lf 12819095707) (lf 138550679928886) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 123710025195735) (lf 3375377))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 24740957888517) (lf 24740957888517)) (lf 57727112241161) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 1946361877) (lf 3391859) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 132505178579089) (lf 13577312605488510992432)) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 136904298930329) (lf 7449862207)) (node (node (lf 53328528777233) (lf 13893107776) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405495) (lf 12986944728738600517712) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p2267088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a6265809a984f1d642d8876a9107220c2494c2586ee2b140aa4c238ace041460f4ac38cce0a3241dc567020a16a40ae8ac31075308616083c497cf187432e8bb917ce18b260fc15d183b2b141bb4c1b86c60e2260cc30f0721305e6098b790ed5305639687310eda232c3164c138b5214ba608c72b0a5d303e1b183749123048c08f8a94907720ec4488c0d86f21ccc2974c0b8b9e1552594cbb5103f2ca440f4c098eda301e5bc852e980b1da457387069807049c3a283869803100c1ddc18107752ffe22b864097fb0d4c1a280b0867b0cf4419c83301452fee465862a967307ec30348cb9672232a3fcc6a90ed11fce48287f28f8b1f143fc47d58faa028a5fcca7f10e12fde562815c97eb115c5f9c61d0c791f063e0881e97e3028c44489070fa52076482881c97a303fc5e84a99953220725f7c24d08aa194243ec87d09252fb60fc841897d72b0c4484be98c662f9e463881a97cb04ec2a84be38be2055a5f0c4410cca18ca5efc04b05192f762b3820702ad2f6e0858bd98b562f4a5ebc62f0e5e14c25e9c56517a52f562208b1c97a7110429a4bd183f6016c0ae4bcf820a14c25e6c3d7043e1ddc26681be97970d6438f487f8cfa1c7a3d8c4930f6221fa5e4c09905dd2f1e12983ef07090b3635682cc8fef23043fb47bd907a20fc3de87c11222232c5e2c76d0e5218b25e1c3cf056e0bb2115c21904552f0633584eb08f12efe3a1825707092ef601e803f07112eee31687290ed12ee632e825705092bde396872715ed2ede12b866305112ed6082837c9137246c44d424b87fe0efa123c2470016092a42bc7d911d6215a5d9c64905312ec635e8714975f1b7c3254bad8bbe152a5d5c1e908312ea61f484169233246448d8838974f0d2405846378c6e1e0a5d2c35d069602c243cc0d3061a02c23d3c7a710f2124a5d1c13b16852e8636985d30f0d2e7e1b28374973b18743164b9b92121ea25ccc4650cee11825cbc7530ed12e561b2837b15521da25c9c90512212e4634a86e906320c4c1de4b8f8e7e0fa4369866114e92e3605d80b908352e2e0f085950bcd2e26288853e970f11dc05e84708f1304142b483770e6614c23c3c7890e421e1a5c2c75f07612e0e393872d0f092e060488b7096ff1ca43968b7d8c5e2dee548837496f32444449c90511252dde39f83f3070d2dd6396876a96e7178c0584b71900e02c45b7c18108160efa403c2af100d2db628985a10a652dae36986fc96d3117c2aa4b67830a03b25b2cb210e0d2d8e43d8492900f10241de47c38f86201a3dcc7b9112214c25b0c2b307851ede3f684930f6e220a402c2b90779066e402819a965f10045974b5f8ba61e125a7c3bf078607645a74b5d868602c2402ca8510092d6e27b861a96b314042be861a96af2b844854b558b52181a5a9cac10a612d46560837a969f0c440584b4d960e10725a5c6d30c7d200e4878802969310745a3cb0706f92d16308861b03b608c2435c8eb10d52d0e22f855096831d4c59fc6b70ed12cf63ac876a96771ac4592c2d1164a1da259cc8f912252cde39b8a0a966b0064599c43708721232598ca910c5d2cbe20180b0965b232c47c889496570c2c0ec80b096531f0441f4b278b56068c40287bd107a224c1bd87330a652c96489882f91f220ba591c7070c662c8647988c7921e231a25dc48f091a12ec2294b1f8f7a22ea58ec5110a612c6e280879d0e3d2c662db876c962f117c3284b158fce24243fd482b921e20aa589c83d120a20b2588c60715d72bac4484b0f874225ea586cb0d069a0d445034b0d936e0d644e04b0b874626ba584c41506e70dcc583ca7f10b92c164848824960714042474b018b0215f452f4aff874a0e7c5044afd8a02186a464c90511912bee2c0857714ad2be61ac871c95ef2b2c20b4af595c222da579ca9b10312bc61f98784908b211448d87ee95df028c24987d5121221ea576c17301d922fe46088be921b18044868aeb921e22e2574c85d08392b9e54f88f295cb2b844784acb8f062b2c48c48d5920a2352427c7c5109d2b8e2d582010c012b8648d891895bf049c5164add91aa241448f40eb83ba03ac0a14adb8da61bfa56cc5d30c012b5e2e7878095ab247c424c90510912b4e134865095a3247c567c905113d2b360ef85969597246c42d4ac986ee210e3e28842958f0564562c83b1587243c3f84ac1912e210255fc5b70ed508ae11580b091fb23f439a4abd8146017c3e989070f8d2aee0c083be957316643b34ab781220bba55ac86d0fbb028c3db87dc9567024406c4ab18d3a1db2557c57914592ab61b2876d15570ddc554ca851221225e3e18896954f0d941bb42c38096036211ec2ef05d608f41614aa595421062551c76b1543217454fc90f12192a7646288d19236234254dc91b10892a66482885e952f068c0cf807f02ee05d454ac00501461ea448487d48f5b00143d5c7ad0f552a4e3168a91907e2a3e47c88ca951b0d8c1bb48638f8a218a545c4170a5a2174544c90f11212a1e00284930f56240c43e4a858f7a20f2541c7590ed12a06283835b0e3929fe487883a90671f4c483883294fb0f341dc82ea94f7089410a80b094f30f4c113842c94ef110429644a18942006253ac2570c7e1cc41c24a7384ba1b5431f4a71825a17541f3853f0e660e1a2d7c4e70b5e181a537c331082d) (ReplayFast.packedGroup 6 0x32961f9873f06d62ddc6518384989b03fc0ae8157009e015465285ab0c0e14d4269842f194631341c24ca5942e28f45b88ca384a632925b1c05b19452a5e00b80151165200e1b587ef0fe22a6c4288803070a2d8c0d1824f00f62a5a654c29d1529329e02a804f06d62a6c428838516c632961278890994705643f78a9b16ed325e196870698ef135455a845c989f1cdc51b4b99853e2e125cac11b19412dc639f838496c70dac129829d070a1c841d84a27879a02441734a23864e1a845774a1f8a06036250cc363120228561bb8a0f94fe211a4fcc5df0b2d2736036850501b1267e0c38c4e92d70d9c1b487ac92970634125491b91f20efa487c18108160f02031c06301b124261e3834506a60eea483c61f11f9241631088fc92071aa44d643bb965e0eec058490186c60e1a47fc363070923e60c7849e91ef0bac17386bf002e003412448eb93fe0adc00689ff05660adc00a88a891d30f345b848e18eb22e5246fc745192d00664a9801891bb252c46e48d792b6235a460c929118122ce4ab88b2915724cc45548a9927622a2453c947114d228e49688a290b3250442c44a589ba2e6221cc0490871119626e846488c31374230446389ba118a22ec4d508b9116e26a845a88b3135422c445d8862117222dc43108b511662188458802f005c252400d801a129200ac0150949006650f801891bb286400c48d7944e0062460c96b003122ce51180189157273400c48a993f20062453ca150031228e4cf801890b3283c00c449f893e006221cc439003110de21b80188f6b21643da481790b2205a400c85910011fb642c87ec8fa321643e844939166124a051c8b3014500164598004911722cc44547af91d61eba443c8eb11d1221648188a69027240c40947e992061fa2434c90310d122064848b628f5324243d44865921223823e7c9090f9d1efe48387be90472194411483190ca20c2012c905004921ce48288728fcb243c3f247e1921e1f82429c90f10a51f5e46087d690ef23044514875918221da3edc8f90fb5031647c80c48f6723e43d9480f91f223da406c8f911ad202647c88748fc7246c3f1458f9236163a11cc91b0471039648d80e48e6b240439a47e591fe1cd2349c8df0d251f8e46e86928b1f22a42c747e19156163a25cc88509711f7e44384b8892722042494239901a08e23edc80f0471075640481d481cb1f8c07247d78fca0392062c7e101891f4e3ef80c481471f6c05147bf8fa6028a3ddc7d7014500963dd80248f671efc01240058f6600123d7c7af00091ed63da800498ab157c63b4b81879a2e025e8cc5318a9224601e8890964f042c5934a718e8a29c2412c4d910492e462b28bd0966713845c844bb966612ea55ec03b1579325e2ae8c96979b171c5e64a738e8629ca627c3ff189d32862ba8b4297871b045e14b9988722e625bbc36b16ed098e01f826284bf00fc12f412f807a04ba130c03f04c113d626984f48dbb136436e45dd89ae177202fc03b00bd017601d805c88bb010422e445b8082116a22cc04108b113ce26984f2826b00f409a4133807a04ca098c03d0261099e338826690f3138443c4075808601d2039c04300e5143626d850c8a17136c285450f89b6143a284c4db0a1105160228144828701140a14147808a051a13ac04704e909ce023827284ef011c13b45e789be179a227c437089d114621b84508dcf138437346e989c21ba2375c4e10dd517ae26f85ea8bd3137c2f4446588721192230c43908c11bb627086ec88c710e42314c3f862630fa5c5c4df171503ae02280ea993f1b4c64ec61d0c7d326e608876a9933117c3254c978a22049c29f4b9b8fd61f663ec80a2972700145cd87e690af16dc5c943fd90ae0ff23d4c7a900093256429890f1239324e220847699231bf438386d106722bba647c2b505d132360b380d896570ecc1ba883910a3246c42840d381a62caa645c7310c593226398837891fb246c47e434786ae0d1c0584c8785660ef2559c06d156521ee15a82408f5705f400287ab0ff9209624986dd10f6242447347fb8b9e152a001c9090ff620940be80030551321626484cb05d5320e3b58c8195520df2603cc070ed531fe1e68c7d856e0ef263dc5db0bb22bba63ccc670a59202e40580a298ef17fc234853c8417028c105880b8fa6241c4054c758152029c2074b9382162e4a639c7530ed5154e22f855298e3046c025817090af215c05147d991d61f62637c363177d31862c983be956714145594c5598aa3182229c43708a531b622f854a98d70de440f828498d3078c0764c678e5e148c3174c658a2214ba631c6cf0e3920f63a9883c98c31c7438f84c90d2a1292600c3c91801317e2c8854a98bb130c25e848695af1b3c56b4407880e10140584c5b8876121a62cc3c91301315e60a87bd06e9315621b8439090d3116622863098a7138426d871c98a31c8c3164c4f87920efa626c7250a5d312e22a8c498a221502623c7210ed52e4e1bb883d907a2e4c3b54c4588761242621c11b1883173c2a74c3f8d320b0261ec24305660b9a61dc24304ca0acc1204c39830a06e2133c2670dc6193261bc7530f0930d60488c3497032dc45c08c35843a06fa3d2c9070f4a0012619c2f50dfd30c622a85408f97240c3e54b1f8ea61d9a44fcb1f113d30be2b8854e985b0ddc615cac10a5d)) (q (ReplayFast.packedGroup 6 0x21023dbc97b0ace1a8c1b28105149228843bb869d0cce0de4420883f112e2a3c5eb8d211a4618b422288830c3a188440b8d148d4725ec0828d1914d21e4c3c88a0919de297a2d7c1fb0b561fdc3e18897117e16bc0ab819f0a5e34840ba81770a22047409a86a30f6d34664bd8d1913b9349607481149a3304145b18a090f2a297c2b3836514922554510866706f220e4420883f15c21fdc44b88bf151e01f45eb84451a4234641928d231106020c3ee81f307ee181437b87869a471a7c68ec61f0c5934661bc88410fee01f441f880f10722b843338c6b1a3209344418d1f1a3a046c0ab4d218a26166c2974d1f88460e4268ec1f30fba0c0436b8d1b8e0a17dc3c34d198da21a7c37f4d1787ee1e1268ac379107e203c37f8c6b0606098a5b1c33716c62a9a689c66f1a251fb604284f5026a1fb44464cd98906117c3098a570b9e3362689c64d0ca21b3c22f87830e7a295a688c1730b9e165a687c285049a1932686c0af014e0d82685cae50dfd3426025815c9a0f0f8c6554d058c5e233c4668843112e0de43998bce823b2ed441f882f1082332c16882cb010a01fc08e4d03912e2a3c54b4d01849a046c1c8411d820a0d9414f829d054621f444187ad0fba14540bb811d0fad330e4ff8cc299ff15a454b4cfd93e219e44f24cfb8ad2110444b8a8f17ad33e65538a7f10ba33de1f1841899eb00f401d815899e715a42ae8a2c99e32f3c01084b3010d2d365a68aa699df0f8c553820719db2c1c20c4cc999921542673c73b19cd33ae22a86cf0c9533a642d8ae10f0d339e434896b08b20de431e8ce5901a20fa671c3eb07da1eea670c61d0cba18b266fc4f50f4e222266ec8c710e1336e44a8a8f0c5d336639e878499af1d7c1f1880299ab274c00b800d002a22aa668c5ab117e18023f7c89b0fdd2c8659086fe999305042f3854a9977159c07f85ab0a5d329e3af8802994b1d7c3ff4c91862e1ba2626c0fb021a2a1a60ec78115a214f2591c32d0d5a13ac5914bf9888218ba5f1c59b0b4e220a5b1ca7f10ba2d7e1f1841695b7231c4798ada90071cf45af47ff8e761b4c3c14025997600944be89f514da200c3ff4b278f7621a422d4887824e14442b388391082226c3fb8897110d22f62ba867308be12340258651049a0a221c1c67308be15d43288551049a046c1c1488791be2f8c29747ff820a0dac39f875f07e6221c53087ff14d628545df838514ce093433688bd124a1e0c564c6cf0c992a5e334844117ad22f61b58ac8910f0fcc3af873f06d6221c30a85cf0f0a2b2449248878aae15c42bd8a59146e049c5b1480394da282c3cd879914c229ac3ffc7ff020a159c1f9836b18062efc5bb8a5914ce046c6508a3700b619ac2758bf88fff04141b58a14804b009439b89f2829719cc326402599761cdc1f98a09004a25ec39f875f029629a43e989c3173e20e44208a9b10a22b843fb8897117e1e1444387828feb077c0f385968fa70f5425cc6c50eed052e3af873f12f62924510836b0296270c1968105173e286441c883f024e2a6c5708ca70f82295c5df8783051a29943678cd0888f003454b414b86d60f543bb8105142a12e203cc69d0eed00964bd8a4912aa2884504836b0f2a1e4c52f8a690e7e1d7c2b38cbf020a052c03c8b9f132220e442083d7004a2b843fb86a30d661e1403e8082829704141b5875f197e159c39f8a4912aa28840a58a9b10a22b843c287830da21f4c2e8873f11fe093c5bb8123023e1d7c1b58ca501060edc040844703f62c9a3e9cc1d00f90ede05187d910521ffc154817d076d12e60828a4906d61a741bc883f0f822a3c664414b820a0dac062c83906f1020e2e885d715dd01f602a820502b901e62b3875f0e7e0dac07f81fb0b5631344018157194e0572012c32d06d61d7c65f85670e7e29244aa8a210fa62a6c5708b77070a1e143c1811f049e1744368802501de040c0a5814d037e32943da807709e2220c06285a7117a181a012cb77023e159c012832d00aa0814278815d0fea031403e8079150d00965bb8123194a1f74027888309ce169c0418447004a12e23e9c32d06d61d7c65f873f149225545108c9101de03d408181bf037201dc0b987d3108e214c1db829f05461ed43d68cd48fa72ddc652814b029a13c43e94cd59096212448f87850ba2175c44187bb09ce015410280c4992329244aa8a211921334e02d866b0519334632b866b0c96117c51a4c4d8b5607ec65f85670e7e1fbc44788b7189a16bc30086071092174448f87830da2175c2788aee999f05740ab80551121324647888c5111e2064333836b0ebe32fc2b3873f199218cc3168849088a1cbc48f852f0f0a166c2eb85ef1921333614f86250471039628a811f01c9332e195807b05a1221e39f88ff04a62ddc091811f06d62efc601875f170a0ecc15186dd110e163445887ff0bba05f4626c5670bda07ec6264cc98cce18cc217844b194a015419c828c998f14542974bf988820de45fc847a998b110433486329987005c00a800d1151330622f86730c9532fe39f82530dae0e1465ecad50f0532ee208837f074d32e653f885d175132de42e8cb594fe0dd2659c10506ed32c63568be085c7024404c850b0e3a0b8c38a48ed8d1e028c47686dc995f139c5774c938cd2324a656c00510520aa258ac17d162a04c2655c329082d) (ReplayFast.packedGroup 6 0x2e9a6f0c3e91431377e1b183e9070d377653f8a890f11341668287310e5e2d4c1bc4ddb90862a326ecc84306f9375e22c886910f92ad631f863d04aa2ad422c4dd58a0212426e9c80d1095374639687829a3b1a9c68e4dcf8a2e14645434dcd857a09026e5c32d0d5a2f9a6e4c7430cc63724398872f177e369429e4dc98e86095c32088db11b2213c43b8bbf0e6614f2573cb9715ce1bfa6c1c6a9176a20fc53f8a85101e21744888d829b8f173c570875307d21cfc3c24dc586aa0f4c2164dc39b661adc6e0ca8f12261da26dfc73d0ba61e026dec6a91b771da46dccaa906e933ae39e889b15c214f467587809b6f15942d4876b1222232444984410cd231e663c8bd29b6b016c5db4db38d6e18b26d8c6510c960c5c1394daf8a622fac0ac4dad8f2e14042bd861a9b570ecc070880187620ecc345817d1002220a6ccc79d1b3136a628985a11b361daa6d3c6b1065a30126d2c8771099368e4de83d31315368609f8b42963b157458e4d9d8ace16a46ce87669013202444a4d9f8aba31925aac56709e208145aa4ca58ace304a56ac36b07e62efc56a8ca49b3b244444985349b372444449852c9af728f46bd4d998a0215bc30d4d97945e117c5284ab786a62ada6c1c3371b061bfa6cac5150a61362e6bc8d8a87c307140e8860083870f840e1841891cf2c1447386dc9b270c0c17c82849b2313cc38241c383860eca6c7c2f910492f1e1b58bc687e30dac09183f09b1b21f431087ac96c722046a68b6315dd362e6c48aef03e20fb420c4d8986460fac20b4d87960a1f526c2c26f0c99360e6bc87690ede107420b87550eae16cc0f8830515dd0bf61d982fd0551056e09a815a9b030fcc3c14d7f892623926bec951143a2bba6bdc949142e2bba6bcc335040610726bbc1f30246056a6bac1cb076535ce2d986af0ecd35c626984d70bfd35be26984d90df935b6310862c9ad733d46978aee9ad3015c0ae4d67913615026b2c24f0509328e1c28ca3070d358e10187ba9ac3013c1464d5f8132133a680cd0105150fc61f88386969b348c5a686ab11012fc65f884f291af293c00b800d002a235a6aec2070831356e1f18d59866e105a6abc4e30c2535564218bb49aa70cac14641f780aa07dc0ae4d518d8a1b245238017001a005400c4d4f8a02185a6a6c3fb07f21f526a5c96b10f935263d68ce29a8f349c2978d45915a16e26a1c03d0076056a6a0c4d309b21c1269fc4ab095214d269ec3250e0a0c0c1424d3b91061ed41b889049a73134c26b86049a6f139c2d385fe915b14bc25785308b731ec445685b89a6b1ea44084d338a2605e42d18d270b1d34c669385dc9a5f10cc21785309a5b07c41f084189a570c8c1ef84169a2b1d7c6898d1502ad34a60f881d102ad349e289858b0a5d345e289859b0ba2163a5c9cb93026934563af81d11a2d344e0e381c90f09083e405820e99df136426b878099b310cc21a88fc97db0dc45f64cd18ebe175c68b4bed8c42319c47e4b918ebe0fd45b1c6d70f052d366918633088a2202012c02515fb26c43f6c737135d10164d284048d47041467c4405801a005c00a88a2854b1d7c47e4025804a10144ef897d13ea29b43518105072e282c5538841107e225c54782a516be28da152ca6b020a1fb41528b4d15fa29825a6c10519dd0a960828aa71082225c3fb883f06ca293451289590aae15d42bd8a5914c214441038d2117ba01f42978b4d02ba049409085a70646013c13d87d50f52220431082a50fb52d7e0828cfe8fdb1e5c6778a608d47277c4fa897d020a0e5c35147b786ca32ca351cb63141516be4098262880b009439b89f3080a29a4351836512f604144ee875f0f6e1fb41bb8a7f10ba16bc50483e306522fb44e183d913211fb618e81050eee1a7436289c306f20ca441c8841107e28245708897151e10b467f83dd071628d46898ce114c91ede2028a690d460d944bd81050f6e0ddc53f885d0fda2d7c50447ed92f616be082836506ee29a43e983d7138626442d78a5f107e2a3c420889710722b84421875f14d20d940828a2119fe28d428086170c36173c2ab856f14ae144439e8bcf0a5e1cd43c28781095e168c30e861f07ea20922d7c3d7132204141bb8841117e225c3e187f70ace16bc03e8b91197607ec2d585d30bae14540ab81a30fda181a3dbc75f06ca04144ab8a4b1492255451087770d3a1b1435e86c31386111c1bc8589107220fc08e8851105e26441688077037605cc0c183b307ba0f8c5048ba5085910164bd8105080a2d8c50445af8ace04141eb8377132221040fd8cd0880b1bbc351836512f604144ee895714961d7c2d78a5f0f6e0c7419689c307aa1ddc216869d0d820f74202840707161ba41bc8839107e2b8454787ff17c2299451a864d0caa140c66c47b786ca041468a83d507ae0ddc4e18991107e1f0466987b69a331b4c39d87808f6f0ddc41f880f151e20bc33386ad0c6618b43838ccb0f6d34561b281050eee1a743338379107e1f04547880f1586334c319862d0e0e01543dbc4450c3a188468a84f3111620522d7c75f0dde1a8c1b2897b020a27742b385af063a0cb44e183d50eee10b436083dd080a0e2c37483791072210441f8ae1112e2a3c3ff8803152e299452b8a3508be19522d7c97b0ace0d940828a4912aa28843db83d507ae0ddc4e189910b5e))) (q (q (ReplayFast.packedGroup 6 0x271c1b18cb3150a244441c8a9b126e266439b89f5074227844f88dc70a9e046c4f281e9082618541c38599188d27c639b89f50f2e39b44f84df390f21cdc4fa8c258b522fbe2b389e696bf21e449a89c7158f15740938a2386c604145638cb293df1b6457746af86761abc51149e590f224d44e38363020a309249bcb5f0cae24dc4f786731ce2279254ac253049e2a525afc935138e21e45af81270e8a37cc49b89ef0aba041454688391536226c1c48bef18912d7e49b89ef10f224d44e38279029227ac0828a8d108220fc44b8a8f16be2794339857508be2d0c6d8854b002638fe0f281429be724d41b189c6926f21e449a89c70e6e27d43a182571be624dc2ab857b0aea27b44f5812706c638fc6fe8388926f197449b89f1126a271c43c873713ea04145468a9119f93a2621d804b091924de49a89c706c637cc12b87430c6a21e413c81490e6e27d449b86791d1227ac23281271cfe0e244f688470ac22a2471f4e89926a271c1b182570e8621e430e8105151a20e454d88d107121904743c11b1ce711542a84df39ce627926e9c7431be522863a181270ac6115c45085410e661cbc1c48dd30c8122863a188a51142213c40683890e621902742c8db0c813a0e43188a49d0309343284e7f8af61e5c2808487091e00ac03980cd019e36b430c8e7b8b222f4257ac78515ea1802739c6631ce321e42b489829a17342c3c14e6382b203d408187a893c7168457749658ffe1b4c6854879926a271c39b89f513c62794738899912ca27843a983e910f2195c33c867313e227bc19b87ff0da61aa46854879926a271c39b89f50ea6278c4f28e7b13de398c73989f110f239f672f89170ed539ee4b289e1126a271c73889991cf3095c73bc3e90e7e23fc73ac84714fe303a739c935138e1cfc4b289e107d21cdc4fa87531ce226644f189e51cbe24943c186cf197a117c4f5880313da19343cb824d13e223fc19b8a9b10b62ea265ec73f0ca2192c12686cf197a23fa4b2c3a312c939c61d2896493c725944f183a5133133763158cdd08e12fee3b7872f17f539be54f8e6d8d522e5a735c363196d39a63b58769096a167443e49e392ca0e8c4f14e678e86095c5db846b0c81278e4f08935138e1cdc4fa89e30cd211046078b7f107220fc5428ae1151e217c48886330c5e1ad435286a90e4618741f48c370f061dac6c4858b104939960f3854e9b6f19a42208b7f1b6d398e49a89c70e6e27d4730c3631b79397e4218c0e9cbb0cd472dc2090839396640688949caf03f40fc8bf797ee0df26ecc37d06ea0406080896a9b071aa4561881b14fe231c645cc8b06e933f63548b9c98571ca43b349e7820a279c594c9171222210c4498c0c93cf04145ba876b19661cac61549b59bb222624c1c4411a0924d63a4873713ea24d44f189e707360e5c1ce899913c225945948bb5108220fc44b8a8f16be279467e89f110f22ed454289111082225c082873713ea360c72b831d169121e639b89f50b3216a42db89ed130621e44da4e578ede1dac34e872b0e3e329428089ec9b071cdc4fa81e9040e27b46d6859918e533f63338d8296530e744b2839713c20e6c4cc8b2919fa27ba72ac5990a5d33f632b873713ea18745da8841107e225c547862d16be1aa467e4b298cda19cc4f88b2913c9393e3548e4e9ca723247264e518cca393e2208dc09c9b24445cb4dc18c662dfc6e04e4b8cce0a12724c6a91c61391e5a9837c8a2f145c2ec873d0da6115c60e4e4387d60fb457746a18d42390a722c32714462bbc721c7550ed1390636b86d115dd305e2d48c169c7f14440828c12921b24343b54e3d90860dd271dc6750ca538e63528b969013202423d4e0d9c1a22e2594cb291bdd38de36983eb04aa1ffc56e86429c6b036c0974e33917e31542964bf38cb21cec3698bf2993f196464f4bf58e7a1b4c5fa4e31972e38be6aa891693d309bc1c849b58b3215ec2808dad0c22076c2e789b50b6e260a4dac9e9126e29ec717871d174e0d1c1848999136a19344f7865d0ea618746e14e2f8d9e1b8c4f787530e761e0448e8a9f172d21e649b869d0d5227c428086791b5a1c5438f821510f138b627586049c5715442a581e501ce050a1b9c3731ab938a63ff87290c791bde37b8caf0eb61e0a70ac84d109221dc48f8e149c4f11942ba84629c4b1efc043c7cd010d34de2d3843d1a6e2bae575852c9c3b1d6c70e4e238a2214f2710c3eb064e106a071c0e3025d387e36987ff0f0e1d6c0414e1d8eba2bba2a6c11b0a99386e3ae8780995f13c46574e198e5e18c270bc71f0e2a0c343764e158a7e1cac4014e138b36169c6264e098cb618747044e1189d619ac3824e0f8d5a1bfa706ca890a5d382e103841a9c132274463862e9c0f18f446c88d510ee247c29e8e058e5636fa5b5c8c911ea2daa08ccac117a5044e0898009023121161c4884502b1380e288852f0a7a2a2444e4e01820a221c5464dff90ee21026fec897109937ee5838cb29433041450c4b2d965a14b2682c1051a0937e63958bce9bef23f441c4df58a661cbc3174df38cc2095c36983891ba618fa6f8c1fb02ad372622b8dc89bdf0cdc6694ded938e1d644ef43e787ce37ae0fa84189847081c6114de989f2133a6f1c30f1bc5379e0c283be9bcb300c6d288de9bc31cfc0858de09bc708fc1604ba786b6) (ReplayFast.packedGroup 6 0x339432043738c3a0e941ce89b113be19743a1836304ae190471e88da81ab154451b845508c6153c2e780d50bc61104336895b149e0dcc4d883a507420e6c133897d1416277c0588569020a377439f83e915020df448e86cf10821e2c44b8df886e71104334898316fe25f41d1839d1416277c1b18c0f0e7e0fa441c8a9b15c20e143c582e3849a2b2206aca3714c203544e2823d1362260c4be83a3073a282c4ef8329197108f61d283a1073625f450589df020a0d8c1f4837281ab28dc53085650882173c33680d5047a0b8c082897d074a0e7423789b113be1c543348c0f09c6210443a847088df1b1c35f88d685c71594681837d13620e941d0846e847b29844da89930aca173c36786df0dc62e2c2f388d705c6079c0ed80990d8e0efc0da823d01de0d4468189b081ab28dc53089b51326173c336895b149e16442ca85e5068e035436786e30162024417181bd037603bc111816506fa11be505846f12f90b8e1e683d313ea282c1b283e30f0e06de71e892481ab28dc53089b51326159417180d5036e06ec07783cd07a6340c1be89f5141626c454283e3074a217c6ae897c9e030efc0f385e69dff0adc35f86df0d3511be1038565108220fc3fb8897117e2a3c0ae856508822f5c23786049a07260c4be839d13be2a344208d03107d26d608589b517b13a362d5810b0a2215646164d47830e165a37bc4d30ded2d8e39f8b629a5f34bc6a34d838cce360a404c5651011375e2188dd681cb03d4072418f801e063a62ac5a90ea61dac4858ae11b7e156444d85110e7a174c29e8911112614b448a88bf18aa200c1828b89039e136401e86010bfe03043dd886908b612a43df88890da613d269dc42f1a75391619d8e4496c733bc5b14d4789ae351a46cc74111b1399e69c8e8c9c6f1cec71b4e418cc6399a69ec6671a792c8e3358b22887f10bc21f48098cca202269bc4d91c8132be2698cae952b00fc54a4a758e8629d2699c5651a6d31ee26b8c7a8ec71d8c6994c1d8e7a3072041c4d70105375e26b8dd6962315a45884cfd8cc233f228bc75d0a2d373e2198dce9afb29146be4efd84f200921ddc3c907752e8e2bb8ba297eb19645fa49378d8e24da73fc6791cfd36a63ab8da8999b0dc466640e586de039268bc75d1a2d2ade1e98ab698ef010463b4eb79d9a3ada6e3c66f1b8d35463608d508fa71e4c3e944479496111a713c0491c4d129602484a488cb012423244638092118a1efc417083a0f7c10487ba943f024450f4efb847e09d250ac363020a28541c44ef998063bde427873498b7052425d804b00e636bc0688c5a9d8f0abc1de4e599cb214c248dc8fd1189228615b83c285bb095c16e476f95521dba221c4430c5d0b7633188a085b71aa46e042d38c3a196c316408f8c66195c3264029811e002401b802905b60b4c16e83bf01b2133c0d48190831f063c00980090946246c76383c29deb11042984ef384d219dc58b4dd78ba617446eb4ef18d521d9a777c73714cd2dae3568b6b1dcd3b0e4638ec288c301242304eed87ae171c3bb4eeb8e6e26c2774c903172d3b9e3568ebc9c0f197c3698e06962307ec2d58b1101fe2f62276c4ed0412181a5ffc65b0c3a2ffa734ce391cd110fe21f8443150d337622084570cb6187466e4ee59716155206ac7170e3a12fc06a850a9dc71c7c75a871c9dc32a7431e4809888213ac4048bd29dbf1cdc5304ed78cb21b4c76b4edd8e6e277a64dc56719352b5e22f8c9915ae152a12fc61d0e7623443a98aef0f761a9436c87e31026191411a825e9db71cec1f586db0f053b6622984c50e3d383610085ab1c1925963a986a912c93b5e3548ae69dab03fc2db8c069da713142294ed18d9e193a74bc89712223a5a767c6a91ca63b0a766c7970f36281a765c8d117e53b26454879900313b1e18882c0993716a40828c9b154d3b164218aa69d871aa475e4ec18e7e35343ea8ebf8bae1e1275ec61d0cb218b2706ce0d0c013aee39b897c9c0b1aa43a98e049d731cec64f4eb794061e6452e4e058ece1cec7024eb58d2a1bb2702c6d31216234475948d98ba61b4c75988d911aa21dc48f8e050a7d3ace30e86590c7d3ac675885670aba2942758c9750ab225ca757c2070ad5120e32684830ca93ab636f86549d5700ac2294c9b90822a1444b8911193533b6676837c9d53042c5a38d589d4f16dc6cf4ea59352260e2b4866913053a8e2f586129d4300240098248921b16c44864e9f95d617fa703c4570e7a157c2e98e070e521cbc60e4af98f262be274eca4b0d861af422346538cee117c329456b80b615ac0ae4e9b86220c541204e9981d2165a647c6bf191d3a5e60887669d2b0da407983789d2714c4748c72f0c55167e2cf85d10c013a3e27585fe9b1b187c6c64c89991218ba746c2f70c0e180406181d30f753a2e40987ba9ce30be417a863e9be70dd4398862e926b088c49a4dc78dbe32626cec6df0c9927ce0a789f2926f0d445e44935842602c243cc0bb017a1c1a209c0bd017218120a7c937133221e449a89c708261cfc1d089e107d20d8c50c814d829a053c6768376997339ac5d44c478e7e23fa5afc3510e2d1ac635889f19b722e5a209c879126a271c20989f113c20d8c65c8cb293e324dc1d0899893d711146ce49e58b52279a4b2c65912c9104e5af89eb1be627b42b88879126a)) (q (ReplayFast.packedGroup 6 0xc442128227043e258c1098ba517de20144ec842b0d3a1cdc4ef8769122e210c3db442b8ebe1ddc38d871713be19e433d850b19ca026417541a597de060c10f8227034a10ac4d989c70fa6277c4eb8c9b12c510ae21589dd058a0e84123442b830610ac0d289c717de0d9455d89b313ba31d43bb89df1bda0dd45428911167d31d64e383650d3a1cdc4ef8ded1b752aee0d289c706ca2fbc3e98ded13ba2fbc3e989df030610ac11389d713a624cc1098ba5044624d41ba8a8512222aec34e8b2b8b521db255dc2e917920c4c78741a5830624cc4e981a504462d3a402c66d0c9906960c1893313a624d41098ba516562fbc0d2842b0eee277c3a989dd0742201438b866d157520163a986e3157506960c181a7030a061c0d2893313a624d41098ba51656089c4eb821f03d238f466a86c3098a277c4ee83a1048e31d401c8805115531d64b1804b10752cae15783c1030e069c63a82ea8307060c6fc8b2b03060d545f7893313a62cbc04881bb14fa061c63ac6c70d7e3352595cbef18ea06e40c189c70fa637b45958df99e1a3712595c17306ca0f745954c7593ba060c5f787d313be271c0778aa7150a24441d083a3132e258c63a89d71b5a3c4a63ac5a918e52aee67289d88307060c5f78abb037e024c0dc835d1bf2277c3c98f17085a33540c38c749bf326cc4ee83a312c633fe7178b40957737e44ef89b301de23861be84cd950a24445a041839576271c0c1875f083e0f7478c8f0d01de2fbc1b28aa7107221441d98173037600b404e8499099a130438d871f1e3a1bb433689dc830726cc78c8abb138e3c342168cff17de274c4998ba50016060c4ef80ef0d6e23820c1c7771e2e1b0c66a809d030606ea67fc359132e274c4998ba5063a26cc78c8abb138e3c340778bef1e3e0e8c4b1837d108220fc44b882f151e3c84455802d037633fc0c189cf1b5a275c79389df0eee3c5c3618cd49e4f16a47824f219e3226cc5f7800901d206ec03b809d05a2133435b8f2113bd3c7e78f88ab02220eb278fc10f07592aee49989d3165e2aec78f4f25830e06ea791c5a90a692aee5978abb17493c6e35b8b249e332fbc0dc893313a63c645978181174a3c7a78ccf1b17de06fc2668f211e32277a790c7931dd93c664e38bef037e3c6c26084cd00ee06e44d98f2103be3c34216831d1e313c8649989d3174a02c478e8f1f9e1a10b278ec42306321c6a78dcbef037205cc49989d31e362e94786842d07ba2cbc4e3875f06ca2caa78dcbef037e06e403b81810306077c66a8f0d138e26cc216831d1e2e277c78cc36506ea20fc41786b705a13c5e35e87769e171e1418287809e07100415d83bc97df3c1c2cc89dd1e060e8c4b18f0b17de275a781cf0d1e0e27741d089971e0619e44e789830746258a781c4990eca128c2e489dd0742265c2cc83a312c6041478b857b0a022f441aa8bb51e0626ca78bc3a312c60e8478ac9971e27260c4e74f11874639fa787c71b0e2e19e42854f0d8f322772781c841107e225c5478d9f1e062752785c5bd0b863352784ca8918193c1e6fc89de9e0b1adc5564b1f8d6e2c7a781c6b7130633844e78dc713b12ab63ac8aac95532aa43b64e69855e0b9a720c187077d38f634b83bc9bf31cdc4ee4ddf8fb21fac09a4ce58c3a265c4d9865d1b85202e4218dd889ff2f2427f8028820329fc54f837d06ea0404734420d90160832540cb83177d08f6334828c81ab08f43368a670cf626c433c8a370cae035408d8a8113be04ec4c1897c950318741b1874304ae0e24423884b118e1f044068e410c5d08f606a823d15020e6c1ce838f136225f44c18a37162e260c51b8a6717be20fc5da4bdf8cba18743e08a8f19c218bc34e843b0e3e124418e8bde950308f406a89df15020e8c1d0897d136204144c18a8d146e20fc5478ddf03ca33942a54ddf9362256c5278143174a004c38f869d19c2299c681c45f1b612a064ef80d50236377a11ec0d5023608f41d283a1073625f450589df020a2a041be423d81aa046c4d8823d073a0e5c4be8a0b020a260c51b837d0a02210453087f717b908f64d880d50236277c11e8d030746377e5058c0f15032a0441c4d0393be26c44be8143020a260c0048a370a0a01cc25d8ce588aa117c4fa8a66847b03540f281390a9625f40828983146e1154280845f14c2299c4fa823d136127d632e89f49593213c4674a8195360dce39f8dde86bf1cfc50c40d581aa2d0c533835f0cba26c41b9850115010dce06a8b4314ce0d7c32e89b10a9e256c5278373174e178c540437381aa19e42a884551686299c1b9897d020a0d7c32e89b10736277c1b1854f159227141bc8a8510be20fc54788410fee20e446883a114161d0c30e8a4d144a1c7c38e869d0d2a1b34367863109921314322844b0922096c12e804b184629846d681e907d2055420a832f11212b261a8871f08de177c540c23d14c10d7e06a86790aa211545a18a6706e625f4082861d06be0e841cd8a0b13be1d0c1b183791072210441f8a8511a21fdc547885f0c8218f431686cf0d3a1c5438b8501063a29845ee8207070210521afc0d50cf2154422a8b4314ce0dcc4be81050a9e256c52789b113ea277c1cb8bb50e76187441c883f11a22a3c320863d19c20934367869d07221c5438b830b03ce14141a3835e93eb18743a18257151a) (ReplayFast.packedGroup 6 0x321c34a8b2f10120364284814b14be16a43b3891710862f0654689dc901303bc025806d0c9a195432b8455178226a44d085a910112f067058df91781382e4eb8a2f1e822f825e0c8711c1615945e04e0b939e2aa62d48aa9151937e64638f4b1e1a11044e745c9990a1722686c3cd002224d42008c86965304142d4856716521d9a685cac502ad31460058013037e0e8c08a47c78d3a0f341cb8757073a32843e347578ce62ccc3264613879a00441598f2d00ea0bac4848f2b0c260acc17587570d520c741218765189a3a8c6c28673073a3144650cf571e8d31464fd84411bf1313633386a918fa1a6c1ee86cf0dfe1d4c4798d0b118e31423abc31d140e1d5c3678ea318fa0f74600c41715ee32da3abcd850ce628cc1ce898312f117ce1598f2d079a0bac00885f28eab199c35487290eae1d541de862d07ba233c7a38843127227f44fb89c9189a2a32309c2b300223cb41e682eb1212090c7958d0d0be73c6464340759e560f3459f82b31e5a004c2f98f2914da184c61e82e7136208ec03a8c01072e277c39f869d0746277c4be8143020a260c5468a37107220fc44d8a8f19c2299c3398ca10ca2296422a81ab8aba382a03acb3f0be63ca41e68f2d0c2630f44d88a6b0d3a282c19b80751eb6299a03ac3cd056601d41de8b3f0be63ca4796861305ce08ec61e8a6d0d3a2ccc0f483dd1362282c53583370c9a19cc51b8be1119e218c20d4075879a0acc1e183bd03be002c59f85f31e523cb43098c3d05ce08ec536869d1eb232140d580170d2a26c45058a6b066e3d6c5338f5d0c9a19544ef840d1e6a19cc0548105146e01d4230897d17c215e446281711536046c1b94f5d8c9a19cc51b8983073a25f27adc66715b633827acc3cd05663cb430982e7047630f40058b3f0be63ca45368013037e03bc7ac81149e6b26c479a8a6a9eb326c4535869d16660e7479ac9df1e6a2a34326883f0ce62a3c5f08a368c270f3459f82b31e5a17cc794869d05c2184c4d88b5d03020f0a7a7c4c90375184e18e8a6b079a184a705c511024e1502383c7310e460e12309c66705663d5c383881910362a6c4638ce10c5a299c3918241049a09bc47f89de8be70f341598f2d05d617cc5358e0b14ce3d3c3098f5787ba321a759c8d115c22fcc68c84550ff5184e00882b3079a3cb4175831d1212282c309885b082d184e1e68f2d05660bb4175831d00222cfc12189b11212282c7ab89df0e761b4c5368a2512b223445708eb30ffe1e1c12a875b0b9e0ef4474869b01a602cc06b8017094e31ec0418a5914c215c42e186129eaf0fa47a64f4f861a1baa705c3cd1e5a0acc17682430be629b400882eb121208ec70583618ce619341868361019e035c7a74f558a623d4e5608a8c9e9f002c751849908a61d342484ecb95362b841b98c4398861e12705c3cd1c16321a751c30d0dd1382e2f983cd1e5a0acc17682431362004451b898312fa0bac4848a6d06160d84053839d1e3117ce15980111e5a0f3417589090f4a17cc644c73714111f1e4b3898313f51e9639b8a688d0325e42fec983146517ce1e682b300223cb4175890905da090c1de830b06c2035c06783c303be034c1ee800b167e08ec00985f3037e1ddc39b80ef022a26bc333840d0f4617f434086eb14ca1a6c30e8017099e10ec228862f0afa123c46284551d9517f62fe8683146a361432884410d9e118409d85730a9e173c3c38925123a210c4638c888bfb15f45d18ea28be70f3415980111e5a0bac48482ed04860ef4185836101660f0c0ef8173063a2cfc11985990b8a171c00b869b0d9e1a141ee8737144225544d78a5f0cce103437585f3103220e442d888f11e20a3420d8e0b1c221c142fe8c0d021a03ec02e87a50f8d17ce3338ae11a2e1e1c2e98a571a362a1444988c91e9e21844078e110e0a28d42f98ba3181a3d46082897a9e9f2554524841b1c1617d44bd8c0d174603ec6338a35087e14b268dc85f11ea346c20d4f4d97722bcc6374707850a093412042c385d61a74383828d09c60b0a2d7c5af19c53d2e53f8a9f151a1d9c0778f498b3206fa7a3c6671ab221744638a9f17752a8e3a98aa3082d3d161b189dc9e5b0f347968c8696bb004461e834f16b93d0e175869d0c593d065488a8c9e7f29a43548a6c9d871d4c3ff8ec312393cd65058a6b066e3cd279eca8d13b13cee4d6896513553ce623f864d08c93cde57087530ffd3cd64d889df17ce299a795c2b3079a0ef41e181df1e5a004459f83471e5623da799c75310053cc64eb8ce514053cbe1b18c029e5b0acc0088b3f079a02640488017165e0f0c0ef88e9081a3a6c18c82e50d353cae1598011079a090c51383c31d36077c0584f298d921b0400b48f785d61b1c47b4f2793623c864d68ecf13553c661858f189e3b3c7478fc65d0cce298a78ec9ad0cb226aa564c36315922efa78cc90908193c3e333866914653c3635486329bf3281c4b389fb1416266c33486a917d2334a136c23b047e09b451383ba9bdb03f40fc8b489b7715e42c0846099cb39ac20b4c7587e62dc25baca7f153e2dd41bb4bef883a10641be8375066a338c5b0c10712d52cfe1e6818716c12c8e082852e81eb03d46634abb86720c9404148059022098a215c401078106962208b22830727744e98183044624cc0d28b2f138e1d7c49a8319062a)))) (q (q (q (ReplayFast.packedGroup 6 0x354423786131552290a309c69d0c251d1e523849b134a2b2c6a8846f06a2292c33d8c530f2e28fc26e84df18aa28ec3a3854a96431cdc5274adb86c60fa45b84acb9596127424a86cc95971cdc5254ac996260b2a55dc32905952ae626e84e10c952aa6336864a954716643084aa196f6338250fc5c70b7e005a4b2c66509d62d92487c6ad1dce196459048098af615c423042ed97c2199446488f509d61bf2136c41715422d02069c36100470f3400882b31e5a008c069890f05da3d5c13646e7839e055a2f9c6ff0da629922e4cadb1d790eee005801302be0452176c3470d8e0baa136c3cd1e5a0acc069890f16ba008c253849900ea1b9c17683cd04da1a74175831d077628144b28a0687771aa45228951143a2a8c35285a110fa105c42e8a7f06ea0df4086896a84db1d94793826d1e8e2022176c3ff077509b65028ec3140d034e011849900ea0f34008800b05663cb400980d3121230f41758c850d3a1b1c25f86e707760f74597822301b206fc077811500da0bb413689da85db0bb478e8a8d107220fc54d8a8f18de18cc2208a3087770acc1e68f2d00222424173823b00460bac25f8c850016004c18d83bb126a03640df816702290bb64d58997135a1d4c39d861d1d7a0d8c46288cf119223f442189110ece148454640d3804601d41e6801105663cb42e485f3143e034c554824316ba0bb40c08f4e955300442f983cd1e5a01d401185c9143e034c18e83dd1336265c55c8347030206d40778aa895730f3450f831d07ba3cea554c41714f32c1c5464a1f856630f417586c71e4117ce2e4802300ea1d941e6801105663cb41e0818116ba266c4cb83e90be60bac3638f268be70c741a38f3a8b930f342f985c9190d17ce13c802300ea0f341598f2d05d61a743638f1d0f3d172618e83dd0be63cac2e449f184ae31aa457c6a91eb517ce03a82790dde023e78e86a90f3d008e1e68011167e0acc7968017190e0f0c0c0802305d61a6c1a3830b011e1baa2e4ca631e9a276a161caf31771023e01182b3079a0f0c0c082e10be5008e1e68f2d05660f0c0c08b5d190e0f7403a85c9115e008c4cd808f1d8626aa011c8af0cce22bc2e483cd190e0f7403a802306c23b0c5024023915e004459f80170d3a0f3479682b3190e0f7434280751212023c1ff8023165d09b676189d88047088c05980231d7a3d0c3198a4113b2286c4a687310e461ca42258445088228c47a58847103623cc48e8ca305861e144bb8abb04da296a011c8cf1086231479b89d91e7a1d4c01148af8b922cfc00b86bf0d3a0f3479682b3078606045ae8c8707ba281c4d6808f07fe3c7453189db0c3a2b2431645c9967e005c35f85c9079a3cb415983c303022d744d680750d3a0d84404ca630c27394c67045c9967e005c35f83cd1e5a0acc1e1818116ba01d42e483611e41172603a869d079a328223fc66708963c321b0c233079a0acc03a808f05c211fc79585c90c261a743cf866706c2276a3ebca851c991e7e62b8dc10eaf1d54295837c8eab20fc5428a8f12222eea309cf2d05660f3430982ec8b9329a44ee866705b60d8c22287551b7911fe61d82e100ea265c7958c3b12060d861b189f085c3023c61d83cd00220acc487826f0b920d1c3ab82e106c226ba170c3cd0566243c00885c9068e09bc12082e10c2629a403a83cd00222cfc1598f2d04de09042e482e10c261d5c4878347063a313400b8ea31b0a195423e845f08fe133c2e18a5718aa297a3abc79f079a0acc48780110b920d1c137824105c230ec03a86130ead1f1e3a98acb1ab11d5e48187568f3f01d4340c7650e71172615983cd187601d459f8f2d05d623dc2e486810d062ccc6c24681873a30ec1e682b304de0bac34e87570f8e1a023abc9ad1ca226822e4c3cd167e0acc1378c3b1e5a23dc17580750eca1d5c39c4509802627a40b0814484db01b450f40db82be27a2047c3cd011e0ffc643408f85663cb41e68011001601d461d89090ea63434175869d0026036c0478997135e0e8c5468115150a06fc4888ab8811f023c06d82b31e5a0f340088075121214243a985ed1a1a0bac34e826d046627745468363144225545248839108220fc54286670e7e2b843e08a8f122235cc6918f0d0ece147c22585990b4206ec5a6888302e622bc3da87d7025604a45b185dd067230dc1c08e4a84db0acc79683cd00222cfc61d890911ee0bac1368b330e961932047c0db0a120f340088b3f0566242461d8f2d11ee09b417589ad13b62a3441c883f15362a3c534879b14f22cbc05983dd06c61cfc50e8a450d3a0e8c4bc8ca308962ccc04740db85663cb41e68011167e01d461d890911ee1d4c6868c87165e02cc2e480db020a25e4383c3a314d117260828b0b12bd036e1ee83cd004604144b183a313b9008e1b1866701de06fc2cc82eb0d3a1d9c7a58911108e23cc48e88c91ade3c347a1842f00461c8c383838701b61e140e88a948a1301d43a98d0d0022002c00982b3079a3cb44848b3f00ea1d942e481bf022a0e540778c3b11ee0bac34e850913b62aa452e45099a1a0044005801305660f347968909167e01d43b285c9037e045461d88f705d6142425f880918a21e7a404c42d191a2cba284cd0d0022002c00982b3079a3cb44848b3f00ea1d942e481bf022a0e540778c3b11ee0bac34e826d002e) (ReplayFast.packedGroup 6 0xe5c01246f98e4a1c9c082898306f228dc5178841112e32921ddc9831459032613c814913aa276c33681051e2615d422f8af3168636c44eb811b0016159c62d402582b61cf439f873b0e4a1c9c5048a6514ae2774082881f14da00940648a5f0776270c1bc8841107e225c5478cbb13220f5c4c18a35059a29a43c9801d0cde117c64c86510dc6011c49a838b871610b2166c72305990eee0ad8a09103e29b41ea80250192297c2b381050e4a1c9c1bc8841107e225c5478b230b321f4c53483bb004a032452f85670e4a1c9c08283791082225c59188ad107e203c54787c1117e1fdc39f89dd0e7a295c39d8a6502b6282452487231306199c51a862d1a461f440ab811b16d2347c2e7824d0c0a1be472547d18ace348403e81f30bf634f46b5460d88be05246648b43133e046c77e81e902ad0eee39187770d3a0b02064c81f14da041439f89dd0e7a295c39d8a6502b6282413c81490e461c9c3ca80c913860f541bc8983107e28d4547845f0ade291c5a1854b14d2199c316869d0eee18341c6842c8193041439383ba804b041439f89dd0e7a295c39d8a6502b62824393802514be03244e183bb86f2207c536815b14121e5439e8a570e76299441f8a8f04f205243918983146a291c53482cd8d5a0b06333862c819300744c18a350ade2d0c022814117f9009640f810502b6282413c81490e4a1c9c2b380c9004a2d4459140258b3210a401240c98ace0c7440f8a6d020a1cfc4ee815b1412288452487250e4e0f2c1ff83bd053603243428c7d1c7a270c1bc8841107e1fdc44b882f00fa2c8c65d859917c61ddc3e8879319e20b3453440c98e7e27740ad8a09103e29b408287250e4e03244c88b511975032600e83ff07960ef4183824b133e379c0c084470b8e293c6f182c1072200441dd8429016203240df4a4f803a034c459800717f9291e22f856f0cde371c2808bad148e111c247844d09862d6c0668072903f1c9408287271966210444b8ca514be2a1448887650e7a295c0ad8a090e42215c5cb8c73132216641138f3f1306366451a415b8e4e207c0ad8a4914422554527415b9306207c39d872702b6290450d894d149f32cc542885f122231cc2d985a11c72362a2b5c5710ad60e3c5a1415b903e056c39e873f0e4e1df41ba8a8510be24445cb8e390d6a293c5288949142e28f44eb8a2f1b2e362c2ba85891991293e639873d15d2284c4a28a39149d2ba6639827902922ba45798a29127e28345274af388be39fa574cc73148a28744a88a4f8b42362a40fc15b0e7a1cec3918727149e29b45308a5914ce28fc51d8a6b066e04141bc881f107e28dc3e08a8f08be19cc3338ac31d1218ba527c737149d207e3938379103e37ba562c69d15732ccc4f94a4f829209e4525c411075d291e3378501090d290e4c18a34947f29b4530857114b128ee3cb80d493ff3b7c52f415b8ace056a3d1c7770e6e1e8a0adc20702b627fa515c4a317163c024ffc727196e10723bec7210e4e36f22b5c673162d056e0ad82070e4e0dd44208a85117e217c6ae877d09571804255860482b70cd419b8323040e1cf439f872706ea210454287f7117e217c6a18d391aba0fb43be8ce30f7e18143f4888909ea15ac02d80f302b5274e2208bce803b007452549a58ba6385200ec01d164104063da886c803b292c00e8101074227fa270c1271431007600e89a489bb115c29e410182020fa44e9801d134a0e6c52541019456274c08086a90ea6040400e89a509ba13845cb890b15c21ffc52182691c76292a515c7531cc2040200ec01d1495284604a81bc928712ac57748af84ae327a422cb6106f91d4674582628e9f39bc42e44df849a392a268c4410d5214b45bc8766803b00744ff874f09be13443a88a3f0af62d723a8c9d30ea2016c51585751c0228ea3a8c9d30e7e0d8c08086ef09ba13843a88127108a290c55c86731e1e250c1268654908b049c1b1855704ae041442247518ea228ea26fc01d13fe0e5c4e9836309ba137c2a58a3b115e290c55c867316b925c60ac8ac51519250e1c48af3051122be09381010c3a374a3c6c23f04e51d462ba8b5c8e9f0e8c4b844d1803a0e5c4ff401d803a2c82237c6b3157500760808337115e040423783371422250c268866716421d4c16d86a91b0636f4602801d003e25ac05e8ce2803b040419b8a111286105c42e885f14fe20741ba837d1586392c1b3836915ee007426dc7a90dae2012237c10108870cdc65c4101949604044b883a5073a2cfc52189d3134a2d9473c89fe82032d944ff8a4b148e110c3cb8a3f040e11bc26d84e10e9e1c6418e878d149e1d4c508894309a204045744443949611bc523894309a2136c27087150e36195c33d866d0cf20c744d28a431456187402d875114761d0422b8563051a206440d88211136234453f88c710ea190431e8e9519c218bc221847904a21a1c2568dcf087e176429e475194961d4426e84df0a952d96525846f148e136c270879907420e8c38a89a512e219e45aec98314552cfe5258a470cda2ae2015c02b00e52cce2e283d10eed2b2e2e9880317061ca41bc852b0c5d2aa602e87cb0f751d1e1f685dc8d9b06146f3838d01d9184e2ee8780893b091401682ee89370dac63a446f88de292a24ace830a7911be24e849508de1cdc366446f8e8e291c26e849b09c2)) (q (ReplayFast.packedGroup 6 0x34f405980df113614f422a826f0d9a22ca06fc3291072216c1ba837d082e037c1b3810d1a912fb662a8a56974b27cc0dbc365036e335a4f4c669174909be13783610caa270c367832918020f740b189e8974b370c35b8731174900762ab85790aee297c50489af146a056c0b4801c82b7056c4c88201021616ac67c89f3076e29b41e78aed938628ae1948b48876f042c3a988570e66301a0adc15b048329b41ec83d11386341c4f9415b92aa288452485a90ea61dac48b891510c622fc6c480dd89da018200ec579135e00742bc8577146a297c6db8a6c80c31d4c2d4876b122e210c4858ae106ea0df406f8367021a1ea43d687d519c6175c61b401d8af228242bb8a3514be155c00e89b51321007651a8441135e19a452f8955149204ec0ca801d048e0b1403089f30ebe0d941f18b9f1072210441f8a8510a22b8444b87c1151e217c0e18b8507661e0c3c28d93152e2fb406e862e80c328d44d7866914be255c09d8af30ee231345158eff18fa0adc2aa8a690d060f7434d8455066e13ac0ad86cf08e224844398d1a803b28d44aa8a4900c200744f9875f06ca0f8c5cf8d071072270c42883b707662bb4459401d92ae34f410e801d16ce22ca00ec26f048227a46e683b9003901864ab80611a7a27cc1b283e3173e341c41c8a851386214442f8095170a105c14d831d05cd018610e80609a0f2e7c5838d069a7b1a445b780b080c301840468d39837e00e42e3844e8d2309c42048390803b00740dc43b7888219a45bf82c5046606541b089f306ca2e7c41c8841107e2a144288ae1112e2a3c42f83b303862e143c28a970c5e362406ec4190b1a03743488209076d347e6ba8daa9a1b04fc40f80ec99e3042c7064093812606fa1f2c00d002e0f923a8c03f0ea133260888061197308740b8447998ee11e2359c10b13210216359808505a132961ae871e99430e544ee42178452085c0584b5f8ce22d7a62dcc4d13212ace226844687cb005446042e387ca0c9c20b415b866e19ac3e0880f050a0b8c0ad477d82221c9e08788b286af0d5c10e8ab281af035c38b472384de1942390c5990c3515ae03680b082b70cdc70840258ad6009439f89dc804b009465083a518b6009465087210e4e1cfc4cb873713be1df442b815b06ea276c4c08599107e1e5c1108b59151e1c8c4e74c5b8e7e275c39b8c5b13bd328639f89628ad700942b5839b191b0e644bd4bf9968628d2391c72317f132161f189f28ad715ac39e89af004a25ec391872706ea20fc5478c8d004a25ec39e8a5702761cec53287231686321264fc24d08aa3b42646cafb190b28d45fcc66917f131d61e883d913e6341c4e14b7d88c62f922b5cc85004a1c8c393839d12be31d439e89730ad62df44b64c858e6e00941ce8c8496fb11043348b7c990b25d462d897c98eb1cec4bb4c5b8b52056a252c655094a1932629c6c1088d3146612895a989b16fc2e38446982f1b242234bfd952218c25ddc18717752f861e883be97770054006801711b913d627a85fe974f0d742828bd0974b1d541ba4b8b89fa111a5c0c5c116f316ec2234b738d8613e438a4b7197be20fa5b2c0450092154206acb5d0aea03525b0c45f168619442a581e502860a4c00484ba96bb26c44c18a3696b715a44e94b4f94060e5c4eb4b3f967e268432d89aa967f19a432e8a308fb709443ed4b2f9c7e152a50fce3915dd007600e8a1e81a700740694023803a008a1b0c01d06c10b8600e82e091ef007447b4075803a01d249ac01d12692c8600e8ba6801b00740064015803a005258bc01d17f9242600e8908802f007400b4407803a101a1a3c01d068d2bce00e8b8095d300745d2422b803a08aa549c01d169d23a600e88e894f7007459740b1803a02c2527c01d14f5291e5498374903f2e2c2a7472581320b9c6428033037d1be60828bdc8c1b173c3c340258c1a00944d7873f13ba1cec532873d14ae3bcc51a87250e4e1f42306c73f0c1a3b7439f860d0df21cf44ea81050ae2275c2ab881e907b2a3c315481f8e4a1c8460b46f9803a009439e873f0e761c84393860d126627644ea89970df21cdc4ef885719662604542891118e62e5c2cc86a913b61e5c1338a7b0c3618542838b728df31cfc30681050e4a1c844eb85670e6e305c4ef460d804a1cec306839b135518361cd86f90e7a009430687250e4e15ac4d087d18ad2207c4e946f987361be23c7c5670ad228ba37cc0250e6e1c9439089a9136204142b38c168c1b0e6c4d3415b8e4e032641e837480f3093441f87c10511009639d8025019201e408286f91ddd01e608280c9004a1cf439f807902b61cdc30686f98e461c9c33386a915260de2306ca6114b215ac4ef415b820a032437780250e461c9c787898306f220fc54787370c5a1aa451b4079820a1c9c1bc80c90ace17b4082815b0dde009439e873f0e4a210441f87f7112e2a3c6528cbb1646166403c87370c1a296203ccf0f0df21e3c4c18723130e18b41eb80788c1b1cdc2ba89df0c1a264a0adc02502b61cf439f873b0e4a1c9c50289c9140204144c1837913f621042b588971406329459b40c9804a056c39e873b019228143e88a00903f2b0465947d1940e1cdc505810504f20524392872713060de44fd884115e6225c6528a028193009439f873b01920e5c4ec40c98e7e1cf401287250192) (ReplayFast.packedGroup 6 0x26bc4aa8a21149218d42408a6d0ea616a43b5890b15c23b6c24289c300460f3413a44858ea616a43b5891710c637ac104806089030f44705447d8ab2295c09d8565146a255c1ee816113e609ae5f689250ebe09066208784835f17d420c416188161024058856b1971037e31a81af0ba6144406f811b02c20e3429f88a5113a226c5678863108622dc48f8ae318aa335c5368a49144225544d7899113e631d41de83bf053605cc1208a351c66270c6cc84b6848325545108a490cc631e206fc1af0ba62a2c0d78635003a26bc12081b713e6037c62a8e0b14d9037e4d7824112ae25545108a490816102405880b3043a05c403680c7019e28d40da8e0708ae061c1dc8a691b9a23dc44d80df138506be52b813b0c6a06bc4d789910402042c2d583b719f2058c53689f310ba37ac20c89c307ba08ee1e78df28423042c2d5841902c621720d7c01d027606bc4cc8211009608ec23e89af0e32093430e865d04d63a1223ec635047602bc09d840b03020e4477d83c484d7210c242423b803a18d45be821100d208ec686813b0aa215ac1358438842308ec00e863516fa343409d8171042208742a88049016211f459a826b84d63a6c1c8447d8aa2012405881e9135e11f42048391049a0c2418787a10902270a3d0c1e9065237ac42f881d0cba0a12240c095079a0b9a11dc01d0c6a2df4686813b157601a42408be5087208ec38cce6507211206034813b003a15442b58481087209ac1c8830b063210244d789f31a0e350c4e18a690e321c7436287a0957718d45be8d0d027605c40f48211043a2aec2a88049016226bc4f98409072209ac21c8b2d1186218c6f588e913852cb601b849109c63104302499988aa2f92242cb9f165a19744cc41af803a18d45be81af090a2f92596c82310862e7c1448998835f007431a8b7d1a1a04ec0b881e9042208742a88049016206bc21c826b0722102423ecabb13e506be2a88049016211f40f48b2d007206bc0d38abb13e6102460c83c0965b091c55d88e913e52aee68d8cf6803b0e6400e48838a22110472c8bf49057196c2208bdb0c3a336a3f6c7290ef218fa046c61d08822cb4317401d803a155c0468a0913fa27dc49c899b140628142bc8581140227ec2e9851108ae198c29e8c7911390236046839d14bd0ede2db83b68fc337dc5cf415b88823822046c01d011a0e742ab8a49144225545328a6d0ea631542d48afb18e628d4485891515c222fc76d80dc811b1fb400e808d073a155c4c882010b56042c67c89f302c6217445c841d0832180419483dd1386056c2e98afa82b7155c2c18a350276056c643827482c729fc784408d811a38542c08afb04822e9457d85d3003a160471989c318160f740b140e38ba6302c1f583ed0652144442e889d083a2e2410480df19c61f743f4896b01c638d45f18c2c896f0ca42e9882b14fe0b2455d837500ee12dc396836706d206fc6df87b50b321b643f0888282c7058c7054c0b8652105c605885a9c6729944ab88e9100e0d5c53486eb066e3d6c34e8e330f45302e42e8ae114fe2e0c1ba408d803a155c2bc8577146a056c04689f307c61d7c2ab85790aee28d4532866308c625545108a490276391c60587849c8f31e448e408d8af229944ab89551442292409d8b6f011a270c1948e0b07ba10246558c010162216c42e86db01662b8453f837506fa0d9c1b48b83021a38fe3d485d70fa9023609d816d0aee15e40118169011a301a71dc73714c938ce62682b70d35385639b85829c273c2c30085ff1a2603041054e0d882e106419a820c8827104c1464d2b8ebe0d9467b8d2b038608341f180bf082d382e6fc82749be737cc13a4543807a01042a14df987a237ca255c41b0956181419a8cde8ad7010c2b5408d800e118c5b78275081202c40468ee5036937ce1c8823f077937be2df81b884eb0e441de830f04e924362e98201121937ae194841c98cb16ac0858c649b0f361c1544dd3866a338a346c1ed03fa1eea071cae10eb636fc401868d07da038c47e4dcf87da37aa6e6c5d31c452c9e26a8b269b6f1b243d14dab807a01046248944908b21141ba43238f76338c191841a9b3304341be4c798882231c5448c78812f025c0df4c798c5e31e454b861f0c42384a63cc441118e2a2463c4d9783ea1802465c8cb0c6500761cc801c9b171b3c252401d873a00726c2c10b1b0711047234d75934e25fc2e98868953320946c48a991b2535be78588250f013546492891d1086231c6f94d49945e29747878e4e9a87356c68dcb07173d33c6288891d12462a2443b8e3299d324945f6c843173d09be6db8a2c803b00742ab8a5f141226bc52b85d304de2a2c52b824198aa0902137ca5f003a295c2e98a090aae09bc545c99110d31444678426f82d2282452f801d14ae2e942c18a5f141226bc52b85d317da29b4137846712ae21a44e188e906ae30d45348c4d066e1b0463e82b707ba1a6c20b86cf19d121a652b85d312aa28845248557065221a408d8b89114a226c4318e5b01bd21a61948bed14da295c28885d312ae25545108a490c6a155c0b68d3d0166023406f81bf036a226c2cc8c4d02e614f43428d1708b6219c434888119c61114545426f980e09bc4e14c0792ae034c47488b3043a02440c281b484df058c13746cd90c6105a137c51112ae25545108a490aae))) (q (q (ReplayFast.packedGroup 6 0xadc15781d9036a06e404c85bf002929e60c288a1002929de1d4801d0e6e277c2d4875313a2272c498876b122e218c72e87530b521dac48b88631b120182538ce5d00c1291e28a8c2c84771d7c11d454d88aa1532508c2571939243612b849a906f37441c246f78186028c37b8837067d21de1f482018402042c2f7ca79083111e62f885ef08360cd413d8478909b2bcc1b643a9803a0ea2401c65d18de18744238a7f118e2a34294862e8db70fa412b865d18de1874423884b109a2a6c4248a89118e203445f885b123e338431786410c7e09bc34384451bad16060888a10817b02f430344ab9afe1aea241c10f090509be3c287870e561d6c3ae86db0da612ac0fa8ace81bb09bc06e898b1006155c2c0857914a214446c28a2e9007037452f421183fa106a06ec26f0aae007406e8985141215e450089c918ca042c7a940dd84de155c06e89af0af235d206ec26f0aae007410885790b021cdc523880307d20372401c9df13aa1d4c48640dd90ee08042d5858b144a296451b85d30a2203746e48af5116e230c45c875b0eba2b844318a890f0e106c401852c948f155c4c089931312261c1f48a469247042c54648778402272c4ea89cf0b56174c288860115ea22dc46188b90eb61d7444d8ae110c62a246e68787083614b422b8803866e10f46c7458b954a31ca108c26f06da0fa42ab8991040208421b6c01d13b909be00e826f13ae26a4501836d0b0236ec39b8a611cf2296c6a4866d15750db61378a5e857b12d42c58d8c84df0af42c085790aae0074137899b132e269c4d083e9148e3baa137c2bd0b0215e40ca8557003a052413789fd127228044fd85110ba60db450587530b5233c470988b9151229da1b6c737057909be6dd85810af2155c1b6873704de183628885d307d20d8c62a860d144a293451b8a8114ce19a44768c790cda211c44e881b123a29ac47f8a7110060cdc6998ac304a6016470e426f84de2962306c03d134a2ef21b6c57913aa1cdc62a89de857b26bc504801d057a0db2241c13716cd0db6504836d0c1a119c31a8557003a28844aa8afb13ba174c24188471096213442489a514fe231c3e08877117e247c0968dcd0f0e1154367864b0cae174c3c38acb1b2618041048b268907174c23386350aae240447f812b049a093c24186cf0f0e2494491884310ee2a346e6810d0203040422d460d8b060db42ab860c95e729b4571c7530b5239f2306ca35003a27744aa8a21149214dc31a8669088231e442e884710e222e448e890111fe046c126825309ca17ec22a86550aaa1b3c30645fb88ee11c413d85fb0835139627683e118ee11dc238827b09ca106c70e85f70f091c6665b8caa83b30764206436d8aae00741b684670e32174c4ee8511149228844aa8a6518de1e8442489a510b6223c45b891f025a200c5d087870eb61d7436d84ab159f08243ee8e1d17c617fc254852c86db0074532836d14692aee1f4875319792a2e0c38dee9503115c6378da51b99291e2e985a919e23cca476c66918f2211c48e88ff11da1e1a41ec8950e5220f24ccc385070e04ac54a48ed8d9e09343274869812a34e23f0c44b0c5d1e8654d8ae115011c6657d8a348d230fa41f189c686db198c5248a2112aa2774220861d0c5e23144678a9b11a22b844118bbf14ea2edc1b6836f17061b6c02980591c7d0af61f489dc84e309c4371814a803b0e6400e40db8cfa036a13acb9f10722a14428885f1a5509063a9832916821adc592826d122e0fb41f58863083a02d4106421d8b6e008c48b8c72836f0d943f040e38e5a1ca452340dd8ab22b8a00ec39d0039036e282848e803b297c00e8a088127073c29f402390c6210c25b401d935e008c53289551442292400e8a6d18aa16a46398a57122e245443188bf1b122e8c51a856501b900764d7802314ca25545248093132200740778111021e22cc06d83dd018e270c17089f30ebe0d9467c8aa717da07d41048839150a2494428885f0f060ec46c48d5b11d9031e5a38caa8127024c5d18274812726d451a401d803a024c4f9875f07c606dc5f68a57124a04ec1204093935e255c0118a65003a031c1e88a5716de174c0718c071386302c1ee8be11bce0ef40c388b305720af428480b1189a024c22340e394ae15642e983d112ae006c071885b11362e2408d8cc91a79038e52b855912aa2884524837f029208741ee8691138637ac071820914fe338c4b583748d230f444ab8c7d189a2bca10ec957195635644e18a6915e63bfc62640df816623a2063c3d116de04ec06f85510d220124058821d02e2031c40f81b48047008c52f44b7908a104e6c4868d0832374c20e432b8656104a242c61d0cba36ca240c95711d109d652b826b8ba609aa11dcce90f09058600388e881bf2df42a8848100920582011ca0901be057c00e802313e61d7c1f181b717da295c4928240804726bc4aa8a211492037c0af80ef0c6a008c4c88201047509ae2ac8868804725545108a4901de044408788b30046270c1be8a8510be32ac6c483dd090a37e453640df941218d400e80df0ab229245108955135e295c09d826b13e609d44c88201021608ee2d584b71456270c11d8a6d18e62dd448b885d10862fba25bc20107ba33b223eca7f06f909d606f801d0ab2295c09d826b13e611f413a426b8ab2295c1f1826a84eb) (ReplayFast.packedGroup 6 0xd8c1f48a9b15c223f456d86390f050f7e1f48a9b15c218dc56d436d83da04c212cc6d311a22b8471442018e6e019c52f41af899a0dd20b6c2b705d504c642287ba8143242c48b8ae110c606bc61b406780ce0e9406e4067909a1cdc504806706da03740a483e901420f6410089908143028409889c281430fa4100899107a20f7a033c36d07d205b406e801d040226440508a570ba6156428887a1025a046c09889c300ce20e444788b707c2166412c43e18a5e14b430080ef088207a451a807102e1019e06e85110ab2174c4aa8a2114920db41f4801d1536226c5708adb1b9a1e143c38ca70c761d6c3ae830313e613a43ec8067146a16642208e9e826315642e983e914ea2a6c44d8ae10db62b6c6e687870c76299433b8671146a23b453440a186da0fa4100853701420f844e181310a4e17e42f743e18aca28d44c880dd003a05243ec83df93e629d43af836307d22a6c4288ae106e60ecc668878501c2163458a413194ea25545108a4907d2052454d8ae106e6303c4208a85112e217c20b841907ce29dc197831f0bea03ec28a87850a66111470e40a186da0fa4100899102da037400e81490be2270c0508599026220e412cc23300cf1d943ec807503b222cc03382450222025401c844f126e36da098c765003a2a6c1b9811b0fda1d7c4f9807503b204c20fac10d08962d4c3da41319166207c2c040a1938614dc1f4820113220d8c4d280a11072216c437888f116e1394104813103ea1f64119cb9f13e504c61f4837302622b6a104c5d71b2d07d6424891f108e214c2728363134a270c1f48201132225545108a490eca09e451a844117a613b429680ef0e56144c3c287830b9e153c09b81f503d20824459823300ea1ea43d689f31d820ec417983de8413019c122886883eb106c30382f90ded02861b189a5138614dc1f4820113222a6c570837315b6028446188b91176218c4218a8910e6139409885d703ea334423c89f308821f6451a413192aa2884524814902621f9c3f587e90f5221ac12c825b0f762e7c22e8209171a27cc20d87d9018628d4220847281432a6c56d837315c20d8c4d2814907c202824d2c10d08961ed4560853487c30d8c52340a187c2046c29b89551442292405089a504b613b45fc8a648be314dc4aa8a2114920fa4607883910822a1454d8ae1112e217c1b9841708320f9c53b832f063e03ec28a84e5115a17c253bc41707ce0cbc18f8b9b0261291e07d8a46934b0284098825917352666104841b0186181a3dac10d06f105b60b68a088b0703ec6ca40a18f6a1ebc3d487eb0262028404f83e11d821d6c5f1416d93320db406e801d07d205b42c18afb040226445d287d987b201c43b2807503b222cc1228095178631342c0818702222acc01c416d8aee14dc1b683e91332037400e816d1cee28d422089551492155c0a48c0f10822a1444b885f07ce105c20c82f504121f620b6c3e906c61d946f089011322211c1ec8a7f06f22e7c07789f300ea07644598067048a05b4434499986da03744e18a090aae0fa44cc858315f6174c53a8a9b11362b8436d8adb1b9a1e1c33b89a494eb20e460746db8ba60fa454d889b15c21b6c56d8dcd0f0e269631d8a6493330fa42ab81490a6e15dc51a8a4912aa1104607883910822a1454d889710be0dcc56d83e7082e0cbc17a87d98fb21fac09885fb01f614c24b2c3d115150db639b836c921f1b4c48748ed8d5a0cc44b28cb091970d0c73445f18be238743c240dd81ba007455d8a610ea6280c4d489d707d2285c72f8e79122e24945cb8c730f061a1c25a85a11196363c67248cb940626a419b8f3084df0fa41378aa490ef1aa433388cb0ecd157e2e9855f1d1d200e54d8ae1188624021d4c3bd07520f0a3f6c3e91d9513a665786dd104a23bc27487dc895712b425540dd81ba00744e483631576282c3a985a9141636e43b547e5908e240408d854e8f43269448046db8ab22a6c44d8ae11501037600e80dd157626c42d487531cfa265a306cb9506e517ee28885150261139607d8cc689731cac2a88785023624944278900892b0f6425c447995ea18043958aea81bb037443b8a768753077c0c8426f8fda09bc3968bbe81bb037453b83a915c608ee39b899281bb2aec53b80dd047509be36986610ffe1fb456e8a7481bb174c5718a5915c6256451285cf01ba09bc533847918da28da23cc5d30bae135c1f48565088219a4565885d108e21c445c891d06e623fc129847884df0fa43f2423b94ee2aec1d48acf144a2564526823b14b21564288826f09ca119c2fd8e7506c60fa41b988ff025604b412784948bf704342258f54892b26643d483350412219c20d845b092913962ac84610c1909be2ac83e91b9231bc3d0884910b6223c45b891f04dd08ee56783e906c61c644e283a9149a2564512823b029e034c2218a6b003a14dc36d8a670cda13946818a3689cb1b6c1f48565088219a44768acb08aa21744238871117224741b988ff04a617ec27246db87d231bc32e8803108e2b2c36d4acf87d2397c4928c369597159463c4abb8e6e0ea23f6c849123e212c40682570cc21fb43ff47e586c6095c637865d0c3a211c4258a7f118e203454687ed18ce1f9223cc47909c92a961f486d30f0e2494490884f101a2e3a540c8ff1b9a327c3c341d987a2043c0c28de70786)) (q (ReplayFast.packedGroup 6 0x1aa415386670eae315a153c66705b509be15389b112b229345358a6704de277c1ce897d0da60cdc221841715ee37ea221c6d30cc20cdc5da883f101e1bfc38284ad0885181e1018d7900aa217c3f9881d1a020552221c6870bda0cdc33086d3020a0fac1f6837d14fe23b2153c6870bda1d4c221892b133a268c4d689ab0da6223408286070ffe249448e886310862a7c5ba841708321edc6b985a1064e07c415346078da61d4c1f183eb07da181c19d87dd116a274c35782a7172e16cc48589e715c215742ee8d18854f1abc19d87d5160a0cc472288811216245c31187e310860a9c1b38cb293a704142d08c82911b1d4c4af839d132e0fa41f387ff124a24744218a9f151a14843b544438886298c73c89db073a22344bc47d98ea638bc3b5444388860e743ec894d1482286c4bb813513330cdc303c3eb07da181a02dc05500b62fc2476c81b11e6334c146870500aa2fc2461ccef15ca35023ecc3371dad1f1e2de85c314f1110e3e3844313b11f1e19b826f0da624c44e889cb0f8e0fac1f6860704de274449889cb043a26043698661066e1d4c34389630afe0884461885b10ba21845708a9f101e34643ec876a91870cdc10e86870bda107443980c101721c1447d8823051922de6c4841903923832446c1050ea6287452289511e3a0df4542875501be217c48886a50d6a0fac1f68d790ed616846be40f583f203d2439c3371b12356420e83ed041921be2e181be821f263c522895112f203bc088810f06fa006441c8a8501a6214442f8d2b029d21a638e871f0d7a1bb2429c6a908821da4488889311923a4a426ce910a6520ee288855b1075145e5a086b70a2d1f9e32d8a648e4f1c9c4c847b98bb61764288888118f61f9c5c38e350f7221c2424c4e3091120ee2db8d9b157d20ce33e8b02903f1da428bc91111920b4a277c3370ab6115c26e85db1c6e13ba218c431086a18f226ec5110ab61372277c4570da6197c28b87050dfe18f425684ef0c462bba3ecc7050b9e16646ab47a392fa1e8639b897a8edf03a41e246f9896a278a2e4c6ad0b911bde01380351ba91b6e10187d48d0f10440274639807a377a31bc7530e3a1c7c367869d0f062d5c3b3458b85360b2a2c0cc490fde056227acd45182110f62758b1080bf10bc00f83371a6e10f402f419d81120672274c435085e18c21fec3130dd903462df8d4680c312ec229807301a2121a027c01d009e259c501856700c2279450540bd820a159c2d481631172081405e883a84d72bbc1fe8f531a41081e3ee8083111a13d2030cc89009f17e42748061009e298410383e913ae2ed4542885f04d635e41cd89a884d72a144888c730b422e5c25a83eb07da38e46bd4207976a1d4c41c8a8515c2217c48887830832105c5cb8c7305f2080c0f884b50d0e16846bd413581be2ed207ac5b70b15037e3a98839150a2b8442f89110f0610646c48d79172e31cc0f887d5096a1a1c2d08880809f13a42fc8061184a31442c083e913be013c1cd89b0809f0fb41f48c25149a25642b38105009e264c2d5816310ba1fc4209826b0df1013e6128105040e28ac4e283eb07da0fa45268959144a159c06f833519c61f740278c2306ee0a0441c8841150a22fc42f8d0501ea111428f8be31c3a241a06fcc2507d2277c10386a3029e037c61283e913be0fac1f683dd040e29344ac8a250ace041467187e9009e0de45838134809f2564512804e826b1f742b3810506f220e4420883f11361fdc45f87c10df23abc08d8391049a0a1432e80f5164e169c5f18dcd1c3a187c09a80a18a2a23f2027c1050e6625ac027844b02ba2fac5e74061803a25d44be806107d20fac4b1839b0b5231cc48b8863124e25a44b78a7112bd01862d48c73122a22fc48b886312162b843a9892712d225bc3c180a1082e266417c80608c0f1d4c0828bb516922a14101891118e635cc35089e28bf31cdc27445f586522d1c20a45f18f6e0f8c542885f14dd17be36082b705d113962df8f2484d71fa413585ab09c91606103841909ff217453f8bb4867f20cc19f446f888a14d2164c33107d60fb4671896b06ea20fc41782c908de3892274c4e9003a297c4bd8c2514d913a600e897b14be13a42cc85ab0b4e166c52f82070d4627cc4c883d10ace04144aa8a2114920df45a48841107e2a143fb882f10be2f740ae8dcf1aba046c05d83dd07d20fac6f389dd15de13fc6fc83bd138622cc14d86a70036389416744ff92ae23a41e88b6f0eca01d46f38c7f17c20ef44598187001a1b243d1834709fd15e62258bce89db1ccc1b3836913a61ea43e4805e89d300744bd8a5f0ace0414103895502c621743f888b91b9e357420e8bdd0c020fa473385d30fd2139609a84cd86d2291a257c72b0eb634ba219cd290bb90c8e219842f179e25a2104c4af096a18ca07ac567020a081c10486010646174c3f484cd113203d4606813510821fdc37c44cd90861f1474a81350df111ce35b876e889f03ec5a8858288372cc460740dd81ba3122161c059152908061618bbe81bb219c22d4067992a2e1200ec0dd00ce00744eb8a030402297c53087530836113c1f38a5b08e629d423cc3e915362b8456d8783049a362a239c75308bb1fb453a444f8ea60fa42888a51100629d220dc75307d215e46dd8a510a220f9c52d867519790f9e3a98a7507c3) (ReplayFast.packedGroup 6 0x3d44bf84ff0c0d0c363a983dd07c6053c6aa8917157e2e5c5a0897f0d3a265463f8e1684bf0414343899707d2138454689a7107215c43f6410f934215a44f385a10b6604144d1899d0ea61bbc34385ed088237743f8891d021e18d40a88bd50f122a144888e390f6235bc458843282a3355444c410f934211046ee891d10e2227442e837f0ad2279c2d085b30b320edc4bf81051346267449587530dde1a1c4d58463167e145c76d8995021e269c2b88bad02a2106420b81f1042b080c19f41518f2e0f741f1814f079a31fc20286c709fa0264267861b08a208540038037068e2f22087c4410ad22c7422b84dd111e2e1c2ed825e81bf0014343805b0f2e257c06f86790a020e740b5899700920fa41868151122e25fc431860681bf1a1c4af857f0ea6037c4cb810f0cda0d84170410f87d21a1c4af857f1356118c1f38511134e152c2e784b881bf0e744af40058ea61a1c02d8797021e19e42bd8501000a05240828e7f08ba037c2178bb5108220fc44b8bdf163a286c22f8a1288bb33bc6aa892481bf115422e845f01bd072652781c881bf037c5da803d128a20e4288855d1acd117634385010af619e43cb80df176a2dc44a640058d0e1d4c22e8005127a25a4186839d1216272c1b18cd888bb25bc1ce8526800b1a1c208845d0c6a120c1d3816b00920c3448b88430d0e17b4607837506fa24c41b38369021a042c35087ad1302338c110833503920012241c5010af61e5c2f6839d04e2249c73f821d04ea0904024845f12ba053c4b08a4f079a36b430c8b6f0b7a17aa22ec6870a0215ec33c87530f2e17b4208845d074e05ac024846509060544186890b0d421fb4498430d8a0219e43cb8b9718e61a742cc871f0e2a36b4186822a890714043a983e913b22f7c30e865d122620fc6e18c7306fa14ac241416b8a0215ec33c8487091e05ac7558c5d1b591176280857b0cf21e5c2f6839d124e39fc4bb821d0092090413a8bdf12ba25840a78861122623a46c48607172e31cc71c80b307da1be2087c10f130628a4506893f01bf2ed454280df10be24441f583ed0fb235e471c85b313c5058651c851109b1043e3a9868700b617b4087896d1452283449f857f043a261c12082751372053c06981610cda0e744e78db106c30fa460784610517200c41c4161946239e41ce89ce821f016c3a986ef0d0e17b414586350cda058408785710a4e0d8422e89ca8a4f135c35743618a6e1d4c34385ed0cd211046e08d510a821ad435285a1153235bc3d8878311621d1a087c75308c236c417089d11262272c087821d13d209d44d98361029d0b861f48cbc82c318d43a986870dde17b41ce892712d225bc10e8275048219a4220895d029e25846e08d510a820b841e686b50d4a168454c878307ba390c6f380b302c22302145c05b0ea61bbc34384630a4e15fc3318b3f088227a41458d5119de1b34348854a8d9b275473c8a528cc71a1c293857f08c62f94366452792ee198c29346cd873a1b344b946918b9e2b3c61b89cb090515063a980c90ed61cc448888c90c5d120e1f4869113b224c44d9861d043a18bc4c088c90442120c1e680d3122222ac639809502223d22293c75312ee1874220862f119e2324421891106ea0df463987330a4e1d5a26cc4d509b2135c60e428b8ea62cfc2208dc11aa21ad43528cef0a8230dc3c185db051610d420d89ca85171d4c2208d5119de370435286b50ab614446c180fb1b5221f454c87e908ae39e4097828a8a8311042ad851107d20fac4ec89311396115c0ad85410f7214f23abc96f12d2249c33484411b0637046d4810d01f61ad43528d8d10fa18bc4b5891a8d9b0dfc4bb84570cc6156c288896f12d2249c3a9808d0882056c2d98dc11aa213742a086a51db61ee231bc5bd17a1181e20c860703d216f46d646078a0215ec33c8797082e106418e81e917a236b2145c15b0a8107262cc8dac82a31d4c2db8abf0c6e245c18e86cc821f273c4ea810f130104d60e4820c821f110441d405b80b626c4535810f026a0542137c1f11ac504d6087805b14d626c413783e913be293451289590c6a199c1f683eb07d20f740828337176a35543038839107e233c67187d50f82204c5a68e4b1ac21d74289826312d62412087c05b14d626c44be8135066e3394087413587d2043e1ce89de80b709bc02d89ad12a2291450e810f026a0fac1f687d90b66168450e8a4512a226b45da8a8510be24446bc8a1e821f28745228951135a1d4c34385ed12f208744c7822105161a843b58599131e29144a889ad048227040878275029e0f341b081b9037e061404a80188d43242c48b8ae110c622dc61b428b87d20e744ed405b8d42016c4818e3082a70ec411a826080b71d4c19b875700b5054627f8d5880b70b6c350826f0d0e17b431a86a9066e1d4c3b4891710c610746bc89111192224c41183ed07d60fa43338d6d180a016c145803f0b5d016e01d815302a234fc02d46a18ea61a844d183370eaf199c46146af959e2742350c6870bda0a9c495895f0d421abc774874f8ea6242c48b8ae110c61e0c61b841708321b5c0e4833b04191abe3a9810b19022afa350c3e9073a265a221c1850f8e06e216dc3370e9e105a141ca7f153e0dd43508d4a800b0fac1f487530ed6032448b836710c6208c002841d102a02e41318282854f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c170802311f6229444c810b07da0fac1ee86870bda0c34288855b00021dec70e85450b6a2c9c29986350cc212c42f94001800a0b842ad895514920cdc20e81fd144212dc41f87c10826204c3e580230cce0014524895507da0fac3df8889066e0fa416d828d00ba0004131828485b723ec19b80050c6a1b4c2f982db095a1c12186c88512f6295c2b6813b0cd60e44126828485c3042c5a3800512aa29244bd83e91442008c44c810b066e0fb41f584b70826107441c87e903fa0a0c170812f0bf60da452388ad11fa168c30f8aee85071cac14142e1800a2554524833707d2277420e81fd144212dc41f87c10046042c1ee82e114ae04ec26f839085c30014524895507da0fac3df888911f6229444c83370a22312429f88ad0a621dfc16d8b270cd611a438242db91f6236c4528337000a29244aa8a210d0e17b433084ef1b210a2e00280b514d90a0e4568e1c84b307e407f8156842b1e1c12c872d0eba0e1c29d85dc816b00145348e49000a02d434385ed050629244aa8a21061a245a05ac0b5000a08544bd8e2f05073cfc5cb4215800a0fa41cc89dc829b0f340a641c99a52349c6b541618cee2d820a6c0d312ae39041de8de7055e0adc4598a4f029a111a0a8c2af0635053604a886e816b001405a8a6c821f1d6c3ae872b09e902d60028a69000a02d416d89ae816b00144d78005016a28844aa8a49133102d619b83ed07d60fa41f18753000a1a1c2f68a2112aa29244f989dd043a2644087820d016a02cc2408b3b1385043e19b8753083a217454f8c731ae62d242d0810d050503d60df8095116503162b4836307d204143a989e7151a286441c8841029a2a6c57083e107be21d456d87830a3e18ec23b40058e6e0012057c55b151a2b045ea40058d0e001406283a50bda02bc4be810f0a221574082839b13be0fa41b18483024e300c6f28ef91bc2211c30f8450815f0014062867b0d0e0e943cb875305c20414057839b01ea15c45b2828b13b205445b08569139d05461db89e70b3227644c08267149e186c30a85070bc602c207ac687000a0b841cd81050ea61bbc13c815102c207241f48a8d01ea1384542898910be181a0e4c93313b22754288855d04ce3b544f381c9130105462b4815082c3273c2678a2c82a31d4c0b0810511c211046ee885d108e227448e8dab02a20fa45d4837308321e0c17c81230429054608289d502a22c72057c2e1020a23843a980050cf61a1c1d28797082218d428b845d0ae212e428080af05170fa41458a8c815f26cc1a8871f0e3a1b1c35f86ed19aa02a405785df0c3218442de8230897318d4231854b0aa2173c08d84b9139e0fa450c44b9820a1d4c2b4844113ce36a46ee85b3108e1fc448e837302ae33d46778edb0f02272c0f8820313dd117628b863505c2001433d86870f2e119425c857b08b912e667984b908f2273c267c3e909c111e6082847889731874516865b0882133a22ec501090e20cc1b6c29700d63b62170c753000a19ec34383a508ba25dc1cd896305c220241b6445d8d0e00141d287530a2e258c1f483e70a2225cc2b888030971031634380c514d61d4c22e84d90a42145c4ed4521820a0fa42708a8d0516295226cc1050aae15ec2b88a3314aa11e60a88bd488bb00141d2897886db11e453a40c5800a1a1c2f684d90292031422e8a670cea0e6c4ef83e906da1cac2578a370af6120c5b08a5889070d8c1f484831bc9117672484d8818b136434386d31d9e0414290851713be0fa41b1845d018a1e1c6f2892512422964427880d12023a1c5f945218bda155c2bd8a3f110628da26cc0050a42136223cc7ed08f1148600286870bda145c1d287530d522e5c4858ae119de245c493896912c60fa4186c30d0e9d145e1cd800489b30e944be44cf82a22cc43c444b99072242c546852118e512be1b187d086db0d8c00286750d0e0db451b84af124a213c601860d14b112be1b181050d0e17b43c187850d9e1b4464c8a590a2215740938c031bc2211c228ca891a5d0db61b184510f061e1436785cf06da12bc42387e518062962257ca7f196503161b18659020a1a1c2f685cf090628fc52c80c5153609642a6838689070d8c082855d024e300c6f08847151212ba22ec3630ffe24944908451109e203451b838718062fcc2bd811b1ce62962228c925123a210c5448b5b0e6632ca219c1f10db50db6404864a86c30d8c659430d90c6210c20b841906760c9c1b6425f8ab62f52002c737000905ae2e086c90eed016e2208329047a1ae420a8059038a0834577810b00b5037e2e283d90eed016e2d18532800b1a1c02d8797000a037c4be810f02d615ec2808e7f08aa2ed42ae85111072210444d88970a7a2c8c108c5cf154505ae00280df16ba25f2087c5ed147e28ec52c40df800a26c4343805b01be15fc51d816b08ca0e744ef83e90a0219e42bf8a3b14b2256c5268a2512b21e5c6078839150a2a6c570885f11fe24041268253025a367432686cf0dc608ac6d686190b22173c46b8bd10f16129c2e1831d0eb61d7457782111325037e002868700b626c451b839d13be0fa42bf8a3b08c219a42208c0f083620e430e8a9b14ce23fc3368e80800b1a1c02d8753000a037c0a4825f021e39fc024830d04e2117c4d3855d076e279c0e4897e861b1a1c3cb875304be043c2808679061a) (ReplayFast.packedGroup 6 0xdcc318811b0d3a1c5470b84990dc2114c11586f702e1037e06f899084d30f3c3bb408d804a104400e857d146a1f9c04642378c5e2a440fe416d800a01b40008a69004a10444bd801d0ea601d44ee83e70a22295c2b9815b00e219f46ea843b02da0f7c53a416d8c3a106a0adc0050c3a28d432d808d8882106a03ac005191a01b6002897b004a104400e89af011a197430e8635000229a40ad8a6d03fa20fc3e08a8f0fc23384317869d0876110451a806d0a6e0014012841112f600740008a69146a14040fe8a8510be20fc3e087910bda29244aa8a2100ea264413a8ab880eb042c20987cb19ce1b3c38d831d00ea1072036c005004a10444bd801d000229a4280879114ae11942888489009601a4036828d063a0ca44e181b713e62ccc1e7877702d616ec614816d088d06de3af81b683fb1e445cf837d13e603bc085899104422ccc4b28e9c82b70014012841112f600742f68a4912aa28843a9821d1b86264413a89c3044227cc06983cd0efa110c07a88b30b3216f42e1800d18e631fc1ee86a0811b197430e8a4912aa28842ab857d0ae628d452b8457088214440ad862f011a0c3446288cd0bb2176c468887505b618f42388b8704aa1b644a141d983420a3419483351b0d068602982c28337303c5078c6e829b009400e4005804a001209ac61d1dee2efa097c4b510010226020803f0c8101d614681fd00b9007e40b88ee8007110c07a85c30b7a111a000c025000a01d400f800113e6255452487b70d461d7c2f88365107207e40f8885115c22e141d98b910f061e142c684330da2000a03ac01f1909017e1348390803f0094044801f00ea00040a484110d0e00144c88105025e017c15c89c280bf17141e8895701a6017c0a688b3012a04d41a783430162293c0c081ba829b255c0c28de707860c4415b8a4f081a06ec22181e701323a64223413587a2255c1228095066e0b9c17782af0d92293c1b3844680bf17141e8895711d2017c1128091069e06ec0df8185077204540198a268263283c546412f800a00042088149075d022601283e907ba007c03a800102921a1c002899113ba04141e883bd0536292c044805f13861ab4564837c80bf0f447208de712ae23a4069814d18fa0d3c02f408987a239046f3831d0662270c069814d18fa017e4598c170939008e0e580e10c71007e00084ff000207e420c802507da0f7400081f91c4203fc03a8687000a17b44aa8a211492107419d833119c61f744e188b5079e0efc0b98023124a04c442087f70f86007c0cf855d0b6a168c70e8d370c25007e19d8ce3000203fc0fc8023124a22641f687dd116a1f543e787cb06621a1c2f683e9050605740ab801f1a6218e43c084cd06d2168c02f401f81fe144458e88ad099e007c044819a81a32bb44d740bf8bbe034203ac6ef004a0a2a000c02503b204d40ec81a100ea1a1c2f686ef000200144ee89f319ee105c17180bf025d07660d080750dde000414580050d0e10444ee897b132208842e281d9138639ac53741d987a2076210ac1c51a261cb41c341d983b2034c07ac77d01e9054e1b5875f02a6126a0d0c1a110ba29fc03a800512462772106cae115361b5c129883683db2b8454d81cd03962e0c1c341a18dde000420b84191ab207b4193833b021601d434385ed0dde000400289dd12aa288452483631bc22a3434687d50fba20e4420883f10861fa440988b515362b8444b8a8f0bf62b6c0d086f50f0e1e0c3ae82830a7217720d0cae1149228840d08261046e2d343ae873483871114355884c83432a6c36982150ffd04d642e8a7f046504be20c89f312aa292409a4075825e0e6403a4135841a04d43af83650f0a32540e1407580ea068434385ed000a27cc4d78955149209d203ac6ef000a01d433389ae83431bbc0d041358832105c05f81348053125c0144435865a10d215ec4d70579023632d808c89031d0c24044dd8ab2319223bc55908ed136e25e84bf0eed081e6b8820689b300ec2764029814e00a2087c753021d134e3348aca899f10bc42244b98e8a3be221ac65d0b910f7e01283de836f00940db42bd886a0af225bc3f9197d12ae26984aa890710d46c6444f8cb22daa221c3cd08850da61b4844e8903197450844778e7a3732234c74509c1117639d88ae88a3009450a43e19e7211821b3c3d109c90cde1e785ee861b1d0426e42e180822c9a06dc06f01b50b6e3a08bfe85930e8478840c7804a240204bc30f0f1901d60d0828b00020014343812f06fe1d945108955135e26442e283d100ea025c4e1407592ae01d4474877d1869025e19b841710ba29fc04b885f103a031c38c8c01050a04341b386d309b50686000812f0732068215dc72f0a650ae65a38a6e8343001475489ae8267042c1be412f800a25ea04bc0fb06d20dda022c045028202c2000c3e9051600144bd89dd00020e644d7402390862112000c00512f60f8c4f98a4912aa28844ab83dd0d0e17b400089910b8a2f8411083d1030a06040c383bd0536008c05880b310e6217453f837d01de043461a82c91385008e15c82bb0efa22cc04b84468003042c5a3800512aa29241f48a2100462264085833707da0fac25b8413083a21043f481fd0f860b6c099812f0bf600040708e1d0b6a14cc25981a085b700141f489dd12aa292451084b7107e1f0419b841d03fa)) (q (ReplayFast.packedGroup 6 0x140008a690f22292400f846700060f741f183ed07d627cc04689c300be264405ac3d11666390474e408d8f221b141e78c7d02d61ddc630844680bf07e40828a2b176a37b472b8841065e225c2bc8abc80af117c6d0866f0e46121c24788b3089a3aaa027c50101b62d1200fc057016a00940b88a35003e000c208804f000215a40828a690f22110402f89f307c61d7c1b287b7107221044288897076614d40b985990eee27e474e405f816a0094208804f003e00045348003146a015c2208ddd0fe2260c3c8856902e229244aa8a2100be264412c80c50236270c3628777011a118c2a886090aa9017e3c88b33017e3a7202bc003016a009451a8a4912aa007c208804f000215a4082805f01c227cc1f1875f06ca1edc41c8841107e2a144288897151e217c1d983b101d6270c1ec899103f205d460f841500ae0bcc19f40eb93e617b451a8a4914421d9416282a307b60654082856908822d6c29a872f0a2618c435c85b881c302d402f801f146a29244aa8a2100060f3c1e889c3132203160fc81050ad2000401284411cae0df46ee805100ae210441f87f1123a225c5478b5b0a6a13645eb872b0e5e144c2da865b0c621a9c7218b09063e363c0e4878a80bf02d402f8a34816b1cdc00f406781fa2fda031c55501d6165a00fc01f0822056a00fc00514da28d452489551442000c00f89f302da09e41f18753004a03cc1b280b519ee34b420b820301be0cfc17c82f300ce1e0a02fc9830005007e0028a6d146a2884001805f13ba1cfc062801e80bf05b40028a3500be018a05acb4104da245c18f80e110c607c420c4063800629b403a8991004a041405a806311c2270a031c5690882279c6ee859910ba2eac031405f800a05b40b8802514da28d452489551442000c1ee81c513860764532805f1876046c09f88b3048a072c4c883cd043a24dc14541cb800615a40e541d9800a29b40b68a351d9e29a40018a2112aa29240e289c30ea615a422089e7020a0edc40f8ddd1b5216642d989910d4a1fc40318e4303d235a20b8c003000a28d40b88a5680c7034c1e6835112ae07f410e840b081202c4283809100c607640dd421d879a31fc720844683fb034c1e68099126e06ec12281d9830a22ca0e5c1f901fa055c23e87f0838b0fac1f68b41122e03844318843083a376413741718ac611e20b6c003000a04be52189ae81e704bc1b280250ea6216c66c80f2825f07e407e8cf881e70d941f180250ea6216c42e885115c229fc54f83b3186e2a9c5cb8b3d039a1634079812e82b7009402740e196820cbc48b880b0f75037e3548e5080eb07e407e8cec80e313f43638d5e80db1b4c32f863c80a700dc21b4003800a00045348025082225ec00e895700da299400189af0ce2016c3c880710afa140402987150e3a3a7459085bb04322d62038c00512f60094208801d000229a40368003135e0e644ee83e900b61e44532867112ae07f441c8a9b15c2311c126807500e21ca46ce864d0d9e1b8c029878b045613f42e784470b761852038c075000a25ec0128411003a0004534805b03fa20e454d806d000626bc1cc89dd06e6046c1f48c47049a2994338807114ae3674326854f00a6177c5c54071800a25ec00189af0732277451a84410a2202bc03886b280eb0014012897b082200740008a6900da000c4d7839913ba0fa402d81fd10722a6c623824d14ca19c42b984610ca101c6002897b004a104400e800114d2016c0fe883f151e1e4431881b71589016e0028738803f1d4c000802507d20d8c60780c910722a142d085b315362b8442f8911188e1e0c5d48e3905ea2092001c00500da29940008a69004a10444bd801d000629b43c881fd150a217c00f8a350afa140433780530e2a3a7436285bb13862d640f48dea80a71e444ab86df0dc608ac5c0861a803f00144bd8025082200740008a69000629b40fe8a8510be20fc54787c11082225c41c8851153601b453285ed14922554510866908822dfc31982370d3a1cc4397861f0c42007c4ee83e9188e0dcc129805b138602344f983b3076203840e581d8803f00144bd8025082200740008a690cd2000c5368441046e188430f872f0e6207f441f8a8f0c661a745bf8a8510be1f04420889710ea20e4570889b10a21e440368a6512ae29244aa8a2106fe01c403a813b003e270c04689f307c60ecc5f2845501be187c39784410cd218cc085817902ee14cc255820908ea014c241408d8f223bfc1e7816b16f21dda00fc4410cd20004194823d050a012c02c808d082a07a40b880ef0a66166430d86150a0e173c2f180b10f160bc436e801f04c502361f585ae80eb188430f872f0e6211043198025149225544bd8a2114ae156c12f83690a5a07d408587ad0f5e166410482bd132221f43f58b890442162471a8615038217aa038c97b14d219a45368441046e188430f872f0e6207f441f8a8f0c662a1442f8841112e20e444d802512aa28842ab857306d214c429681f514ae1eb43d78209057a238c3f58b890d7638d419481cf038a1052001c00500da29940008a69004a10444bd801d0bda29244aa8a21043a264413a8241044227cc4e18eff079a034c3be800280db00140008a69004a10444bd801d12ae18d430e806d02da29b43c8807513ba02340ad80710cfa14046ea843b181e20e441f8a9b151e) (ReplayFast.packedGroup 6 0x1c60ad807113f6259c503873714160b0c1d380af08c2118c13382c3139211042b48105051624ec1b08841112e14d42cc85b7130a0a3452785490c2902be16189c906c6009422089670ad2041450585ed127227f40578ddd06c2280442387f11082154444b811b0a6a0d7c11b838902b216dc07983010172083a038ca0702b60094280896705160414038839b133639fc22a80e108be28042ae837d1072084442040e1940e14041458a0517be20fc1be40cf804a187432e8ee119c101c6503815b0a02259c145893b13920e9c1b180710aba280439b8a0b02c2045459080e10e3a1a5406781fd0bbe330c36381af136d033e2808115074e050c0048ed3057a121c03785490c32184431b823080e3281c0ad828b074e27244b38105004a140449d807114020584067836d01ce2c8408ac5e3185e075c30c40e78e3a1c7c769800b006e0a6418b8276819f281c1458105140a1874012807114021cdc5058501057a121c025829708aa376c38e88db124a1b3c3228a2302360e040fe85cf0ea61e2a038c501024e01c421d82bd090e012c22a858080e314442988daf111e012c44d8c4b1065016e06780a90a0a3b8a002c8bb0009009e50382db13f619e4171805b12ce0e744e483a51336059c0af802701de12ec39b845514162a344fa8841140a225c5a18a010a2201c42808a030ab2304a038c28b140e0b6c4fd867905c6059c0b280270922114c261861b0299016e14582db13f606dc1718a07004e052408a80e71686281430e81fd02261cdc50580250cf203bc49d815b0a02177c2f1827101620bcc38e871f17a21b841898319062e3b4c30d8cc30ede0e4415e81e900e227840e4804b136e016c60f851b1e090bce1a4830906160e441d342718a0219e41128dad0b862f4422980cf057906de0ad8a010a2215740a4811305b627ec50380ef127627f417989c9073639fc232837d04e221045278897036e36b2179c5110aba05241bf8363158e03ac23483a703ea02e40e383f904f22af2171c2db13f615ec0ad42db82b603bc4fb82db074a15fc4cd80250cd20b0c4e48a8d1072210441f8ae1112e2a3c17087371416057c220825f16da18cc3178a010d121ad4394854f0b9e35ba170ca8d107e2a3c3e086690c3a27d45db846b0c5d0b6e4b389831336009c08a80e7022615a4077828d140202bc151c39b13910a36503844108ce0a2c49d85710a9e0b0c2a885e31392118c54682671082293c05888970a0e1c8429a4027940e009c01a828d14060af415189fa857b15ec15e42a385462724161c39b1336260c1ce8966854703bc1468a0305460d8c1bf84410e6e282c1bd8841112e097c50082c30e5e2d6c29989670b6e04444c242c38e6e282c077837b107e2a3c01380330516281c15c86310cae19a432d869d0d6e266c50289b7074a2c345af8bb31c550af633c8dd485732cc41bd42a38af615c44fd80af14010a362f6815a85173b340ad428386720c94577427588023b1a0e6c3f7076607343c2426f879a24d4157842a84db0fd41d882ff0f0509a61bd88c90e620b02131c49709461b2a096c53f0a7a04b4170425d86c6215a12dc7810f0e0bdc70e425983a2031a120c6c918a508de6858a8c811b169c2cd852b011908763b387290581084644d88971c4608446cf420389c61bf20fec54f1c4e15520fcc0ff1d4d07c6282887e83b33a9451741cb8b4e11ba0e4c36306ca271a0e2c06f0915016e3ac805a836f166459141718c3a12e20b6c63108961eaa0b5c365185904fe289852e824b0944666410f8aba14dc6d587ef19e903ce0e386e681d704141b0855d024e342a070cb210cf61c7a06dc3bb134d034641c889b11bd03160258848817f386429940b58b9e237a046c4830c5d01d61b88b9880bf0c0c3c1405b86ca37dc553405789921732027c00f000e2302011c385070e097412d8890803f1cc431840058ac22b62001c01f000a000c0a484110755007e002800114d2016c5248a21003e000c208805f009e00942fc81050bda1e442808bb5107221045428ae1112e217c01189910b8a125430d8611138607a42e785f5082a26bc18e808d0cfa3a7438e85df0d9e295c3c5855d021d008e0018005004a104402d85f9000229a400f87910a022ed4542885f107e2a3c42087c30fee20e44688105009e017c1bf8a4903f2105418e807514ae015c532861d016a395c0aa811b017e270c362871f0cae19f4738862f135e149419a8023033d02fe2808791011a3a742ef854e816b187418e8025009602d44e186c50e3e1c6c32b867d0d9e18fc13d89ae816b17d404689af0d3a19f462240758006157403a408d863a0ca438f867d135d013e001801f000a016c0008a6900be0f741f189f3004a10442fc8105011a013c4c8408d8f2202d2027c08d0a021e440a48411032a07e46f680d1063a19f438f8e9d0d7a16ec308804f0c362d142ef85950bc2119428480a9184101d62888003176a210444b8bcf08962c8c2cc8105115a2a1442f87f7000a0004534805b1492255400f846703f2395c12c85a3082a04840928483036e27cc03a89c30d8a09a203ac0bb0bea0c7c55e405f8aae00140008a6900b62924510801f0006104401285f9020a17b43c8856f14ae144402f8075176a264441c8841150a1714570889710be043c20c878503d2173c6a7405f80b6))) (q (q (ReplayFast.packedGroup 6 0x242218bc007080d0c360038ae88613001c54942d5800e29ea058c00701610b2618482728053001c1e684bd099202540c081a9162e1c941778a7d055e00a405841c5807a2e4a0c1c9c91302060c4ed40a58bae344c300406181fa37c2024c67d0a0a0712023c3a707b1010e59785508033173c3c540118b6e042c008837b10822a1474b40118e5a1ccc604400f8b52199422086a917f60cea003c317065e255c0088007001e006446083a305a90066008800f000e0b2445380a5114600644ab80470092010c229898310b215d403084ba85930044003800f061a006470088dc80c3122433c850e8033255c008800f000e00642bf88c10af621642b888a70a2212bc186401986620044003800f062e01244ab806100320b2442c83a3067e2302030c011001e001c4ab831707462304451806113062162030c957062e0e8c0038011001e228c0238049066a0e6403042a58c6a0a92108c63507f9016e31a805a811f08440474443975e023a21bc63510d110ce391808e88571294047441d9982023a20dc553011d052e0a5808e883318d478f44178c6a3c7220aceff011d104e5b4808e88172b5c04744098ca6023a200cead011d0fb665e808e87d7326404743e99b8e023a1f3cd9d011d0f8e675808e87bf36c404743db917a023a1c1c383011d0f66569808e87a32d0c04743cf8c92023a132c265011d0f1622f808e87771b8c04743b78dbe023a1d7c6e5011d0eae323808e874f19c4047439b8cee023a1ccc673011d0e1e337808e870b195404743738c9e023a1b6c64d011d0d9e328808e86af192c04743498c6a1baa1a3c63508c902b631a86ec815718d4231404f8cda023a023c347128202b44ab830d0022011c2bf8571009e01c44a340478022001c00782d50156125c0568047097e13244ab879b0c222d942f54347815a011c25f84c512ae0124021857b091102b602384bf098a255c186804900860044003800f11ba02b41a389410912122c2ab85750cfe19e43398947125a254c047812704ae23621a3c0ad067f0cc44c1892c867711042b285a909a220f429640ad92520cec18b4047808e0cc44964071820a078412f404780e2254c24c80ad0092011c37483350caa253a19dc3a312ad0cd618682571d72234c46389570e6e33f44ad43318022001c007832f05a901c64ab8049008e01c44a7866d0ca101c600786ef12ae004400380031d9224ec31a807112820cc408283a312510cc6197892d05c20c32038c4990cf201c2197c3a112ad0ca6216834d07590c9e2d0813e863f130428643178022003c00382d4861b0044003800f05aa24cc1cb895685ab000c454408f94ca023c00183a3140908de2208df4811f023c532414d8b6e058a047c08f1356000c1d08a04811f08dc1cb82d5062e08dc186873714ce053452d89d9151a2a14488808f14c619e46d6822708521d4c4c68b1b0b6e2ac2047c73714ce09e4377808e862f25dc18b898314610c5e4bb8bb5029a296c2cc8237062e1cdc5338a8512221d4c3b6831f0d3a1adc33c85010e3e0d544df431f94c609e44bb8f1d0d521ef45da4317829a296c3cd8236861b04144bb430b982a1d541bd4301967a2fb448b42ff875e0b6c1d6421d922a233410e42f5912e3042047c08f14c5053671d8a6705ea29941d185ed02990be66918aee85eb30944bb42f38ea60972171c72d0e5630b216dc3ff07790b56518898312ed0b0e53d80b103022f8215ec21f06ae29ec6e242a58a0a02a433e871d1d6a07c214cc93504de0abc0d382ea852f0d941da428d891605bc243420d87f20832145c75f15e103960bb80e484ef048c0f5815684e316ac59c400591260012133c8e7055108de0018a0484630f3413781ba84571aa4332862a843314fc29e81210201019e0fd8066842319bc36f871683fb14442ad8d8283cf009c50440dd82420372018c031098e114a0f0c1051ea506de0128365054906be196837b16260b4209bc1370aa1059e3af83b3170a05d40bb8ca882cb093462341618d720b44259863282bf1b5412a864282b71d7c6c04115912e14d2013c74d0e96009a073c363035d03862a3846080e313e470b4027966e01c414583a513360e744e480e1181e2a14488883f0f8220e4503893b0ea6039c4f08027063a2ee4502815b130a16dc3b686b7136e0d1c10c81150c3207840f383bf05aa0f1208ac31d0a0204520adc071074a266c1ce89c901c2303c41f87c1004e0c745dc8a0510721d4c07389e1150a2444503822102b616642e185bd0eda330c35b8eff136d056e1458a0700e20e944cd839d13920384607883f0f820c745dc8a051b5a186c08ac9fb0e2219a468740278ea601c41d2899b073a27240708c0f150a244441f8a8f1072281c08a89850442009c4db86b70eda16646d68cc513f504563a9807105160e944cd839d139203846078a851222210444b8363140e042c2db876d0d3a1c7c28089fb0cd2110415d82b881cf2b8454d80e100e2009414583a513360e744e48a0712760fcc5bb849b18de046c1268a050c9a1b3c37186510f1608ac08a402795c22a6c0708071004a0a2c1d2899b073a27240138a070442039c4f083f316ee126c637811b049a281432686cf0ca21e2c08ac5cf185e1864280846081cf034c1e68443115202540df85c30b7a23ac47b40e1829a01c2057c1e1077d) (ReplayFast.packedGroup 6 0x137e24e838709560f1426a84df096e123c62e8eaa89ab0cbc117821b09a903c60bb80f1033d15860f9850887df21ac45842b5856a1b041744377804a0d941bb883915360fc44438c0301d62b1c1f7820f8172083a231c0031411007600e8462875300741d441cf803a073a091c01d02450be600e82f88aa700743a84283803a0a0a12dc01d04b5059e00e81668a9b007466f408d803a02322a4c01d150d008e00e8022834300740d0426b803a09aa2a3c01d1c39120e00e848284170074105433d803a0cf221fc01d087d151600e8be28a830074760453d803a387a29dc01d152914e600e8e248a57007468f4527803a2ad2107c01d041d148600e8ca28a3700746a6411d803a047228bc01d15dd143e00e8d3a8a1700745a64509803a35aa249c01d0925141e00e87a68a0700744404501803a1f7227fc01d0fa9028e00e80a289fb007443e44f7803a1eea27ac01d199d13be00e889089db007455e40e18982038425b44e5885212da26cc1a709b1138600189b689bf0f14255848689b30f7c3bb44d7893a1c7a26ac0b1061a0eec38e44d3960208b425b41238cba048a011c7430045054e1f98152825b1d1409641358e8604d2136c66510a50876354821c842b1d7c13641cd8ebe07320e3c1c70429134600e84d2841b1cfc10641ed8e7e07b20afc66102bd01b639d806c826f15dc09b415b8e7e056a145c73f0515133e2f68584899b17b42e544c98bda142a263c5ed0bcd13162f685e88003186400044c18c2e000225fc615000112e63088000896f186c000422f845e000210dc21b000112d62ef8000896716f400044b18b760002116c22d000112be2b98000895715bc00044a58c1e0002250c5070001127e2818000893b140400044958c16000223cc5e3000111be2f08000885313f400043fd8b8600021efc5c100010f6e27b8000844308840004225844a00021c1c5c500010cbe3ce800084df1e44000425d8f360002118c5710001089e1138000834f1e54000414d876e2ec2098c359085900de1e28366803b292400e814d134600dc4b78397034e274401b896f029a04c426b84d5004a04140098a390aba388c6ed88a480270e642ba801283b315ec00041a7930628a20a6c3a1003904c60988037149104c64b78a49000627f409883a1134504c600189fd020a292426a89f5072e274201bc3a3003b000c4fe401b81e63afa000ca5f0e92297c00e8a5d0002280c4ff8753169e09744c5813113da11e400d82310b3200dc54289111de100de00e8a5d0002280c52f83a312ea04141fe401b8036297c00e8a5d0002280c1d18975020a2d3c09889ed08f20f1c2168a8d003a29740008a03026227b416a80b307ba297c1d18975169e0d8c012832f135227fc51e8a17107220fc54d8a8f08fe328a00dc479026227b400e8a5d13fe297c3a98001169e09744c580d314060e8c4ba810506c60cbc4d484b7078e28f450b894903d210a41ec826f05320abc0c281a70d3a2374173801b006e0de44c181d9108220fc33381230fee1f0454783db1ada3ac46674131803a29744ff80438eb20d946de401d94be010c012801c8087010c4c5832f12ea000c501814d14be013c098839703d20f640ec89d7077603ac1f58a508263053423c82c5008625d40018a031b460d54377832f135211bc1cb842d13ae04141ee81310705053623c82c5008625d40018a031b460d544c586ef065e26a452f846f072e04144eb814d13da127c21683dd18de211c53f83fc829b0cbc4d48257154e045641c8a9b0935010e19789a9094225d452f849d022a155c3c78eb1092a0dfc009865d0949004e1e283df0026010a08ac14d022a12844ba8a5f094b0cbc4d48a3d1292260c0918494829b045408589ff029a206c250897514be0cbc4d481d91a0a0df421d884107b6225c0fc8a50822b042c4ff85b706fa00444208629022912860128a5f003b0e8c00e434f8b6e042c185c6a90cce0c2a1a1c34f068602c2115c4410a661cbc1154275878e09d224fc47907a60a6413786c70d7e2eea197c003065e280a23cc479092a297a24ec67b0cf2076224ac003169d11f626184bd092111e64ff80e713790e0e1b189751e5e29441c18983145d0cbe1d08a5e84630cbc19d82d7030208c223ac6ef08df000c75b4137878a04da235c3b70d3511961d3879306b21af41db871688c701d40b3445f87f21b5c6198c4684c3126c5bb8261023e34d20a1c14303af078c0eb842c88af0b541df4419865a0a12205c3f308d1101e759839908150ff65468b4e8753160c0868482860b0e840018a06858726b4522895108320b0c4c18122858726b420c861d148a25441618a8d05c220e441f8a9b0f822a3c3f081ce8587303c41c82c3107d0bde43286ba839f095c1b18025071231bc0e78bb905120bdc05d8aa8858726b454d8c6f11a21204182825706c600941c481cf083218745228951143a1f045478bb9051233843178c67017612c470e88fc8247095c30e8363004a04142288a8d13ea31ac0938123107220fc22c88d10f8221b4738828900aa1f720d5c455078a06ac52a42b380260acc06983a880bf017c6234007800e0b0a15ec00705790a6600382988463001c118426f800e09ba029c00700a5085e003821687b3001c49a433f800e23e219dc007162d0cd6003849e8663001c250432f800e)) (q (ReplayFast.packedGroup 6 0xd9c22a84890356056c7878a3707761d4c2bc80190702031c4f983dd00ae1c442b9842d130e0f1c2db8b1f0055015e00084b7054a12d4186857300ae1c7a0d5c73715c2226c0a4837f002606ac52c849d015e1d4c26a8001029e173c1f9878a82b719a451641518052199c080405380a600a4001866712f20e8c013405380521bbc02981018006009a029c02907463aec0148025049a095c32b879907460dfc13c875300a60db436783bb06ce19a422a896d002625cc080849d0af202bc000814f0b9e0fcc5cf89190f15040628887530ba6156460e4053849a095c01485570ea6195c1d1866906ce0db44b68455078a158c36789730ba6144460e40298cae095c13c80031412199c3348a69146a0404015835500520d8c029897b02a229b40ad849d045a2c0430581e39cf600020adc3630056000c5048a210ada264418082bd13e505461aa87d307aa1b14307808f0e2e1c7c62683bb09f2141410b8447016210b42c881e3082617ca029c37f02920eb2014c66714d2000c5048101005619a451a873f0cae095c1268279065e1e4c536815b005217544c84029800628241e3841506aa034c0a882990052111c0c380531166025417780330369014e1e384571d422ada014c3c706aa2f247508355078e2f2404c80d31166014c0198de9005206d214cc00314120a641e384150f2629b434e86c706e6111c1ee8e4082a30f1c1aa815085331e4c53685a9065d054614c83d9084a1c2c0a8415b800628243338a690f2629b419781011442095c4f9815b06032e7c180859d0b01056e1f9873f184e242c4288ae102b5182e24e84d286e71d4c0018a09065e1d9c4858ae11e661e0c52b86cf078a0dca107cad10f1504063348a350cae095c1268101006e295a080c0031412199c53482570cae19a451a80e714da1e4c1b18a2104fe093c126803f0a22182c30881f50c1e3a344c8821f0ba604044528843173e2a344f980ef12ca2f341f3844682031cfc23b820f0201183e3c9849d045a2c0430746118f26155c2ac849d045a183e0a684b70c1b12c41ef84468c1725ec7a881270aba25c22eac3630ad916b61e382270966061c0dd809108ad160654289111072214454d83630ea60fcc59e8a8316ee16b42954439802e003400a84388913049c082855d0b0111f61b28e8c8757130c23e83ab0911024e2ea80928c130dac1f98b848c0f3c2c06084fe85bb189416e43818e7e2a6c570890d16ee126c12683808bff0d5401545fb878e00aa2fcc5cf0b3212fa056c49d0cf21e641aa84d70e3a1a5413a80ac8beb234c22e45f3932217c67468a568bdf30fc15f830f06d917b61ea802a8bd303f41be45e78ba2386a296c52d0a93145428985488bc71cdc53544c98ebe0ecc03a858281af035c26445e1849a163a2e6c5c113b916366908548804713b41fc80228aff0dac1f9875f0766344414542678dde2c3433e871682b70dac0ad8215170a1a3c11a826686df069c3bb422984520d7406c40c38dfe030c37e40a186de028229bc30d08590cf6341857e8187030c19e44e184ae33f454e8eb8898f0794263402b8b9a27140158c250bc10b761288b4a8057270c0158737138900ae4e184e10bc20e844ca85e313861d2c27089c3074226542f089831386138412e83a1072e26e416e89b3132a163401542dd804a26cc2f081491386004c4dd85110aba04140938a8d08a220e4126889b18620d9a015c9c309c217840a4892f005626ec1d08995072e26cc4c18123002626e2015c9c309c200ac1d08994805717844c189c10bce26cc16e85371386138412e85e11372076424e802b09aa12dc08285110aba078472a402b937209e44e085e102920d1c01542dd8bc2270c027867905ba26e22f3c9c3072e13822f1c1d9130626e22c6c2570d52199c3a9845d1c0a234446a859911e2247c2c645e192c2270c1d184e08bbf14442ac85d307c5173639b89c2804339b44858917122220c446480208b970dac00e44378f2610da2e2c5c51469172625a85968b8b187422082b883bb07742cb45c3908220fc44b8a8f1d2517064d78003072628222dec17902ea145a2ddc5d31c0516e657d8aaf146916be1978a688b4f127c00045a5806e106c126811b0b1d14fe26084bf093a161a28cc49d096d04c61978130817302e4276420f8a3204ac29f420b8182082c300402d837200b40dd40c18c0203042ff415782ae083c0ac42bb8d6e1e7a0c4c457031202c2084c10908960aec3f042f585aa10b2171c5670b5204141718b28843b159c2d481050d52087417a8b288b1f009460d44ef89de398c27f438986c60a24638838889af19e426b458d8da6346437e85cf09c612e22c2c11b07a114e616a83bc854b086c23c800082cf0d6c15240b78cfa0d645e840b38166008a010cae110a21d4c356832d0cce369c6e18f1b059a34746b681610c662b9c398872f016e2e4401081cd1a6e14e40b385830b4a1dfc2c7458382ee05e42a4457f88c20d5a1a8c35110fd15f61e286828af712ac25c4579843608bc058400787963c5c2668f03000d016e24e802b890e123c02d802a87030db43678018815f013c3cc83a1072e0e8c009849d09aa000425b8591174e2f442f582d5084e02ba00cc11b070200642a745738792089c2164571844e12cc260456f8cfa135a2b6c5b10191158e0ec823108c1) (ReplayFast.packedGroup 6 0x22e4423827b0dae1b44152850118ee15142af42a5804a09640e38e2c84f7134443886670aca1104275847b123a23cc423802505da38442f3869f0d5609ec14183fb188d0a463458cac83a7000c0e98e6d122e210c1ce83a3181e27220e9c0030746282a061c1d3018508ee1e980d082bb081443c815c82b712c40ad40d381a60342042c32d010908c611380d181a226420f1c32f0af200aa0a7c2b50522184a080c761120d03d6197860a81b70a9418640d58d76124c47240d1847600644c780d1054e25fa068c3a100062612067c2b705d50326069877d187203d2057c62d058202b633289a0815703441b0405b896e130425a858680331bbc00c8100809f0fcc0cd40198032016c61280190dde17641cb804f0156016c0828799151a221c39b83a101aa296202dc0190bb21cdc4be86ef0b520e5c027805b019102ae2088963030626041e483d713e6326c4ef405b88220d8c0e48c590305013e00c83970e6e1764027805b184a277a02dc0190bb20e5c39b804f184a00642ec83970e6e013c02d8a5903c2137202dc5d9072e1cdc02783a10f320352027c96305e625f200cc47507ca185c05785ef0bfe006433c81d9093a135c34e83d5084a0f64067805b01560d1c4d88405096a02b425c8105009e27ca067c019093a076433c80af0bde17fc23a815103c61462055c0af0bde17fc23a801909ae19e424e871d0d9e1a7430b805b08aa033a027c5991559006605785ef072e185c1f2847501b608c40278997134211042b487370e9603543a980c712fe089c2ce83dd004a37741af8847123a046c62380190aa2093436780ab06d9031e08285b703c214d2027c0db04620f9405785ef020a17fc1cb802508ea260c4e78a8d024620e4027840b15362b843a98381029e17ec13a8579085a0f7416a8c47018e1284631801881b70f942f783970c2e118406d861913061d2c4e78123024e0d9c12684508c33265c03889a0815f1bbc08086190c2e0f9423a80af0c3619e402d83470e6e035230dc0af072e0f9430d86230246273a311c3970c323c1c30d80af07ca36d440d8a7f06c632cc1f2461b8c2e186477540af8c3202bc205c61707ca1cdc5ae40af872e186430b83e50bb2004c0ec80af0e6e3c1c4f9840b14b1186667f83e48a331bbc001802702a2146230bc6ef0742040202dc4750bb2016a1f2c6ef0bb2000c01386170bfe1cdc4be83a112be0e5c4b18475181e20e441f8a851536214454789110b6618644ae82270b3a0f740cd8c47018e013c126802907ce0f943de86330b32110428c896c87cb0f7437785d90006009c1cb896306c61cdc4be875312d211d434e871f094210a416a83e513e6162429546198bb21cdc4be86ef0006009c1cb89630742257c6078a851222210444b88430c2e17fc1b1875308ea16dc0858b190d3a135c4b684410cd20b9c0ac85328c2f176439b897d0dde000c013839712c61d4c6078a8512221adc30b8b19044e257202dc1d900b5185e2ec873712fa1bbc0018027072e258c1d0895f181e2a14488883f151e1adc58f85990a3233144b6451988ea076428c43a9875206da30ac6b70882041400f8b5b0e661cbc5fe837a803f1adc44c889510862a3c00f837a86ef04141bb45b38d6a11142d98c2b0c6104d61f9875f026917be37781008bb31bbc1d18100824704144fa8041024514b60098a548a2b0c144d640f98a2a03e42974005800a367a1f1cd230c662f5c31786ab011a188429641038896040c5eb40538bb20f8a015c053005516b62d6802a858b0b142f740ad815a00aa131c2c504c50d461a8802a856b0ad401542b3856600aa1a1c3430055105620a802a86530ca4015427584ea00aa309c87b00551846465802a84830904015460f914200aa07ac0f500550cde19b802a81a7034c015418f858a063a2f9cc8f005517561628de28b3b3714015458191d600aa19dc33b005515f63e9802a8ae730f4015456d98fa00aa29dc80700550246048802a85630ac401542df85be00aa156c2ad00550b5e16b802a85b30b640154345868a00aa15bc2b700550b96172802a89ab1b040154489858a1b2a04ac09500550d361a6802a813b0b1404e42bf858a0afa175c2eb0055026604c802a88f31b240154247858a091a174c2e900550bbe177802a884b1afc01543d98d8e00aa1eac6c500550916122802a8487090c015435386a600aa1e9c3d300550f361e6802a80ab01546a940b387ba02cc16a43c7895e12fa182c30514d10dce180897886ab16dc29a8ec511310c8e23c854e86031c1c50340118d6e0042173c8cf1132042c54b42af855e00aa12cc1d304b10af6173802a853303fc0fb852f115a168c284427f865a383a10bc6ad192d06ae1e2838482bf0dac47e415b896a12fa0acc72f0a3a0ae20a8c49d070e1352045c6610da613ac27884e70ba6175c29386230106375c0af40578d7a1a541c2857d06d9014e1aa83c7085900a60a8802900ae0974045810500a5015e029810500ae022e546883f151e210444b87f700a6052413f8253007e159c690815d02b2072c1918d7700fa07ec08f850909fe14ec30f87cf089618c43d986a70115015e0298105151a21043fb8053005209fc33480570aae07641188adf02b1015e01481510cce19a4542891110722b8454d827904ae0094029827f0cae09341b687370d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x3420bcc1bf01a105de19784de82d7199c4bc41698936283c49141678bf60ef20acc505194905464bd856700c1045608a8c0e82773c3c00c8669146904862df80d081930abc2bc8328818f29644be80ab13bd02761e68221019101361d883b3055205e413d401186da00441db809d05aa27cc0268050813b12841ae871a80a308545cf404d85361a6a008c019065e118a000c019000220e400880ef1ea2042c06882210966013426084a108c62e7c4f981870792115a026c4b30b2a06e423183c90465007e25a83c68023223c41c8019146a11040168a6d154e097c4f98a57002225ec30a80030ad2282429a85ad0b6e0342008c4b5003212bc2a7813b1781000600c8a35088200b45368a9b009a25ec008859909661644068810b003e118c00089f306aa155c2ad8a570a9e046c09d8b7713b9000600c822d00560e541cf82d513ba26bc25083630cd200042ab82a4803f042c35b8133003e20fc2998a8f1c31004600c804d12f601444f9836d045a004406881870792115c0dc84a102d212da008c019005a29b40858011096a07f452b4011898212fc250855705aa004401540518032118c1b28375003201344bd822d150a244441f8a8f1082225c00c802d14da11042c489550b66014425f84b514ae144412f855b0751014622089550aae12bc52b85110752097a026c851153611042c48025003200b45368955144218540018105130615a450485c113ba0d8c06380d1044e16b42ce84b307a627cc1ee8759154e0fc41d98c4707620da441f817302fa08d40dd87fd0f5a01dc02887b2805b006402684b1005a1e840ac89f30f6e20e44288ae1013a28d44c1857f0b99027601687a10032013413784b106da05644f987b71082225c41c875f1ea2162424e812102a218740db8511013a295a090c89b06ca00944aa84b70982155c25585cf14ae144458e8b89024222b40fa81010a1d0566026836d005a00647a8815902662a34068899f13b90566137804d09620db41e587770d3a056424e8839107e226c547816b173a0f2c00c86570cba26bc1ac816715f210dc189853882d709bc02684b106da0f2c3bb869d02b2127400c802d0f42054426f84c114ae173c2ca88df049627720acc02d0f4200647a88a35088215a41be813f8b86210441f8897151e0ad4318413187960bd204ec4b50af500b6026826f09620db400c822d0c1600b42ab84af08c202741eb87770d3a05a40dc85950ae2138c389870d06ae295c66e8a34813b00b4257826f009a12c41b6860b0032027205bc46f159900b6137804d09620db4305822d003215f424b815b096e12fc2508595005a02760688a57016e28d2016c3d7037600b404e40b7821604cc560825e809b0064231826f0032013432b8e9d016e0d640b5871f146a10a4223865b08c902de00c8e9d009a195c13789af0cba19a451a849d02621c7c223842709b101360ac80b7009a0342098c26f0399036e35e846b012e100205bc26f07060f5c78b404d84de056435e8019021602dc02685c1135e2774232816b06c61712026c6bd0032042c012895514421a1406d89f30ebe0d945538839108220fc4288897151e04c4397861d0c4211ac14d83b1076a0fd41fb817902ee04fc29985b50332160c28b804d0f6504fe222844b0a1d04c60db851d0c5d036e13c855704de00641e58f030af204c43d083ad130615741ff8a3514ae10b424e80da826309bc35e87770b320064085895502920e544ee8a8d1072210441f8a9b112e1f045478109026208dc51a413184de119c12840b784de056435e80190216255405b89f307961ddc2cc813102c6211c40d813f02920e544ee8363151a269442182e7146a09460e781cd893a0e1c0a6413f84de1af41e587770b320064085813102c6206c3f882791e0615e434287a105fe0eb44c18d0503ee1a641ff8a35088a0df4216849d10820c741868715112e0a140e08387027e0954284413187961af41378f030af21ddc2cc8019144210442e089af13ba119457f816b02620d8c3d08a35134a11040598dfd0a6902de0ac86bd0d0a02dc0e642159072214430441cd8f420d94085802500322554510826f06f60a9441c8841107e28d44288ae10fee225c547876317ae111428181cd042a13fc0b581f7135d05ae1ac856e816f056400c810b045a1a1413780b70afa17b42ff83950b3210b44ee839f07ba2a340b589af10861444173819b14ae0fa451a40b786ca0064085895514420dec1528839108220fc51a8897151e1274580860b0ec62f5c2cc80b7088a112c07c852f135e13f43d684830a220a7c11c8a5704a2137a0acc26f00323a7422383df09b23bb41e580d113e60d940ac822d0c16139451a855702160a920acc01904de0f7c26c83cb13e60d942be8eed01a2129c4aa8a210f4203f41bd8839108220fc42887f7112e2a3c68e815902061d8c264850307e60fd41fb89dd09fe07dc2e0415987be0064137836506f620e42ab856902b2139451a81b70c3a05421cec3b107660a742de435f86be277a1c0c343048a0af21b6c01908c50d86122861086bf2f9c4d84347935e0bb600c85148573074c4af42b58e5e189c29842a588820dec15c88410e5e225c77a4049809202c20e9c01903a6000c1d18a0684f7124c41441d38e6e074a02cc4d110e2199c2b2844109d611ec02c8471123a) (ReplayFast.packedGroup 6 0xe606b8387000e0d5c023804907761e4c00c802d02b20a8c3bb85930b2200e422b808f8aaa005a024c0190759011e06b838706ae0eec1b380070b12128c24b8793003200b41ca80470f4201242be87770baa1a74387870d05b601a42ab84cf071e0e2c2aa81e903b602c40668223091603f421d8a2112aa26bc4f98bf71a0a0a0408e4069890e3aac247404980321e4c06b838706ae0eec003802d0242164c3b885910496056400b8045808a104a01cc359007201240eb80b08093029c1cf814680730d6424b8c5f0aee050c004813d08a6012200bca5708fa27ca003c0d7070e1e4c00b80390012001c221801509f21b0c5b981590eee0c241dd84c3091601cc1ca827306cd001e00b80d7070e1e4c03483cf16e610e435e82f702b2023c00382c50bfd01a600b803901ae0e1c1f380150f26035c27c83870d861c5438f834b0eee130c0ac826d005a00640c480690e5a08fa00bc0d70f260e1c016801903420f1410783e7002e13e4361826d02b21ddc26182bf048f3d1411fc3c50be1083e1c3823f079e0bdc5b980168343035c1c3835701ae0e1c219879300320edc00b86c302b20d9c126823f029b14e408ac9f3022a2772034c6cf01ae00b400c8455078a0f3c034403981ae0e1c0d082d7029a0f9c01c800c80d30afc52b89f313ba1cf42e9847707e6083a01cc0d709f20e1c3c986c30e3e17fc3bb84cb0b321c541848159089a09b4016824706ce115415f8025059201a418280390aae03bc2dd8afa85930064377826f14ae38044ee42bf81ae00641c3802d072a0c5c3d08391099e07ec07e811b0922012c0aa87f114fe17a20a6c3870f26053428284f9001a0edc35e82f7000e1c5c18782bf0bfd05361c3802d0f2600640a6800d0d861134184871f0e2a0b241e78395099e121a16bc0d70f260e1c01683e9078a003427c86c304da11342458487009601a42ab80670f41068600c88b281af035c16b81a100321e4c01689af0b9a0a14151810b1ea62f62142c02d00321594220813f073e3d4209fc69d027e2a320d0c2d701ae04ec00c802d0f26068415183110aca260c173828512f50c463c981a102160a8e1aa81210eed068634e81a101de00647a884410216087c31983550242233c0dc8843030e08ca0d0c69d005a006422085651306170c0d0897a81b7061c12540d78dde09f43c982a30d7a00b424c83b701ae195c2328019144225544d78983042a13444bd881b10e2036c5e98899050b210c0d0ca8d1941036e016856508821af41db84650f261bbc208810b01f60d541ca818301b61154649847109c61c6c18e830d050a07040d04309874e2f2a16bc6ef04f90a8e377827d0032111c01687930d8626d4136c35506821dda10ac5990b56059e1aa877681970f0c2ca84c1019615cc1c0833e819312c413c84630b820f2c1cf877704c603240b341df812206ea0dac5cf0236104a0c8c1bb05ae0f0206ecb7b0c65030e15b84a30c1e0ef40ef819080f31b4c485891311a22b844078a731a32030c3ff4043898e1542013c309004e010c3548b3680872cdc021899b004e04144fb8939036a112c222807914020df405bc55d1306041433380251072210441f889b112e2a3c1938ce10582142c06e848280f306d421d80431336260c4fd8027043a07640828667016e33841608399078a1cc4246836706f2012c03c40b78086266c013821d130627ec0828025118a02dc46741b58086266c0138667043a260c4fd8105004a3414319855d118a233c50080b790860de43968ae103b2101a035c6ad0b862a32021c309008627ec01387370ad20414505875304d9010e59b8043074a30944b3404385460dfc39b8a0b004e02dc0da806b008627820dac0270e6e282c354810b0fae2a3205bc363004e1cdc3588a0a80d7085403583bf07860c4405b858101320db40da81ba816f0d7405b840c80d708540c08185030e0d0c15988a900d602541b080b1044a127c06c437781320bba184c1d312cd055e1fc8156836b08941844195832a133208bc195022d026e0ca809a832306540c84113832a044a068c1b501a106ee0dd80d0837b06f406841b983720342112c22501a10dc61c180d086db0ff4068435d89660342109c21301a1024604880d0836306c406841b38366034204ac09501a1044608880d08447088c068421f843e03421adc3c901a10d561eb80d08133026406843418b8e03420c3c18701a106a60d480d0835b06b40684181830203420bfc17f01a106160c280d08647029430342198a8608620abccf502ad001e003802c863f0224293408b8e76022a09ac36b02690c4e00183768487006429f414f8486053a0e3c73f038d00fe2d5803e8247260c09142178cce085a13fc66704fd0b7639d82dc860b12f41d542c3860a0b0a138c56704e107b61fd81ec85ff17f428a41f186b607c217bc6bd08d50bd600c8e9c851b032c18f42218cc22774085822084fb28d400c8a3284f7255400c895082830504191426f92f600644bc425f9442006450e425186820bdc41a423988e6303a113ca35027611045f4828484430d8c19689f0807f03fc0fd81a2807b00f401f858f126108561e680d083fb12a42568632839b00943ac836519b106fe26e8bdb0b710666310829f06e235b411c827d0595035e06b871482fb1c34384828c813b16a42cc85b7013a)) (q (ReplayFast.packedGroup 6 0x233c42881251062062c3d68ccb053a00741fb84f68047065c39b801704f6097c00181e714d200b400385ab0c3a008c32e8133108220fc3e18897151e33840848d1d0d7201041378567007e32ec07c82c70e661f6a020c149072a01040ac402394d200b400b800303ce001c41585ab0216097c1a385cd06c62a3441c884115361fdc3e1839f04de159c13b803f134a019c03d8022802f028403a82790006079c00b8167010e0dfc0578062810f000c0f3813f04ba08c400c827902b2303c11c8839107e166444d8a8f074609bc04381d9002612fc05a8a5482cf000c0f3801700320e5c0b3413f984a018e0e9826e802f028403a81a90006079c53480e702b204fc19782310ea61adc0b68839108220fc5428897105e2a3c488876d0b32005c4f983ff06b6050c031831d0321005e44d800303ce29a4197802504be0d940cc80ad08ce03d40bb826f1ea2295c00b8243163a14442e7844b043106a600181e700ea02840738159090a233c421816d86fa0e547a8413f984a0e544bd40a1832e04fc53480a1005904fe39b8196814305b40ac800303ce065c1aa807504f6097c5348007072a197413785671a0a111422581a907fe0efc09f80a0835318744f98b9f06ca2a8441c86a7024a15240db416d832e1cdc03a837f0006079c1aa8a690f26001c0eb8257043e04540b683dd033505b621683bf027f0604186407580ea065c17680b381ce173203ac2ed0b9a0d8c00181e70a2a0d1c1ac85c104f6097c0168793000e0e7c30e826f02323d440c685671072210441f8a9b112e2a3c0e58d2100ea028416a80b303e2112c09f40a18f260d5421683bf0352061c17a877680eb214454d8363004a27cc3af83f316ee0ecc29580a100ea0fc40b6420f8742265a0c4c3970b8105ce54f88c71789034611d835306760d140c0818902e603420f2c18f161e257a0f0c07d039607766908d230a11076e12b861d06c6199c5468c6b107220fc4688a8f09021bc416041b1936225f44ef8123011e06c2014c025188e2f1c014824f01ba18b407184450c3e01320ebc9dd024625ea0dec5ab0083042c32e8a8d05c227d441c8841107e010454d88970f822a3c08481ce8363004c52c41038ace196430e8a8d108220fc4438897151e072c6908d230206068667384fc832f29b400c8a6a8323162c1e0418f873e2c2a07cc5ab01fe03e42c641198dde006413e8159050a06347a88215023106362e68f511519062e1678197076905f627684ee82230444393410d8882159444c88cf054a04341f14173812a22ca0b3c2c313b505664ee801913b50366058856b01b105360ef8d2502f1051e52b808f13b90516016837100ca130426d8488828708c41ad842c827708c411d842c8273127c269412b94ae255451a868308c210fc1b3812b0bc104c60cf8173078102de1a78372815f052400c86b7176a20fc5428a8f122213a424285b3010e0e5c49889db002611fc05b40878d6e0bfc0438731015d02b651a813b0261021e35b8375107e2a3c27480ad05fe0dd441f8a8f0d6e315c1048d1d0c661f0408286150b42112c4d0850700aa021c0d741318882037205bc0b713a904be78a8397025d043e0128105021e0c4a090c2250b4d047609d823704f9045e6b682188227199c3d28a6a81af009c50440ad827602b428a40cd83020642053c69507d5026e23c8376812f061c0ef81bb05aa0b7c1e0406f830e025c1118456802b12c41a6839304ea15e419481310fea032c24f806f0029023e082808e803f12c4116801e812f09d40c381df0091023e0f08d9e80e717fc2f982e905de0ac40d881b3035a024404a80b1085a31a4198406586e2059a031c181046214da024c457030202c2017c2eb05d200bc04d404794d2199451a404580ca13ec06c403987e6172c224839c80632a144648c8a802f00643778a570aba09ba00ac2df01b1001e00a80d7070e0d5c00380d7078a0d541e5802d0032005a00ac00706aa0f2c06b802d003200c402383bb01ae141405884f9076e001c1aa83cb005a006400a800d0072179400b403980160eec06b80470a0a02c427c83b7002a003401c800706aa0f2c0168019011d00e60f281dc802b002c02383bb01ae141405884f9076e001c1aa83cb005a00640248039002a062c2cb81e501d900e600c802d01ae0e1c00383cb06aa002c1db80470a0a13e41dd80b10072018c19a804506ce12ec132807280c700642234039888e00e400b81390bca106a024c113022e04dc00b4047800e1dcc02340458162133c2f2804500c5011e00380d7070e1e4c213871e807315dc00b4031878a005a005c775000d0026684848a800f001c06b8009078a115401680190061001e003800b014e063422b400b805a035c00483c5098a00d400c800b000e1dc42cb8247030d00d600583d501ae00241e28455000e128c0168019072a00c416d894b031e17540a283ff072100c652b89f308ee37fc5cf400b81ae00241e280070f2600641c3802d02b20a8c3bb859308ae005a004c007092e035c3c9838700320d9c1ab824d0776011c004839f012e09cc005845302fa05640a64009808e035c1c3836700920a4c00c802d01ae0e1c3c98007092e0d5c01c870d00d2133c1b384a307aa17543b8804700920d6413c824d09163b4c01880350012050c2aa8595078606f42e6816913e5) (ReplayFast.packedGroup 6 0x4cc0048a35002e069400180d7045a32840048a35002e06941b8800301ae0d5465888cf1086069c37782790d060cb43568a8d01de089c0bc824d051a03841b3401d8006035c4d78009146a005c00e8cb0804300840048a35002e1ab416988cf10460cb430e88c511a201b43778047119223d4369870108da08f2010c0170d5a002451a82d3135e000c06b801d919e210c1cf818c8013002401880170d5a00743a987f91216245c4888913122a2b8441888231192203c45f8039073200fc19686671b4e332c1668d6d1a3a09fc16584e902c218cc27186cf0dae10ec0a58357049a0a1c01d804b0042124415585570ac62c142d88083064500fe00b801d0ea6002400180d70742015a01cc753002e1fe448888c91dcd0076004803108ce000c06b801d03a61cdc3d18959144a0e5c07e80391e0d0076043800980121d4c00b80310ff2244c40789111192245c418890b12aa288423386ad003a0cb433380211b4e332c23f8d6d04fe0b2c0b08d1d0dae0aac41388290f5a222c051849302f6345c279401d806200243a980410b990026018801700120cb453689551442119c00180d70d5a042c031882d05960a6c01f803913ba019c2338031144225540858039002e1ab41968063105a0b4403f82cb199621541b28aa7053a0a7c00e883f07ee1f042a98e4a8073005c356832d00c620b4168807f0596332c04288550cce303c1b18c6b01c6037441c883f04a6093c54d87c1151e2b0c68e80390556209c4148b050f961eb405184930a360174094817b03d609640ea403f802e0cb4356810b00c620b4165829b12aa288400180d7044200fc033c9f307960b6a031ca8504d1015630e86d306d61d7c39f885111a22b8403183b317e61e2c289817508b20fbc2ee400994da26bc00b80310b9a0d8c085837b107e2a3c773839b10722a6c233800301ae1bbc0f28009034e015452b84ab078a019c4f983cb0126169426c8777092a01a2033c58516ed01561b18511015611a456380eb0aba07d42ed83f901710026004806a8063000c06b801700621d4c02a83a1054e015e3fc89171aaa01ea02ac01700620a9c05980318006035c033823100621cdc0ec800301ae0e8412e805503a60e5c00980c70bf206c202ac01713620cb400180d70d5a0e5c1af403180ce29b405380170cce0cb413c86ef0006035c0d3806504c60dc41aa82310d5a02bc02b897b1ea203144ee80f713e60d945cf8031035e31ac41f882d00ee1f0454782cb02f206ec02a8d6d053a03a40c981c10aa503de1aa80170dde069c032826304620ffc12582db028638f40c08307028a175437481ab0bd5031613c837f0759015e00b86ef0006035c0d383950272134c1ed84890d2e1a5429c8115049a0e1402b83e0815f005c333832d12aa288400180d70d5a1b4c6708dcb118a233c46489dd11a2210c41188f5072a0b7475c870112f609542718e9500aa358425b84c10f5212ac2f581c109fd029e00180d714da019c0d38065002e1bbc4d785cd15fe25ec7a8818d1072210441f8a9b0fee2a3c773839b0126295c2ae8f2f024e03cc0ab409387d6029c64880368113027c2a040678112005c03380250d5a159c082806b012610d4682842f088a03141bc872d0e620b0446288cf119a232457087c5112e23d400d807d19ea348469b827e8127019c04484670126021e001808681430624107406b820a159c00b86ad06fe2a340358839108220fc2178a9b15c21fdc44b8a8f101e00f40504093802e05245108f510ace024c057832d01822ed4062c6ad108220fc44b87c1151e203c69084191ada09fc2858303100903062b38d0508960d8c5468c6b108220fc129824f0fee225c54781e103e613d2057c56702923d444aa8a21002e1ab42e6818d1072210441f8a9b15c21fdc44b8a8f101e0286690862d02ba117c28587290a81024e4aa8a21002e1b4c21a81030b9902260018067002e0024333808781ae01d61d08eea8013005c32c86670cae052423380030d5a28844aa8f510b9a06344d78e010ace20e4420883f150a295c54d8ae10fee225c45f8a8f101e0f140e582b5004618c421d844b00ea021c044870309c617dc00440758ace009403a80930de613c43c087870eb60fe41fd826a8127159c69087030c0a1b5c36882050ac10226367877f02ca1022043c5d70ace0c8419986f5010605f42a382a10d2501d619986fb0dea18140f9825a80cf1e8c00b800301ae01d4233808700ce01ec0e98a2112aa022452b8559194214442e98017065a0d8c0fa809301f602845618d650f52219c3e4845b00ba11dc44f832a814314442e988191036208444d820d118e22fc096808d0181024e1b18a8d18d620e4420883f04a6226c45f87c1065604b2044c00301ae074c00b83c50aee0e544ee8363065a1ab460780dd006220fc21d88f50f82085c0628ac2810f199c03dc2b9135d01d613c800303ca035a033c025002e1ab422786d30c3a3af448784f109ce2314190889b11a22b845f980890862179c29e806708b2174c6df825b0e561564049406790ce21b428185010eb6175c68c40638ebe057a011cae115360a2c0da8b76802f008c3a986b7002e018c13785e9150a244458c40638006079c00b80230ea60e540ac804186c61adc0858aab163100fe670803f1d8a233a01fc0f7020e0d943af8ce1118a))) (q (q (ReplayFast.packedGroup 6 0x8ec066833a80770f142a540378d020052017c179037202540c28187056622ca00ac00301ae00343d18015006e002400180d7020a00941188a210b9a29b40178279130600b40d3806513e604bc089869d04820d9401d837914ae20e4420883f0a22157444d8897151e07d40808d2f19c2045a00ac7a30006035c082800d04620dfc00a825d07423bac4c18a8d024620e444d8737146e06c40ec80130b3212fc05a8a58802b002400180d706c60dfc3d1800d046208ec536802d034e0dc40328329048211e41ee80970fea27cc207875f01520c6418a83ad002a00ec52b842b0a2205c201dc4ab02b50056286805a801b000c06b80150076003400c83a1072e265c1a789da801b00ec00a85b70006035c004800d0bf625ec2e689dd01fe0ffc1a7804314d20df40f1802b10820abc0f487c3026100f6047852c80770bcc00ac00301ae00240068015005e00de1cb8f06805f17ec53689dd034e14ec1ff82db0af210b42b682d90c1a0dba00ac7a3001a03fc00a827906fe0eb400c81130e6e0dfc07f8a8d10722a6c01e883f151e21043fb8123130609e40cb8a25146e06c400985a314b2142c2ae8f2f03ee146a00ac00301ae00bc03a85cd0012000c06b87a30bf626bc5368241069a00b40d384b10192005421082d5080628d406580710772172452b402f8006035c03a8a6d005a1704004800301ae1e8c2fd89af14da0d341b782750b3218340a382b7066e1a6c14782950692063401b8841107e28d40238cfa801b000c06b89f300aa00342db810b069e08cc556825f04de20e4420883f0d3a1a9435a8983112e2a3c01781f902b20e5c13e800301ae010c13d825f001229a452b85ff02ee127430e865d0e361f840db86cf0a260682017c36b07e61cfc3af80091536214402e400d93e601543af800301ae00243d180ff004a08cc4c183651072210441f8843153621444688cd90fee1f0c44b8a8f001a01042f6802d034e044c06e862d1ada1114225872f0c3e015c01d804d1b3e1cdc0178a68809b0d9407f85a30a4a124c67a88290b060bf414b403b8896111407f875f0006035c00481e90af20bc402683f70532157429280f1033e07142c1803b02a9010600180d706ca065c53689590cce0104033400d8012000c06b802506ca1d7c66c88d110a2260c07f82790d3a01a42f6802d034e0dbc26c81130b3212c40848d9f00d6003439b8a690d561a7c017c75f0006035c0048955146a295c4ee84ab02820cec21683dd071a0ecc1e882dd0b05003600180d7001207a410d8579045e068c19d802f00ee0ab415882ef001a0922035c02506ca1d7c66c8851153600240b48bbd01ca2f1c304824f052101a600180d7032e29b40368067872e277a02ac0550b6e042c5538aad10721aa435286b510a2073417680570b9901563af800301ae1e8c07f802506ca1edc41c8841107e2a6c4288cd9112e2a3c033802d0a2a01a42cc8d9f00d605a43048bbd05f608d4036805504c2112c05f406d8d561a7c02b406b8142173202bc3650ebe00241f981690c120bec02b4069805a1454004800301ae17b43db883f151e00941b2875f107233644288a9b06de01a434e83f302d218242348bbd00aa0bec11a815304c220442258b050c62187c15440698e6e173202ac3f305a60152033c9b1074229b2031c0c3077a3a8420f833680c3127438d871f0d9e12041c3405f99220d9a02ec05109362f1c02bc2350099012e16a802a808709742d740419a461d7c012800907e62ddc24d8609178e047c1278cad009a1aac224820903fa02043ef403f8132111a01cc0430a9500c600e801700620d1c4af86a905c500c600180d70742005c3a9801d0b9a25ec2d4873f0ace00e43548b2b1216245457088bf014a25ec3548b2b122a22fc5aa85671222224c489880f1192242c54d895514423d441b181cb1a4200c422f82f8807300744bd85cd12aa288400b8f51007e110401c403f802e00744bd85671ea23c8c44c8843031900e62b3873f0b521d4c17181630d4a211c48e803907f2017a01cc73f088a006e2b385a90ea602f40b187f11172247400d82068063159c0188b511e4500c631482e2802f2bf400b80030742035a00bc00301ae00742e68a6d12f6159c01880070a2a005c332810506c60a9200bca35003a25ec2e68e0114ae005c2d581fb020a159c0b187f1117201840da8600802f173400e897b0006035c7008a57073600e400b89f28073173400e897b1c02295c1e2875f07e60fb200bc009069a00e41478016806300744bd856714da17042e68955144200c428a8659007e1104082836317820da4421810c807f29b40188515003a1b4c4bd85cd12aa28840828102807317b404d833718b601bc22340318012000c06b801d12f617041ea8793042a051c08c800301ae1e4c004857d07aa17b41a6826703e20d4427c80310012065401784a3042100c63c9857d07aa17b41a68c5b029e01cc3708699048a02c41758331027a05fc0d980ec803b000c0c780d6802f0e6c01b4009802e007400486670575007600e80090062260c01f40098072005c00480e70082199415d40418006035c4d08393139d00fe0e987a2807300e400180d7003a0e844d840398e6e0072018c01d0012313a010c3af0635007600b8009146a037c0048a35002e007465888cf1086008453689830f46) (ReplayFast.packedGroup 6 0x1c008843d146a003400b81fb01fe16ac0028a570ace05244aa8a2102c6234c3f888b902a209c4300811b0b9e022c20940118002001c2b381490012000c06b800d14da17b4510801700223d444c18a35002627cc1b28379108220fc44b8a8f002a072c6908a690afa00d462d8ce10d0a035200ac0070002003400b80090006035c53680110ace05247a88983146a004c4f9836506f221043fb807d004a20e45708d15112e199c6828015088a147c2cc859b1dfa084c11180b105e2040428440158002003400b86670022001c2b3814914da000c06b8009004a3d444c18d0502c628d422287f1123a01f400989f306ca34545c88379108220fc44b8a8f03b9004e2f6853b01a6092c1ff80db030a0604024856d11660cec0488223008a111a008c0070292002400180d7001a29b40008017002229a42be81d700150046000800d002e199c00389dd0e7e159c0a489551442000c7a8898303ae38041b180c11a0a2a3451a8a57064a0ce4222844b001f20e4420883f15361fdc54780230a42348c079826a800f25ec00180d7072a0024007810b000216ac006801712aa2884536800301ae27740de8a8d000e20e4420883f14d208343e18897117e2a3c40786670212348c0e180110eba141c3e68013013e07bc0f6819c80271d7433380010a8e0a0c65781ff0e0a1de43014011801a29b40008017001e288408589dd151a20e442088970006035c0de800714d2199c2d5883f151e070c6918955002628d426e8a57078a25ec0df88bf041a2b84008850b011200045b18caf03fe1fec30140118002162401c400f92f6000c06b8ca112f6000c06b821f00120094000800d002e29b42f68363001e29a42ff857d00161e4c62d861d0cba095c216868507ba080463788471096231c3e0880d19c218bc1448e71088a02ec128400f80120d8c4bd800301ae087c000800d002e29b42f689551442199c00980110b3200544f98ad5001e29fc4638a8d01f61ed4046400f923a003c145401581a6044401740118002003400b8a2112aa004c1b18a6d0006035c008855914ae32d451a897b043e00242f688d3123a117409b800f051627cc0698111116600bc068809518b613540674013800213442fa805880230d8c4d28001001a005c333895500060dd441c8841107e2a6c570820d117e1f040e7800f0c02071c105400f946a25ec00085cf0ba6295c2dc803a801b000c00087530b5200343408027004a003c2b3821d020a260c05e82e302c6097c13d80110d4a211c48e801b1e1617442818013072e0562009c51b04a6311a007c00d0d02006400085a90ea6004c137816b001e1aa443b896d165605cc21d890b122223cc4648cfd0732177c4b98575083a0f143678203090d004e0e98680802300043a986b513d5003601880018002074c006400180120034012800301ae08b400885fb072a277400a8013003a29b43a9809d00020cbc02188771e7e199c270830b088205cc0778a35108e206c0178b0106da0d742528389088e093415b82b301a2108c1e08181035a008406c40018012000c06b800d045a00440098015072a277400f8a690bfe00ac02583dd012212840cd89cd04521054000816f088e0db425b401f80220024006800301ae08b4009801d14da02743a980150bf600943548667061621dc0b980ef088224740178a3506ba2c0415980d1085a0f7416a8c370b9e048200ec5fb034e0dc403280970481004e004800d002a000c06b839513ba05240858a8d1072210441f8a8511a2225c547891100261d4c05b85b7069e2c642ff832f023a1a740304013802a0024006800301ae00441ca89dd02162a3441f8a8f04f217ec536802d0602044c0ed8d230026183415b80628027000c06b81a7005a20fc54788391536002413c839513ba17ec116836f0d3a09043198d6d0b12007c0958b01027212fc2ca84568023003400180d71942002400180d7002608ec00689f3002a0d943af8a21045a0fcc00e8a6d173e01440278839107e2a1414d8a9b10a22a3c4888b770b6639b40218a690bfe10b4014876d0d3a14ac00882eb0b1200fa014c9f3001a00745368015173e2a144888e6d14d220fc54785b310722a6c5bb885107e6004c1b2875f1442000c06b85990b4203d429580ac803b002400180d7002608ec4f9801504f20034116802d034e0dc4032824109aa007c52b8511026a00745808139097e165423781b903760cec058811105ca3a6c216401d8d060cf4230805e802700344f9800301ae08cc41c883f153621445478ca1002a002400683651442000c1f98013005229b4036802d0601005600e800c8027042c49185b710722ab442886a50d6a015a006c00301ae0024006823b002a00dc12e83970742011c01985990082004c0c18963020a0c2a009c003002a00dc06b825d001200341cb83a1008e00cc2cc80410032004c13782ff058600f2009c363004a1d4c3548877061613843b384450896110408280fb0a52148c485896d124e23f400983990906014c4b94041801200643a9899705da240c4af892b020a023c3b389a71222224c464822b1342004c30e841700f100ce118823b0082107c16a809103be05340bc83b900660af2020c231008204ea023c00301ae003401b83a1072e006400a89f303920dd454289111cda09bc17f81590586004c0878a548083)) (q (ReplayFast.packedGroup 2 0x414012800312b2277c51b8e0102460d8c0608a8d14b20c9419c800e800f001439b8005001a074c4be4005800e004407f800103f616ac2b381491442003453680170006035c0048005002629a42be800b0c3a1cec32e89831a0a058c22288d30fe222e40a8807d04e2167c30081d10a9a1b6418f40138002) (ReplayFast.packedGroup 1 0x1a001400c85e30006035c0028397000a001c39b80010ace003400b86671a0a112c222842f1306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267088 : (runProg 6 (evenMask 217) (s2267088,get4 s2267088 0) p2267088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h18 h26 h28 h30 h42 h50 h60 h63 h64 h92 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z4071,Z774,Z774⟩,Z1581,(R Z2458 u64 64)⟩,⟨⟨Z265,Z3668,Z265,Z265⟩,Z989,Z1851,(R Z2695 u114 114)⟩,⟨⟨(R u26 Z454 26),Z3841,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1146 7),Z2054,Z2882⟩,⟨⟨Z628,Z3963,Z628,Z628⟩,Z1358,Z2269,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3514,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z797,(R Z4097 u60 60),Z797,Z797⟩,(R u92 Z1638 92),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z314 7),Z3721,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1030,(R u101 Z1899 101),Z2755⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,Z1186,(R u42 Z2124 42),(R u57 Z2919 57)⟩,⟨⟨(R Z677 u30 30),Z3987,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u92 Z1438 92),(R u42 Z2335 42),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z859 u89 89) u113 113),Z4122,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u50 (R u42 Z1726 42) 50),Z2618⟩,⟨⟨(R u7 Z343 7),Z3763,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u101 Z1935 101),Z2788⟩,⟨⟨Z538,Z3916,Z538,Z538⟩,Z1206,Z2194,(R u57 Z3013 57)⟩,⟨⟨Z705,Z4013,Z705,Z705⟩,(R Z1497 u125 125),Z2369,Z3335⟩⟩,⟨⟨⟨Z178,Z3617,Z178,Z178⟩,⟨Z940,Z4151,Z940,Z940⟩,Z1813,Z2654⟩,⟨⟨(R u1 Z398 1),Z3811,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1115,(R u101 (R u71 Z2000 71) 101),Z2836⟩,⟨⟨(R u92 Z578 92),Z3941,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1233,Z2230,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z746 71),Z4050,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1556,Z2412,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R Z4076 u60 60),Z778,Z778⟩,Z1590,Z2462⟩,⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z994 u18 18) u28 28),Z1866,(R u37 Z2706 37)⟩,⟨⟨(R u42 Z458 42),Z3868,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1161 71),Z2058,Z2886⟩,⟨⟨Z637,Z3972,Z637,Z637⟩,(R Z1365 u28 28),Z2276,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z801,Z4103,Z801,Z801⟩,(R u92 Z1649 92),(R u50 Z2553 50)⟩,⟨⟨(R u71 Z321 71),Z3733,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u37 Z1906 37),(R u50 Z2764 50)⟩,⟨⟨Z505,Z3896,Z505,Z505⟩,Z1193,(R u42 Z2132 42),(R u57 Z2923 57)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,(R u92 (R Z1442 u90 90) 92),(R u42 Z2341 42),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4126 u60 60),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R u50 Z1731 50),Z2639⟩,⟨⟨(R u71 Z363 71),Z3778,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1097 u18 18) u30 30),(R u101 Z1939 101),Z2799⟩,⟨⟨Z546,Z3925,Z546,Z546⟩,Z1215,Z2214,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨(R u7 Z714 7),Z4035,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1529,(R Z2376 u106 106),Z3352⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,⟨Z952,(R Z4162 u60 60),Z952,Z952⟩,Z1819,(R u50 Z2663 50)⟩,⟨⟨(R u65 Z418 65),Z3822,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,Z2026,(R Z2856 u127 127)⟩,⟨⟨(R u92 Z588 92),Z3946,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2238 42),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z758,Z4055,Z758,Z758⟩,(R u63 Z1560 63),(R Z2433 u127 127),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z4082,Z785,Z785⟩,Z1606,Z2482⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,(R u92 Z1001 92),Z1870,(R u37 Z2719 37)⟩,⟨⟨Z477,Z3876,Z477,Z477⟩,(R u71 Z1169 71),(R u57 (R u42 Z2067 42) 57),Z2895⟩,⟨⟨(R Z647 u69 69),(R Z3977 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2304 101),Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,Z4109,Z805,Z805⟩,(R u37 (R u1 Z1672 1) 37),(R (R u50 (R Z2566 u18 18) 50) u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3754,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1053,(R u37 Z1911 37),Z2768⟩,⟨⟨Z515,Z3905,Z515,Z515⟩,Z1197,(R (R u42 Z2141 42) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z693,Z3997,Z693,Z693⟩,(R Z1469 u30 30),Z2345,Z3324⟩⟩,⟨⟨⟨Z156,Z3589,Z156,Z156⟩,⟨Z921,Z4140,Z921,Z921⟩,(R (R Z1762 u106 106) u114 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z367 71),Z3784,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1102 u18 18) u30 30),Z1958,(R u63 Z2808 63)⟩,⟨⟨Z557,Z3931,Z557,Z557⟩,Z1221,(R (R Z2220 u105 105) u123 123),(R u92 Z3098 92)⟩,⟨⟨(R u7 Z723 7),Z4039,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1536,(R u63 Z2385 63),Z3380⟩⟩,⟨⟨⟨Z187,Z3653,Z187,Z187⟩,Z961,Z1839,Z2680⟩,⟨⟨Z441,Z3826,Z441,Z441⟩,Z1129,Z2031,Z2863⟩,⟨⟨Z594,Z3950,Z594,Z594⟩,(R u57 Z1253 57),Z2255,(R u122 Z3201 122)⟩,⟨⟨Z764,Z4061,Z764,Z764⟩,Z1565,Z2439,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3508,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z791,Z4090,Z791,Z791⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2486⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,Z1019,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3880,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u71 Z1175 71),(R u57 Z2080 57),Z2908⟩,⟨⟨Z661,Z3983,Z661,Z661⟩,(R u92 Z1428 92),Z2329,Z3308⟩⟩,⟨⟨⟨Z87,Z3563,Z87,Z87⟩,⟨(R Z833 u18 18),Z4116,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u101 (R u65 Z1698 65) 101),Z2607⟩,⟨⟨(R u7 Z339 7),Z3759,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1060,Z1931,(R u50 Z2772 50)⟩,⟨⟨Z526,Z3909,Z526,Z526⟩,Z1201,Z2177,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨Z701,Z4005,Z701,Z701⟩,Z1487,Z2353,Z3331⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z928,Z4145,Z928,Z928⟩,Z1787,(R u50 Z2648 50)⟩,⟨⟨Z386,Z3791,Z386,Z386⟩,Z1106,(R u37 (R u7 Z1974 7) 37),(R u63 Z2817 63)⟩,⟨⟨(R Z570 u28 28),Z3935,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1226,(R u42 Z2224 42),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z739 71),Z4045,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1546,(R u63 Z2394 63),Z3386⟩⟩,⟨⟨⟨Z259,Z3661,Z259,Z259⟩,Z970,Z1843,Z2690⟩,⟨⟨(R u42 Z447 42),Z3830,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u7 Z1139 7),Z2049,Z2875⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2259,(R u63 Z3225 63)⟩,⟨⟨Z770,Z4066,Z770,Z770⟩,(R u63 Z1571 63),Z2448,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z775,Z4072,Z775,Z775⟩,Z1582,(R Z2459 u64 64)⟩,⟨⟨Z266,Z3670,Z266,Z266⟩,(R (R Z991 u18 18) u28 28),Z1852,(R Z2699 u114 114)⟩,⟨⟨(R u42 Z455 42),Z3854,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1148 7),Z2055,(R Z2883 u64 64)⟩,⟨⟨Z629,Z3964,Z629,Z629⟩,(R Z1362 u28 28),(R Z2270 u106 106),(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R Z4098 u60 60),Z798,Z798⟩,(R u92 Z1639 92),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3722,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1032,(R u101 Z1901 101),Z2757⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,Z1187,(R u42 Z2126 42),(R u57 Z2920 57)⟩,⟨⟨(R Z678 u30 30),Z3988,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u92 Z1439 92),(R u42 Z2336 42),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z891,Z4123,Z891,Z891⟩,(R u50 Z1728 50),Z2619⟩,⟨⟨(R u7 Z344 7),Z3764,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),(R u101 Z1936 101),Z2793⟩,⟨⟨Z540,Z3918,Z540,Z540⟩,Z1209,Z2195,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z707 7),(R Z4014 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1498 u89 89) u125 125),Z2370,Z3337⟩⟩,⟨⟨⟨Z179,Z3619,Z179,Z179⟩,⟨Z943,Z4158,Z943,Z943⟩,Z1814,Z2657⟩,⟨⟨(R u1 Z401 1),Z3813,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1118,Z2011,Z2839⟩,⟨⟨(R u92 Z582 92),Z3943,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u57 (R u26 Z1239 26) 57),Z2232,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z748 71),Z4051,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u63 Z1557 63),Z2415,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z779,Z4077,Z779,Z779⟩,Z1591,Z2463⟩,⟨⟨(R Z271 u5 5),Z3694,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z995 u28 28),Z1867,(R u37 Z2710 37)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3873,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u71 Z1163 71),Z2059,Z2887⟩,⟨⟨Z638,Z3973,Z638,Z638⟩,(R u92 Z1372 92),(R u37 Z2278 37),(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z802,Z4104,Z802,Z802⟩,(R u92 Z1651 92),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z327 71),Z3735,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u37 Z1907 37),(R u50 Z2765 50)⟩,⟨⟨Z509,Z3899,Z509,Z509⟩,Z1194,(R u42 Z2135 42),(R u57 Z2924 57)⟩,⟨⟨Z685,Z3994,Z685,Z685⟩,(R u92 (R Z1443 u90 90) 92),(R u42 Z2342 42),Z3321⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4127 u60 60),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,(R u50 (R u42 Z1732 42) 50),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z364 71),Z3780,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1098 u18 18) u30 30),(R u101 Z1940 101),(R Z2802 u114 114)⟩,⟨⟨Z547,Z3926,Z547,Z547⟩,Z1217,(R (R Z2217 u105 105) u123 123),(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨(R u7 Z716 7),Z4036,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1530,(R Z2377 u106 106),Z3353⟩⟩,⟨⟨⟨Z183,Z3647,Z183,Z183⟩,⟨Z954,Z4163,Z954,Z954⟩,Z1822,Z2666⟩,⟨⟨(R u65 Z424 65),Z3823,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1126,Z2028,(R Z2857 u127 127)⟩,⟨⟨(R u92 Z589 92),Z3947,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u57 Z1248 57),Z2241,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z759,Z4057,Z759,Z759⟩,(R u63 Z1562 63),(R Z2434 u127 127),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z4087,Z787,Z787⟩,Z1614,Z2483⟩,⟨⟨Z288,Z3710,Z288,Z288⟩,(R u92 Z1004 92),(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3877,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u71 Z1171 71),(R u57 (R u42 Z2070 42) 57),Z2897⟩,⟨⟨(R Z651 u69 69),Z3978,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1425 92),(R u101 Z2311 101),Z3305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z811,Z4110,Z811,Z811⟩,(R u37 (R u1 Z1677 1) 37),(R (R u50 (R Z2567 u18 18) 50) u58 58)⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,Z1054,(R u37 Z1912 37),Z2769⟩,⟨⟨Z518,Z3906,Z518,Z518⟩,Z1198,(R (R u42 Z2142 42) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z696,Z4000,Z696,Z696⟩,(R Z1470 u30 30),(R u42 Z2346 42),Z3325⟩⟩,⟨⟨⟨Z157,Z3591,Z157,Z157⟩,⟨Z922,Z4142,Z922,Z922⟩,(R (R Z1763 u106 106) u114 114),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3786,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R u37 (R u7 Z1962 7) 37),(R u63 Z2811 63)⟩,⟨⟨Z564,Z3932,Z564,Z564⟩,Z1222,(R Z2221 u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z725 7),Z4040,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1540,(R u63 Z2388 63),Z3382⟩⟩,⟨⟨⟨Z188,Z3654,Z188,Z188⟩,Z964,Z1840,Z2681⟩,⟨⟨(R u26 Z443 26),Z3827,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1132 7),Z2033,Z2865⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),Z2256,(R u122 Z3202 122)⟩,⟨⟨Z765,(R Z4062 u60 60),Z765,Z765⟩,(R u63 Z1566 63),Z2440,Z3434⟩⟩⟩,⟨⟨⟨⟨Z35,Z3509,Z35,Z35⟩,⟨Z794,Z4093,Z794,Z794⟩,(R (R Z1631 u28 28) u64 64),Z2487⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u101 Z1895 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,Z1177,(R u42 Z2118 42),Z2909⟩,⟨⟨(R Z673 u30 30),Z3984,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u92 Z1429 92),(R u42 Z2330 42),Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),Z4117,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1712,Z2613⟩,⟨⟨(R u7 Z340 7),Z3760,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1064,(R u101 Z1932 101),Z2777⟩,⟨⟨Z529,Z3910,Z529,Z529⟩,Z1202,Z2188,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z702,Z4009,Z702,Z702⟩,(R Z1494 u89 89),Z2358,Z3332⟩⟩,⟨⟨⟨Z161,Z3614,Z161,Z161⟩,⟨Z932,Z4148,Z932,Z932⟩,Z1788,(R u50 Z2650 50)⟩,⟨⟨(R u1 Z389 1),Z3792,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1107,(R u101 (R u71 Z1988 71) 101),(R u63 Z2824 63)⟩,⟨⟨(R Z571 u28 28),Z3936,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1227,(R u42 Z2225 42),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z740 71),Z4046,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1547 u90 90),(R u63 Z2401 63),Z3388⟩⟩,⟨⟨⟨Z261,Z3663,Z261,Z261⟩,Z976,Z1844,Z2691⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3832,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u7 Z1141 7),Z2050,Z2878⟩,⟨⟨Z612,(R Z3957 u60 60),Z612,Z612⟩,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2266,(R u63 Z3227 63)⟩,⟨⟨Z771,Z4067,Z771,Z771⟩,(R u63 Z1572 63),Z2450,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3454,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z776,Z4074,Z776,Z776⟩,Z1584,(R Z2460 u64 64)⟩,⟨⟨Z267,Z3674,Z267,Z267⟩,(R (R Z992 u18 18) u28 28),Z1854,Z2700⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3861,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u7 Z1149 7),Z2056,(R Z2884 u64 64)⟩,⟨⟨Z631,Z3965,Z631,Z631⟩,(R Z1363 u28 28),(R Z2272 u106 106),(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3519,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨Z799,Z4099,Z799,Z799⟩,Z1642,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z319 71),Z3724,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R u50 Z2758 50)⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,Z1189,(R u42 Z2128 42),(R u57 Z2921 57)⟩,⟨⟨Z679,Z3989,Z679,Z679⟩,(R u92 Z1440 92),Z2339,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4124,Z902,Z902⟩,(R u50 (R u42 Z1729 42) 50),Z2620⟩,⟨⟨Z360,Z3775,Z360,Z360⟩,Z1076,(R u101 Z1937 101),Z2794⟩,⟨⟨Z541,Z3923,Z541,Z541⟩,Z1210,Z2196,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z710 7),Z4015,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1499 u89 89) u125 125),Z2371,Z3339⟩⟩,⟨⟨⟨Z180,Z3620,Z180,Z180⟩,⟨Z947,(R Z4159 u60 60),Z947,Z947⟩,Z1817,(R u50 Z2659 50)⟩,⟨⟨Z410,Z3816,Z410,Z410⟩,Z1121,Z2022,Z2845⟩,⟨⟨(R u92 Z584 92),Z3944,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u57 (R u26 Z1242 26) 57),(R u42 Z2234 42),Z3158⟩,⟨⟨(R u71 Z749 71),Z4053,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1558,Z2421,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3477,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z4079,Z780,Z780⟩,(R Z1604 u127 127),Z2465⟩,⟨⟨Z284,Z3696,Z284,Z284⟩,(R (R Z996 u18 18) u28 28),Z1868,(R u37 Z2712 37)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z3874,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u71 Z1165 71),Z2060,Z2888⟩,⟨⟨Z641,Z3975,Z641,Z641⟩,(R u92 Z1373 92),(R u37 Z2291 37),Z3301⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z803,Z4106,Z803,Z803⟩,Z1656,(R (R u50 (R Z2563 u18 18) 50) u58 58)⟩,⟨⟨(R u71 Z328 71),Z3746,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1050,(R u37 Z1908 37),(R u50 Z2766 50)⟩,⟨⟨Z512,Z3900,Z512,Z512⟩,Z1195,(R (R u42 Z2138 42) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z687,Z3995,Z687,Z687⟩,(R u92 (R Z1444 u90 90) 92),Z2343,Z3322⟩⟩,⟨⟨⟨Z153,Z3578,Z153,Z153⟩,⟨Z917,Z4128,Z917,Z917⟩,Z1751,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z365 71),Z3782,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1099 u18 18),(R u101 Z1941 101),(R Z2804 u114 114)⟩,⟨⟨Z548,Z3929,Z548,Z548⟩,Z1219,(R Z2218 u105 105),(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨(R u7 Z720 7),Z4037,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1534,(R Z2380 u106 106),Z3372⟩⟩,⟨⟨⟨Z185,Z3651,Z185,Z185⟩,⟨Z956,(R Z4165 u60 60),Z956,Z956⟩,Z1825,Z2678⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3824,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1127,Z2029,(R Z2858 u127 127)⟩,⟨⟨(R u92 Z591 92),Z3948,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u57 Z1250 57),(R Z2248 u60 60),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z761,Z4058,Z761,Z761⟩,(R u63 Z1563 63),Z2435,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,Z4088,Z788,Z788⟩,(R (R Z1627 u28 28) u30 30),Z2484⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,(R u92 Z1011 92),(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3878,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u71 Z1172 71),(R u57 (R u42 Z2074 42) 57),Z2906⟩,⟨⟨Z652,Z3980,Z652,Z652⟩,(R u92 Z1426 92),(R u101 Z2317 101),Z3306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),(R Z4111 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2594⟩,⟨⟨(R u7 Z336 7),Z3757,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1056,(R u37 Z1913 37),(R u50 Z2770 50)⟩,⟨⟨Z519,Z3907,Z519,Z519⟩,Z1199,(R (R u42 Z2143 42) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z699,Z4001,Z699,Z699⟩,(R Z1472 u30 30),(R u42 Z2347 42),Z3327⟩⟩,⟨⟨⟨Z158,Z3593,Z158,Z158⟩,⟨Z924,Z4143,Z924,Z924⟩,Z1765,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z369 71),Z3787,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1104,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨(R Z567 u28 28),(R Z3933 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1223,(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z728,Z4042,Z728,Z728⟩,Z1541,Z2389,Z3384⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,Z966,Z1841,Z2682⟩,⟨⟨(R u42 Z444 42),Z3828,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1135 7),Z2034,Z2866⟩,⟨⟨Z602,Z3953,Z602,Z602⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z2257,(R u122 Z3203 122)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R u63 Z1568 63),Z2442,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,Z4095,Z795,Z795⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R u101 Z1896 101),Z2753⟩,⟨⟨Z494,Z3882,Z494,Z494⟩,Z1182,(R u42 Z2119 42),Z2910⟩,⟨⟨Z674,Z3985,Z674,Z674⟩,(R u92 Z1430 92),Z2332,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),Z4118,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u42 Z1723 42),Z2615⟩,⟨⟨(R u7 Z341 7),Z3761,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u101 Z1933 101),Z2781⟩,⟨⟨Z532,Z3913,Z532,Z532⟩,Z1203,Z2191,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z703,Z4010,Z703,Z703⟩,(R (R Z1495 u89 89) u125 125),Z2359,Z3333⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z935,Z4149,Z935,Z935⟩,Z1791,(R u50 Z2651 50)⟩,⟨⟨(R u1 Z392 1),Z3801,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1109,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨(R Z572 u28 28),Z3939,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1228,(R u42 Z2227 42),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z742 71),(R Z4047 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1553,Z2404,Z3390⟩⟩,⟨⟨⟨Z263,Z3665,Z263,Z263⟩,Z977,Z1847,Z2692⟩,⟨⟨(R u26 Z452 26),Z3833,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1143 7),Z2051,(R Z2880 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3958,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2267,(R u63 Z3230 63)⟩,⟨⟨Z772,Z4068,Z772,Z772⟩,Z1574,Z2453,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,Z4075,Z777,Z777⟩,Z1585,(R Z2461 u64 64)⟩,⟨⟨(R Z269 u5 5),Z3679,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z993 u18 18),Z1865,(R u37 Z2703 37)⟩,⟨⟨(R u26 Z457 26),Z3866,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1158 71),Z2057,(R Z2885 u64 64)⟩,⟨⟨Z635,Z3968,Z635,Z635⟩,(R Z1364 u28 28),(R Z2273 u106 106),(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z800,Z4100,Z800,Z800⟩,(R u92 Z1643 92),(R u50 Z2544 50)⟩,⟨⟨(R u71 Z320 71),Z3727,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1044 u5 5),Z1905,(R u50 Z2760 50)⟩,⟨⟨Z503,Z3895,Z503,Z503⟩,Z1191,(R u42 Z2130 42),(R u57 Z2922 57)⟩,⟨⟨Z680,Z3991,Z680,Z680⟩,(R u92 (R Z1441 u90 90) 92),(R u42 Z2340 42),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u90 90) u114 114),Z4125,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,(R u42 Z1730 42),Z2626⟩,⟨⟨(R u71 Z361 71),Z3776,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1086,(R u101 Z1938 101),Z2795⟩,⟨⟨Z544,Z3924,Z544,Z544⟩,Z1212,Z2201,(R u122 Z3090 122)⟩,⟨⟨(R u7 Z713 7),Z4034,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1528,Z2375,Z3351⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,⟨Z950,Z4160,Z950,Z950⟩,Z1818,(R u50 Z2660 50)⟩,⟨⟨(R u65 Z415 65),Z3820,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,Z2025,(R Z2853 u127 127)⟩,⟨⟨(R u92 Z586 92),Z3945,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u57 (R u26 Z1244 26) 57),(R u42 Z2236 42),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4054,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1559,(R Z2432 u127 127),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,Z4080,Z782,Z782⟩,(R Z1605 u127 127),Z2475⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,(R u92 Z998 92),Z1869,(R u37 Z2716 37)⟩,⟨⟨Z467,Z3875,Z467,Z467⟩,(R u71 Z1167 71),Z2061,Z2889⟩,⟨⟨Z644,Z3976,Z644,Z644⟩,(R u92 Z1375 92),Z2299,Z3303⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z804,Z4107,Z804,Z804⟩,(R u37 (R u1 Z1666 1) 37),(R (R u50 (R Z2565 u18 18) 50) u58 58)⟩,⟨⟨(R u71 Z330 71),Z3752,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u37 Z1910 37),Z2767⟩,⟨⟨Z514,Z3901,Z514,Z514⟩,Z1196,(R (R u42 Z2140 42) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z692,(R Z3996 u60 60),Z692,Z692⟩,(R u92 (R Z1446 u90 90) 92),Z2344,Z3323⟩⟩,⟨⟨⟨Z155,Z3579,Z155,Z155⟩,⟨Z919,Z4129,Z919,Z919⟩,(R (R Z1759 u106 106) u114 114),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1101 u18 18) u30 30),Z1957,Z2806⟩,⟨⟨Z551,Z3930,Z551,Z551⟩,Z1220,(R (R Z2219 u105 105) u123 123),(R u92 Z3096 92)⟩,⟨⟨(R u7 Z722 7),Z4038,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1535,Z2382,Z3373⟩⟩,⟨⟨⟨Z186,Z3652,Z186,Z186⟩,Z958,Z1837,Z2679⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,Z1128,Z2030,Z2859⟩,⟨⟨(R u92 Z592 92),Z3949,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u57 Z1251 57),Z2254,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z762,Z4060,Z762,Z762⟩,Z1564,Z2437,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3506,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,Z4089,Z790,Z790⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2485⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,(R u92 Z1013 92),(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3879,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u71 Z1174 71),(R u57 Z2076 57),Z2907⟩,⟨⟨Z657,Z3982,Z657,Z657⟩,(R u92 Z1427 92),(R (R Z2325 u105 105) u125 125),Z3307⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4112,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 (R u65 Z1692 65) 101),Z2601⟩,⟨⟨(R u7 Z338 7),Z3758,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1058,(R u37 Z1915 37),(R u50 Z2771 50)⟩,⟨⟨Z523,Z3908,Z523,Z523⟩,Z1200,Z2170,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z700,Z4002,Z700,Z700⟩,Z1473,(R u42 Z2348 42),Z3328⟩⟩,⟨⟨⟨Z159,Z3610,Z159,Z159⟩,⟨Z926,(R Z4144 u60 60),Z926,Z926⟩,Z1773,Z2647⟩,⟨⟨(R u71 Z370 71),Z3789,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1105,(R u37 (R u7 Z1973 7) 37),(R u63 Z2815 63)⟩,⟨⟨(R Z569 u28 28),(R Z3934 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1224,Z2223,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z736 71),Z4043,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1542,(R u63 Z2392 63),Z3385⟩⟩,⟨⟨⟨Z247,Z3658,Z247,Z247⟩,Z969,Z1842,Z2683⟩,⟨⟨(R u26 Z446 26),Z3829,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1137 7),Z2048,Z2869⟩,⟨⟨Z605,Z3955,Z605,Z605⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2258,(R Z3208 u125 125)⟩,⟨⟨Z769,Z4065,Z769,Z769⟩,(R u63 Z1569 63),Z2444,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z796,Z4096,Z796,Z796⟩,(R u92 Z1637 92),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 Z304 7),Z3719,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,(R u101 Z1898 101),(R u50 Z2754 50)⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,Z1184,(R u42 Z2122 42),Z2911⟩,⟨⟨(R Z675 u30 30),Z3986,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u92 Z1437 92),Z2333,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z4119,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u50 Z1724 50),Z2616⟩,⟨⟨(R u7 Z342 7),Z3762,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1070 u69 69),(R u101 Z1934 101),Z2783⟩,⟨⟨Z535,Z3915,Z535,Z535⟩,Z1205,Z2193,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z704,Z4012,Z704,Z704⟩,(R (R Z1496 u89 89) u125 125),Z2365,Z3334⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z938,(R Z4150 u60 60),Z938,Z938⟩,Z1799,Z2653⟩,⟨⟨(R u1 Z395 1),Z3805,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1112,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R u92 Z575 92),Z3940,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1229,Z2228,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z745 71),Z4048,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1555,Z2409,Z3392⟩⟩,⟨⟨⟨Z264,Z3666,Z264,Z264⟩,Z980,Z1850,Z2693⟩,⟨⟨(R u42 Z453 42),Z3835,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1145 7),Z2053,(R Z2881 u64 64)⟩,⟨⟨Z626,Z3960,Z626,Z626⟩,Z1341,Z2268,(R u63 Z3231 63)⟩,⟨⟨Z773,Z4069,Z773,Z773⟩,Z1580,(R Z2456 u64 64),Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267088 ok2267088)
