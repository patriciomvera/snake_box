import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2480542 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 55531042054213) (lf 141302345474209)) (node (node (lf 918828891648401540) (lf 10469212167) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168319113) (lf 1679555) (lf 128108608659657)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 51132995624981) (lf 17248936145)) (node (node (lf 10805829787) (lf 548922) (lf 10805829787) (lf 10805829787)) (lf 532539) (lf 6510321749) (lf 8523833403))) (node (node (node (lf 2483101701) (lf 3195197) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 8412670172896167502018) (lf 15772459235)) (node (node (lf 1433759) (lf 1597575) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 14027432133) (lf 16040960235)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 52232641372183) (lf 974899)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 995415378645057692) (lf 140204578824415))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 1827023) (lf 13429720636300764741676)) (node (node (lf 972878684850667656) (lf 123156845821996) (lf 972878684850667656) (lf 972878684850667656)) (lf 134152768102564) (lf 123709622509769) (lf 2023603)) (node (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (lf 1144019871287656622) (lf 140202833862875) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 3342675) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 119311039013001) (lf 8781695141208057757862)) (node (node (lf 15944596496403) (lf 123155503644696) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 17114718443)) (node (node (lf 88521223397517) (lf 126455917625396) (lf 88521223397517) (lf 88521223397517)) (lf 101717107875993) (lf 14967087323) (lf 8523800679)) (node (node (lf 2617548835) (lf 14228774996) (lf 2617548835) (lf 2617548835)) (lf 1153027620231119024) (lf 53332689952801) (lf 3293455)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021381) (lf 8302034753247350751392)) (node (node (lf 385041) (lf 11543085063) (lf 385041) (lf 385041)) (lf 8560118005452542083208) (lf 1925327) (lf 128108608430249)) (node (node (lf 100615582834835) (lf 139648446742556) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 50583239802900) (lf 15906709681)) (node (node (lf 10671579287) (lf 1695802) (lf 10671579287) (lf 10671579287)) (lf 483373) (lf 6241820749) (lf 17114816731))) (node (node (node (lf 4630814725) (lf 3326269) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 1630279) (lf 15772442787)) (node (node (lf 2214731785) (lf 1105999) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 15906480325) (lf 16040943843)) (node (node (lf 17593863946260) (lf 139649252048936) (lf 17593863946260) (lf 17593863946260)) (lf 819754100241744018) (lf 531476438915268630) (lf 811091)) (node (node (lf 53328528777233) (lf 126456722931776) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705583) (lf 69825498701915) (lf 9445881521099734106334))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 119310502125765) (lf 9003056068993060733092)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 53331750395921) (lf 15906676941)) (node (node (lf 10404224882845128286226) (lf 12215287860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135802505322647) (lf 123709622493337) (lf 1859795)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 140202833862815) (lf 3260675))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 5704933395) (lf 17114718383)) (node (node (lf 87971467575436) (lf 1491011) (lf 87971467575436) (lf 87971467575436)) (lf 106115288604825) (lf 14967070931) (lf 17114783959)) (node (node (lf 6644097059) (lf 15034081376) (lf 6644097059) (lf 6644097059)) (lf 1153027619828400288) (lf 53332488618016) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 139653278580836) (lf 55528894275589) (lf 55528894275589)) (lf 117111747322053) (lf 9445746396616225063072)) (node (node (lf 647199) (lf 1490951) (lf 647199) (lf 647199)) (lf 32438747488291) (lf 1053962173398220994) (lf 15638012073)) (node (node (lf 118209782161559) (lf 11274764328) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 121510599237829) (lf 1153052362330144944)) (node (node (lf 14966579351) (lf 15301640250) (lf 14966579351) (lf 14966579351)) (lf 532533) (lf 123709890977949) (lf 893021))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 59930162520101)) (node (node (lf 5436088337) (lf 14362001415) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907620) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 88520954929289) (lf 105564659515436) (lf 88520954929289) (lf 88520954929289)) (lf 29140413874196) (lf 8191327264458147414166) (lf 2023669)) (node (node (lf 53330676293657) (lf 1695811) (lf 53330676293657) (lf 53330676293657)) (lf 11732696719070832476190) (lf 69825498701855) (lf 9445881518900173848766))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 128107668906183) (lf 61029808365639)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14027432137) (lf 1067481769849749676)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 977398781112287384) (lf 16443547861)) (node (node (lf 106113677861009) (lf 13893173320) (lf 106113677861009) (lf 106113677861009)) (lf 106115691389105) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468400752277372936) (lf 647245) (lf 7047274569)) (node (node (lf 46730922074117) (lf 10469457948) (lf 46730922074117) (lf 46730922074117)) (lf 97318524526761) (lf 14430150867) (lf 9372022478413690945710)) (node (node (lf 120957017759884) (lf 1695926) (lf 120957017759884) (lf 120957017759884)) (lf 4228341811) (lf 16846119067) (lf 16577650871)) (node (node (lf 12013838499) (lf 15436734566) (lf 12013838499) (lf 12013838499)) (lf 811075) (lf 123710025212065) (lf 3326231)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 125907571875973) (lf 6778806307)) (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 129204361732267) (lf 7315529805) (lf 7449960547)) (node (node (lf 118209782210711) (lf 109962437656616) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 1098997070630109380) (lf 1153051262549885104)) (node (node (lf 18144022470681) (lf 13087801408) (lf 18144022470681) (lf 18144022470681)) (lf 434221) (lf 123709890863261) (lf 572024230805094462))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 486445941139456036)) (node (node (lf 10805715085) (lf 15301640199) (lf 10805715085) (lf 10805715085)) (lf 1062946280693858444) (lf 778319) (lf 7315742765)) (node (node (lf 119309428072601) (lf 11543371820) (lf 119309428072601) (lf 119309428072601)) (lf 1098979476296319140) (lf 9076798001593970114710) (lf 2007219)) (node (node (lf 88521357631641) (lf 14228676692) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117039) (lf 69825364418591) (lf 141304358772929))) (node (node (node (lf 84122371432581) (lf 3244369) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 128107132035269) (lf 4353900032388126785574)) (node (node (lf 10403111059) (lf 10201194520) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 15101206729) (lf 69826438291503)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 6376104027) (lf 2023543)) (node (node (lf 7084274890716363292816) (lf 125357748158536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744801) (lf 9371950412022486253726) (lf 3162383))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 745539) (lf 7047258153)) (node (node (lf 83417800140907063963435012) (lf 109961632350236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702697) (lf 14430134419) (lf 16040960177)) (node (node (lf 2080595991) (lf 15302312036) (lf 2080595991) (lf 2080595991)) (lf 4501284809600976371738) (lf 6510321755) (lf 1007707)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 123709890961617) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 24741763391493) (lf 125358687682646) (lf 24741763391493) (lf 24741763391493)) (lf 46734143692805) (lf 123709622460577)) (node (node (lf 918828892453707908) (lf 10470088732) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 1794253) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 46734814781461) (lf 17248936113)) (node (node (lf 10805829783) (lf 1597498) (lf 10805829783) (lf 10805829783)) (lf 3959857197) (lf 53332555767837) (lf 8255266875))) (node (node (node (lf 4630585349) (lf 3244349) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 7822338331541218279556) (lf 15369789603)) (node (node (lf 1695919) (lf 13422362631) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 14832771277) (lf 15906726115)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 531476438915366982) (lf 1007715)) (node (node (lf 18143888220177) (lf 117660629778496) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956091) (lf 1008927826794610844) (lf 140204578693311))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 468414498119122952) (lf 9003074085041039229124)) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 1958095) (lf 15906726117)) (node (node (lf 7969822190145161576584) (lf 125355869110316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 123709622509721) (lf 2056419)) (node (node (lf 123708011454623) (lf 15301640259) (lf 123708011454623) (lf 123708011454623)) (lf 1144019871287656606) (lf 123710025195679) (lf 3195139))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 128107668906121) (lf 9076843046387410583718)) (node (node (lf 29138736029715) (lf 125354526933016) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 1728595) (lf 16040943791)) (node (node (lf 121506840682651) (lf 139650057355316) (lf 121506840682651) (lf 121506840682651)) (lf 106115288703145) (lf 14832853203) (lf 8523800663)) (node (node (lf 6644080675) (lf 14362001487) (lf 6644080675) (lf 6644080675)) (lf 1153027620231119008) (lf 53332622934096) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 55528088969221) (lf 126458870415456) (lf 55528088969221) (lf 55528088969221)) (lf 97926090784102505085681668) (lf 9445746397716005191840)) (node (node (lf 647185) (lf 11543830572) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 1794243) (lf 15638241481)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (lf 12953460905) (lf 46734747664404) (lf 15906513073)) (node (node (lf 12819095707) (lf 14227767354) (lf 12819095707) (lf 12819095707)) (lf 483357) (lf 6241820701) (lf 139654822969562))) (node (node (node (lf 9463472261) (lf 3162431) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 56630687899719) (lf 8634112179769926238370)) (node (node (lf 3288473609) (lf 1695879) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 13758931085) (lf 16040943787)) (node (node (lf 13745371906056) (lf 98967589650476) (lf 13745371906056) (lf 13745371906056)) (lf 1482805) (lf 122610110881991) (lf 811059)) (node (node (lf 53330676293661) (lf 139650862661696) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 53332690034719) (lf 9445881521099734106302))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 110514274869385) (lf 9003074083391570215076)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 53331750363153) (lf 15906676909)) (node (node (lf 10404368998033204142098) (lf 12080070708) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7010591510958326464662) (lf 119311307448473) (lf 1859763)) (node (node (lf 106113677893777) (lf 17046683715) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 140202699612375) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372964) (lf 8560262138234951729288) (lf 7047274597)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (lf 35737416572945) (lf 6107619411) (lf 140203773485287)) (node (node (lf 990879889489084556) (lf 1597622) (lf 990879889489084556) (lf 990879889489084556)) (lf 864792845495992488) (lf 16846151899) (lf 17114783927)) (node (node (lf 3615787041520735256611) (lf 15301640271) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 565315) (lf 123710025212121) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125907840344261) (lf 1859683)) (node (node (lf 647215) (lf 1491079) (lf 647215) (lf 647215)) (lf 10994520702001000833058) (lf 1679437) (lf 1049465172316979368)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 9003002018649834406084) (lf 1071986469257216176)) (node (node (lf 14966841503) (lf 15435874362) (lf 14966841503) (lf 14966841503)) (lf 532525) (lf 121510733455517) (lf 8188166236))) (node (node (node (lf 13221601413) (lf 3326271) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 127008023060679) (lf 55531981545509)) (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (lf 8707655931444491223180) (lf 1695823) (lf 1941613)) (node (node (lf 119307817394327) (lf 11543273516) (lf 119307817394327) (lf 119307817394327)) (lf 101716973740197) (lf 9076798002144061571222) (lf 2056437)) (node (node (lf 53330676293649) (lf 1597519) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 69825364451415) (lf 9408965512754617893054))) (node (node (node (lf 40134926016521) (lf 3342667) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 3422740499) (lf 10201096216) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 15101206733) (lf 1957999)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651826838) (lf 1008925627905540248) (lf 16443547829)) (node (node (lf 123705863905425) (lf 116561655005256) (lf 123705863905425) (lf 123705863905425)) (lf 106115691389089) (lf 8265145767599913156766) (lf 3326217))) (node (node (node (lf 9887797121270329483268) (lf 3309935) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 468400752277356552) (lf 630851) (lf 7047274537)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 14698586323) (lf 16040960233)) (node (node (lf 2214846487) (lf 14228570196) (lf 2214846487) (lf 2214846487)) (lf 4228341803) (lf 9224371956933029675162) (lf 1144050110474928310)) (node (node (lf 15235063971) (lf 17046683727) (lf 15235063971) (lf 15235063971)) (lf 1614019) (lf 123710025179345) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3326257) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 125908377247941) (lf 7181492323)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 6241755205) (lf 7449960491)) (node (node (lf 6715326495144419672198) (lf 11274936360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 1098999269653364932) (lf 1007735)) (node (node (lf 53328528793629) (lf 109964048269376) (lf 53328528793629) (lf 53328528793629)) (lf 434205) (lf 121510330736797) (lf 572024230804963390))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 1646665) (lf 468429893160960036)) (node (node (lf 10805715081) (lf 15301927012) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 909391) (lf 7315693645)) (node (node (lf 828750302635278472) (lf 13892943916) (lf 828750302635278472) (lf 828750302635278472)) (lf 134152768102578) (lf 123709622509781) (lf 2056439)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 105784551419033653416149022) (lf 17248821441))) (node (node (node (lf 92918464454789) (lf 3293521) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 114912455598217) (lf 4353927054535982366758)) (node (node (lf 12013723795) (lf 13892780056) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 123709085524113) (lf 13503516619794991923246)) (node (node (lf 6241394717) (lf 117659824472116) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 6376087635) (lf 1040503)) (node (node (lf 8265006124671624773776) (lf 126457259802696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197695665) (lf 1843297) (lf 3211535))) (node (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 876611) (lf 57731139051561)) (node (node (lf 83418980840616371454885892) (lf 10469629980) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953460911) (lf 14698569875) (lf 17248936169)) (node (node (lf 4228112407) (lf 15436529766) (lf 4228112407) (lf 4228112407)) (lf 4362559541) (lf 53332555816989) (lf 1007675)) (node (node (lf 29139809902627) (lf 125358553464916) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 141302345474265) (lf 3293473))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 55530236715013) (lf 141302345441441)) (node (node (lf 139271) (lf 11274616839) (lf 139271) (lf 139271)) (lf 8560118009301034123428) (lf 1925325) (lf 15638257865)) (node (node (lf 10256524826167014998022) (lf 125354795368476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953460909) (lf 51132995510293) (lf 16040730801)) (node (node (lf 12819112095) (lf 13422362682) (lf 12819112095) (lf 12819112095)) (lf 3959857181) (lf 6510321741) (lf 8255135803))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 8412634141899923931268) (lf 15772475619)) (node (node (lf 927837191354318982) (lf 13422878792) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234853) (lf 15906513101) (lf 16846266603)) (node (node (lf 18143619768341) (lf 125355600674856) (lf 18143619768341) (lf 18143619768341)) (lf 12282388643) (lf 531476438915366934) (lf 1007699)) (node (node (lf 35736342732825) (lf 123158187999296) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 1826911) (lf 140204310257855))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (lf 10846892702916925472774) (lf 468418346611163144) (lf 9003074085041039229092)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 1712209) (lf 15906726061)) (node (node (lf 972878685320454280) (lf 126455380754476) (lf 972878685320454280) (lf 972878685320454280)) (lf 105015777091735) (lf 119311441666201) (lf 2056403)) (node (node (lf 88521223381137) (lf 15302418532) (lf 88521223381137) (lf 88521223381137)) (lf 1144019871287591070) (lf 140202833862871) (lf 3227907))) (node (node (node (lf 110511187435657) (lf 3211615) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 26941189365801) (lf 5839167571) (lf 17114718439)) (node (node (lf 121506572230797) (lf 1491002) (lf 121506572230797) (lf 121506572230797)) (lf 106115288703129) (lf 16846135515) (lf 7986798679)) (node (node (lf 2886000675) (lf 14362992726) (lf 2886000675) (lf 2886000675)) (lf 1153027620231053472) (lf 53332622934048) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (lf 97926681079912863791333380) (lf 9445746397716005126304)) (node (node (lf 385031) (lf 12080021511) (lf 385031) (lf 385031)) (lf 8560118009301034107016) (lf 1925315) (lf 15638241449)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 11879653521) (lf 414377900465750036) (lf 17248886961)) (node (node (lf 14966579355) (lf 14362001466) (lf 14966579355) (lf 14966579355)) (lf 4362510381) (lf 105180088500219139439820828) (lf 1007725))) (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 5435957257) (lf 14227767303) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 15906611405) (lf 15772442795)) (node (node (lf 17593863946248) (lf 12215222316) (lf 17593863946248) (lf 17593863946248)) (lf 3557187621) (lf 122609976533143) (lf 679987)) (node (node (lf 35736342700049) (lf 13422362691) (lf 35736342700049) (lf 35736342700049)) (lf 11732417495893935505438) (lf 69825498701911) (lf 9445881521099733975230))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 119311039013063) (lf 9003074085041038983332)) (node (node (lf 3422724115) (lf 12215058456) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 12396576851988690042896) (lf 15906480301)) (node (node (lf 10404369013426501148690) (lf 105565196386356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653869361651925158) (lf 123709622395033) (lf 1728691)) (node (node (lf 123705863938193) (lf 17047249022) (lf 123705863938193) (lf 123705863938193)) (lf 4362592289) (lf 122610245099679) (lf 3293443))) (node (node (node (lf 7379382255801213173892) (lf 3309933) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3837138962656239321096) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 5839151123) (lf 140203773485231)) (node (node (lf 120957017759898) (lf 13423263816) (lf 120957017759898) (lf 120957017759898)) (lf 833265998702641304) (lf 14967070875) (lf 16577781975)) (node (node (lf 11208532131) (lf 15302516836) (lf 11208532131) (lf 11208532131)) (lf 581699) (lf 123710025212113) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (lf 88255274414894044026257412) (lf 125908377215173) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 475143) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318609451) (lf 5436448837) (lf 1925227)) (node (node (lf 118208171532435) (lf 11274838056) (lf 118208171532435) (lf 118208171532435)) (lf 3557187619) (lf 990910679573217476) (lf 1153052362329948336)) (node (node (lf 8191210140627843104918) (lf 17046683706) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 532509) (lf 123709890928845) (lf 2089087))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 2951695242168969035784) (lf 15033171975) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1062946280693907596) (lf 663631) (lf 7315742821)) (node (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (lf 134702591025317) (lf 9076770979996205891734) (lf 2007267)) (node (node (lf 87045020344130017658339344) (lf 1695939) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372703) (lf 52232909938719) (lf 17249067233))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 128106595147913) (lf 4353927054535982596166)) (node (node (lf 5570224147) (lf 13087473688) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 123709085556881) (lf 69826438324327)) (node (node (lf 119857371898002) (lf 12080242740) (lf 119857371898002) (lf 119857371898002)) (lf 9076653868811560468630) (lf 1008925627771322520) (lf 16443416757)) (node (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744825) (lf 9371954918371161129118) (lf 3178765))) (node (node (node (lf 9887797121271134789636) (lf 3342703) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318121824421) (lf 745551) (lf 57731273269289)) (node (node (lf 46731190509573) (lf 10469531676) (lf 46731190509573) (lf 46731190509573)) (lf 11879702701) (lf 14295916691) (lf 17248936173)) (node (node (lf 4228128799) (lf 14362787926) (lf 4228128799) (lf 4228128799)) (lf 4228341787) (lf 1810525) (lf 1040507)) (node (node (lf 11476983971) (lf 17047347326) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 123710025179297) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3309875) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499043) (lf 117111747289221) (lf 6913024035)) (node (node (lf 1302663) (lf 1597447) (lf 1302663) (lf 1302663)) (lf 128654538793122) (lf 7315497029) (lf 7181459499)) (node (node (lf 7895918115861830975622) (lf 13892911144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11289668610479358230546) (lf 1098999269854716100) (lf 974947)) (node (node (lf 35736342749209) (lf 12885549120) (lf 35736342749209) (lf 35736342749209)) (lf 368669) (lf 1008927827197329612) (lf 572024230268092478))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (lf 1368103) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 11879456905) (lf 15435874311) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 1712335) (lf 7315693613)) (node (node (lf 972865490711134344) (lf 116559775957036) (lf 972865490711134344) (lf 972865490711134344)) (lf 1098979476296319140) (lf 119311441764553) (lf 2023651)) (node (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 105785658223678075989245982) (lf 141304291655872))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 128107668906181) (lf 9076870068535266394310)) (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 14027399313) (lf 13503584176538449985582)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 6376087579) (lf 974951)) (node (node (lf 8265006124671624741008) (lf 139651399532616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197695649) (lf 53332690051153) (lf 3244303))) (node (node (node (lf 112711552966797) (lf 10200743943) (lf 112711552966797) (lf 112711552966797)) (lf 97318121808009) (lf 12175328519692063703106) (lf 7047028777)) (node (node (lf 1237015) (lf 13892812828) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 1744981) (lf 16040927441)) (node (node (lf 6375596055) (lf 17047142526) (lf 6375596055) (lf 6375596055)) (lf 4362559533) (lf 6241869909) (lf 8523833451)) (node (node (lf 55528088969251) (lf 126458065109076) (lf 55528088969251) (lf 55528088969251)) (lf 46734412161093) (lf 141302345474257) (lf 3326241))))) (node (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 29139809902597) (lf 139652339056726) (lf 29139809902597) (lf 29139809902597)) (lf 55531042086981) (lf 9445746397716005191888)) (node (node (lf 253969) (lf 11275395112) (lf 253969) (lf 253969)) (lf 8560081976655523119240) (lf 1794255) (lf 15638257833)) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11879686289) (lf 50583239802948) (lf 17248919785)) (node (node (lf 14966595743) (lf 647226) (lf 14966595743) (lf 14966595743)) (lf 483381) (lf 6510321693) (lf 17114816747))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 8412670172895966150788) (lf 15504007331)) (node (node (lf 1187857) (lf 1695751) (lf 1187857) (lf 1187857)) (lf 95119232770189) (lf 14832738501) (lf 15906726059)) (node (node (lf 18143619751945) (lf 126455112319016) (lf 18143619751945) (lf 18143619751945)) (lf 12282388627) (lf 531472590289027094) (lf 1007667)) (node (node (lf 53328528777241) (lf 125357211287616) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (lf 10847144907794593103878) (lf 468418346611146760) (lf 8707908163813707907236)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 123709622493385) (lf 2056371)) (node (node (lf 106113677893785) (lf 15435874371) (lf 106113677893785) (lf 106113677893785)) (lf 1144019320927797406) (lf 123710025162911) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 3277151) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 6107603027) (lf 16040911023)) (node (node (lf 121506840682637) (lf 12886392896) (lf 121506840682637) (lf 121506840682637)) (lf 101716973658265) (lf 14832853147) (lf 17114783975)) (node (node (lf 3422871587) (lf 15033172047) (lf 3422871587) (lf 3422871587)) (lf 9445602264933327044768) (lf 53332622835744) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 55528357404677) (lf 126459138850916) (lf 55528357404677) (lf 55528357404677)) (lf 97926681115943859833552900) (lf 9445746397715736690848)) (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 1925339) (lf 128108474212521)) (node (node (lf 118208171548823) (lf 12215189544) (lf 118208171548823) (lf 118208171548823)) (lf 12953460881) (lf 50583239688212) (lf 1153052362330144976)) (node (node (lf 12819095703) (lf 15033172026) (lf 12819095703) (lf 12819095703)) (lf 4362510365) (lf 123709890978005) (lf 1007709))) (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (lf 792728653582860428) (lf 14832738445) (lf 16846250155)) (node (node (lf 17593863929864) (lf 11543199788) (lf 17593863929864) (lf 17593863929864)) (lf 3557072917) (lf 9076798002144061571270) (lf 549504032302579762)) (node (node (lf 53328528744465) (lf 13423370312) (lf 53328528744465) (lf 53328528744465)) (lf 11732696719620923834398) (lf 53332690001951) (lf 9445881521099197104318))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 114912455614601) (lf 1892455)) (node (node (lf 5570207763) (lf 10201022488) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 87421711769747) (lf 12080144436) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925142) (lf 1008925627905638600) (lf 9224480056518695862450)) (node (node (lf 123708011454621) (lf 13422420040) (lf 123708011454621) (lf 123708011454621)) (lf 35738289045536) (lf 140202699612319) (lf 3326211))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468396903785332744) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 29138736029701) (lf 12215091228) (lf 29138736029701) (lf 29138736029701)) (lf 11215908654132681342992) (lf 102157552558725185994768402) (lf 140203773452463)) (node (node (lf 120956816408716) (lf 1491023) (lf 120956816408716) (lf 120956816408716)) (lf 864792845495894168) (lf 14698569883) (lf 16577781943)) (node (node (lf 11476967587) (lf 15435874383) (lf 11476967587) (lf 11476967587)) (lf 680003) (lf 141302345490653) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 117111478853765) (lf 7181475939)) (node (node (lf 1187975) (lf 1105978) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 6241787981) (lf 7449976939)) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 1098999269854716114) (lf 1153052362061512880)) (node (node (lf 1318945) (lf 12885450816) (lf 1318945) (lf 1318945)) (lf 3557138461) (lf 123709890928797) (lf 572024230805094494))) (node (node (node (lf 882795696314450053) (lf 3178821) (lf 882795696314450053) (lf 882795696314450053)) (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 486445941139456068)) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (lf 1062944631225090188) (lf 647239) (lf 59930565189677)) (node (node (lf 101715631349897) (lf 109962706092076) (lf 101715631349897) (lf 101715631349897)) (lf 101167217918116) (lf 9076798002144061472918) (lf 2007251)) (node (node (lf 87046201075363972919820304) (lf 14227767363) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117047) (lf 69825364451359) (lf 17249067201))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 119311039013061) (lf 4353927054535982596134)) (node (node (lf 3025491222364862709779) (lf 109961363914776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226795) (lf 14027432081) (lf 69826438324271)) (node (node (lf 1286173) (lf 13893009460) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 1794139) (lf 134705476960436)) (node (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 141300197744817) (lf 9371954918370892693662) (lf 3195149))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 92919941079177) (lf 876623) (lf 7047258185)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 14698602707) (lf 16040960209)) (node (node (lf 6375612447) (lf 15033876576) (lf 6375612447) (lf 6375612447)) (lf 3959840811) (lf 53332555817045) (lf 1007723)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1728707) (lf 123710025113761) (lf 3326235)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 125908377182341) (lf 15504023779)) (node (node (lf 1433735) (lf 1105987) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 7315628109) (lf 4501501009324950700074)) (node (node (lf 7896026205551489900678) (lf 116559507521576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282405043) (lf 1761367) (lf 974931)) (node (node (lf 53328528793625) (lf 13893107776) (lf 53328528793625) (lf 53328528793625)) (lf 11658630516849915559964) (lf 1008927827197329564) (lf 572022031244836926))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (lf 25841275035683) (lf 44535120437257) (lf 125909316706469)) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 1695943) (lf 7315497005)) (node (node (lf 972878685320454294) (lf 117659287601196) (lf 972878685320454294) (lf 972878685320454294)) (lf 134152566751396) (lf 119311441764505) (lf 2023635)) (node (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 140200551833759) (lf 123710025195735) (lf 3162371))) (node (node (node (lf 110511187370117) (lf 3277139) (lf 110511187370117) (lf 110511187370117)) (lf 8486322021408760414342) (lf 128107668971721) (lf 9076870068535266394278)) (node (node (lf 945853788618670227) (lf 117657945423896) (lf 945853788618670227) (lf 945853788618670227)) (lf 16040583343) (lf 15101206673) (lf 16040943847)) (node (node (lf 3394345040695296950284) (lf 125356405981236) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 106115288719513) (lf 4501428942933745877018) (lf 974935)) (node (node (lf 1335331) (lf 14227767375) (lf 1335331) (lf 1335331)) (lf 869299194036617376) (lf 53332690051105) (lf 3260687))) (node (node (node (lf 918820095555379332) (lf 10201653272) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289445) (lf 1695949) (lf 15638257893)) (node (node (lf 17044108140563) (lf 116558702215196) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 51132995625029) (lf 16040927409)) (node (node (lf 6375858207) (lf 12885426234) (lf 6375858207) (lf 6375858207)) (lf 4362559517) (lf 53332555767885) (lf 8523833435)) (node (node (lf 55528357404707) (lf 139652204838996) (lf 55528357404707) (lf 55528357404707)) (lf 55530505183301) (lf 123709890896033) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7250ac4150a25 0x1004283448d891a 0x26144c8898b142f 0x1a1c128828a9433) (w 0x28760e783e49437 0x287e0e681bd0149 0x28863c387890921 0x1a4a511c2230671)) (q (w 0x2052512c2230462 0x25417687d910f2 0x243e887ce85db 0x1f1443b884c8f9f) (w 0x101c513c00908fa 0x28ae27b85389453 0x1f1600487c70f89 0x2543e1887b0fb5))) (q (q (w 0x7cc31547c78012 0x3400b8238945b 0x28c61028638945f 0xd8c1f04a338c2a) (w 0x28de26f860c946b 0xa7251cc3811309 0x28ee15c82b503de 0x191251ec6cb0c89)) (q (w 0x29251fc6cb0462 0xf92520c1c303ae 0x7d41304a43860a 0x291e03c80c6948b) (w 0x1792524c399126d 0xe1c4c24a4b8b0e 0x2543e887e2949b 0x1f8e03c82b88fa3)))) (q (q (q (w 0x1422527c5750f25 0x276a528c4e50b16 0x13d428b4a538ce6 0x295e278852e94ab) (w 0x124252cc3931335 0x15ca52dc5990b22 0x13c42994a5d8316 0x29862d2879694bf)) (q (w 0x72531c5ad0bc9 0x1792532c3230642 0xcea0d5c5830356 0x13c429a4a678646) (w 0x29ae2cb851694d3 0x212a536c3fb0a31 0x11f4537c7db10f6 0x21c44054a71812a))) (q (q (w 0x29ce18587169017 0x1a3c1b3822b0511 0xd941b3891294eb 0x29e6345895e94ef) (w 0x29ee4c188970039 0x29253ec4f501bd 0x144a53fc8af13c2 0x19ac31d4a818e92)) (q (w 0x8ac4ec4a838c2a 0x26e400e4a8592a6 0x2a1e11189429373 0xa1a408c87b1021) (w 0x24c2544c2270d1e 0xa0a545c3010616 0x2a3617e822306c6 0x198a3f9c87b0fe5))))) (q (q (q (q (w 0x1da42994a8f8866 0x13643dd87189523 0x142a549c6cb060a 0x1d2428c4a9589ca) (w 0x11ac2508426952f 0x13cc28b4a9988da 0x2a7619083389537 0x29254fc2190671)) (q (w 0x9341454aa185ee 0xecc1a54aa385ee 0x2a9e0c280a4954b 0x1d041a94aa985a6) (w 0x2a9655283b31557 0xfd42354aad849a 0x2ac600e8aaf87e6 0x2ace1db876b0f55))) (q (q (w 0x2ad6124832506a1 0x2ade3a884150c91 0x2ae64d48a83134d 0x2aee17e82230519) (w 0x1c4a55ec4f50a31 0x1db429a4abf8dce 0x21c44224ac18866 0x1dac1df834e908b)) (q (w 0x88c180828c9587 0x2b1e10e833e958b 0xa22564c61f0c85 0x89c1464acb8436) (w 0xbe41454acd8602 0x2b4612680a4959f 0x2b4e1dc83bb0149 0x2b561c6837b125d)))) (q (q (q (w 0x145a267c4cf0c21 0x16b43cd4ad78e92 0x2b6e3a2853295b3 0x2b762e287690f59) (w 0xde256fc3991261 0x1dac1a7469d8d3a 0x2b8e115833c95c3 0x11f2572c3931281)) (q (w 0x188c3224ae79096 0x2bae219853895d3 0x2bb6273857d0a19 0x2aea577c4150c85) (w 0x138c2994abb86c6 0x1c84393879a95e3 0x1e7c38d879c8e4f 0x110c05684408f3b))) (q (q (w 0x2bce27285248f3f 0x2bd60c6856d0ba9 0x1a6634b86990c6d 0x99613281e10489) (w 0x2bde21c86890869 0x18e257cc87b0f85 0x10cc29a4afb8c2a 0x212423e4afd8222)) (q (w 0x137405247c18f82 0xc3c17d80a495ff 0x2c0e3a187aa9603 0x2c1636186210c85) (w 0x292583c2f90149 0x189432e4b09821a 0x17243d84b0b8dbe 0x1d9c38b8b010776)))))) (q (q (q (q (q (w 0x171421a4b0d8dca 0x1d9c510865d0f52 0x107c3244b0f8dca 0x1922588c751045a) (w 0x2c4e30f84150d02 0x7258ac41b0a25 0x29258bc233043e 0xa2258cc1870182)) (q (w 0x21c44174b1b845a 0x2541d8882f8fbe 0xc241b483e68763 0x1ce41a04b1d83a2) (w 0x1a043314337866e 0xd0630f876d0866 0x4fa58fc11106a1 0xbc2114b218222))) (q (q (w 0xa2432286490952 0x4aa591cb11045a 0x6240aa4b2580aa 0xb540fa829c964f) (w 0x104429e85129653 0xae2595c7450e66 0x8f432c4b2d80fa 0x11f43e5884e965f)) (q (w 0x9ca427c8630f97 0x106c32542038406 0x2cc6098828290c7 0x1912599c07d02e1) (w 0x5540b64b358d06 0x2ce63ae8a12966f 0x4ba59dc1c702e1 0xfec2874b3d80aa)))) (q (q (q (w 0x2d060d38b3c967f 0x143a5a1c111069d 0x1ca42854b458802 0x160c5a24b478c76) (w 0x2c9e06c8b269693 0x9aa5a5c1b10251 0x44429a4b4d847a 0x2d4630a8636969f)) (q (w 0x11f25a9c4e50a0d 0x45c1a8484d909a 0x2d5e0768b4096ab 0xcfa5acc67f0c89) (w 0xd8c19c4b5b8462 0x13942844b5d8456 0x2d86128834c96bf 0x5025b1c10b01bd))) (q (q (w 0x6340aa4b658222 0x1844250851296cf 0x19525b4c7450e66 0x1f6c04a4b6b8c2a) (w 0xc0c17980a48fb7 0x2dbe215865896db 0x14225b8c2410cb1 0x2d425b9c3310e5a)) (q (w 0x1d4c5ae4b758802 0x2dde392850896bb 0x289a5bcc5810a11 0xd325bdc61b0c3a) (w 0x1cdc28e4b7d8e76 0x3cc09745158a2a 0x2dfe075812e8a3b 0xcf45c0c74d0a31))))) (q (q (q (q (w 0x1cc41a64b838eaa 0x2e1e1c08994970b 0x2e2e1ab8b899356 0x258c5c6c3871329) (w 0x9dc398833c971f 0x2940c2834b069e 0xd44398833a9723 0x25f405d8b91049a)) (q (w 0x2e4607e88c313ea 0x4b45c8835912f9 0x230c4e6806b14ca 0x2ec0cb804b11ce) (w 0x2e2e5c5897c94cb 0xcda5c8c6bd128d 0x2996532802d1716 0xd441a782db154d))) (q (q (w 0x2e2e1c889aa954f 0x132c2224b938376 0x165c2a38514972b 0x2dfc5c98908972f) (w 0x65c0258a6512c6 0x214c23e4a6591ce 0x24241ca89aa90a7 0x299653281b9037e)) (q (w 0x154a5bfc363066d 0x2e4e28d851509e2 0x1752537ca6f0129 0x2e6629a853709ee) (w 0x1972556c35d1559 0xa2a5cdc7670dca 0x5d45374b9d80d2 0x21dc41d4a6f88fa)))) (q (q (q (w 0x21e43df80089077 0x1e40e281708f7f 0x2e863ba879a973f 0x2e8e27585a70a45) (w 0xc345d2c0670515 0x2ea61c3897e974f 0x2925d5c9831441 0x187c5cd4bad912e)) (q (w 0x2c6e0308b1a975f 0x167e2d184830b3d 0x16722d1c68b0c85 0x122c2ce4bb1891e) (w 0x13942934bb38902 0x193439a8646976b 0x2ede39285068c9b 0x2ee626184bd0e2d))) (q (q (w 0x1eba5ddc3871221 0x31a3d7c7b10e76 0x4440a147b180c6 0xef41df80a4977b) (w 0x2a861848aa0977f 0x1eba5e0c0f716bd 0x24625e1cad30b92 0xfd42324a5394a6)) (q (w 0x19c44934bc587e6 0x2c3a529ca530cfa 0xfd425f8b0d09a6 0x187c32f8b9b008e) (w 0x1b943b387b90cfe 0xed41d980a4961b 0x129c2518464961f 0x2ce63ad8b38978f))))))) (q (q (q (q (q (q (w 0x158e2b185610a5d 0x1e625e4c18f0149 0x167a5e5c3a10da6 0x12425e6c1c703aa) (w 0x1c5c38c84ad0d42 0x2f46126834c979f 0x2c825e9c1090275 0x2b42590c54506be)) (q (w 0x2b461a7834d021a 0x191e113861f0c8d 0x2f5639485030c75 0x1eb25ebc2090661) (w 0x1da42e2854115b6 0x2f66025846c95b7 0x1c525edc36907d1 0x16825eec6e10d8a))) (q (q (w 0x1b9438b45a182ae 0x296c4784bdf8d0a 0xfcc2134a5b9306 0x2f165e28bce884f) (w 0xfa25e7c6cd0e29 0xe1c4784be18f76 0x291a5f2c39b17c7 0x16b44c64a4789ba)) (q (w 0x25d25f3c98f132a 0x121c2ce4be98ebe 0xe1c4974beb88fe 0x2fbe3ad897c97db) (w 0x2fc63728b031735 0x2523efc8710fbd 0x12b451d482f905e 0x5a42b3859d090a)))) (q (q (q (w 0x26c0e5830300f2 0x4fa5f9c4fd0b3e 0x10cc29b4bf581fa 0x1cfc29b4bf78eda) (w 0x2641e345318a62 0xe1c44b45378136 0x1b2c113864c97f3 0x1f6443c87f897f7)) (q (w 0x2ff604a81b50ff3 0x1c423fcc7f90129 0x25925ffc7b70dca 0x2f542834c01870e) (w 0x16e42d98a709807 0x301e1b683e8980b 0x1c52604c0791475 0x1932605c30f09be))) (q (q (w 0x3cc5b94c0d8d96 0x2fac5f98b0e981f 0x3cc0944bf389fa 0x2ab407e8387119e) (w 0x2f340e581bb014a 0x13f41ae83df032e 0xf943db8b8c9823 0x128c25687149827)) (q (w 0x1ba43d58a210947 0x2e34052876b0f6e 0x2ecc60981cb0376 0x14ba510c4fd17d6) (w 0x1a2c33f84370aaa 0x167432687710ac2 0xfec5968991131a 0x7e410484e309ca))))) (q (q (q (q (w 0x3cc5b98b790a1e 0x2fac5d98575119e 0xf7a5d9c98f09fa 0x1acc5d98bcd06be) (w 0x1dd41c389110f26 0x15d45f98c111442 0x30045d484fd17d6 0x28865d48bf9060a)) (q (w 0x17f638885fd0e25 0xad25d9c0690289 0x1e426f87150d56 0x296c58787bb0d8a) (w 0xe1c0ab8989112e 0x2f343dd8a1c979b 0x2eb64c48bac979b 0x14c25e6c3051799))) (q (q (w 0x2f345d44beb8222 0xf82510cc011442 0xd525e6c3df0c02 0x11402388c30ed6) (w 0x1dc408c834e97e7 0x28865108be49823 0x14ba609c35f07c5 0x28845f64c158b4a)) (q (w 0x13643044a218732 0x212c43d886e982f 0xf02425c47d0db6 0x1e6a1e0c3c30142) (w 0xfec28343c38b4a 0x291e0328a469833 0x1ac25cfca21173d 0xbd40524c1b8dc6)))) (q (q (q (w 0x1cac1984c1d860e 0x21e443586c0983f 0x4fa424c47d1092 0x1e40b8486b8a9a) (w 0xd3a611c0a51843 0x1dd43c94c25822e 0x1cae3958638984f 0x2aa2614c62303ed)) (q (w 0x16045b94aa98182 0x30b61c3898e9857 0x19e4617c4010c79 0x30ce20084409863) (w 0x195a61ac5810f25 0x54c00e4c378da6 0x30e614c82970922 0x2c5c61dc29b0561))) (q (q (w 0x5440a78491003a 0x30f60568272962f 0x2c5e58b8c390149 0xd7c1ef8b9f161d) (w 0x110a5cfcba91802 0xe1c4c44c398802 0x30d25cfcb9f187f 0x30845694c418eea)) (q (w 0x1ec58b816c9887 0xae4158899100f2 0x30d43598635165a 0x2de428781f90e4a) (w 0x263c07985811856 0x28841c38983119e 0x16945d04983973e 0x1f0e3e18008962f)))))) (q (q (q (q (q (w 0xf925cfc24f05c1 0x1cc43254c458f76 0x30845874c478e7a 0x312e3dd83e51893) (w 0x260a417c82f0759 0x30045d48a211896 0x2be43f54983987e 0x1f7c04a4af98012)) (q (w 0x1db4219865c8fbf 0x1ee42e2860a9753 0x264c33889849897 0xedc3db83e6989b) (w 0x260e4c18be4989f 0x1c257ac4c115e9 0xfd421b40718086 0x97e023825e886f))) (q (q (w 0x10d2378c4c30de1 0xfd421c443587ea 0x175e26085d68873 0x17622e9c4c10ba5) (w 0xfe431545d98982 0x28b61fc8a2c8c57 0x1082212c3f30849 0x13042ea442187e6)) (q (w 0x98602382608bab 0x97212dc04704b5 0xb54522425d808e 0x47e022811e948b) (w 0x48208dc0450235 0x11408e4121808a 0x138625e84e0823b 0x1aa036c04300d9)))) (q (q (q (w 0x10c037406b8086 0x108e1f9842280df 0x2c62628c75514cd 0x1d445894b198982) (w 0x28fe3a98a3e9627 0x10b2083c03d020d 0x104217442d8082 0x10c60208430885f)) (q (w 0x102a02bc03b00ad 0xfac207440b87d6 0x16ee25c85ba881f 0x1b6a2dec4b90b79) (w 0xfac20646db8976 0x133625a84cc881b 0x13ba36ec4bb0db9 0xf408244ef87de))) (q (q (w 0x91601f8244820b 0x29d2123c03f048d 0x1a2c5494a7580d2 0x2a8e1ae8aa29527) (w 0x2bda566c68d1599 0x19ac57d4af787ea 0x99601d826495f7 0x191a52dc98914b5)) (q (w 0x1a445d346478d06 0x2da62ca8b68974f 0x2a62519c66f1465 0xfc45bd4a99955e) (w 0x212e25d884a955f 0x2f12591c0111645 0xd845684b7b9772 0x1f263e4800895a3))))) (q (q (q (q (w 0x252004c7cd0011 0x1f6404a47cd8fba 0x2563f080948fb3 0x11f218ec81d0639) (w 0x217c277447d90a2 0x13be43084ee8fbb 0x20aa3f0c8791009 0x21e43ec480590f2)) (q (w 0x1f5e43d87d68fb3 0x20823f3c87b0fcd 0x21ec41c481d90f6 0x1f0e43d87c29043) (w 0x210a415c87b15cd 0x21dc3f6483990ee 0x202643b88088fdb 0x216a3e4c8710f91))) (q (q (w 0x21a43fd484390d2 0x20f6434883c8ff7 0x252004c8690011 0x21a423e409590d2) (w 0x1f4e41a87d288fb 0x1fda3f8c8350fe1 0x20d43fe47f7906a 0x200e41a88028ffb)) (q (w 0x204a407c835101d 0x20d440d4813906a 0x20a641a88289037 0x72419c8351065) (w 0xfcc00e43f987f2 0x1206240801c87e7 0x721fbc3f70039 0x122c00e43f587ea)))) (q (q (q (w 0x20d644e801c8917 0x72428c9b30039 0x26bc00e485b936a 0x218649a801c90bf) (w 0x72434c9170039 0x271400e4871939a 0x21e647b801c90ef 0x7243dc9c90039)) (q (w 0x254400e489d937a 0x245e4cc801c91ef 0x7249ac96b0039 0x270400e48d591aa) (w 0x6600c8490803b 0x1242008c0110921 0x2284248401b8036 0x10b61f6842c8923))) (q (q (w 0x10c2217c3ed085d 0x12dc216443187da 0x10be25b842e885b 0x216a218c4b70861) (w 0x12fc21b485b9156 0x10d625f8434886f 0x291221cc4bf0871 0x1241fa48a1808e)) (q (w 0x20d601c883487eb 0x1242428c8a910a1 0x12fc57b44919156 0x217e452885e9157) (w 0x21a2430c88b10c1 0x230c4384869910e 0x21de45d887690e3 0x21ea43cc88310f1)))))))) (q (q (q (q (q (q (q (w 0x22cc44e487b917e 0x227645789b89107 0x245a452c88f11ed 0x224c49a48f79136) (w 0x235643f88d4922f 0x146a00ec8b70039 0x6444e493587e6 0x198439e866492a3)) (q (w 0x1ce43a6851a8cc3 0x1ccc3a285188ccb 0x26663a8864a92d7 0x1f3c4d7c6190e5d) (w 0x16b442987cb0fba 0x185c39747dd8b52 0x12b4254851a9367 0xc5418b87c4936b))) (q (q (w 0x26e63a88a14862b 0x26f603284dd018d 0x27063a886210e9d 0x14c4299876d086d) (w 0x27261828c44938b 0x1ac24e6c73515ad 0x1f1a50ac6eb0c4a 0x29164df89e7116a)) (q (w 0x2b5e39987450a2d 0x2b9e0c480d90241 0x2bde50486791245 0x192432284a90845) (w 0x100e201850e9773 0x25425e2c5a50bc9 0x6443c49518036 0x6453d4c458036)))) (q (q (q (w 0x87419c4c538036 0x21cc36d4c558642 0xb1c34d8c57812a 0xb1e3c0879906f2) (w 0x23da34dc14702d9 0x316600d80190022 0x6c00c80111149 0x3176274850898b7)) (q (w 0x4ba62fc04d04dd 0x29c2630c04f035e 0x314a631c5a90b62 0x7cc3a74c538022) (w 0x19ec2008b4683e7 0x319e30a865898cb 0x318a56cc76315b1 0x214a634c4cb098e))) (q (q (w 0x18ea635c5770afe 0xfec31d4c6d8802 0x31c618f833898df 0x972639c78115b1) (w 0x160c2844c7585b6 0x6448b4c7781da 0x31e64b8801b0022 0x4aa63dc401088d)) (q (w 0x255c62d4c7d81fa 0x1e041d18ad898b7 0x13343e0885498ff 0x185433786389903) (w 0xe941d387cc9907 0x10a4369865c990b 0xf401d812a990f 0x31160088c449913))))) (q (q (q (q (w 0xd5262cc99f18b1 0x2db2645c23d01fa 0x32361f483e3076a 0x197a4a8c01112a1) (w 0x18e41358613047a 0x104c3408642991f 0x104e20985a29923 0xd521d5c3ab0f35)) (q (w 0x1ce42d1c35107aa 0x15dc2844c938e62 0x20241234c9589ce 0x325e1d087989013) (w 0x21a264cc3b51601 0x326e008801b0032 0x326a64ec22f066d 0xfec01b4c9b923a))) (q (q (w 0x1cbc319850a993f 0x82c3e184e90c67 0x2f543974ca183fa 0xeaa651c1fd0c32) (w 0x328a652c7810b62 0xfc43974ca78632 0x12e43cb4ca987de 0x1fe40db4cab8976)) (q (w 0x5d40bb879a8ff3 0x142c24d840c82ef 0x20dc3e184e90a12 0xeaa656c7d90fb6) (w 0x41a1d5c78102fa 0x13942748af995f2 0x15dc2d4855e995f 0x15642844cb189ce)))) (q (q (q (w 0x5f40944cb389ce 0xf3a65bc19d196b 0x4a265cc2eb035a 0x32ee3c081770756) (w 0x142a65ec8650b75 0x16ea65fc3ef07d6 0x56c2844cc19966 0x794177826a82b7)) (q (w 0x201c12341e5851e 0x142424d850a851f 0x13401482728937 0x331624e850e9987) (w 0x179a663c40d1529 0x1032664c4b50972 0x1f3c41b8319135e 0x1cba665c8530f82))) (q (q (w 0xfe43a7469d8d3a 0x12542874ccd87ee 0xc7c1b74ccf892e 0x17a2668c33f066e) (w 0x16ac2f24cd3899a 0xc7c1ab833a99ab 0xf401d812c99af 0xb1c30e865899b3)) (q (w 0x336e3c08cab0632 0x9ba66ec5770bc9 0x49c1e74cdf80aa 0x8c45044ce184e6) (w 0x2cb400d4ce39282 0x6b40974ce5843a 0x5ec09441ad809e 0xce2674c19f19cf)))))) (q (q (q (q (q (w 0x18e2675c31f06ae 0x3f41a74ced83fa 0x2b4c1f24cef8a4a 0x15044d14cf180f2) (w 0x33d626c860c99e7 0x312a579c75f15e5 0x68c0974cf78a82 0x27844a84cf9809e)) (q (w 0x33ee14c82b092a3 0x1f1267ec6d30d61 0xedc1a74cff8636 0x34063b5831f06ae) (w 0xc7c1ab83b70699 0x3fc0944d038ed6 0x39451340ff81ca 0x341e3ae86549a0b))) (q (q (w 0x9c2684c1270bd1 0x1f42584d0b9916 0x7f467f8ca08963 0x1e1420388529943) (w 0x7f4653863b0f06 0x1f443e687c50c32 0x33fe3ad8cba8f0b 0x78613981e104e1)) (q (w 0x3436026820b04e5 0x31ea611c5c91845 0x1a2c2114c7b80aa 0x3446311864a9a1f) (w 0x4b2689c42d0cb1 0xd5c1f14d0b9a16 0x1ffc10a4d15876e 0x80e02682029a2f)))) (q (q (q (w 0xd5c1f48c9907c5 0x1e6c2d28a369933 0x41a68cc3a1161e 0x1db45754d1b952a) (w 0x347627b874e95d7 0x27ac4e188b914e1 0x22244998a709a3f 0x32fc5384d219272)) (q (w 0x1a043224d239912 0x2cfc3254d258c3e 0x33b259fc6b30f22 0x185c5134ced8c32) (w 0x143c026840c9a4f 0x25b2694cb3d025e 0x2fa45f7897719ee 0x34ae118892c99ef))) (q (q (w 0x34b61f783eb0a0d 0xcfc03d8323122d 0x24b4477823102e2 0x12d425c85e29a5f) (w 0xcdc15583de9a63 0x349e69386369a67 0x265c44c89a719da 0x34de02a84449a6b)) (q (w 0x1632570c3b715c1 0x154221458d909e 0xd5c5878d32909f 0x272c5384d3380f2) (w 0x328431c4d399182 0x1c68d4ca18c2e 0x1346508cad081a 0x4a409788210fda))))) (q (q (q (q (w 0x1fe43ed87cd167a 0xea436b87989943 0x33fc3ad8ca10daf 0x201c36a82469943) (w 0xc6c1bb87c30d3e 0x343431b84ff0e5e 0x1d4c66843778c2e 0x7e41bb89a7100f)) (q (w 0x2bc0f0827104e6 0x2674650804f025e 0x1d6c36b8899132e 0x1d4c1188cd0995b) (w 0x3c42828d351a77 0x332a69ac99d01ca 0x16ec2728a950202 0x4a4097879b009a))) (q (q (w 0x348c0db83a9167a 0x214c3fe8cff0eb6 0xa3a0dbc82b10ca 0xc6c274872f0c2a) (w 0x346a2ddcd0d0f8a 0x346e10a80011986 0x78413882730b76 0x13c097812b015e)) (q (w 0x1fc440181b70112 0x32b4429882b109a 0x1d6c69a8cad99fe 0x16244d287b51356) (w 0x1dec3c985810afa 0x22644cb899d0656 0x34f61c489310716 0x17a42f1819f0b79)))) (q (q (q (w 0x20ac42b8865099a 0x32545af8c61168a 0xebc0f2837890cb 0x1c8440c883103fa) (w 0x1f6c3c280950f86 0xa6c31486b09063 0x316447b86e10f0e 0x133269fc151029e)) (q (w 0x4b4415805510ae 0x17942f4817d0b56 0x3c40728831033e 0x139c283483190ca) (w 0x1f3c31a88531a83 0x17a405981e104e6 0xaec418804f035e 0x1f40a38d3f014a))) (q (q (w 0x5c40b6807900f6 0x1e5443280e501e2 0x265c4ce85db0f7a 0x1acc44d899f1132) (w 0x784057812e9063 0x214c0db87cf009e 0x143c27384e90812 0x33cc60b4d3f8a12)) (q (w 0x10042d285b31336 0x214c27385070abe 0x329c0b687cf028e 0x1d6c69f80e501e2) (w 0x20c44d287b51356 0x34ec4d386b50d76 0x24c44798d3d0f22 0x26743bd83890716))))))) (q (q (q (q (q (q (w 0x20c61c08899132e 0x28243a98cd712ed 0x5c46998976982f 0x27a445b89031282) (w 0x16ec60b4cf38f76 0x4bc05781e104e2 0x1d6c0db8089009e 0x20ac42687b7141a)) (q (w 0x32fc64483c913ce 0x1d4c19f45bb8f76 0x28246718323182f 0x77c676807b003a) (w 0x250442687c502e2 0x22d44f389bf1206 0xe2c2c08cf299c7 0x34f63bd87930712))) (q (q (w 0xcfc191832110e1 0x5c43a9823100f6 0x34fe4848a11128e 0x8c46978321067d) (w 0xd5c4bc8d2f8ea6 0x335a6a1c30507be 0x351e4968d458ea6 0x350e6a18d499286)) (q (w 0x34fc3ad87990742 0x1a5c35a8d4b8f6e 0x34f41c583890ef6 0xea414883789a9b) (w 0x32943e78a710296 0x21b436088650812 0x3184429847d0fee 0x13a424e85bb1a62)))) (q (q (q (w 0x143c396871f09ce 0x16ee6968c890a12 0x251c360cd3302e1 0x2fbc46189f51212) (w 0x34cc4be486d8eb6 0x27d4484894702e2 0xdd45d04d4f9186 0xdd63bd85a91962)) (q (w 0x21404682ef04e1 0x206c3e7803b007e 0x353c1ba8d5190a6 0x1aec3db886d194e) (w 0xe2c1c483c90ef6 0xbba6a9c7911a5a 0xb2c04a8d559032 0x7e41378273007e))) (q (q (w 0x49c6a183d5066e 0x212424c85e9035e 0x34fc4368ca506ea 0x34c46a98d4b0f6e) (w 0x3c40728d2d0792 0xe2c3c88d4d0b76 0x33cc3bd8d3d0712 0x1f3a2ddc3890716)) (q (w 0x16ec4184cf3994e 0x20c61c089a08b77 0x23fc0b88d3312e5 0x27841c4838b127a) (w 0x16ee2dd8831115e 0x34f61c083871299 0x4b26a5c2990d61 0xa5c1584d4d820e))))) (q (q (q (q (w 0x54445280a5043e 0x1ec03e8c5b02a6 0x257c0b8816d00f2 0xe2449586950d6a) (w 0xe2c4768957111e 0x336a6a9c6b3070e 0x52c3e783a9047e 0x13a42048d23085a)) (q (w 0x143c5af8c61168a 0x1fdc3ad8ca50a12 0x52e415884110a6 0x52c07280f119e5) (w 0x52e3ad884910a6 0x1f0c40c82ef03c1 0xb1a3fbc7db012a 0x1fdc1d487990db2))) (q (q (w 0x6bc093816d028e 0x17a407280f10e5a 0x127424c850f0a0e 0x1e4c1ba8d530296) (w 0x258c2c0875b194a 0x1eec3db830512ba 0x22344a7895511da 0xe1c1c58d3d1256)) (q (w 0x52e3bd83810712 0x52c163c38712b1 0xe04468414b8b76 0x21fc36088cc8b77) (w 0xe2c46288c911b6 0x82c5a34cdb8712 0x8c419c4cf38812 0x336c2dd4d578ea6)))) (q (q (q (w 0x35661c388ca99b7 0x32ba0a5c14b19b6 0x2c9459e850b02e6 0x7e431e4cdb8802) (w 0x95c32f4d5b866e 0x314a6aec76f0c4e 0x1ec03e8a7b02a6 0x357e4c4817102da)) (q (w 0x264c6b0c6851ab9 0x359636986d51ac7 0x32dc14988110fb5 0x1a7c3cb8799058a) (w 0x1a5430b8d5f1aca 0xa4e4978987112a 0x29ec408c07b02e1 0x3fe0ce80fe9acb))) (q (q (w 0x1e6436986d91ac5 0x359407f87db074a 0x214c41587cf0192 0x33cc66d89850526) (w 0x261c4c08895035a 0x3fe676875b125e 0x39407885051a4d 0x260444a8ced01fe)) (q (w 0x3fe4ca8965130e 0x15f42c4898f0f6a 0x233c4bf87930b02 0x9c2038d048527) (w 0x1ddc3bc86370a12 0xa4c39187250f1e 0x24bc69d899119da 0x22541ca839311e2)))))) (q (q (q (q (q (w 0x25fc46789871302 0x24ba149c14b1316 0x34164bf83931a76 0x4a4133817b079d) (w 0xa540ce81eb025e 0x1e45d682bb1a46 0x35940b8816d029e 0x214c40987cf03be)) (q (w 0x1ca427384e90c6a 0x14242878cf30e5a 0x261c4c08895035a 0x2efc3d9419d925e) (w 0x1d6c4ca86e10f0e 0x18bc2d2872f0eb2 0x139c62985070abe 0x24429831d0aae))) (q (q (w 0x22544c488970f9e 0x2f12004c9871302 0x2efc4c787b30362 0x225c3da876b0f0e) (w 0x16e421642959312 0xc76426883914e2 0x16cc23385411319 0x19643cd8429063a)) (q (w 0x9ac4c982eb0796 0x328c38981e70d0a 0x26543de875b09b2 0x2eb415d86e3052a) (w 0x53c50c8401183a 0x357c6b28bd50c76 0x240ef81fd0c32 0x260444a8989112e)))) (q (q (q (w 0x1acc4bf832b130e 0x262c07880e51322 0x109c0b6814700f2 0xa560b8807b00fa) (w 0x2eb439a87331835 0x3594191814f0676 0xcdc153821d1abe 0x1ec035829506de)) (q (w 0x6740b8816d00f2 0x34144c886b50d76 0x1e343c888f1125e 0x233c4c583950726) (w 0xa4c359814b12fe 0x263c62089948527 0xc763dd87b7052b 0x23c419183211ac9))) (q (q (w 0x32c2409c0ed067e 0xe7c41287cb0d36 0x1a6e4c3898111e2 0x33e464a8c810bd1) (w 0x1a6c0768b57034e 0x260435e86b50d76 0x1a6e3c8878d130e 0x1d2c19c835712c9)) (q (w 0x24bc1188813167e 0x143a59fc9910ea6 0x215c20684cd1a12 0x2f16426882b1076) (w 0x32542d481270bc9 0x13402a804f178a 0x1ae415182a504e6 0x1e444c38981167e))))) (q (q (q (q (w 0x143c1188812967f 0x2cfc35f849d125e 0x265434d89910ea6 0x1e443dd87b7131e) (w 0xa4c18e83c90656 0xa4e0a588cf1316 0x24bc34dc3051305 0xe444bf88138732)) (q (w 0x225c4c582931296 0x2ccc62c414b8296 0x10a429c42938b82 0x2c9422284f701fa) (w 0x266c62c876900aa 0x131426c84d30aa2 0xa4e149860d0c16 0x18345ee82f51845))) (q (q (w 0x8c4310864a9667 0xfec20089a70ea6 0x13644cd8055088e 0xa4c3628b33098a) (w 0x32b2149c89b133e 0x34d414989ab0eb6 0x226449888f3134a 0x15f42c4899d132e)) (q (w 0xe041c4838b0b02 0xcac3bd814b0f26 0x1eac3748c22967f 0x1ccc1b78bbf0f5a) (w 0x1e466883370e62 0x23d45384bc582e2 0x18643e24bdd9102 0x11044e74c1b909a)))) (q (q (q (w 0x192c32283fb0d16 0x187c68389ee9883 0x328e25d84b70c26 0x310625b84b51881) (w 0x7aa656c791167d 0x1f14148c23f0522 0x1cb439484e90c6a 0x34b4284850f19e6)) (q (w 0x7f430c82909a0f 0x3c43e282918632 0x341e6968d0701ca 0x26ac43282931349) (w 0xa4e4ce8d2d19fe 0xc8c06c835512cd 0x23dc3ac823d0742 0x18640f281eb06f2))) (q (q (w 0x77c18c8ca703fa 0x5b43e2807b028e 0x343414980e502e2 0x24c444c8a7105de) (w 0x2674429881b109a 0x2bc13941e59a5a 0x143c09786350527 0x2bc6a64379809e)) (q (w 0x329c0f0875f1a13 0xde407280f10f8a 0x341c0f28087009e 0x2674696884d0fda) (w 0x1e1c3d441e59132 0x268c3b48d278dc2 0x26942d485a71356 0x31642af85a519ea))))))))) (q (q (q (q (q (q (q (q (w 0x5c40b6807d028e 0x139c28384011336 0x1ad435d81e50aae 0x23cc4988d3b134e) (w 0x32b41c083890716 0x7963bd814b167e 0x27b445d86c112f1 0xc8c1908916967f)) (q (w 0x8c466b833f195b 0x5c403d8b3f0ea6 0x1d4c66b88ee967f 0x2cfe6a48b3f120a) (w 0x78413987bf1a2d 0x34d639486589a2f 0x214c3e783571121 0x18dc0fc83f1066e))) (q (q (w 0x25a26a4cced0c7a 0x227c49988f50d82 0xc144a34d639362 0x359e1ab8d1507d2) (w 0x27241dc8c2319e9 0x25dc449897112da 0x359c477892d12fa 0x2bc1bb82709ad3)) (q (w 0x328436b804f025e 0x18dc2008d690eb6 0x11dc1e48ced0c2e 0x35a21bbcc8908f6) (w 0x11dc1e487f9167a 0x10ec58646d79912 0x2fbc4bc897712f6 0x2cf2586c75d19ee)))) (q (q (q (w 0x35a467bcb2502e6 0x272451b8ad29ad7 0x25dc44989711846 0x359c4be88ef125a) (w 0x35ac36b82bb1adb 0x11ec23b83c91942 0x359c58646d79912 0xebc34e4b0d8eb6)) (q (w 0x1efc18d84e901a2 0x11ec10a87ff100a 0x330c2238d68875f 0x7841e4832b075e) (w 0x10321d7cb0d04e6 0x32bc400850b107a 0x1b5432a469d842a 0x2114405842d048e))) (q (q (w 0x2a5439481070fde 0x1a740008cc30a16 0x186c397469d88f6 0x1f843df82470636) (w 0x13fc66182150ffe 0x78423d869d088e 0x2c341d7827104e6 0x4ac09780b1015e)) (q (w 0x1b5c0448087009e 0x2261958c8906ee 0x228a10ac6170c6d 0x222445c84431526) (w 0xdde020803b116a 0x34fc6b683b91a85 0x141410a8b3e875f 0x336c6b440898112))))) (q (q (q (q (w 0x32fc644875b08f7 0x32fc644847a8d3b 0xc1426c8bde88f7 0x1b5e4f989cf13de) (w 0x1f866918d2113ce 0xee45698c23146d 0x6da3ffc9f31392 0xf2423d81b79956)) (q (w 0x33cc34e8cbf1912 0x13a4319827288f7 0x4bc3e280af0636 0x11ec045804f109a) (w 0x32246768cf30d3a 0xaec538447b997e 0x35ac6b3896f1ada 0xf240db8cbf1912))) (q (q (w 0x6de5868cbf1912 0x2bc0f08d1b04e5 0x4ac09787eb1002 0x21c027882b08fa) (w 0x32fc23d81b70116 0x1e5c36b41b78656 0x24e438e86150882 0x12d425b84bb0972)) (q (w 0x273a23dcd490c6e 0x24e44f584411526 0x212a319c4b5096e 0x325c1d7469d8586) (w 0x9ac34e82e307ca 0x1cbc55781e903c6 0x18cc42687c50632 0x358c23d8b0d06ee)))) (q (q (q (w 0x3c4282850119c6 0x162404481b701ca 0xe241c585810afa 0x192a044c77b0f26) (w 0x27ac65187530462 0x187c32541b79272 0x24b44bd87530462 0x1d744368d1512f2)) (q (w 0x7a63c8808883c7 0x348c67f88651ad5 0x32fc644884d1a0e 0xdde28484e706f2) (w 0x34c465586550fc1 0x12dc25d80910126 0x1ca4273840106ee 0x142428783790e3e))) (q (q (w 0x1ad435e877b03d2 0x1c421bbc0890d76 0x24b43728685060a 0x359c4bd840112da) (w 0x1d6c3ae886d0a0e 0xc1467843798e3e 0x24b4449897102e2 0xdd46b38d4f11de)) (q (w 0xb0c13543af8d7a 0x33d4451447b8596 0x3422280c785148a 0x13c3e182730fd6) (w 0x16dc23d8501010a 0x1e645d085a50b66 0x10043978d6906e2 0xebc283862f0c6a)))))) (q (q (q (q (q (w 0x358c1e48d5109ce 0x39435a8379194e 0x1af43c880f10d76 0xddc3bd80890d66) (w 0x1ffc4f343778716 0x22a447d8d311272 0xde41bb8cab0966 0x1acc3bd86bd0f22)) (q (w 0x1cba1bbc38b0112 0x24b218dc31b09d2 0xf8a1bcc9791a5e 0xde41ab8d67192e) (w 0x2124280c697075f 0x139c1fd849d036e 0x142428783890e3e 0x1acc3bd8cbf03d2))) (q (q (w 0x6de1bb838b0112 0x78e38f8c1903c5 0x25c46a18c431259 0xeba0f4c8ef1126) (w 0xcac3fb8d170586 0x326444843af8792 0x49c1d788a70072 0x12642f4819f035e)) (q (w 0xebe69680f101ca 0xdd46b381e91a7d 0xe2428083af1092 0x7a63bd838b1a5a) (w 0x27b445d8d191411 0xde46a28d671a86 0xe2c3bd838903d2 0x1d4c1188c4083d3)))) (q (q (q (w 0x7a449c89eb1946 0x6dc3c8838903c6 0x224359838b06ee 0x26ba044c14b03ca) (w 0x22441841b78632 0x7961ab8c8c83c7 0x22bc4f08c9912e5 0x2260a5808903c6)) (q (w 0x5ce0b9817d0bc9 0xe2446481e51199 0x2242dd88db10fe 0x31241b640898296) (w 0x23b418283e507d2 0xe1c495888f12ae 0x52c0448d3d0712 0xdbc19b40898716))) (q (q (w 0xcac0ef821d0012 0x307437187148013 0x357c6b2814f175a 0x1f403c81470012) (w 0x394078817102da 0x34144c886b5033a 0x1e4c26284990d66 0x225c0d885810bd2)) (q (w 0xe5447888cf1312 0x78e4bf8393125e 0x13643888a151449 0x1b843c382ab054e) (w 0x5c45e286c51666 0x7964c488971abe 0x52c0f2821d1789 0x2244788989112e))))) (q (q (q (q (w 0x1e4c2be858901fe 0x24bc69d899112fe 0x224467898b11e2 0x13645ea8a1881ff) (w 0x1b8c158871503f2 0x53c5d68c1d0532 0x51c0048d5f1aca 0x5c40b6807d00f2)) (q (w 0x1e440ce80e501e2 0x3fc35a86bb0d66 0x78c4c78d3b1322 0x262c4c488970296) (w 0x24bc1ca88f1119e 0x26044897f0726 0x34ec4c88ced1451 0x142428380e501e2))) (q (q (w 0x1e3c3bb87790f1a 0xe4c49780090e4a 0x261c4c0889512fe 0x2604488cf1316) (w 0x259207fc6171461 0x262444b819d9932 0x26044814b0012 0x31ea0a5c3030fc5)) (q (w 0x225c40941e3898a 0x244a5839112fe 0x3492004c0891316 0x24c43a986cb0462) (w 0xe244d3899b1352 0x125426640898702 0x6c42c085e90a0e 0x7a630f8a3e83cb)))) (q (q (q (w 0x1842181c4331735 0x277450384d90a82 0x19e40444377941a 0x22600486730cfa) (w 0xe2c48286c106f1 0xde614f89ed1176 0x8c451f874b067d 0x19a41bc83af8ea6)) (q (w 0x14061c4894286f3 0xde428083891a8d 0x22600480890cf2 0x1d7c4b1830312b5) (w 0x95c45243038eb6 0x14e403d80d91292 0x5b43b683410866 0x138c4ad85a502e2))) (q (q (w 0x12642838b530bc6 0x354c1ba8849093a 0xc143658bff12c6 0x253c2c083891256) (w 0x30d41c588ed12aa 0x257c30f83030ef6 0xe1c4a98961070e 0xdd61c3895e8607)) (q (w 0x24ac4a98a9312b9 0xc0c1ba8389070e 0x19f433c86691a7a 0x2404482c70ce6) (w 0x13ec191874e8113 0x8846298bab07ea 0x192436486c3046a 0x26345a983fb0c86))))))) (q (q (q (q (q (q (w 0x26243b38b9b0866 0x202163c7530c3e 0x5c41a0825b0136 0x8845a9898d19ae) (w 0x104c32283fb0832 0x1acc478897f0c86 0x2654613839d0726 0x28fc4978753058e)) (q (w 0x1b0c62942c78c3e 0x1eec0ce43038d92 0x16044c7839312fe 0x225c51f892f058e) (w 0x67630f89851312 0x7e41fd8c0d125d 0x160461583990a1e 0x2a4c1cc892e858f))) (q (q (w 0xb1c4c7839112fe 0x264c0ce894b01e6 0x262c4678991130a 0x19e433e86730112) (w 0x1792004c0090cd2 0x16b45bc8525024a 0x2262c084e50ec6 0x8c40cec23510c1)) (q (w 0xcec19b83230642 0x18dc3948506858f 0xde61188c0c86eb 0x28c2280c2dd04b5) (w 0xc141f445bb8d7a 0x2b4c3708c088c67 0x29c2360c2df060a 0x1b5e2878c9507fa)))) (q (q (q (w 0x1d8c2918c870f2d 0x1d8c2d687968f0b 0x8745338a7a8fc3 0x252c4978337045e) (w 0x1eaa3f1c3910726 0x1cd454b46ed8dda 0x1d4420a86490fff 0xc1c26b8bce9003)) (q (w 0x40c08087c689af 0xc9419383f28f8f 0x1dc40888a689017 0xc7c1ad83509027) (w 0x3fe35b80fe907b 0xd341a782591611 0x4ba432c35f161e 0x182a074c04d01d2))) (q (q (w 0x18ea436c58f0b82 0x20e4426487f8412 0x21fa457c42d1153 0x2c1a43fc209183e) (w 0x17ec2cf48bb861a 0x1f8e1c087e2935f 0xe4450ac3811295 0x29163bd89649453)) (q (w 0x146254ac41f07e5 0x1542234a978a96 0x2c2629e8518960f 0x145a586c22b16fd) (w 0x187c3314b338e9a 0xc8c1908a94967f 0x123254ac33d1706 0x29ea5e2c21f0466))))) (q (q (q (q (w 0x21fa5e7c2290432 0xc241f4487f81e6 0xf3a604c1cb17ff 0x1f3c41f4c198362) (w 0x308e2158654983f 0x4ba620c0350845 0x8246414c4384d2 0x31ee20b85189893)) (q (w 0x502641c77f0f2d 0x1d3a643c519005e 0x1dfc5384c8d8c4a 0x32862728522992f) (w 0x190a64bc77d192d 0x64c6084c419882 0x14c429a8b990e9a 0x32be2d285e69947))) (q (q (w 0x199a66dcb6d07c1 0x1d9c37287b51606 0x1dbc12b83549607 0x8cc53d4ce3864a) (w 0x1c8c3c94cf1843e 0x33fe065810499eb 0x41a678ccf1125d 0x3416097812d01ca)) (q (w 0xa72683c23d0cb5 0x342615c82af0d4e 0x2de268ac22500f6 0x29ea68bc4e501e6) (w 0x145428b841709ea 0xfec28d4d198aea 0x3486104863c9a37 0x18da43fc40110fd)))) (q (q (q (w 0x2c3c66d4d2599ea 0x1eba66dc1cb0376 0x169c5384d2f85ba 0x65c1ef4d3f8b5e) (w 0x1cfc28c4d438742 0x39407887c29a8f 0x1ad40fe8a269a93 0x354e2c085e49a9f)) (q (w 0xc8c53d4d5f8362 0x15d468d4d638642 0x359621585289a37 0x16f63e588670b79) (w 0xc3c58086ff1785 0x2f0e0768b5e8dff 0x292181c9890605 0x1c543d784df0b92))) (q (q (w 0x5460a885729acf 0x179a69acd350a45 0x1eaa054c0ad0152 0x1b943b387a90326) (w 0x2bbe3a88aee9ad3 0x35ae2e287b50f51 0x2eba409c4331025 0x35a457f4baf8cfe)) (q (w 0x2c344a54aff97be 0x28fc4974d6d8732 0x108a6b7c3931452 0xae401987510956) (w 0x1b2c11386470c8a 0x35b44974d718c3e 0x35bc4bf830b1ae2 0x19f44c889110c3e)))))) (q (q (q (q (q (w 0x19a44c28c4d0cee 0xd042808ba8989b 0x136438b4d718c3e 0x335c4b24d738f76) (w 0x24bc1cc894b0ea6 0x2942628abe9aeb 0x65c0dd81cb0bd2 0x262c5f289830b02)) (q (w 0x28fc4c78aef1296 0x35d41828a930d96 0xf244c488970c3e 0x2b341ae88a09527) (w 0x3034158845b050e 0xc2c36582270e26 0x1c6422d8a88957f 0x1bc414e87b703ea))) (q (q (w 0x303415886ab05b2 0x24bc3658227157e 0x19cc488830b1ada 0x31343348a931326) (w 0x1db42198a2a88b7 0x314c5f380a50306 0x134426c84dd07ca 0x1b7c4c488970e02)) (q (w 0x1c062d286e50dce 0x13dc297853d1315 0x2f9c2c0876d0866 0x29046138c53131e) (w 0x1c641f286b30d9a 0x16944ca8989112e 0x1d3439b8a229457 0x60c5f285391296)))) (q (q (q (w 0xf7405c80a50376 0x295a511c989112e 0x252c4c1898b0a7a 0x10cc51183df06c6) (w 0x1bd45f38a3b0eda 0xe843808a2b0f76 0x1dd43cb87990b4a 0x1b7c37386e5132a)) (q (w 0xc2c1e488970da6 0x1cd43138d188e03 0x2592511cba90a7a 0x2b641d083df06ba) (w 0x93c15482849457 0x6ec0e580a5173e 0x2b641d08a2b07ba 0x161c4788a23131a))) (q (q (w 0xc7461387751316 0x1c4c3db86b3132a 0x263c4c488970e2e 0x179a154c30b1ae6) (w 0x1dd42d68a2b032e 0x2eac56987aa9447 0x252a515c7670f6e 0x60c4c58abb1306)) (q (w 0x14bc29c853d08c2 0x93c62980a50b9a 0x2ea433087490c4a 0x288c4c6876d0866) (w 0x134426e8a2b132a 0x35cc4c782a9098a 0xf244c488970e02 0x2f3c19b42a98616))))) (q (q (q (q (w 0x2b4c14a446198a2 0xf841f48c09039e 0xd8c230898b063a 0xe641ce894b11e2) (w 0xc2c154892f0d7a 0x19ac33c89931222 0x262444b845b1322 0xcda14acc4d0cd2)) (q (w 0x24bc51482a98446 0xd644b2431d8726 0x25fc514831d08b7 0x187c6b7431d852a) (w 0x19cc33c89931322 0xa544bf831d1222 0x6ec05242958cd2 0x11861808b2c863b))) (q (q (w 0x2614128867d1221 0x17363348ba90cbe 0x244421982510cc1 0x264433b8679130a) (w 0x265437285cd0c3e 0x1d6c4c9898d12ca 0xa543ac875d0ebe 0x189432f42958cd2)) (q (w 0xd8c14245cd8dbe 0x18945d447018616 0x72c18e48978dbe 0x7a633f81e8863b) (w 0x195a511c2010f89 0x502515c2c3057e 0x50a544c1450306 0x1eaa549c361021a)))) (q (q (q (w 0x102a377c6ef0772 0x219255fc7bf106e 0x5742f448658ede 0x1d9c3774b9f82b2) (w 0x1dc429f8a688ddf 0x4341a94a698222 0xc2417b8b0f014a 0x185c60d435386d2)) (q (w 0x15ec2d485e49757 0x142c39486368af7 0xc5c0718330979f 0x1d5419f43178412) (w 0x1edc1db83e09813 0x2bb42748d509837 0x1aec35a86350a16 0x2bb60fe820b040a))) (q (q (w 0x30ea5bbcb770f25 0xca46664c4d8d8a 0x6c00c80110922 0x34661b2833a8653) (w 0x88454e4d6f8646 0x1da468e4a9d8ea6 0x1c8c3cb4d1d8f12 0x10ac3b185ad0caa)) (q (w 0xd2e555834a9ae7 0x10d247ec8fd1889 0xfd4331445388a6 0x2aae30f822d0436) (w 0xa225aac32716a9 0x8ea622c285017a 0x21fa6bac00d002e 0xc941fa487f8cf6)))))))) (q (q (q (q (q (q (q (w 0x35e601784269aef 0xd426bdc00f04b9 0x1eb26bec32504ae 0x4726bfc5c10f12) (w 0x19c1464d818312 0xfbc1f5850c9b07 0x294089834e9b0b 0x362619188f69b0f)) (q (w 0x361e1938b0f1b0d 0x1eaa6c5c5b10f35 0x5326c6c3b90dd2 0x11c145414d8aba) (w 0xc741ef455d8086 0x2a7e1908a9e9b1f 0x364610c822910e1 0x1c626c9c5830bc9))) (q (q (w 0x8b41464d958952 0xe9436c87989b2f 0x19c5874d998ec2 0x15762ae834d0516) (w 0x24aa6c0c0d91b01 0xa2a6cdc3870712 0x17a26cec285005a 0xd426cfc1a70b0e)) (q (w 0x10926d0c045008e 0x368e28c8517094e 0x36962cd85930021 0x369e10c822907ed) (w 0xfa41f083b90639 0x36ae3ba87969b53 0x14e26d6caf50a71 0x63c1a64daf8326)))) (q (q (q (w 0x1c942914db186a2 0x289a6d9c5ad15b2 0x2dba6dac3ff080a 0x179a5b7c66d0c2a) (w 0x45c29c4db78996 0x13d428d4db989f2 0x121424684251b77 0x319e3368c669b7b)) (q (w 0x92e313824b0cbd 0xa325a4c0ed1691 0xa2202dc30900b6 0x292622cc4500da) (w 0x2a8a608cb0f1822 0x10d26dfc09b00da 0xb414244358092 0x2a8c12682f71b7e))) (q (q (w 0x37063a58c109b7f 0x157259fc683167d 0x1d2c39e82510d12 0x2c6e3478b1a8abb) (w 0x22be2d685a9115d 0x944344855d151d 0x14e422885328abb 0xc2417b8dc088a3)) (q (w 0x944219855d0cc6 0x36022aec6890ede 0xc246c14a8f8ee2 0x9443b78b3e9b83) (w 0x1cf439886449b87 0x64c2b485d48e7b 0x185433686389b8b 0x6c00c88709b8f))))) (q (q (q (q (w 0x84431d4dc993ea 0x165400d4dcb880a 0x29940ed4dcd8b1e 0x299620a851883b7) (w 0x1ba6e7c0bf00d5 0x2a240904dd18176 0x3756114833c9ba7 0x31b630a866d18d9)) (q (w 0x37220fac1f504b9 0x30ea6e4c9f50022 0x12421b4c3b843e 0x10e60248438886f) (w 0x114a455c0491155 0x262462944538092 0x225e342889698a7 0x2d526dcc7711b71))) (q (q (w 0x13e45b14b558ee2 0x104e364841296c7 0x32c2648c61f1921 0xc8c19f4cb18efe) (w 0xb1e3a982c69baf 0x2d3a5acc61f16b1 0x1da46b54b4f8ee2 0x36363db8d8c9ad7)) (q (w 0x30ea5bac66d16e9 0x1a046b84c3b8d8e 0x2fc63b38bf09ae3 0x35b2230c6cd08c1) (w 0xd746df4d6d8712 0x2aae3418aaa9b7f 0x76a57ec54515f9 0x2c6c59141db8176)))) (q (q (q (w 0x2a9e6d08aa69637 0x34e247dc8fb17b9 0x1d4454a4b2393e6 0x2f760078d14952b) (w 0x2afa37fc70d0dfd 0x4c6c34abf87d6 0x34e63aa85169a2b 0x1572457c4b9115d)) (q (w 0x12e4631455d86ba 0x361e3b1879698c7 0x1f1a602c4b91809 0x12e469f47c7807a) (w 0x36ce3b18db29a7f 0x36d2634c4b918d1 0x1ed46b34db587d6 0x1b0626186c09acf))) (q (q (w 0x332a36bcd850dad 0x12e43ee4ccb87d6 0x12fc26186608fbb 0x11c02486609b0b) (w 0x1e1c3c48c529bb3 0x2bf63b88afc9bb7 0x2e52457c3ed115d 0x32a43ee4ddd80a2)) (q (w 0x1cc43a08d188fbb 0x10542a587fe9953 0x1d443ff86429bbf 0x145c6d28da28fff) (w 0x37861af834e9b4b 0x189c55986ef04b5 0x1d9c330865d0e86 0x81c0fd87c49bc7)))))) (q (q (q (q (q (w 0x7dc16b83c49bcb 0x4b26f3cdb1069a 0x19bc2dd4de980aa 0x1f7c3f781068cdf) (w 0x37b606581069bd7 0xf8c16980bd1791 0x4b2169c04307d2 0x15459e8bc98196)) (q (w 0x105c10a896d1aa2 0x25cc604866507f6 0x1e4c2ba85810b0a 0x290c4bb819719da) (w 0xf244b78969143a 0x24b41178305003e 0x309a50ec679119a 0xf744be81710aea))) (q (q (w 0x31e42ab8a1d0f6e 0xb5c1b2890f12f2 0x1acc36586cd0d8a 0xabc684833716fe) (w 0xc14117807b0572 0xe241c3892d1292 0x28760078965148a 0x1de0e5807702e1)) (q (w 0x36343d787690ba5 0x37c61e48a209bdf 0x31e2527c6b3149d 0x19126f9c59b0b26) (w 0xe244b24df58d86 0x19142538d0e9bef 0x166463c4d0f8c96 0xa6415a4df98b22)))) (q (q (q (w 0x1164583896c9bf7 0x1166262866907f6 0x146422f853709c1 0x13c4388871508b2) (w 0x2b643cc89750da6 0x23344878c270d66 0x1d541f4836506c6 0x2fbc4bb897d0eea)) (q (w 0xc404044598742 0xf440c5833702d2 0x11645808305061e 0x25242ba889312e2) (w 0x2062cd85971802 0x290c22ccdf71259 0xc3c56940818102 0x24b222fc3e907c6))) (q (q (w 0x37f61828b078712 0x28942d287670f51 0x52c26284dd0bc6 0x1acc49687110e2a) (w 0xf9456987930712 0x1b844b28a451bfa 0x224c4b880810f0e 0x37cc60089490aea)) (q (w 0x37ba040c59712ee 0x289637187870772 0xe243598dfb1259 0x28944be8def984e) (w 0xc740b38b0112ca 0x224c4b880810376 0x165c6f985930aea 0x289650e89168103))))) (q (q (q (q (w 0xf7419d8c510642 0x20460089490eaa 0x245c01881689bfb 0xcec628832102aa) (w 0x25b26ffc755066e 0x47c137889700aa 0x245c4bc8a7d0cf2 0x97c0fc83330462)) (q (w 0xb84158823d03da 0x309c49686b30532 0x243c0b28389143a 0xd8c1ea8def119a) (w 0x15d44b28dff06ca 0x25f42c98c011292 0x2846fe80810f6e 0x47e6f986e305f6))) (q (q (w 0x315a199c09510e5 0x25d456c87e10752 0x25bc448864f0eda 0x9cc51587f69bdf) (w 0x14f44b68055080a 0x2a0c30a83fb0a32 0x29c6f7897b0ee6 0x1d3c0b4814f014a)) (q (w 0x22444b486ad054e 0x1a54449897112de 0x2fbc652892d03f2 0x13d4064867912fa) (w 0x6bc2758a70880b 0x16b41d485e50a4a 0x3f408a897515b2 0x1e40b280a514fa)))) (q (q (q (w 0x25c44b7889112d2 0x37cc34a85751126 0x4562cb8977194a 0x45415a86af0809) (w 0x8744bc89170d76 0x2874359892d0462 0x23344878c270712 0xcfc1b2836307b6)) (q (w 0x25dc3aa83c90676 0x47c6fe8bef0eea 0x2043db897d12ca 0x30044a485971be6) (w 0xc8c51240818aea 0x252404081158642 0x1af449640819802 0x305c4bc411f92f2))) (q (q (w 0x10161c486bd1ac6 0x1d4c19f874b1a1d 0x1dce027812c8d5f 0x41c5388a25835e) (w 0x122c14e80c90576 0x155c42687ed091e 0x2bb40728d50982f 0xea43cc847b0416)) (q (w 0x65407e8a2514e2 0x305c0ef8297014a 0x25e435d86790d6a 0x15844b28ca50d5e) (w 0xac40b2859d0aae 0x24b40a582b9165a 0x23343598089080a 0xf541ed890f184e))))))) (q (q (q (q (q (q (w 0xcdc5bf836507ba 0x25c44b7889112d2 0x25242ba83c91126 0x2044b987751802) (w 0x28743ca8bef12ee 0x1e6433c847a8297 0x1dd41c483a91092 0x25bc4b4896507b7)) (q (w 0x2fbc2ba8c2703f2 0xb343cb44058f2a 0x34ac4bc4aed8f36 0x1ae635a86b91a1f) (w 0x1dd457685a90809 0x309c35c879517de 0x10164a4857512ee 0x16740a384af02d1))) (q (q (w 0x29ba658c5571962 0x29be2f2879b035e 0x318c0d7804f1a09 0x21343f68a6f0b62) (w 0x25bc4488969080a 0x15d461386b90eea 0x2fbc65880891292 0x10164b989770f2a)) (q (w 0x29be35f86bb1a1d 0xcec1828753023d 0x1014466836507be 0x15d40408c2714de) (w 0x101660089490296 0x10043e288af16e1 0x2a0c30a80c90812 0x11ec10e884b122e)))) (q (q (q (w 0x25e435e8679125a 0x2e843cc833b0ea6 0x224420283a107aa 0x287465681f90eea) (w 0x1e545f78cb1109a 0x25cc61386b914de 0x52c2ba89770102 0x25bc4b48c011292)) (q (w 0x88c5ae811e87ab 0x2b43f68d04823f 0x16c42d68c63109a 0x179446682bb0b52) (w 0x65c0e3831d0bd2 0x29bc08f890f07aa 0x22444b48c270d72 0x15d4449897112de))) (q (q (w 0x52c4bb808112e6 0x30044a48a1d195a 0xf5603d82b88297 0x1c540c7845109c1) (w 0x169436980a50e22 0x2e843cc82d712ea 0x14dc59682b118e6 0x18cc52183350742)) (q (w 0x30044a4889312e2 0x52c2ba8c270d66 0x1e545f789770eea 0x259439b8731060a) (w 0x131416c8714880b 0xc740b385e9056a 0x11461828575032e 0x7e40d783db14e1))))) (q (q (q (q (w 0x1014262833f0bd2 0xe7c2d886d30e2a 0x23344148ba10f32 0x290c1b288530742) (w 0xc1422886331962 0x1af435d86b5125a 0x25c44b7889112d2 0x1acc0ab83c91126)) (q (w 0x15d46138a1d195a 0x2044b9879517de 0x25243ba89770296 0x8c422c414b9802) (w 0x28740a589790d5e 0x25242ba8c270d66 0x309a0a5c0811802 0x2dfc1148cad023e))) (q (q (w 0x25242ba814b121e 0x6ec580411f9802 0x52e3db8da908be 0x16721edc30508b1) (w 0x1ba43d785610946 0x10163db83e5063a 0x159c0b48079160d 0x24b2228c4a30b3a)) (q (w 0x30d41c486b30d82 0x2b4c4b28a4508a2 0x52c1ed840507a6 0x25dc08f897d0f6e) (w 0x2044b9889312e2 0x302c3628b06823f 0x25c43708ad312ca 0x73c1f28df91126)))) (q (q (q (w 0x1aba202c11f0f76 0x24b420089790462 0x259402a8389088e 0x19a426284d912da) (w 0x1e6436985fd0e2a 0x1dd461386b3143a 0x243c202897d17de 0xd941b183a1119a)) (q (w 0x25242ba83e907ca 0x1eec04089731802 0x2061ed811f039e 0x252208fc221067d) (w 0x160428743db8732 0x11461c38948880b 0x1abe33b8401179d 0x1694360c3a11741))) (q (q (w 0x2d7635e8c34960f 0x31e25b8c2311811 0x54c39a87330d62 0x29448b833b05be) (w 0xa9c10e82ad195a 0xcdc03e807b0316 0x224c4b8817102da 0x302e040816c979f)) (q (w 0x36f422b845d0e25 0x31e428d85170dc6 0x53c0a980dd014a 0x8c410e82ad122e) (w 0x224c4b887551812 0x2403c807d195a 0x1164040830502e2 0x243c1b28a1d1816)))))) (q (q (q (q (w 0x14dc5e740dd86c6 0x25c406e814b07be 0x116418280811126 0x289206ec96508a2) (w 0x10dc29c4459820e 0x1c5c25287108a6f 0x2f3e0598c3c894b 0x17a435c8a6f18c6)) (q (w 0x25cc2c08c351aa6 0xcec48787550cf2 0x22444b481f90446 0x355c4bc8337195a) (w 0xe2450e892d195a 0x25243c082bb032e 0x25940a5897d070e 0x25c418e81cf12ee))) (q (q (w 0x19920a5c0dd1126 0x1d1c6c64c0b883e 0x32c614b82ae987b 0x31e208ac115067d) (w 0x22414c8297182e 0x1ad41588b2d194a 0x30d450e86b30d76 0x25cc4bc897d17de)) (q (w 0x1ccc3aa87531b1a 0x37dc49681150e62 0x25a41b1890f148a 0x2c0418e896f1122) (w 0x23344b888930376 0x25940e78977038e 0x259422880dd0296 0x16046dd8972822b)))) (q (q (w 0x114631e879307f6 0x31a430a88af0ca9 0x1b9c4be8bef12f6 0x131438a86d30dd2) (w 0x1ae453785e50bd2 0x19e422886b30f22 0x8744878979122e 0x25241b183350462)) (q (w 0x22444b48a1d070e 0x7e44b282bb12ee 0x52c1ee8115148a 0x25c418e81bb1602) (w 0x3740cb81cf1126 0x2060408df7125a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,8117522247922920652841),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(43,9740205152083120300036),(45,70124818809616195195641989),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(59,990898031430869125),(64,12953501853),(68,572010484829167641),(74,14942214005766452543494),(84,53332622319625),(116,184665178854596613),(127,481942341511651369),(130,1252017190694215698),(131,1252047977422446610),(141,819742003801809042),(142,963857191877664914),(143,1099004215307944099),(144,963870386419851410),(166,10404391531424638001170),(168,75566055071195379098968221),(173,382851050518061076),(185,53332488216599),(187,572024230804463647),(206,69217681669002059599462444),(213,436900846606229533),(214,292756517445337105),(219,4501537034272000925731),(237,76775054551653624084242558),(240,468400752277348360),(241,63170211452542002473017369),(242,831925025987217026776547139600),(244,127008962420909),(249,75566940622992358264578211),(250,1035923583283822759),(257,3837138964855463813125),(266,486447590608248900),(290,1324083581899038754),(291,1324114368627269666),(293,9076870068535265927331),(301,819750800968704162),(302,1035923583082487970),(303,1035927981128999074),(304,1035927981531652258),(306,1324083581831913481),(327,1765467132109578274),(328,454896001111892003),(329,3837107434709732958216),(330,860218),(340,101167217877161),(355,125906430894124),(361,77378853383190529407377545),(374,193133457167108237248782532614),(385,130307497607226),(394,14647012061241271173124),(395,454892702174224403),(397,4501537032622934810643),(398,7600927848764735201414),(404,5071211541165355067698921073983668),(409,13540261456164526620678),(411,12349513892),(416,1040457422434017446),(421,855785096552431766),(425,4989982852131919602931171549454470),(442,3984965149814021595204),(443,633902075020948267349203140680),(444,1044961020786155693),(469,572022027821768727),(471,127558718234797),(472,311984466277949301900057903110),(480,139650863194294),(481,1004372544080232510),(490,8707655931444088512645),(493,12215287853),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(513,414377899861377029),(514,53332018757652),(517,11953868503918762827780),(518,11953940561512800755716),(519,11953940565911115702276),(521,1099004218328064201),(528,1026937276964864197),(529,954875284611965060),(530,1026932878649892996),(531,1026937276964839556),(534,179226167279687),(535,179227241021511),(536,179227241136199),(538,14362935495),(539,15436677319),(540,15436792007),(553,119311374540937),(556,688323981466821732358517047313),(557,101716973658170),(559,77380661222661497512263814),(560,923333042709495965),(573,499956736397221924),(574,14942340130748496445506),(576,923326993851793540),(581,986377388634980484),(582,1058434982672908420),(584,128657491853447),(589,46734747738132),(593,1153052361323290800),(594,1153052362061488304),(600,71334740861516989100040349),(614,1513254010118275088),(615,77379554481080115515695264),(619,1153052360249286801),(624,1008921229187940496),(631,15052948535398095282194),(640,1076460377775333538),(650,120960776315076),(654,382835107532316680),(664,999917878962077846),(667,74357424408490929508909206),(686,571993285513613861330126971014),(689,9076793500193768792262),(701,572010485097168925),(710,2150173130585465956269840052797468),(719,123160135106716),(720,995415378645057565),(721,77682560577619534917451926),(733,468429893160771625),(734,2555846082063747991168796903096350),(742,1108014716520554662),(745,1008928926708973726),(746,1144037465621479582),(747,1144037465621446814),(748,1144036915530088606),(766,8781713156156256133296),(789,1053968771944571042),(793,1153027619828375712),(803,8707903660212067082409),(806,1062977070777794724),(816,1071984270166769830),(818,120960574849203),(823,463926293533401129),(844,499958389490360388),(845,58337054090504974547550261),(846,33551602663466231138893873),(855,486444290798067732),(864,105011884245086),(875,144295842330118957532808900163662967341062),(877,1648378493627318318),(878,1648386740300103726),(886,77380661420849021597499567),(887,9445881521098727104687),(888,1144045712696983726),(895,77077618196594137348055174),(896,8560158544446459527332),(915,69825297104947),(917,486445941139071012),(926,1112518865903722660),(953,184665178586136593),(962,4990047236500343923828957760905298),(974,69826371108926),(975,468414498119122961),(983,1153061708313116862),(984,62870636635070971071570060),(991,14351864145614343290884),(992,14352044320389790793794),(993,14499438098204019703812),(994,14647012050793696116740),(995,1764762774112797123438590556241924),(996,14794586003383372529668),(997,14794766178158820032578),(998,14610172612439680614406),(999,15089733908562725355524),(1000,15089787958356128956422),(1001,3350793),(1003,3219725),(1004,14351918195407746891782),(1005,14462598659850004201478),(1006,11602029752402043787644045980056605914803732529156),(1007,14794640053176776130566),(1008,572024230268117079),(1009,16376070209),(1011,3219733),(1014,3252503),(1016,3350807),(1017,3219739),(1019,9500630461558791286820297871013089466057563881476),(1020,1947304459941199242945950717706246),(1021,3318049),(1022,3350817),(1023,8707908163813036957892),(1024,8560320693277451428004),(1025,3350821),(1026,3187007),(1027,8449473576404507721880),(1028,1787985130246430754),(1029,887309743919513732),(1031,3350823),(1032,990887036516016261),(1033,69823436044575708728975513),(1037,3350833),(1038,3219773),(1040,3219781),(1044,3350845),(1045,14499618272979467206722),(1047,193137991266184144307630505990),(1048,116561118134331),(1049,3350847),(1050,89070240825351),(1052,3252551),(1053,3252549),(1054,9076622342513851834518),(1057,3318097),(1058,3285319),(1060,269902968788186869195566759980),(1061,33551602663466231138893870),(1062,14610298737421724516418),(1063,3837251568591855493145),(1064,89070240825423),(1065,15053020595190753755202),(1069,113810326306948),(1071,900808995714924616),(1072,774708206148550700),(1073,73753182891143744343089316),(1074,571990564950823309456392192134),(1076,756693807639068712),(1077,8301940157860208124054),(1078,77380661308244186231382176),(1080,1144003375592931454),(1083,1026909785281298532),(1084,729668911339962396),(1085,1035916984536039526),(1087,3726625148993387438105),(1089,963859390498111574),(1099,129208120172745),(1102,954852191243370580),(1104,126456052408487),(1106,810737003167514676),(1108,12064648055249806393410),(1109,128107467563177),(1111,38387305919409498479984711),(1117,927838841360072838),(1130,729666712316706840),(1147,864780198695960640),(1149,386269332112014665571836854288),(1150,1053962173263609884),(1163,100066430959748),(1178,604181237950603199147639095428),(1192,1053962173800874068),(1205,138003206545604),(1217,53199119357142800555049013),(1228,8707894651364685938852),(1239,1157546614833447068),(1241,4501537037571811065906),(1242,1099008615502201037),(1244,8449599696438547857609),(1246,7416383839136856023180),(1248,75566940582470409327886514),(1250,67103352950441143751065734),(1252,1013416031782543520),(1254,124809335472341),(1290,12080128052),(1291,454914145604223049),(1292,8412670170689895546938),(1293,8523224525002375504008),(1295,8301962670360853979270),(1296,121501739647029),(1297,982954919004746136508650536964),(1298,436871705521209361),(1299,2150158270771006118228631549427716),(1300,1474625),(1301,4353900032388126613551),(1302,1053968771944571045),(1303,1026915284316102803),(1304,3984965149814423920681),(1305,486445391383207977),(1306,9445602264933125718185),(1307,9445746397716004733073),(1308,13422362689),(1309,8707917141872414662796),(1310,9003056068993060544676),(1311,1044961022799421613),(1312,8301962680807086891142),(1313,1153027620231028896),(1314,1491067),(1315,60755016468759768793817233),(1316,109962706092085),(1317,53332622442525),(1318,13422362677),(1319,15906611322),(1320,47834460299284),(1321,126457260343401),(1322,1098999269854716051),(1323,9076798002144061595846),(1324,109964048269357),(1325,1053966022694354972),(1326,75566055071195379099230367),(1327,9076798002144061595798),(1328,1004372544080232558),(1329,572010485164728352),(1330,9003042551046480740553),(1331,134152768102547),(1332,968391031162069145),(1333,9003024536647971258525),(1334,1098997070630109253),(1336,2150158270771006118235229424582662),(1337,9445804950007913652393),(1338,8449514108801221181593),(1339,833265447134036008),(1340,1049449226176331828),(1341,89070240825402),(1342,959364587500781715),(1343,954858789118541908),(1344,9003033546046450606276),(1345,56631627382820),(1346,7379458828537267028020),(1347,8412530542063915925548),(1348,972878685253345416),(1349,97318120980524),(1350,7121258459103539544200),(1351,1112489723677573271),(1352,9408839395470833500310),(1353,65288746528717261757423752),(1354,69218973125745250625945734),(1355,9002970490153102508185),(1356,574473094970082794893887996036),(1357,1098999270056067285),(1358,125906430894243),(1359,1098979476296245411),(1360,7600927850414539522182),(1361,8560158545546373832840),(1362,7121271975400382447766),(1363,609128765797343324377130909840),(1364,927846538478362758),(1365,74357461333478982599090322),(1366,869295345141883030),(1367,255045572327589054522597621764),(1368,574469467638996418572978274436),(1369,9445881521099196866743),(1370,9076626847213192241302),(1371,8560320698775009566884),(1372,8486529200179114410020),(1373,8560158544446727987336),(1374,1098997070629994643),(1375,207996898847158477818741964804),(1376,8523368657784919367830),(1377,9408668240540568117398),(1378,8560118012050081652872),(1379,1098977826827509923),(1380,9003074085041173471428),(1381,70126146975189502417723528),(1382,1031425481348817032),(1383,8560118008751278309512),(1384,4989982851225225242723798423306374),(1385,9408767325230800699526),(1386,11543257141),(1387,138003475005653),(1388,572024229395619902),(1389,77380661308241986201305238),(1390,9445881521098324631742),(1391,105564659515445),(1392,9408708773487305965718),(1393,9003042533452146950313),(1394,123156845822017),(1395,117659959255191),(1396,9003074085041038721187),(1397,8523395679382683590806),(1398,572024230804963375),(1399,8707908163813708046537),(1400,9076798002144061079635),(1401,51682885672982),(1402,139653010940059),(1403,1026943871617933408),(1404,212945635287622766310694371332),(1405,59380540940324),(1406,8523364151435908800665),(1407,5192928283521250221999108084056198),(1408,927847637989965958),(1409,9408879932814141145254),(1410,1099007517265797316),(1411,122608365330550),(1412,9002979499002228711620),(1413,1108014716520554694),(1414,125907034874025),(1415,7600927858112060326022),(1416,8560320698775009304709),(1417,1040457422299799716),(1418,73752924596188818204934349),(1419,122604070289470),(1420,1004400035360940166),(1421,604184865318429923084078465157),(1422,9445602264932320223377),(1423,74356870835014338048475289),(1424,7933005281335362977945),(1425,628911625031406149845175746576),(1426,328785314464317460),(1427,14631002263),(1428,15704875175),(1429,9261256435132012273865),(1431,6161744002556537618502),(1432,455615133428830169469295992983),(1433,1098999269854716083),(1434,73753182900152593737392292),(1435,8117549265122504188050),(1436,17047535735),(1437,990898031430934668),(1438,328785314934104084),(1439,9076838541686392299686),(1440,3578997135614385790996),(1441,74356870862036485904154777),(1442,454914145604149268),(1443,3837377677627759034388),(1444,3726679198787327729689),(1445,436884899660742676),(1446,752158315597078564),(1447,7969961829224420925593),(1448,486445941273698372),(1449,50583374045252),(1450,968375087236694163),(1451,3579051196402905620505),(1452,1099008066954502308),(1453,1099004215307944109),(1454,549494686386659373),(1455,50583374045204),(1456,74357461157846844609806505),(1457,968371786755547283),(1458,7969961814929762885768),(1459,122610177499282),(1460,77380513734289947086135456),(1461,4353927054535982620742),(1462,7600927850414807957638),(1463,4353895527688249614374),(1464,1031441424804364461),(1465,414377898519330836),(1466,486445391383535689),(1467,59379802611732),(1468,53332018872340),(1469,633895425966095133300089233584),(1470,9261121310098747441318),(1471,106115020169380),(1472,1098997070629994675),(1473,7969952814327645249700),(1474,9039760381214232821926),(1475,17046683713),(1476,17047224446),(1477,139650862661685),(1478,17046683701),(1479,17047126142),(1480,1144008871808704613),(1481,73752740128746430969446552),(1482,3837359656632313847816),(1483,1013427027637207197),(1484,5152341173534668555024111376777366),(1485,1148545463832297670),(1486,70125113957525223174881433),(1487,53331682893845),(1488,69826907979838),(1489,531478088451285062),(1490,70125113957525223174881425),(1491,905324691513983121),(1492,8781695141208057897161),(1493,2048768509300306193827614299308036),(1494,95668115996730),(1495,140203236565190),(1496,1058469072567173324),(1497,7969898764534040232089),(1498,531472590490353686),(1499,67626139820100),(1500,604184865318429938479321612420),(1501,11274723368),(1502,65289927187904618030112904),(1503,9408767324130752200838),(1504,414379000178581533),(1505,414379000178384921),(1506,8671001134076987064454),(1507,8560284664479895593158),(1508,144128933380644872),(1509,1076465322825826422),(1510,8302030234802571378864),(1511,468418894219214865),(1512,74355948497810652570968233),(1513,6789226065828122878088),(1514,3837377677628765667349),(1515,454892702778335252),(1516,8560262142083443769353),(1517,9445602257235738886297),(1518,6494037635400023122053),(1519,9445881510651823202480),(1520,1013416031379914912),(1521,10469416988),(1522,1278005),(1523,1144037465016492090),(1524,14362787959),(1525,8191327264457341984921),(1526,11543158828),(1527,17047142519),(1528,9445881511203122495678),(1529,855784546460819582),(1530,972878685320454167),(1531,8523395679932774949014),(1532,1105973),(1533,1044961020786090153),(1534,1582186419313723367543556622385158),(1535,9445602261633785397393),(1536,1490997),(1537,31435797966661147397750805),(1538,2576128491667288936085706539925510),(1539,633883637500336694137533497496),(1540,117110136520868),(1541,1031445275242553477),(1542,1044961020786090148),(1543,414377898519330841),(1544,4361228154418754740303500282036358),(1545,9445602264933259804825),(1546,9076770979996205891679),(1548,436884902143983641),(1549,1148524020201087152),(1550,927838841628508294),(1551,11990680904179520684036),(1552,990887036516016273),(1553,35667370430758769427931209),(1554,74356870862036485904154771),(1555,8523710556),(1556,8449410519962276364451),(1557,436895896656183316),(1558,15033172021),(1559,3984965149813551734820),(1560,3984951630217771032612),(1561,3837377677628564643910),(1562,67077457846357),(1563,8818075149170713051174),(1564,3837377677628094857224),(1565,1058471818326024355),(1566,1148553157863170223),(1567,1695797),(1568,4949492321115697447297210518143141),(1569,1807965587151371051028),(1570,574464631308560197744541761668),(1571,1112518865702125732),(1572,486445391383273513),(1573,77077323026176458893041824),(1574,1058442681066487971),(1575,9408708773487305949344),(1576,117110337872019),(1577,128657491853370),(1578,1098979476296278179),(1579,274854729019061305799199555590),(1580,1053962173263904832),(1581,1053962173263806516),(1582,50583239294995),(1583,3837107435809445978117),(1584,436871705521192977),(1585,2576128492272046993798200480104454),(1586,3726625148992582090772),(1587,4353895527687310065702),(1589,123314344747336099095494722),(1590,463926292661215268),(1591,887266307975430180),(1592,1098979476430561444),(1593,572010484828979259),(1594,1035932928931324066),(1595,436895898602283033),(1596,128657491853494),(1597,9002984002601856082053),(1598,83014805782536),(1599,572010484829003835),(1600,262470492148165809933201719312),(1601,572022031244836955),(1602,119688341966159519812812806),(1603,604180029024783596613562187909),(1604,1677885447),(1605,9076653868811559428119),(1606,75566940623006105717063858),(1607,40878588658345829868817308748528033828),(1608,9003074084491283243209),(1609,9482729941910569664662),(1610,53332421550100),(1611,2576170576490284032236265043787782),(1612,77378853383189981060923526),(1613,1053962173263708200),(1614,101167217877125),(1615,738667313830600773),(1616,531476438915391558),(1617,42207978893596004802757520400305283222),(1618,572022030372134943),(1619,2474746156930573076588095393259541),(1620,135802639523993),(1621,69827176611919),(1622,100067706298500),(1623,122602056712224),(1624,6494042138999314997388),(1625,52232909922324),(1626,427859558866821140),(1627,427877700808679444),(1628,292768063391211537),(1629,4686004451915929427988),(1630,14462679751585358856222),(1631,5704802324),(1632,105784551419031454325391380),(1633,3837233542096906035205),(1634,490942942623146004),(1635,802215371812533100444062482436),(1636,6510207008),(1637,11145265872909527110849665386693454350641667293188),(1638,619044377583409274917980520580),(1639,46734680629268),(1640,9002875898615794270360),(1641,101553347930352102320373776),(1642,436899747496984607),(1643,134153372098741),(1644,2147688455),(1645,5192806948168473227682587933384838),(1646,436900847009046560),(1647,3837251552646923583513),(1648,257511175503540295367609491477),(1649,1040435979809480854),(1650,4787228088294237820824163638861981),(1651,283744370790965268),(1652,436883800551792660),(1653,1098984424232886436),(1654,486445941138989091),(1655,4989943235330579381105016382873682),(1656,1031415034175504428),(1657,3837377677625946963973),(1658,7248568412),(1659,328785314866995220),(1660,184663529318678545),(1661,8707921645472109142180),(1662,9224435015574619504751),(1663,1252017190694215701),(1664,1148524020133961878),(1665,1148524020133961894),(1667,6161744005855139651654),(1668,6494037635399687618700),(1669,40877614981350712323733611348555407368),(1670,3837377657284981891077),(1672,9003074083389556687011),(1673,807172572763133262769930436646),(1674,609128766129389224053181669520),(1675,436896998315434009),(1676,1098984424098644121),(1677,1098995421160382533),(1678,9408938480160462266546),(1679,564532698138107373520033136656),(1680,3984965149812410720297),(1681,17614096571487847502423012084151386128),(1682,486445941139406916),(1683,1153061708850094302),(1684,6571748327399428433339004699746324),(1686,6174711875),(1687,9445881505702812704935),(1688,6510313551),(1689,4178654278522443012053919429927046),(1690,35667149065321336745279526),(1691,3837283095438648746009),(1692,990910679573217461),(1693,8449473576404843298968),(1694,12886376507),(1695,2150175607069896720337866078683142),(1696,50583642480708),(1697,869295894963937313),(1698,125907034890421),(1699,1112523262876360900),(1700,118780098020886115820675078),(1701,75566645439072129009442989),(1702,84023517447329088113098760),(1703,148379895306585960579731324446134734209028),(1705,53332622876704),(1706,14905257468874591666192),(1707,1031425481885761709),(1708,98966247530520),(1709,6789217030038277103684),(1710,1071984270166646947),(1711,436900846606229529),(1712,1071983718397567139),(1713,99517815881786),(1714,4353895523839958917142),(1715,5172603779724801119059680322502790),(1716,1153061709118496927),(1717,1148555359906701527),(1718,125907034775597),(1719,1098984424098439315),(1720,69823915659915026832359586),(1721,38387453524891685003911241),(1722,1026919682362613907),(1723,896316943174353028),(1724,1026937276964839561),(1725,1035923583082487941),(1726,9076838516946373992598),(1727,9445881518899301408958),(1728,117658147291287),(1729,70125113957525223174865041),(1730,127558852665510),(1731,572024230268092503),(1732,7084364974254185283648),(1733,4686022498754461417503),(1734,1148555360443310255),(1735,510089633866964586225886011526),(1736,9371761233896812986494),(1737,436900846605959197),(1738,9445777915215808602288),(1739,70126146975193350909526149),(1740,572024229798092847),(1741,12081004603),(1742,8560118009301034123397),(1743,53331682893849),(1744,1107986675685277831),(1745,73752887684684622807498884),(1746,4949487368146134812267670765371549),(1747,7785341243557791547526),(1748,633902376736042987621539094662),(1749,69826908110942),(1750,628947897159989213746773057686),(1751,74356870952116175569674390),(1752,9076626847213796245663),(1753,572010484829044798),(1754,2150185509078721673959301611405318),(1755,436900845800652817),(1756,999917328065290387),(1759,70125077104573321095487640),(1760,70125113998062017867710609),(1761,1040457421293019305),(1762,1144037465621422271),(1763,486445391383437348),(1764,1144042962843959422),(1765,3837377684774920298501),(1766,8634089657922559262883),(1767,941344691298836612),(1768,900812295256481924),(1769,534854781291855219797339029640),(1770,9002839869819446435973),(1771,134152566636691),(1772,130857454854279),(1773,140204578537530),(1774,3837359656632313913361),(1775,1031449123533430937),(1776,74356059205296692592320662),(1777,633902377916810274564417790120),(1778,119988322805682997972582406),(1779,42207978898540510261179627367107428515),(1780,328785314934104086),(1781,212949262507803467967247810566),(1782,1252047977422446613),(1784,121508987576373),(1786,9003069581441411858596),(1787,1490989),(1789,8707921645472109142156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480542,get4 s2480542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda06ec07d0569 0x33d431c811583f2 0xa3a228c5810297 0x39462e428f8f86) (w 0x22460788cf28d73 0x2ec250ec72b0661 0x14c5ca4a6f890a 0x2cb6367801a80a7)) (q (w 0x26925cac21d1811 0x2cb25d8c95d0722 0x1dd456c4b2d8d8e 0x87c3678862982f) (w 0x87c59682b68d9f 0x1acc0fc863890c7 0x259a634c2b5055e 0x20246424cf38722))) (q (q (w 0x34160798c2a9013 0x9b2687c40112d9 0x27ea136c2cb0586 0x2682695c91f0cf2) (w 0xb8c5a64d519442 0xe444864b4d83ee 0x307436682b49b77 0x257c33c890c9b7b)) (q (w 0x37ce1c089889bdf 0x255c19b835712e1 0x7bc6f9899f070e 0x28c2448989053a) (w 0x27a42c388fc9bf3 0x122423f81d5038e 0x1cc419f4dfd890e 0x23f40e7860c9bff)))) (q (q (q (w 0x11fc3c9839d0aea 0x121c24484bd0982 0xd6419c4e018eea 0x31c61ac8c709c07) (w 0x1c06346822b0e01 0x1b42702c3931275 0x24ec244847f1ada 0x35b4702899e9adb)) (q (w 0xe1c6294d6d923a 0xe045bf899e9c0b 0x30fc4ab82231312 0x1eba6b6c91d1ada) (w 0xd6419b4e07876e 0x1dec6294e098446 0x382e243848908fe 0x11fc706c38118a5))) (q (q (w 0x38144ab4e0f8912 0x384612e83549c0b 0x314a709ccd712ad 0x122423f8e158712) (w 0x1b2c70bc93b090e 0x121c707899e9c33 0x1c5c18286d09c1f 0x387657d89ec9c37)) (q (w 0x12f423f84c31c35 0x33ac4b84e1b8912 0x7e410489570eaa 0x1dd461a89e11c3a) (w 0x2e5270ec9ed13d2 0x33ac12d8b958642 0x7e410489570eaa 0x18e2051c2630146))))) (q (q (q (q (w 0x25c43b7865d0c26 0x38744f88d850146 0x1b443ba8c3513c2 0x1edc3dd89f513d2) (w 0x27b433c8e0f1c36 0x122423f84c31c32 0x36166b686b3097e 0x37f44ab831711b5)) (q (w 0x1ec1578171045e 0x36d447e80c910b6 0x185c2ba85870af2 0x33b431c863d0f26) (w 0x27a461a89e10146 0x12cc243848908fe 0x4ba051c9d1114e 0x236c47e805502ba))) (q (q (w 0x18340cb8dfd039e 0x130423f87930aea 0x382c2438489097a 0x28e4e88e0b0146) (w 0x36d626084c31c0d 0x255a051c2570145 0x18e40fc820919d6 0x28c33386130e6a)) (q (w 0x12fc26186850ede 0x1d5467540a38cd2 0x312457d895703f2 0x27a461a89e11c37) (w 0x73c47e4e1d9c16 0x255c2c583570c66 0x386c624879313c2 0x382c05189f11c3a)))) (q (q (q (w 0x25c4243848908fe 0x27b4244847f0da2 0x35b46c287090e0e 0x1b42051c6b31bf2) (w 0xe046ed4707853e 0x38640518e0e91fb 0x31263aa8cd68147 0x2b646a1cd430bc9)) (q (w 0xe1c7094d6d8b5a 0x44429c89890e6e 0x262625f84c10ee2 0xe846b68dfd07bd) (w 0x26244f2877515b2 0xd7c38687b713ea 0xc1470b470d93d2 0x130c38689898e2a))) (q (q (w 0x2622386c0a3097a 0x12f4261870d0f76 0xa94139470d8146 0x27b434589d100aa) (w 0x27d41718e010d7a 0x1eec182893b1b6a 0x1c5438688db0cd2 0x12f405184c30f76)) (q (w 0x9cc15f826e9313 0x3bc1cc87f7065e 0x67c624895701c6 0x1545928a25025a) (w 0x14e429e80fd13a2 0x12cc26084f114ae 0x267c4d888a7097e 0x1af422847f78ee2)))))) (q (q (q (q (q (w 0xd5c66b875313da 0x8bc42d4d8593c2 0x361449d8337043a 0x1fdc61f895706ae) (w 0x27a425f84c11b72 0x267c38688db1312 0x1edc70344bf8cd2 0x2782260c4c10986)) (q (w 0x13044fa8c490112 0xe1c674882e8fef 0x24ee45384b318c2 0x30fe45384b3105d) (w 0x215c4f886d51055 0x1544e884cd0d0a 0x179c09685790b0a 0x30fc0cf81030bca))) (q (q (w 0x12ce2d689b10966 0x20b40598de504e5 0x13c0d783ad0bce 0x26c445384b3010e) (w 0x38c1c385ad0cd2 0x305c6d58aed1276 0x16b43fb89571c16 0x27943af84c113ea)) (q (w 0x236c4c489e9097e 0x2bea043c99f0e1a 0x21c4b844b38d7a 0x7e45bf8956810f) (w 0x10045a28a83065e 0x88c5bf44bf8b02 0x2a7c114885a8983 0x1d541b18c5116fe)))) (q (q (q (w 0xf5611283d48e1b 0x12fc4f0870d1c09 0x267c243848908fe 0x7e45bf447f923a) (w 0x1eec23f89e8890f 0x27b44f889d10e2a 0x1a3434386910616 0x130c4cf8087123a)) (q (w 0x21e6f980a3097a 0xcea23fc7711685 0xd42244c31f06b6 0xc1470744bf8212) (w 0x28c25e84c30e26 0x1d5419d4087810e 0x21e0438e168147 0x12f618f835b0679))) (q (q (w 0x1d54261c31f0675 0x1fde07e85288e1b 0x2132416c4f507ed 0x5640ad485b9bca) (w 0x229e1048a1c82b7 0xd2a46dc1c707bd 0x1ba48ec34d151e 0x1792015c1690056)) (q (w 0x2d6a0acc15d02b2 0xb24135415d8ea6 0x255e03d816e9277 0x260a4b8c42b0a45) (w 0x8a419b498985fa 0x26c607b8508933f 0x179a4e8c7ed020d 0x145224bc5e5092e))))) (q (q (q (q (w 0x136423249e1882a 0x10a422149e58d0a 0x27b605d806a93d3 0x1c844f8c0f30661) (w 0x14f44dc49f58412 0x2d0e2b5874e951f 0x211a5adc41708c9 0x311240dc2ef1036)) (q (w 0x1a0c30f8aab1636 0xe6c1c888f2908f 0x30fe20e85149557 0x55256fc39115bd) (w 0x31160b481710ace 0x33a630f86cb15dd 0x29250fc087143d 0x21c52040a5810e))) (q (q (w 0x2c060438b009483 0x2a9a5ccc0871731 0x21c60e4aa7810e 0x2b460438ad0983b) (w 0x2efa569c08715a5 0x21c5544bbf810e 0x2c3e0438b0e9553 0x2db200dc0870035)) (q (w 0x21c00c4b6d810e 0x4604380108033 0x34ca64cc0871931 0x21c6724d33810e) (w 0x22ee04388ba99cb 0xc72432c08710c9 0x21c6b3431d810e 0x1bfe04386fe9acf)))) (q (q (q (w 0x2bfa651c0871945 0x21c66d4aff810e 0x30460438c1099b7 0xca268ac0871a29) (w 0x21c1a94329810e 0x36160438d8e86a7 0x3732431c08710c5 0x21c22f4d8f810e)) (q (w 0x36a60438da888bf 0x2a82596c0871659 0x21c2ae4aa1810e 0x36960438da48abb) (w 0x36f2169c08705a5 0x13c45474087810e 0x89c30f8a3c951f 0xb8c2628718947b))) (q (q (w 0x36f60f6825a9b6b 0x8f46e6c3a10695 0x37e60bd812c9be7 0x24a4508887f13fd) (w 0x114023834a90ff 0x21fe43f89dc9bfb 0x14d2700c6e90149 0x2f5a024c0450092)) (q (w 0x6c42f4bd78e42 0x119463d8dce9c0b 0x1a0429e843308d6 0x373e2788751082a) (w 0xe4469ecd3d12fd 0x1a145cd4e078656 0x382e07e812c9737 0x383e37286850e1d))))))) (q (q (q (q (q (q (w 0x1c3c21484c50889 0x384e372867f175e 0x385e21a8baf1409 0x30fa70cc4d91c1d) (w 0x13745bd4c3f8b36 0x1a146f14e1b861e 0x38763db84330dca 0x2e3270fc6230e9d)) (q (w 0x1bac5594e218eb6 0x389659381689c47 0x389e3db86e51565 0x373c714c3871319) (w 0x6c1f94dcf8ebe 0x106c2488e2b8032 0x389c5f44e2d883e 0x38c626685e29c5f))) (q (q (w 0x381a719ce1d1c0d 0x381c0408e359c4e 0xe1c4c94e379c42 0x38de3ae8e371c73) (w 0x38841cd8e3511dd 0xe6c4834e359c6e 0x38d63ae8e371c6a 0x1b2c6ae8011046d)) (q (w 0x192432186e50d92 0x1547094e378cd2 0xe1c4c287b70606 0x1d0c703832b1c6e) (w 0x1e1c3c48e2d0e66 0x38d40918dcf1802 0x373e3ae8e391c42 0x384e719875f1c51)))) (q (q (q (w 0x38ce33e867913b1 0x376a71bc3871321 0xfec1c3851b0b36 0x1ccc38e82090c76) (w 0x38cc71b8e3b8e8a 0x373c7108e351c26 0x283c33c8e3a9c27 0x38d43ae8dcf1c26)) (q (w 0x262a6e7cbe51c42 0x373e6e78e13870e 0x30b4079871f16f1 0x6c00e4dcf9b9e) (w 0x220a71ac0190022 0x38ee00880190036 0xedc5598d7f0dd6 0x1d743ac8be9140a))) (q (q (w 0x2da271ec7b90ebe 0x9640524b698a76 0x16542a384ce9c7f 0x27042ca83289c83) (w 0x290406d8c4b10da 0xedc1dd83b90236 0x1243a887b915ba 0x12629d85c51522)) (q (w 0x135421a8e3f0ccd 0x184426785c90f42 0x14e206dc7430c16 0x38bc50244cf98fa) (w 0x1d7c3ae87b915ba 0x25cc27880488f43 0x373c3d08e208093 0x28dc05247a19c0e))))) (q (q (q (q (w 0x2fa444985c51482 0x21b61db83bb0772 0x373c71087b90f42 0x16544fb47a19c0e) (w 0x2a463af8e3d146f 0x2a4456e83b70091 0xcac3ac87a11442 0x38843dc83c90246)) (q (w 0x385a024ce071b9e 0x1e8671685130a8e 0x73c06d84130aa1 0x1d643d0839b1202) (w 0x381c6e787b90246 0x2fa43a287330e86 0x1e1c71d875d140a 0x1d7c71080490f12))) (q (q (w 0x36c5108a3681b7 0x1d6c5f48e3b17e6 0x1d7c6e78e070792 0x1243c487870e8e) (w 0x1b9471c40db9c42 0x36c2e287af0eba 0x381c6e78e210f72 0x171437287ae81b7)) (q (w 0x25cc510860c8f43 0x2945208b6909aa 0xee45f4889318f2 0x36c3d183b70776) (w 0x1ee402487870f12 0x373c70383c91c42 0x1c7463785148093 0x281c29d86790412)))) (q (q (q (w 0x279206dc75b0ebe 0x15042198b4707f6 0x373c4ff887f01e6 0x284433c82091672) (w 0x1d6c3af8a070092 0x2424075833089ab 0x82426a80db0b2e 0x373c3ad87211422)) (q (w 0x1e1c71140db8092 0x1bfc12c8d6689ab 0x2fc45818bf3136a 0x1d1c39987450dca) (w 0x73c72084351c5e 0x38ec5eb80eb1202 0x2fa45028a0309aa 0x1ee43ac8d7f0eb6))) (q (q (w 0x2b5a26ac75f0eba 0x1ee426a8add0a76 0x280c4fa89f68dff 0x12437f87a10ebe) (w 0x373c70380db0f72 0x1ee4436875d1c72 0x1bfe7038dcf01b6 0x13563af84d513ed)) (q (w 0x4400c83f514ad 0x1c862ca853b1b1e 0x1e1c39086e513f9 0x13542e28add0f5e) (w 0x1d743dc87591afe 0x1ea226ac3c91442 0x163c39087870dd6 0x2fa44bd89730b8a)))))) (q (q (q (q (q (w 0x1d7451084d5076e 0x12406d87b90dfe 0x381c1e487591b9e 0xc9c6bb40499776) (w 0x135627c874e81b7 0x29237fce2d0c91 0x36c59f4721849a 0x112428d47a184a2)) (q (w 0x367406d486d8a2e 0x21fe3a582510cc6 0xd741a687471c4d 0x1243ac8251076e) (w 0x279604088ee8093 0x381c710839b0092 0x1d743af8a048093 0x28de3ae8e3893eb))) (q (q (w 0xdec4c540498092 0xe444d14a419342 0x1bac31286669523 0x1a1c37286609607) (w 0x199c455865e96d3 0x2f5e02e81409157 0x292341c6831635 0x1640a24b1b80ca)) (q (w 0x2b2e1248aca80b3 0x2fa66d08bbf15a1 0x1eca625c2570cc5 0x3143884c6f8686) (w 0xc1c0e28a46818b 0x31f645d8a1a948f 0x4400c801b10ed 0x35de37580109acf)))) (q (q (q (w 0x23526c7c1c50149 0x172c3d44dcf8032 0x6fc0524e178f12 0xa7415a4e2383a2) (w 0x107c11989989c5f 0x38f6253859c9c77 0x2b0a1a9c25106a5 0x107c28c4ac3821a)) (q (w 0x388c12c8aa49c7f 0x1d4471f4e4186be 0x2fe05f87129c7f 0x390e3c387890035) (w 0x373e008801b1b9d 0x124722c387119d 0x381c7138e208093 0x38a40888de10e8e))) (q (q (w 0xedc024875f0eb2 0x2792024ce211c0e 0x1246004e218736 0x94434187a08093) (w 0xfd2341c7390e96 0x44429f8a69190e 0x321e1bd898c8f43 0x11a2024c049146d)) (q (w 0x312a51bc02d006a 0x8646f34c4b8c4e 0xd64128831f0c4e 0x87411788709bcf) (w 0x7e413982e9128e 0x37c57a8db89c4f 0x2a9a57ac4f9022e 0x392609c8e47838a))))) (q (q (q (q (w 0x1e5a725c1331c8d 0x1ba726caed1096 0x61409d8e4f805a 0x62c0154e518132) (w 0x1f92015c3c50132 0x1efe07c8ca70f7e 0x17923f2c3911149 0x300c5a24e538342)) (q (w 0xdf44954e558802 0x35f256acad51296 0x9640154d7d8ede 0x1dbc1a8834f0276) (w 0x2aac1ca88ec8057 0x10bc24a88a89caf 0x2d4c2f1877d0efe 0x22a62d68ad91b66))) (q (q (w 0xf40208bb51161 0xfb46d989ba9cb3 0x396e2d68ca09b67 0x179424b85771055) (w 0x397e1c8895c9cbb 0x36da730ca291a79 0x1e044bf4db78352 0x2f062c18bc09cc7)) (q (w 0xaa732c7750f31 0xc7c72581110a8a 0xae730876f06b6 0xc7c733c0a30a9d) (w 0xac730835b1cd3 0x2e841c08be69cd7 0x262c07e8af29cdb 0xe8c1a78be7131a)))) (q (q (q (w 0xc7c3b78e6d0742 0xac735854b06b6 0x263a735cb871cc2 0x1a143c24e6d8702) (w 0x153c27284890e6a 0x16b43ba876f1342 0xac05189a51346 0xd6c18f8e6b1356)) (q (w 0x160472a402b9cc2 0xe5447f88f9120a 0x23a2735c7531c66 0xcdc0fc8e6b072a) (w 0x240a735c35b0912 0xac7358e6f872a 0x39ae73085450a7e 0x22a2738c3951211))) (q (q (w 0x36cc47f89010b02 0x1d542a7843b072a 0x21e2454ce650976 0x22a42444db3872a) (w 0x1dbc1a783a10c9e 0x39ac730835b063e 0x16b457948a98056 0xe5447f89011ce7)) (q (w 0x39de3aa84889ceb 0x398445480fd1cea 0xac7388e6b0056 0x269a454c02b1cde) (w 0xcdc16381f91caa 0x15144d0899b0cfa 0x20ba735c35b0a7e 0x292c576819b0352)))))))) (q (q (q (q (q (q (q (w 0x39ac4d185ad182e 0x1dd42c3838b073a 0x244c44c899d1cc2 0x26944d5802b11e6) (w 0x8d447b402b9152 0xb7c455419b8442 0x4d463e41a987f2 0xac128883d1b62)) (q (w 0x398418f835b1b42 0x62c0b4402b8ede 0x1fb4642418b988a 0x2bcc2f28cff0366) (w 0x34c41d385ad16be 0x22ae0218b1a9153 0x125c2f382eb1901 0x1fbc67f4b1b879e))) (q (q (w 0x126e64b87df0936 0x126a643cc8712b5 0x212a0d0c1a10366 0x125c58d82e70856) (w 0x1b640d084b7079e 0x2b643ce877d0efe 0x12dc1f684e50b5a 0xf402085288343)) (q (w 0x248463f8910892f 0x2c6e739893e8f3b 0x325e3ef87ef0209 0xfbc4dd85ad0a45) (w 0xf342f24e6b87da 0x2c45fe4e759742 0x2bb42f285e302ee 0x7d616a81f49cf3)))) (q (q (q (w 0x1b2c73dcc1d0571 0x39fe2c08e749cfb 0x1cdc29c81930789 0xb6c12e81ed0672) (w 0x151441e834f086e 0x3a061ad831f0222 0x16041c08be71ce9 0x39840158e8117cf)) (q (w 0x3a0e1ca89009ceb 0x398473a87310911 0xac3b88e809ceb 0x39dc4fb4e819cc2) (w 0x3a167308e751d02 0x28c743cc7f1315 0x3a14744c35b063e 0x39d67368e611cea))) (q (q (w 0x39e263acc751079 0x13940adc5e502b6 0x160474089a30b5a 0x22644ce81230eea) (w 0x325a73cce75134a 0x148c294805309da 0x22644ce8123194a 0x35cc36c85ad0856)) (q (w 0x28c4d044ed8ce6 0xd6c18f8e79192f 0x35ce5c48e751cc2 0x18c1fb8daf0149) (w 0x92416d813b00ba 0xd3c1a88e4b15ea 0x4443b883611b42 0x1c941e1853885b7))))) (q (q (q (q (w 0x1c841a543c389c6 0xc9c57a47219bfa 0x363e0dc8d8e95eb 0x36be03181c50275) (w 0x1f8249ac3f71269 0x160c4d84e4b8daa 0x398c3cd49b191e6 0x39d60dc80a49cc7)) (q (w 0x17473ccdaf0276 0x3dc6db86d69d03 0x1b5474088f30b06 0x32941d488f70f2e) (w 0x25fc12683270f02 0xe846fe834b069e 0x151455a899b1cc6 0x26746b983610ee2))) (q (q (w 0x3de01589a91132 0xd2c126889b1cf1 0x153c0348ba10742 0x35cc1b084fd01ee) (w 0x34d236bca29129a 0x31cc1d0834b047a 0x266c4bf86710856 0x268429f854b1346)) (q (w 0x26a46b983610dae 0x268236bca290056 0x268a07bc53f01ee 0x37cc32c4d359782) (w 0x148c39287290f36 0x266c338842b1b6f 0x268c69a89a10a96 0xd8436b88f301ee)))) (q (q (q (w 0x253401589a91ae6 0x2bcc4d140f79452 0x152c6b2899a8daf 0x4444d186d71342) (w 0xac4d480f701fa 0xb6c4d840f79452 0x10dc29c874d09c6 0x44429f85451342)) (q (w 0x16942d689a30ee2 0xac514894d01ee 0xc7c16d40f79ae6 0x1cdc6d3833c85b7) (w 0x1b042d285391b72 0x15146d0834f086e 0x35cc1b0802b0ee2 0x19ac54249b1863e))) (q (q (w 0x19dc5074a858ce2 0x399a4edca8513b6 0x26c418f8d7306c2 0x1cc47244a8581ee) (w 0x34d618f833b0276 0x35964fb81ab1201 0x34d46b28e7f1d11 0x3596034854b06c2)) (q (w 0x1a41b08d351d05 0x35cc4d88d650b5a 0x39a24d8c0f7150a 0x8a44414a8586c2) (w 0x37ce19b8d658432 0x392610c82291139 0x398e6f98e73066e 0x152c7314e6786c2)))))) (q (q (q (q (q (w 0x4440848361150a 0x3dc6b989b101fa 0x8ac3a9833c9363 0x141c20089a7150b) (w 0xb6c47985830786 0x268421b899b0742 0x1dc429f8545069e 0xac18f8d7306c2)) (q (w 0x8f46e6879a8787 0x269c2918c670e4a 0x10ac3aa833d0456 0xc7c1b0899b0a9e) (w 0x1a469a4c679346 0x364c4794dcd86c2 0xd8409d81971b9a 0x152c4d080690b5a))) (q (q (w 0xf0c4d185ad18ce 0xac4d480f71ae6 0x8a447b43c39362 0x1d5419e8c678432) (w 0x268c2d686d71342 0xf0c07e81110212 0xd8407b831f1362 0x36bc73a40f79ae6)) (q (w 0x1b5e07b8bb08787 0x2ad457a899f0039 0x2b924d8c3610ee2 0x1d5419e8d938446) (w 0xd8421b89b10a9e 0x8a400e49b1863e 0x1a441464dcd8432 0xcf4398834f1552)))) (q (q (q (w 0x4ec6c9831f116e 0x1b5c4d8806906c2 0x3dc0158d73134a 0x1a4445d828c9363) (w 0xcf43aa854f1b27 0x42408681351b9a 0x1b5c18f89b10222 0x35cc1b080f7116e)) (q (w 0x894126828281ef 0x2c02e8e8105e2 0xd843f28ad5026b 0x1f962d68e7e8daf) (w 0x44455a8af50dad 0xe3c48483610ee2 0x1cdc19e46d792c6 0x16946dc85391b22))) (q (q (w 0xc7c16d89090356 0x15144ff84370dae 0xd843b881110a7e 0xdec4ca41ab941a) (w 0xbc417f80a485b7 0x2e2a178c2170506 0x21bc36e437b81ee 0xb2c1ff86b71056)) (q (w 0x2dbc32a863b15f6 0x251c50886151746 0xcf40fc82230456 0x153c338842b0eaa) (w 0x28344f989cb13ba 0xd8469a43ff940e 0xc7c1ff80691ce2 0x26ac0d5837b12c6))))) (q (q (q (q (w 0x35cc1b0802b1426 0x36446c946b781ee 0x230c35b8109021a 0x6ac18f83ff00d2) (w 0xd840158a131356 0x35cc07b837b12c6 0xd546bd806e8057 0x2640dc8dc5027a)) (q (w 0x2e64298874d0142 0x4443b88437169e 0x1d3406d8b4e81ef 0xdee0f68ccc8357) (w 0x17a21ffc5a919b9 0xd6c51446b7898a 0x20ec67f8cc68daf 0x1df4635884d0fe2))) (q (q (w 0x82410386530f2e 0x12dc2d6827304e2 0x15dc2bf86730856 0x126c7258a708efb) (w 0x15fc2bb877d0152 0xe9c1d288a90796 0x147c73584e50342 0x12dc2d68af3092e)) (q (w 0xd6c69e41a19cb6 0x1d44532449b8dae 0x1df605985e68daf 0x2a9a454c5ad0a49) (w 0x26c60a0813f0176 0x36a532c7710222 0x29940a080db80be 0x1dc408880f71946)))) (q (q (q (w 0x1e740d08c8681ef 0xac0918e5701ee 0x686520832b0c9e 0x31fc72b80f712b5) (w 0x3de327802b1296 0x27da0d0c49b0341 0xc7c5328be71d0e 0x126c0d0802b01ee)) (q (w 0x6861c0898a81ef 0x1e7620a868b08c9 0x28a2337c6150cdd 0x3de07b849b0e1a) (w 0x29940a080db086d 0x36e3b881111946 0x4140cb8e5d0fd5 0x3f436a831b027e))) (q (q (w 0x396c57987e10ca2 0x16b43c08123194a 0x105455e88f6820b 0x1c363aa82350442) (w 0x1464271873f19dd 0x31cc54183a107f6 0x7e44cd870d134e 0xc7c3aa833d09da)) (q (w 0x16b408289a11a7a 0xac4bf80db1346 0x265c4ce849b0c9e 0x269207bc0f71226) (w 0x3de07b81059cda 0xe040518be71315 0xc7c1ad8a65063e 0x34f424dc02b1452))))))) (q (q (q (q (q (q (w 0xd6c18f8a6489db 0x1dd42c0815a8e1b 0x22644ce812309ca 0x1c344d18c970b5a) (w 0x126c276831f06b6 0x126e5d8815b8056 0x740848e47027d 0x250419b822f043a)) (q (w 0x39bc1ad831f0726 0x282c4d2849b0ede 0x3de01580f702b6 0x11b20adc1111945) (w 0x1fdc6db44ed89ba 0x290630a85ba8fef 0x5025a7c23d1079 0xf146fe4b998212))) (q (q (w 0x2a9a5d1c09d013e 0x202c08481430186 0x11b423584191562 0x1a41b0868f1596) (w 0x13b634884ec9763 0x1a420a868f08d5 0x36e1b080da98d7 0x2d5455a8bd707e9)) (q (w 0x1dbc1b0811102b6 0x10ac3fb4bd784a2 0x3f473347f78ce2 0xd845cc8141192f) (w 0x331e07e81409947 0xc340868aa71525 0x2a12186c3611176 0x126a542c31f06c2)))) (q (q (q (w 0xd8421b815b1946 0x2ed2549c02b01ee 0x275c500842b198e 0x56c5498a0b13f2) (w 0x10dc01580f706c2 0x1cc41b084c29527 0x3dc24d8a930987 0x2a64114828c9527)) (q (w 0xc7c1b08691061a 0x2e8c06d84391762 0xac07b83610936 0x11c1f9430d9526) (w 0xd8453a8acb0832 0xd845cc846b1532 0x1dc421c8dd50d22 0xc7c549830d0e62))) (q (q (w 0xac07b83610936 0x369c1f98518861b 0xcf46ea80450432 0x31f2235c7550282) (w 0x1dbc1288ba31b62 0xac5cc846b061a 0x126c18f80f706c2 0x11ae1b08df2861b)) (q (w 0x1fdc42f8c971569 0x264a53ac5ad06c2 0x2b441d08a7518e6 0x174021846b063e) (w 0x30e2235c06900c6 0x2804504866b0856 0x11ac50589f913ae 0x56c025849b150a))))) (q (q (q (q (w 0xd841868069086e 0x4fa0adc02b01ee 0xac0ad8109154e 0x18c24d831f06c2) (w 0x126c26180f7061a 0x20b46d1415b81ee 0x1d5419e82190456 0x11ae034805d0086)) (q (w 0x4240528de70351 0x944568883d1b62 0x11ac0ad876f0e1a 0xc34021805d00c6) (w 0xc7c07b83610056 0x3de5c580438936 0x27720adc10910e1 0x2d3a0d4c4c508ce))) (q (q (w 0x7e4713826f0212 0xd6c2448731066e 0x10a421e81a8861b 0x3f40cb85270bd2) (w 0x6a61fd8141028a 0xc343a986791421 0x2d4c0d4804b0912 0x1c3450384e50b02)) (q (w 0x24a407b896306b6 0x10c50689ab0056 0x13940d48b52861b 0x281c0d4c3610b02) (w 0xac1868a0d01b6 0xaec3ef443d8086 0x33fc09f87ef0786 0x3f42ee84cb0a12)))) (q (q (q (w 0x148c5da84450b5e 0x1a44ee86710856 0x281c272843d0096 0xac0918a1301b6) (w 0xd8446189f31182 0x28341c78909061a 0x283206dc0431356 0x36c5eb8a070352)) (q (w 0x6a6021802b061a 0x2844200858116a5 0x1a44ee8435167e 0x9445eb8a070352) (w 0x283401580db0ede 0xd3206dc30d0086 0x93439882831552 0x36440e280a5067a))) (q (q (w 0x230c5cc81451512 0x1faa0d4c31f06c2 0x9c67f80f90fce 0x1424283817d0196) (w 0x139421585270a46 0x20f46f3815a871f 0x56e509876f04a2 0x17403489dd071e)) (q (w 0x299450385810352 0xc7c1b0812302ae 0x364419b41a992c6 0xac1b08b99071f) (w 0x10c06d8963061a 0x10ac5fa8bb48787 0x27740ad8a65140e 0xf0c02e806903b6)))))) (q (q (q (q (q (w 0x36c4b1831f0352 0x2834015830d06c2 0x31b4508402b8086 0x10c01589fe81b7) (w 0x10c07b89628057 0x1462015c02b1cee 0x2592021cda3006a 0x36b406f40f78746)) (q (w 0x66c19f415b89f2 0x8d448b419b8ea6 0x8d411088688353 0xe041c9892e83b7) (w 0x250c2008936861b 0x10f61c089908787 0x5a401b85671c79 0x18ea01bc07b02e2))) (q (q (w 0x12ec62b446b8812 0x130e1c0892e8937 0x16be498838912fd 0x14023bec0af0ef9) (w 0x1406331865d03da 0x101c5a9849f0c79 0x1f243f480f8893f 0x141c0fe820b09d2)) (q (w 0x3e62008e55168a 0x2442416c393058d 0x29d64898a018702 0x2a165ea87910a0d) (w 0x6a2549c0330849 0xe044c641a98442 0x2b2e1c5897e9533 0xac568c38112c9)))) (q (q (q (w 0x2d3e117833e967f 0x264a5c5c39310c1 0x82c2354ba38702 0xbb605982ec88d7) (w 0xae0158b3f12cd 0x317207cc67b01f1 0xe0447840e781ce 0x21d426487d0967f)) (q (w 0x18f2264c6db1096 0xfec31e4bb18f22 0x864114891697af 0x299c4cf88f6922f) (w 0x2cc2f4499f953e 0xbb20d9c1b3079e 0xb0e1e785e90586 0x3952176c5b11ca5))) (q (q (w 0x19ac5b54a9f8cee 0x2fd61b382a896d7 0x24fa61cc30d1452 0xd9c19b83930446) (w 0x13be3e784ee98af 0x267e3aa8367133d 0x2b9262ec3230679 0xe444ae83670552)) (q (w 0xd9c533838e95cb 0x328e11a8336992f 0x33b430c878d0e5d 0xe4c1548946998f) (w 0x16a43cd42a986ce 0xb0c3cc4cdd8efe 0x33be026812e8587 0x2172054c0a90259))))) (q (q (q (q (w 0x10fc26680570fa6 0x17a409780ad199e 0x1b4c38940578a1e 0x1f4e1648656887f) (w 0x1f44631885d1c61 0x269468288d0999f 0x1ae442d4cff8056 0x305242dc0f3192a)) (q (w 0x1a2c6d58555086e 0x193462386970cfe 0x18d424e89a71092 0x143c4d184e307f6) (w 0x1acc68b8c9516f2 0x3cc4cb899d186a 0x26842c083990eea 0x33fc0fc89a511a2))) (q (q (w 0x2de601583911342 0x395260ac2411a91 0x34c3974c478cf6 0xc7c1ac833a81a7) (w 0xb6616c8a3a99ff 0x233a161c2ed0585 0x1adc38a42ed8702 0x1b4c2c08c350d66)) (q (w 0xb8c0d887750f32 0xac3de82ed1832 0x9cc0568cce8d6f 0x238c33c8a9f0d6a) (w 0x23242f4849902ba 0xc7c1c983cd0796 0x23343ba8581186a 0x2364469887d118e)))) (q (q (q (w 0x133268bc3a5074e 0x1fb442e81071bd2 0xe941d38c850fa2 0x13c14a82728fdb) (w 0x1ae42f484990fda 0x30d41e58cab0112 0x16043ba81b10746 0x217635d87928fdb)) (q (w 0x29c469ac6b50f25 0x1dd41ff885d1ae7 0x33643f64d7b8b02 0x274409647ed8362) (w 0x1aec35a80ad109a 0x27461ff85e91af6 0x57449287e50d72 0x1dd42c08c35063e))) (q (q (w 0x242c48a891b121e 0x33641d283a70fda 0x19f413947ed8362 0xe4c3f64d7b80aa) (w 0x2de450a86b71a2e 0x12e416146b78056 0x1dd42c082c38f36 0x98c17681b119b2)) (q (w 0x382446647ed8726 0x16044e84d179192 0x26441ac882c93a3 0x34b435c89d101ee) (w 0xe8c61a8cab0fca 0x1dd40d883a5074e 0x345c0d88cd90b02 0x285435b87ed0726))))))))) (q (q (q (q (q (q (q (q (w 0x14ca35bc02b16f2 0x1c623f6c4f9022e 0x8cc73e49d18d96 0x33be0788cee96f3) (w 0x1ada68bc03d1bd5 0x1ade3ca83c909fa 0xac1764d91822a 0x345a6c9c7950792)) (q (w 0x31845a586b91956 0xe942c087750fca 0x98c66847e5874e 0x3da6d6c3c91b47) (w 0x36b46dbc91106b2 0x11643ed4dad8746 0x1f946a480e50fd6 0x2f9c4c8851f03fa))) (q (q (w 0x6c466c89871302 0x1d4c1d383a50746 0x7e46c88d931b5a 0xf243ca802b0d6e) (w 0x11666c883a31b6e 0x1a5c173849918c5 0x30640d98d2d0bd2 0x6c43cd8c270f32)) (q (w 0x6c466c85810eea 0x336422c83930586 0x16043ba8d930362 0xb0e01984228367) (w 0x2ba20d9c1b31451 0x6cc73644598442 0x299c398834e8367 0x21a235bc31f0212)))) (q (q (q (w 0x1f96485822f043a 0x88c10c822910c1 0x1dbc5b047e58fca 0x76e11581da90d3) (w 0x2cba574c4e512e1 0x9641e24b2f8852 0x199c214852696c3 0x3646031814497cf)) (q (w 0x2926c9c2490509 0x360e34888bb1b06 0x36b6089814f01bd 0x22ec6c1824d0509) (w 0x8c419b4d838d22 0x12ec25c8d869b6f 0x447024d8793c6 0x1acc3874dc58032))) (q (q (w 0x2c7e3b88b1e9b9b 0x251242ec58910b9 0x322c0964db79b6e 0x18e42828c429917) (w 0x15f434e8617042a 0x130a34ec85d0f26 0xcda621ca2917ea 0x32cc6914de78fca)) (q (w 0x4640524cb3996e 0x1ca42864de9808a 0x32b618f8cac8a1b 0x312a549c4ab1525) (w 0x1d9c5814c4b8ede 0x37ae3b48e169607 0x1fb222cc75308b1 0x188c36747ed8ee2))))) (q (q (q (q (w 0x33a633f8ce88d9f 0x28f26f9c7b51c31 0x1d043414a3d8cfe 0x204e29e88128d07) (w 0x2dba5ccc35b1731 0x19c2764b6f8eca 0x31ee2a58c7a89db 0x1ada574c76515d1)) (q (w 0xc9c6d646b786b6 0x117e3db845e9b5b 0xd4a43fc74110fd 0xd845f443538ede) (w 0x276e4ed8a5297d3 0x2de2178c01505e1 0x98c0044b798016 0x1e8627887a08013))) (q (q (w 0x2eaa702c18f1ca1 0x12ec2644bab87e2 0x2f9e3af8be68993 0x1b3a667cd31199d) (w 0x1dac5f446cf8ea2 0x30be33b8c2e97d3 0x119a2afc4e70abd 0x6c6664e179156)) (q (w 0x7e46684e198022 0x38c635d86369c4f 0x106020803f0cb1 0x31b4084886b1309) (w 0x8bc10e81f914f6 0x23c449781c9066e 0x6cc1c083931322 0x20b63ad8395105a)))) (q (q (q (w 0x21ae338866b13b1 0xbb271ecc391401 0xe0453d482d905a 0x36b45b0883c9c8f) (w 0x8bc72386b70212 0xcec19b8737043a 0x2e8c3b784c3167e 0xc7c3ca83c90726)) (q (w 0xcf2261c2ed072a 0xe944044b61846a 0x392e01a83f29013 0x19fc5ac86431896) (w 0x107c28a4e518c3e 0x200634788009ca7 0x12c26fac6211be9 0x110a258c4d30d9a))) (q (q (w 0x1b243214e578c6a 0x2dc618f8b709cb7 0xdba72ec7491a71 0xd6c23f4e638446) (w 0x20b42614e67863e 0x32f472644c386b6 0x2b12416ccab1056 0x130c5144ac580d2)) (q (w 0x4c00588d48987 0x130e26182ec997b 0x1182734c6910e2d 0x15f46a04e6b8446) (w 0x38f671e82ec9a83 0x256a261c4c315a1 0x2b12736c9610866 0x682562c3670d22)))))) (q (q (q (q (q (w 0x10fc3cb44c38986 0x310662086449ceb 0x34ea161c4ab0585 0xc3413183c90246) (w 0x39fe1d7830c9cf3 0x39e473f868d1401 0x16245af8cc09cf3 0x32dc3ef8cb310ce)) (q (w 0x32ac0d985db035a 0x28a23efc75b0eea 0x8bc73d4cb39cf2 0xad273cc00b00f6) (w 0x1e446764e7b983a 0x19e465f8b5f0f8e 0x3a0e399833e9d03 0xf340948e811a2d))) (q (q (w 0x19e444883a7074a 0x353c31b41ad835a 0x353e6a08bab0c76 0x1cbc64281e70f89) (w 0x9cc1358503009e 0x22446a783cb035a 0x1d6c3ba885d0cf2 0x12c64f8d4e835b)) (q (w 0x3f4094812d01ca 0x7c19f873106aa 0x1a7657d869c993f 0x34a742c3591b05) (w 0x1f14094861509d2 0x32143ad8d491012 0x34e1d383a50fb6 0x1ccc36286e31a95)))) (q (q (q (w 0x334452d8a1f0e6a 0x1ec117895702d2 0x33ec05243a78016 0x5a452d80790d8a) (w 0x35ca404cc1d0012 0x4b415d8505009e 0x20240cb8a1f0252 0x263457985b30b72)) (q (w 0x36b406f80fd022e 0xcdc668836f0e6e 0x260444a8cab09fa 0x24443ad877510ba) (w 0x4c09183a71ac6 0x10e43f689649013 0x1c5434285fb08ce 0x1e642d286d30bfa))) (q (q (w 0x1ac31781ad1742 0xab403c82ab0f26 0x48c00481690aea 0x13641fd830d09fa) (w 0x3246a78401130a 0x217448882951122 0x1dd46558981112a 0x6cc1c08cb31322)) (q (w 0x34a155c1f90eb6 0x9ac1398619009e 0x1dd465583cb035a 0x10e2069c75b1122) (w 0x1a1430284670fda 0x321626c87130e2a 0x97c0b782a705c1 0x321434286010782))))) (q (q (q (q (w 0x1a7435987130e2a 0x1e641e785a50da6 0x1ac60e80d31742 0x65c0e681bd143e) (w 0x136440481f90556 0x353c1fd8401130a 0xe9c53d80130192 0xf2409189111122)) (q (w 0x32ac18681b30f2a 0x21744c08295112a 0x1d6c3ba8cb31322 0xcda069ca290702) (w 0x34c111825f88b6 0x34e1c0830d1452 0x31346a786351699 0x296c35c87930536))) (q (q (w 0x21744c088950aea 0x94c0fb42a79122 0xa9c0b68a1f052e 0xcdc19f836f0e6a) (w 0xc8410e80150246 0x307465841f79222 0x2c5c2b942a7943e 0xd64399873701ee)) (q (w 0x6c3ad8337067e 0xc042308c4d14b6 0x34c10e832103ee 0xc3451481b30792) (w 0x26443ad87751956 0x34e1c082951966 0x1e64670847b0fbd 0x18d40d682e31742)))) (q (q (q (w 0x1b146a7862f0572 0x59435c87930d2a 0xc340d9857514b6 0x21744c088951956) (w 0x264444880d30eea 0x1d6c1c082951966 0x327c0a9848a81ef 0x1b3416a82d718a6)) (q (w 0xbd415c82af0d8a 0x6f40b08bad013e 0x3dc0048197039a 0xcdc668836f0e72) (w 0x6cc27e83c90246 0xa5444a8cab061a 0x32cc4c8885d1302 0x2444069875b0eea))) (q (q (w 0x26320fbca290702 0x17ec60284550a62 0x169423d80a7018e 0x1e645d685fd0e2a) (w 0x6b414c86ab1742 0x1a54362862f056a 0x15d452d81650f26 0xc3427e81230012)) (q (w 0x10044c284d901a6 0x217414a88911a9e 0x1dd46558981112a 0x6cc1c08cb31322) (w 0x1b146fd41ad8eb6 0x58450f84b118a6 0x353c1fd81ad02c6 0x3640a9814f183a))))))) (q (q (q (q (q (q (w 0x8bc53d80130192 0x28a40d981f703f2 0x260444a8cab061a 0x2244069877510ba) (w 0xa5465989911222 0xa9a0d6c75b0702 0x3dc00481bd02c2 0x24440d68015043a)) (q (w 0x28a40d984fd0246 0x34c1c0830d0eb6 0x88c1c0825e81a7 0x34e1868a2901a6) (w 0x2cfa07bc067018d 0x32aa069c39501a6 0x2eac31d41ad8eea 0x1de42be855e8367))) (q (q (w 0x26ec4588a7083ef 0x1d4c11a833e84bf 0xaae3af8ca0854f 0x3da16ac1b11991) (w 0x1ed456e40f79176 0x1eac2e48e0085eb 0x29c1d3c7b50f5a 0xe840698bf30762)) (q (w 0x2254568876b063e 0xbd44c643c1930e 0xe840bd817f15e6 0x28ec3668c5282f7) (w 0x35fc03c83070dc2 0x23c43da83a70f56 0xf0415d8395061a 0xe840698bf302f6)))) (q (q (q (w 0x5ee568876b063e 0xec407e80ad0259 0x195c11e82c906aa 0x264c4c8875d0c2a) (w 0x1bec36986e51cfe 0x16940bf87ad0f66 0x160414a85e91abe 0x261c0bd898f0362)) (q (w 0xc7c1d080d3112a 0x278a056cad10ed6 0xbd625b817b9942 0x2e1a056c3810159) (w 0x2b6056830781a6 0x1cec3a28adb0a6d 0x1ba450f43a78b8a 0x3721e0c7af0c1a))) (q (q (w 0xf0206ec6cd183a 0xe9a1e0c4d30b32 0x1ebc1e086e5008a 0x23c21d3c7b50b8a) (w 0xe9e6ed83a7072a 0xd5459480dd0619 0x16942e48af301fa 0x26341ca88f10782)) (q (w 0x1e1c39d8ddb074e 0x1ed43a380d317e6 0x2b41d0838101bb 0x39ac1b743a795a2) (w 0xc343f188f10783 0x1ccc1e48ddb072a 0x115605681230702 0x1f1413581fd1321))))) (q (q (q (q (w 0x261442c82c90826 0x1540bf84cd0762 0x1ae46a985e9009e 0xd644888d0b19de) (w 0x16041e582950fc6 0x376c4c784930362 0x34c44a89871302 0x1ccc3a387430742)) (q (w 0xe9c22a80ad0e76 0x97a056c3070702 0x2b451440d393c6 0x5fe0ba8ce6815b) (w 0x386212fc1dd1889 0x139c28443a78032 0xe9e24883a68763 0xcea1e5c62b0e9d))) (q (q (w 0x380a22ac33f1cc6 0x1f9419c445b8446 0x116e18f845a88c3 0x12c6364868b0e1d) (w 0x1c6229bc6e1074d 0x19c234455f88ba 0x17f668789788bf7 0x2582300c0ed14a1)) (q (w 0x18e2315ca0f0ea6 0x17443d9469d99ea 0x5bc05c816c8d57 0x202620081e48fbf) (w 0x22458c7411bfd 0xefc52d8bad039a 0x35ac56e8d270dd2 0x1ed43b581570b8a)))) (q (q (q (w 0x26443458e7e9377 0x2cf409489851d02 0x33bc65c89871452 0xe0405683cf05ce) (w 0x1ea45578c3695b7 0x1542d2842f093e 0x2ed42da826904ce 0x21043ed812d15e6)) (q (w 0x1d7c67787c30f8e 0x1c5461b899284cf 0x79c50c84d91be6 0x186466386b30f22) (w 0x5744c8826719da 0x13943af8adb01ca 0xb9c3da89bb131a 0xb8c70489111972))) (q (q (w 0x2b427e8123079e 0x2b4418f876b061a 0x261c4c088951452 0x2bca0f3c381052a) (w 0x26342d28b5f024a 0x296c3da89bb1a4e 0x79c0cb80090aea 0x24440ab84fd0246)) (q (w 0xc34568876b1c12 0x345a092c3811452 0x261c5a58adb196e 0x1ae46af81b11972) (w 0x2b460c82e70b02 0x5cc68b41e78702 0x16ac35a882a84cf 0x101c3e287d919da)))))) (q (q (q (q (q (w 0x141c42c885710aa 0x9a402a8bd503ca 0xb9c2c086b91abe 0x2d4c42a880883cb) (w 0x5cc13387d909ca 0x5744c881e5025a 0x33bc35c82e703ce 0x263c0d885811832)) (q (w 0x382448881251972 0x22544c08987052a 0xc7c18680ad0702 0x395a092ca2915a2) (w 0x14140d941e58862 0x2cfa0f3c57f0aee 0x4960928267872a 0x1f8c1e481230781))) (q (q (w 0x3640b4426984ce 0x120406e835503ba 0x26c05082d71652 0x28ec15a8ce5013e) (w 0x48c1e782e30d9a 0x2d3c39d80ad0792 0x376c134826700fa 0xc343a387890f0e)) (q (w 0xe0409287331452 0x242cc898e815b 0x244405681970362 0x99c6ed826908b6) (w 0x1ccc27e81230702 0x2b6092830d1452 0x29206ec5cf02a1 0xc1a092ca3b00f2)))) (q (q (q (w 0x84451140ad815a 0x1af41068dc682a3 0x166c2c98e348423 0xa5610d828484d3) (w 0x396a183c25116d1 0x151c21243c19c5a 0x105460643cf8a36 0x2f72217c691044e)) (q (w 0x6040ee809b05fe 0x127e1938c2485ff 0x1c622bfcc510fc9 0xccc36e45ab8d92) (w 0x1d5453543338976 0x37e22dac4f10a76 0xd5c1a645cf82ea 0x388c0154619863e))) (q (q (w 0xf345fe46dd83a6 0x7b40f8834c879b 0x8ac346828c83e3 0x109431f874e851b) (w 0xf2a31fc4830f12 0xf2e2e9856b091e 0x1eca2b5c75519fd 0xd143c3874f0d52)) (q (w 0xc7c3aa8a7d0032 0x1e1c64647e38ed6 0x1f7c0a983f29013 0xe9c06e81dd012e) (w 0x3743a18b9a81bb 0x146c43680350822 0x23f41d340dd9012 0x3742c9859b18b2))))) (q (q (q (q (w 0x3024051835b1892 0x1d5418f876b1012 0x3742a98da481bb 0xd6c3b587551012) (w 0x264206ec31f0146 0x2ae23efc9931506 0xfec0fc87df0702 0x3746048c490a36)) (q (w 0xfca3efc755063e 0xfca436c09d1b5a 0x7741e580970fc6 0x1dac3aa803510da) (w 0x3024051835b1892 0x164c0b180dd063e 0x23f447b49bb8b36 0x2641e587e3199a))) (q (q (w 0x1dac06e8c49012e 0x166c2c981630eaa 0xf2e18f80a30fbe 0x2841df81831c21) (w 0x16ec4a048fd8ed6 0x215c26685e91246 0x18e424e840b1042 0xe244c84a198c76)) (q (w 0x184c50c89431447 0x4433487870e9e 0xf2c234801f045e 0x15d42c9859b1376) (w 0x65c27e843b0fbe 0x1dac21c8c0903f2 0x30c05d80a70eaa 0xd6c62488fd03ba)))) (q (q (q (w 0x15ac06e831f0146 0x7c2a98042803f 0x1d54051835b1812 0x29044d3401f863e) (w 0xc3448989a91262 0x31ba06ec32b13b6 0x4406e8b030dd6 0xfdc2e9822f187e)) (q (w 0x31243b580970132 0x13cc27a87450ad6 0x28c2a98435003e 0x30fc6bb40dd863e) (w 0x61c47e83f70f66 0x1d143b5809d077e 0x7721e5c4f309ea 0xc7c2a983cb01ba))) (q (q (w 0x37600f856b1892 0x8bc1e5c30d0b5d 0x31241e545af9892 0x33343d185388fbf) (w 0x58c2788a7d07ea 0x7745c980dd012e 0x31243b5831f0eaa 0x16bc1a283bf06b6)) (q (w 0x226a06ec7df172a 0x73450f8bad0702 0xefc1de8c4901ba 0x2aa4717823881bb) (w 0x5bc0aa8013002e 0x120c242859b0952 0x16bc06e8a93084a 0x3761df83bd0ad6)))))))) (q (q (q (q (q (q (q (w 0x1d545ca8b4f07e9 0x1ecc2cd853682c7 0x8e40b28e7a868b 0x299c6048cff0fc6) (w 0x1a8c00b8013001a 0x1d543c3874f0d5a 0x643b584f5063e 0x1c4a29bc59b0b26)) (q (w 0x1aa462280c10186 0x20243a786930d46 0x1dac00880310f0e 0xc7c604859b0b26) (w 0x7ca3f1c75519fe 0x2643f141f39c86 0x13c428c853d001a 0xc7c60480350eaa))) (q (q (w 0x2efc355825e8fc7 0x13c43a786a90fc6 0x12242cb876b1892 0xc4005800d0eaa) (w 0x443c3831f1812 0xd1212fc59b0b26 0x16bc60443458b26 0x391c47b45af863e)) (q (w 0x16be62485af0d57 0x14dc2d78b950795 0x31242c985970ba6 0x13d45c5819a8a6f) (w 0x2dc415382211382 0x1dac62483a70a6e 0x1d5418f8c090b36 0xe0462c419b8b26)))) (q (q (q (w 0x3124153c7871bb6 0xdea29bc59b0b26 0x5a453e83550062 0xd140c3818d0322) (w 0x14dc0cd809d077e 0xc7c604876b0eaa 0x166c2c982a68337 0x270412f86aa854f)) (q (w 0x164c62482a7074e 0x30240cd84f103e6 0x1d5418f876b0b36 0x1a8c3568e7a84bf) (w 0x29f43a7823902ca 0x6408b87871382 0x97c00680131b5a 0x33fc0cd84f103e6))) (q (q (w 0x1dac18f87551812 0x37520b2c59b0b26 0x2cda0cdc31f06b2 0x333404b809d03ba) (w 0x13cc1e58b95169e 0xc7c3aa874509ea 0xd6c0b2876b1892 0x1aa45df87b283e7)) (q (w 0x174c0aa83a70026 0x1b946ec425f8ed6 0x123c0a98a2d0916 0x1dac18f874f04be) (w 0x1e1c00c815484bf 0x5c403c825f0f12 0x302400f886d02da 0x1d5428d831f172a))))) (q (q (q (q (w 0x104422e83cb02ca 0x146c28b8553082e 0xd6c0f981650eaa 0x304092401f9892) (w 0x3740ee8bf30136 0xc7c3ca81710472 0xd6c1ac81651892 0x21b424289b5067e)) (q (w 0x14f4549831f084a 0x5943aa851b0a2e 0xcfa0eec01f09e2 0xc7c0ee8035806a) (w 0x13c40b287550a36 0x6040aa41dd803e 0x1094241816f02e2 0x2a4c0ee8017001e))) (q (q (w 0x13c428d85170a7a 0x7e0b28755003e 0x2fcc0aa80dd02d9 0x13d42798ccd013a) (w 0xc7c3aa87950e8a 0xd520c0c1650ed6 0x17d400980a51a5e 0x5540e680dd0c0a)) (q (w 0x21b40b781711b02 0x146c535863f1526 0x1dac18f87550302 0x3762da835b02ca) (w 0x2c0c43b8a8310f5 0x33341d38163008e 0x29ac56b84f509e6 0x2e5c208854707f6)))) (q (q (q (w 0x30240fc822f01ba 0xc7c3aa87df172a 0x7e00f81650ed6 0xf2a06ec22107ed) (w 0x7e624801f16e2 0xcea06ec23501b9 0x58e3aa831f003e 0x5960b781b902a9)) (q (w 0x269c49882051225 0x7766e981408303 0x7ce3aa857f19d5 0x2742066c0cd0e5d) (w 0x924178425f8d1a 0x120c24786d0854f 0x5c417f8cd085e3 0xbfe03d8957045e))) (q (q (w 0xd1618f835915c5 0x1c5a1bdc5ad0a51 0x1ddc69a445d89ba 0x15fe19088f68a6f) (w 0x100a2d7c321158d 0x2f4234440381e2 0x319407281e68b6b 0x79e33d8891188e)) (q (w 0x8f40fa8cfd0cad 0x10d231fc7330e6a 0x6bc096452b8a56 0xfdc28946a380a2) (w 0x6c008801907e6 0x28cc4d344918922 0xfd2354c9131352 0x1a3c6358b110436)))))) (q (q (q (q (q (w 0x1e1c37646ab9002 0x105c2088e2a8d5b 0x1bb63a683a68da3 0x399a3bbc1d107d1) (w 0x42c29a47df876e 0x21fc434410b89f2 0x8b402d47e38d0e 0xc4c3c0872e80b7)) (q (w 0x12ac21343138092 0x15b45b344278066 0x200602a851c8957 0xa7247ec61f1669) (w 0x1ec15c82b7059e 0xc8c19088f70796 0x7346104957867e 0x303c3c88a1c9377))) (q (q (w 0x1c344b349d181e6 0x381c4a6853f13b7 0x20263b388089433 0x287e55c81f91811) (w 0xac516c16312cd 0x176c50c89a30ebe 0x23da50cce07129a 0x1d343aa8b95169e)) (q (w 0x28b44d54a4189ea 0xa7c1e54a2d8eb6 0x18f468d8c2694b7 0x146c22b855e955f) (w 0x1b7c38844578a2e 0x6bc667455f8d0a 0x268c56c8a630752 0x157c50f83fb1612)))) (q (q (q (w 0x15d42cd859318b2 0x22644cb843b08ae 0x115e5168ca50eaa 0x14c1d08c631741) (w 0x8f415f842906aa 0x9bc3b8811715ea 0x10c02a8d7b0aa6 0x1aec60e84571336)) (q (w 0x1ef455786b30d6a 0xdbc00f8dad1356 0x23dc33c8a670646 0x8c4117877b134e) (w 0x2904668897f03f2 0x28b452d8931172a 0x265c3aa8a1911a2 0x253413188991136))) (q (q (w 0x353a00fc5db1c0e 0x34ea1b7c85d0802 0x176c4d5875b0056 0x17a4059827288af) (w 0x354a2afc1af009e 0x16046678c63033e 0x1e64160893a9433 0x18d42af8a1908f6)) (q (w 0x217429b836f1a9e 0x115c4d386791122 0x1dd401588d10d72 0x26744cb89ab0eb6) (w 0x381c4a682631132 0x7c4d085810bb6 0x21640938cd28057 0x8fc51387c5192a))))) (q (q (q (q (w 0x157c35c826b04e6 0x32545af85bc847f 0xb062f185e9024e 0x20740f58319073d) (w 0x133442c88570f8a 0xaf415f826f0582 0x157c35c808f047e 0x67c669408f8b02)) (q (w 0x205440c87d91086 0x17a40cf82c083d7 0x1f640938cd4847f 0x13346408855192a) (w 0x7ac1778273047e 0x18bc31a855f011e 0x160433c86b91a9e 0x7ac69d89a683d7))) (q (q (w 0x22644ce899711a2 0x7c4d0826302ae 0x1e54703894d053e 0x1a2c1d741eb8056) (w 0x39e40dc8036847f 0x1ada15ec05f045e 0x7c447b42c1977e 0x1dac5df82c1066e)) (q (w 0xaf44b3889b06b6 0x7c2ed81eb148e 0xac703894d0d66 0x8fc4d3402b9336) (w 0x82c6018b4683d7 0x7c4d085810812 0x1aec015423f8cf2 0x25340f586b5047e)))) (q (q (q (w 0x201a015c99b1c0e 0x29bc0b241eb84c6 0xbc03d8037091e 0x1d2c47b864b12ae) (w 0x375c0f5815d0b5e 0x7c2ed87530462 0x3e201bce07129a 0x3e62c081570246)) (q (w 0x22443c686b906dd 0xdc4d380f911a2 0x26744cb802b0cfa 0x26842c08e071132) (w 0x35ea015c6b3003e 0xf2a01bc2a3054a 0x1dec4bf402b8056 0xac00f89a1186a))) (q (q (w 0x1f1c69f8524803f 0x3e65968d108057 0x59636186c90021 0xe1c0f6833712c1) (w 0x2f341a582fd04ba 0xd5c510896083d7 0x34cc712423f8792 0xbcc510896103d6)) (q (w 0xf2445f8bcd1326 0x27f411f8591039e 0x97464941eb8b2e 0x28844b08cd70982) (w 0x5a462280d9002e 0xecc5b6807907d2 0x8fc0f583b5161e 0xf2445f859713fa))))))) (w 0x1eb839e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,990908476992716841),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,864777446627999785),(21,88307766451035721956619804146478763089494162549030916),(26,1098986623121899653),(27,490932494578032665),(32,531481937547378695),(33,73752887684684622807498917),(36,974901),(41,3837359656632314044433),(43,240188176051341563911030865924),(44,7969822190145161535621),(45,70126147015730145602445445),(53,756688309946753156),(54,900803498022609028),(55,900812294115631236),(56,900812294652502148),(59,990898031430869125),(64,12953501853),(67,7563944286425543966854),(68,572010484829167641),(71,28498636151716448072730034824602387247632840894203171673407773084565540749316),(74,14942214005766452543494),(81,117110337872050),(82,95668115996806),(84,3579091706258489786385),(86,5704785945),(95,8781713156152967176329),(98,9445804952208547651729),(102,4501537032622733172755),(105,529870376669163829950157144080),(109,76775201828336747751743524),(110,8449559144797226287238),(115,50583239565331),(116,184665178854596613),(123,515043811100873989199422914694),(124,73752924587170621149184163),(127,481942341511651369),(130,15033958496),(131,1252047977422446610),(133,9076770979995400216723),(138,12349513765),(141,819742003801809042),(142,963857191877664914),(143,1099004215307944099),(144,963870386419851410),(146,584378427197184580958391869574),(154,455617249196601954610082660485),(165,6789217030038277103708),(166,10404391531424638001170),(168,119989614136321549866778630),(172,53332622417941),(173,628947897159989207148361072787),(174,125906229543085),(177,1148535015250239645),(178,130307497607301),(185,53332488216599),(187,572024230804463647),(189,7895737939986469216326),(191,34636696854548),(192,8412580083309285474341),(197,860275500295274636),(205,1098978926540431493),(206,69217681669002059599462444),(208,14227767361),(212,1031424382374027410),(213,7969961814379738636420),(214,8523792463),(217,17282012691426659095524608977703845892),(219,4501537034272000925731),(237,1031423831544315944),(238,65289890294415920385376392),(240,468400752277348360),(241,63170211452542002473017369),(242,6612335433154843671788973482876936),(243,2048763556028991764263686665084934),(244,127008962420909),(245,569520428302958425269303746662),(248,9076653869361651818659),(249,64382421166454404337205288),(250,126455314186407),(251,51683154108442),(257,3837138964855463813125),(264,463926291855745069),(266,486447590608248900),(290,1324083581899038754),(291,1324114368627269666),(293,9076870068535265927331),(301,819750800968704162),(302,1035923583082487970),(303,9445764404414980137129),(304,1035927981531652258),(306,1324083581831913481),(307,1278017),(308,8634085154322931490912),(310,4095645584566042001416),(326,8449437547608025669768),(327,252559716987517331320455872516),(328,454896001111892003),(329,3837107434709732958216),(330,70126146975193350909771939),(339,55617339989819574940057736),(340,9371761233896007516225),(341,51682885673030),(353,116561655931021),(355,125906430894124),(361,9445602261633181343881),(362,53331616079897),(364,72242025639115965536231564),(365,139646432976949),(374,10201079832),(376,130307430506668),(378,963835197752254543),(383,4949462606926611877581844045299845),(385,130307497607226),(387,1148544911861538985),(390,1409089),(393,572011034249224245),(394,14647012061241271173124),(395,454892702174224403),(397,4501537032622934810643),(398,869290396399935622),(404,619044377583661507287331553460),(409,38085258972452033805811718),(411,12349513892),(416,1040457422434017446),(418,1099004215442186409),(421,855785096552431766),(425,69822587350213336656715910),(439,166075077070097017428718789764038866812932),(442,3984965149814021595204),(443,633902075020948267349203140680),(444,1044961020786155693),(445,4686004472810408820758),(455,9371774751293033300094),(467,75566940623005555088785586),(469,572022027821768727),(472,50583642480660),(480,604185469892033728732838142157),(481,8412616112100734443564),(485,1573036),(486,1582183943433644796783006824136710),(487,4949472511959116614962037816656004),(490,8707655931444424056965),(493,12215287853),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(511,572010485097603104),(513,414377899861417989),(514,53332018757652),(517,11953868503918762827780),(518,11953940561512800755716),(519,11953940565911115702276),(521,1099004218328064201),(528,1026937276964864197),(529,954875284611965060),(530,1026932878649892996),(531,125358554259597),(534,179226167279687),(535,1031441426146500777),(536,179227241136199),(538,14362935495),(539,15436677319),(540,15436792007),(542,15301640257),(543,1062977069368344687),(552,55617265910073566033616981),(553,119311374540937),(554,73751559365971334055436440),(556,1062977070777671843),(557,1098978926540464297),(558,9445804950007443751057),(559,1148524020200898694),(560,73751264213560903659257896),(565,3837377684775725506565),(573,499956736397221924),(574,14942340130748496445506),(575,7932955736791659724953),(576,923326993851793540),(579,106115020169253),(580,134152700993689),(581,986377388634980484),(582,1058434982672908420),(584,73753109063630655013429452),(587,64877494984711),(589,33551602663442038795665414),(591,9076766462650938220691),(593,1153052361323290800),(594,1153052362061488304),(597,14966546578),(600,9445804948358646309065),(601,56631627194404),(606,1098978926540390553),(607,74355727132375418844422291),(608,106115020202153),(609,116556755902488),(612,18445188629502782599727253331441336326),(614,1513254010118275088),(615,609133602644441523639749345288),(618,75566940623001156840734867),(619,1153052360249286801),(624,1008921229187940496),(630,972888033719558289),(631,1825629815405912092242252031639556),(640,609136625549358428175966994597),(646,445906946349367316),(650,120960776315076),(654,382835107532316680),(661,122610110759111),(664,999917878962077846),(667,7181475932),(686,69823399088026170202333318),(687,31435650392684366317953041),(689,9076793500193768792262),(693,117110270763177),(701,572010485097168925),(703,7084364974253111541824),(710,2150173130585465956269840052797468),(719,123160135106716),(720,995415378645057565),(721,77682560577619534917451926),(725,9445777926760882086064),(727,134152566710435),(730,70125372288515545213837457),(733,468429893160771625),(742,1108014716520554662),(743,34636696854536),(745,1008928926708973726),(746,1144037465621479582),(747,1144037465621446814),(748,1144036915530088606),(765,70125372288515545213771921),(766,1026930678417760325),(768,47834460299289),(780,9076667383459068944550),(789,1103508359388889140),(793,1153027619828375712),(799,40712394601480848299513887934869463138),(803,8707903660212067082409),(806,1062977070777794724),(816,1071984270166769830),(818,120960574849203),(823,56631627194409),(833,8523427187535832834217),(844,499958389490360388),(845,58337054090504974547550261),(846,486445941139406884),(849,436889297707253777),(852,69521647207922283781292077),(853,567044850271465209527587250322),(854,9445881518899972260015),(855,486444290798067732),(859,855784546662293651),(860,50583239335955),(864,105011884245086),(871,1031441426414936227),(872,8634058128326315778182),(875,1031443076219551945),(877,1648378493627318318),(878,76773209737630265895862390),(886,75566940623005555088842956),(887,9445881521098727104687),(888,1144045712696983726),(895,604185469892033728732838142116),(896,1031430429688012966),(899,1067481769849749549),(902,972895729294418073),(912,57430765657765662059315344),(915,69825297104947),(917,486445941139071012),(926,1112518865903722660),(953,184665178586136593),(955,9445602261634255102097),(958,53332622581777),(962,4990047236500343923828957760905298),(974,8449581680390435315910),(975,468414498119122961),(976,604179726793211598816805068946),(983,1153061708313116862),(984,62870636635070971071570060),(991,747946131526361692699946388740031140545302907005479993348),(992,14352044320389790793794),(993,14499438098204019703812),(994,14647012050793696116740),(996,14794586003383372529668),(997,14794766178158820032578),(998,14610172612439680614406),(999,15089733908562725355524),(1000,15089787958356128956422),(1001,35667370430758769427734575),(1003,3219725),(1005,14462598659850004201478),(1006,11602029752402043787644045980056605914803732529156),(1007,9408807857626910466201),(1008,572024230268117079),(1009,8523251547150365360297),(1010,815242252061605928),(1011,3219733),(1014,999917878961954963),(1016,3350807),(1017,3219739),(1019,455617247499271786557034127433),(1020,1947304459941199242945950717706246),(1021,3318049),(1022,3350817),(1023,8707908163813036957892),(1024,3136275284443231682585),(1025,3350821),(1026,3187007),(1028,9408938485109069856946),(1029,887309743919513732),(1031,3350823),(1032,990887036516016261),(1033,8523364153085176242329),(1037,12064458881523320717328),(1038,3219773),(1040,3219781),(1044,3350845),(1045,14499618272979467206722),(1046,172883715516359266756832274683508545830942),(1047,193137991266184144307630505990),(1048,116561118134331),(1049,3350847),(1050,89070240825351),(1052,3252551),(1053,3252549),(1054,9076622342513851834518),(1058,3285319),(1059,40878710350326970631920519491712385170),(1060,269902968788186869195566759980),(1061,33551602663466231138893870),(1062,14610298737421724516418),(1063,3837251568591855493145),(1064,89070240825423),(1065,15053020595190753755202),(1069,1182071540368334500109677942478795286432129030),(1070,67076987985997),(1071,900808995714924616),(1072,774708206148550700),(1073,8449590665596907053196),(1074,69822587350213885338714246),(1076,8523251547150365376681),(1077,125357748199527),(1078,63475874371180876157657220),(1080,1144003375592931454),(1083,1026909785281298532),(1084,729668911339962396),(1085,1035916984536039526),(1087,70126220762173494709846185),(1089,963859390498111574),(1096,3837377677625947004933),(1099,129208120172745),(1102,954852191243370580),(1104,126456052408487),(1106,810737003167514676),(1107,3984965149811403989012),(1108,4686004472810408919062),(1109,905319193217540233),(1111,38387305919409498479984711),(1112,16577372324),(1117,97318121750662),(1130,729666712316706840),(1133,7121298997547969519769),(1147,864780198695960640),(1149,386269332112014665571836854288),(1150,9003074084491282948260),(1163,819754649326493842),(1166,57430765657770610398552216),(1178,73752592523240602730545284),(1192,1053962173800874068),(1205,138003206545604),(1208,4353895523839958990921),(1217,53199119357142800555049013),(1220,477897147441575265350059556917),(1228,8707894651364685938852),(1231,7859177766045869088832),(1239,1157546614833447068),(1240,74356907728502485467472022),(1241,4501537037571811065906),(1242,1099008615502201037),(1244,8449599696438547857609),(1245,1013430874048536721),(1246,7416383839136856023180),(1248,75566940582470409327886514),(1250,67103352950441143751065734),(1252,1013416031782543520),(1254,124809335472341),(1256,3837377677626752401433),(1261,7969961819327675179072),(1264,1031445275444158665),(1266,12953501724),(1268,896273505350877192),(1270,756693258285949060),(1272,382835108740366361),(1274,15436791927),(1280,11274821672),(1290,12080128052),(1291,454914145604223049),(1292,172881056634385093907848022875937538441222),(1293,8523224525002375504008),(1294,3984965149811403948052),(1296,121501739647029),(1297,15301640237),(1298,436871705521209361),(1299,2150158270771006118228631549427716),(1300,1474625),(1301,4353900032388126613551),(1303,1026915284316102803),(1304,3984965149814423920681),(1305,486445391383207977),(1306,9445602264933125718185),(1307,8560226109437932511365),(1308,13422362689),(1309,8707917141872414662796),(1310,1099005318040756393),(1311,1044961022799421613),(1313,1153027620231028896),(1314,1491067),(1316,109962706092085),(1317,53332622442525),(1318,13422362677),(1319,15906611322),(1320,47834460299284),(1321,126457260343401),(1322,1098999269854716051),(1323,9076798002144061595846),(1324,109964048269357),(1325,1572909),(1326,75566055071195379099230367),(1327,9076798002144061595798),(1328,1004372544080232558),(1329,572010485164728352),(1330,7969961814929763090585),(1331,134152768102547),(1332,968391031162069145),(1333,9003024536647971258525),(1334,1098997070630109253),(1335,129207650459860),(1336,2150158270771006118235229424582662),(1337,9445804950007913652393),(1338,12886278184),(1339,833265447134036008),(1340,1049449226176331828),(1341,89070240825402),(1342,959364587500781715),(1343,954858789118541908),(1344,9003033546046450606276),(1345,56631627382820),(1346,32947065962176272769777685),(1347,8412530542063915925548),(1348,972878685253345416),(1349,97318120980524),(1350,7121258459103539544200),(1351,1031445275377049801),(1352,117660629778485),(1353,125357748953229),(1354,69218973125745250625945734),(1355,9002970490153102508185),(1356,14362001473),(1357,1098999270056067285),(1358,125906430894243),(1359,454914145604149284),(1360,869292046204256390),(1361,8560158545546373832840),(1362,7121271975400382447766),(1363,74355727132375418508853392),(1364,105015240040582),(1365,12886179893),(1366,869295345141883030),(1367,604179122219364580645621506084),(1368,574469467638996418572978274436),(1369,9445881521099196866743),(1370,9076626847213192241302),(1371,8560320698775009566884),(1373,8560158544446727987336),(1374,1098997070629994643),(1375,207996898847158477818741964804),(1376,8523368657784919367830),(1377,9408668240540568117401),(1378,905323042515001497),(1380,9003074085041173471428),(1381,12885426205),(1382,1031425481348817032),(1383,8560118008751278309512),(1384,1491009),(1385,1148524020670529670),(1386,12081004609),(1387,138003475005653),(1388,572024229395619902),(1391,12886310965),(1392,9408708773487305965718),(1394,1008899235531980865),(1395,117659959255191),(1396,463922444504834121),(1397,8523395679382683590806),(1398,572024230804963375),(1399,8707908163813708046537),(1400,9076798002144061079635),(1401,51682885672982),(1402,9371954913971772252307),(1403,1026943871617933408),(1404,212945635287622766310694371332),(1405,59380540940324),(1406,8523364151435908800665),(1407,633902378359527612239668691078),(1408,106114751643782),(1410,1099007517265797316),(1411,122608365330550),(1413,1108014716520554694),(1414,125907034874025),(1415,869299743725060230),(1416,8560320698775009304709),(1417,1040457422299799716),(1418,73752924596188818204934349),(1419,122604070289470),(1420,1004400035360940166),(1421,64683877601354501627150358),(1422,9445602264932320223377),(1423,7932928714643804045465),(1424,7933005281335362977945),(1425,628911625031406149845175746576),(1426,328785314464317460),(1427,14631002263),(1428,15704875175),(1429,9261256435132012273865),(1430,1067479020399337635),(1431,7342556307352338620514),(1432,455615133428830169469295992983),(1433,1098999269854716083),(1436,17047535735),(1437,990898031430934668),(1438,328785314934104084),(1440,3578997135614385790996),(1441,74357940935343790536409266),(1442,454914145604149268),(1443,3837377677627759034388),(1444,3726679198787327729689),(1447,1098977826827509893),(1448,486445941273698372),(1449,50583374045252),(1450,968375087236694163),(1451,3579051196402905620505),(1452,1099008066954502308),(1453,70125667490469417988964485),(1454,549494686386659373),(1455,50583374045204),(1456,9003042533452146950277),(1457,968371786755547283),(1458,7969961814929762885768),(1461,531485236082286662),(1462,869292046472691846),(1463,463926292795432998),(1464,1031441424938606765),(1465,414377898519330836),(1466,486445391383535689),(1467,59379802611732),(1468,1031419433027993733),(1469,633895425966095133300089233584),(1470,9261121310098747441318),(1471,106115020169380),(1472,1098997070629994675),(1473,7969952814327645249700),(1474,9039760381214232821926),(1475,17046683713),(1476,17047224446),(1478,17046683701),(1479,17047126142),(1480,1144008871808704613),(1482,117110136479907),(1484,7969817698090406273160),(1485,1148544913740734662),(1486,70125113957525223174881433),(1487,53331682893845),(1488,69826907979838),(1489,15435874369),(1490,70125113957525223174881425),(1491,905324691513983121),(1492,8781695141208057897161),(1493,250093812170447533423001124868),(1494,95668115996730),(1495,140203236565190),(1496,468429892825415716),(1497,7969898764534040232089),(1498,531472590490353686),(1499,67626139820100),(1500,604184865318429938479321612420),(1501,11274723368),(1502,65289927187904618030112904),(1503,1148522920622030982),(1504,436896998315434013),(1505,414379000178384921),(1506,8671001134076987064454),(1507,8560284664479895593158),(1508,144128933380644872),(1509,1076465322825826422),(1511,468418894219214865),(1512,74355948497810652570968233),(1513,6789226065828122878088),(1514,3837377677628765667349),(1515,887268507200036900),(1516,8560262142083443769353),(1517,9445602257235738886297),(1519,9445881510651823202480),(1520,1013416031379914912),(1521,10469416988),(1522,1278005),(1523,609138438938087832521166962710),(1524,9408663734191557648528),(1525,8191327264457341984921),(1526,11543158828),(1527,17047142519),(1528,9445881511203122495678),(1530,99517413531801),(1531,8523395679932774949014),(1532,1105973),(1533,1044961020786090153),(1534,1582186419313723367543556622385158),(1535,9445602261633785397393),(1536,1490997),(1537,31435797966661147397750805),(1538,2576128491667288936085706539925510),(1539,633883637500336694137533497496),(1540,117110136520868),(1541,1031445275242553477),(1542,1044961020786090148),(1543,414377898519330841),(1544,532372554352735999789439778950),(1545,9445602264933259804825),(1546,7971242015575308086645525475139590),(1547,69825498636350),(1548,436884902143983641),(1549,1148524020201087152),(1550,97318390186118),(1551,11990680904179520684036),(1553,35667370430758769427931209),(1555,8523710556),(1556,8449410519962276364451),(1557,436895896656183316),(1558,15033172021),(1559,486444290798067748),(1560,3984951630217771032612),(1561,3837377677628564643910),(1562,67077457846357),(1564,11342651457),(1565,1058471818326024355),(1566,1148553157863170223),(1568,604186074354943536047022768328),(1569,92919000735788),(1571,3726656680789190975524),(1572,117110941868213),(1573,1044962120432017571),(1575,9408708773487305949344),(1576,117110337872019),(1577,128657491853370),(1578,1098979476296278179),(1579,7896021707999243059265),(1580,1053962173263904832),(1581,1053962173263806516),(1582,1098979476296204435),(1583,3837107435809445978117),(1584,436871705521192977),(1585,2576128492272046993798200480104454),(1587,7084364968756828586048),(1588,53199119402182096639008866),(1590,463926292661215268),(1592,1098978926540431524),(1593,572010484828979259),(1594,4990042272649342409390900605296790),(1595,436895898602283033),(1596,128657491853494),(1597,9002970490153102155909),(1598,69822255308815611099938950),(1599,572010484829003835),(1600,262470492148165809933201719312),(1601,572022031244836955),(1603,117659824472129),(1604,1677885447),(1605,609123930057148783290159931400),(1607,40878588658345829868817308748528033828),(1608,9003074084491283243209),(1611,9372044967270675587198),(1612,9445602261084834889862),(1613,1053962173263708200),(1614,101167217877125),(1616,531476438915391558),(1617,125906430894213),(1618,572022030372134943),(1619,2474746156930573076588095393259541),(1620,135802639523993),(1622,12148170884),(1623,122602056712224),(1626,427859558866821140),(1628,292768063391211537),(1629,4686004451915929427988),(1630,89070643503128),(1631,5704802324),(1632,105784551419031454325391380),(1633,3837233542096906035205),(1634,490942942623146004),(1637,11145265872909527110849665386693454350641667293188),(1639,172881056634402425068398018199786461724678),(1640,9002875898615794270360),(1641,101553347930352102320373776),(1643,134153372098741),(1644,2147688455),(1645,633883637574137179581516587142),(1646,572022030372397118),(1647,3837251552646923583513),(1649,1040435979809480854),(1652,1040457422299799725),(1653,1098984424232886436),(1654,486445941138989091),(1655,382828510462550021),(1656,1031415034175504428),(1657,12886392885),(1659,328785314866995220),(1660,184663529318678545),(1664,1148524020133961878),(1665,1148524020133961894),(1666,436895896656183321),(1667,6161744005855139651654),(1668,6494037635399687618700),(1670,3837377657284981891077),(1673,807172572763133262769930436646),(1674,74356059178275094559613072),(1675,25994783020972103023345680),(1676,1098984424098644121),(1678,9408938480160462266546),(1679,564532698138107373520033136656),(1680,3984965149812410720297),(1681,17614096571487847502423012084151386128),(1682,486445941139406916),(1683,1153061708850094302),(1684,6571748327399428433339004699746324),(1685,1026937274548166740),(1686,6174711875),(1688,6510313551),(1689,477900170198904720785665007750),(1691,3837283095438648746009),(1692,990910679573217461),(1694,12886376512),(1696,6107603012),(1697,58337459990911849834709055),(1698,125907034890421),(1699,1112523262876360900),(1700,118780098020886115820675078),(1702,84023517447329088113098760),(1703,141574247866755143292279379746247659274244),(1704,995412078766850101),(1706,14905257468874591666192),(1707,1031425481885761709),(1708,98966247530520),(1709,6789217030038277103684),(1710,1071984270166646947),(1712,1071983718397567139),(1713,99517815881786),(1714,7896021708000048857174),(1715,1053967671761666148),(1716,1153061709118496927),(1718,477900472245684997228256264279),(1719,1098984424098439315),(1720,69823915659915026832359586),(1722,1026919682362613907),(1724,1026937276964839561),(1725,328789163828871193),(1726,1040432681274597526),(1728,117658147291287),(1729,60755311661705892692476038),(1730,58337681387912967446831238),(1731,117656267997263),(1732,7084364974254185283648),(1733,4686022498754461417503),(1734,1148555360443310255),(1735,783714856385847430),(1736,7969822195093433688209),(1737,70124486763723117422739619),(1738,9445777915215808602288),(1739,70126146975193350909526149),(1740,572024229798092847),(1741,12081004603),(1742,8560118009301034123397),(1743,53331682893849),(1744,1107986675685277831),(1745,9002875898615525736489),(1747,7785341243557791547526),(1748,77380661164109754017226886),(1749,69826908110942),(1750,945856537733341331),(1751,6789163013784072274065),(1752,9076626847213796245663),(1753,729668911339962433),(1754,1153051262548844593),(1755,8486533699388278882348),(1756,999917328065290387),(1757,98967321321512),(1758,819750800968704165),(1759,70125077104573321095487640),(1760,70125113998062017867710609),(1761,1040457421293019305),(1762,1053962173263970376),(1764,1144042962843959422),(1765,3837377684774920298501),(1766,1153052362061512813),(1767,1053962173263577112),(1768,900812295256481924),(1771,134152566636691),(1774,3837359656632313913361),(1775,1031449123533430937),(1776,74356059205296692592320662),(1777,633902377916810274564417790120),(1778,119988322805682997972582406),(1779,828761847036739624),(1780,968374536876777616),(1781,1153061708313092311),(1782,1252047977422446613),(1783,1026919682362122292),(1784,121508987576373),(1786,1099007517265797284),(1787,1490989),(1790,104465954168967),(1794,60453338465722317271195801),(1795,1572917),(1796,100617462063273),(1797,83015275585544),(1798,128657491853377),(1799,9445881513402145833161),(1801,14227767349),(1802,128657491853357),(1803,534852968530387177594783252633),(1804,5071211541165355067697819817230470),(1805,633895425966095133299619405969),(1806,9408879927316784357544),(1807,75566940623002805772632227),(1808,12953501749),(1809,869290396399902854),(1811,9002875898615794171941),(1812,14362001461),(1814,1053968221517553861),(1816,468429893161033796),(1817,125357748199465),(1818,1053965472738410592),(1819,15301640245),(1820,15435874357),(1821,8707894651364685750405),(1822,4362403864),(1823,1031443076219551877),(1824,69822587350204539489927302),(1825,140204578537635),(1826,10200981528),(1827,89070240825409),(1828,7822234731705210650708),(1829,887299847174111366),(1830,2576168112700570624422408457125954),(1831,900812295524974729),(1832,604186074318050032504494243974),(1833,1031445275444158597),(1834,3837377681477190885412),(1836,117655663714311),(1838,1022438076189417653),(1839,123157382692929),(1840,1573044),(1842,69826908110910),(1844,9445804936813304217769),(1846,7416487432919978786868),(1847,123155772080193),(1848,139648446742593),(1849,572010484829167638),(1850,584377823914875376269286883422),(1851,117110270763161),(1854,8449387998665067561094),(1857,138000857448612),(1858,60755274759210546018631814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac4dd8b0f1391 0x21ea0f5c1cf117e 0xd3a11fc22f043a 0xc7c00b810918ea) (w 0x2e8c4d442a386b6 0xc7c1ab8a64854b 0x335c15242bd854a 0x1cdc58b85388583)) (q (w 0xaf42a284370582 0x11fc1d087710222 0x2ce4509831f06ae 0xa9215ec2a50fbe) (w 0x11ec42543199892 0x88c1c48944875f 0x7ac50544579326 0xe241b78a19128a))) (q (q (w 0x242ba86b90a6e 0x217423d89070396 0x19e444887990716 0x22f40fc8457124e) (w 0xc644fe89ef138e 0xe8431582bd11ca 0x22fc58780a71672 0xedc50989930ef6)) (q (w 0xcdc19582c1054a 0xcda15ec2a506ae 0x264a160c2a506ae 0xb0411f89450712) (w 0xd5c3b882bd093e 0x23c01542bd854a 0x14dc204862f0abe 0x6dc4728b6d1ada)))) (q (q (q (w 0x160461a8e550a0e 0x217427282a31b5a 0x1cc439b8a0b0cf2 0x7ac507892713fa) (w 0x8fc1118c4914ce 0xe2c4a289071b6e 0x271c45f88bd0712 0xd5c1e4832b13de)) (q (w 0xaf44fa8a05054a 0xae16081f90ef6 0xfa41f183b51541 0x7ae3988cd6811f) (w 0x17a2015c02b1325 0x73c5f0423f8996 0xaf63598c26854b 0x81434e42c18aea))) (q (q (w 0x115e33c83198d7a 0x16142f481af0fa1 0x16a42d884c91096 0x1e4a264c6db10ea) (w 0x25ea2dec7790af2 0x1a2c577402b8056 0x1e3635e8c2e8c57 0x145a3e3c4e5142d)) (q (w 0x25823ecc4f10a7e 0xa52015c02b1c72 0x1746cb42498492 0x388c61e8be8852b) (w 0x1edc627876b163a 0x2ef2403c35d0616 0x54442648158a8a 0x388c0998aac82a3))))) (q (q (q (q (w 0x25c04f8bac8267 0x58c6d94819813a 0x23dc1e280ad14fe 0xd546d08cbd06ae) (w 0x1140098cad107a 0x25c02380150016 0x20f6449809f013a 0x20f4421c387111d)) (q (w 0xe2c43c483d9032 0x5400580131097 0xd5c42148759032 0x222a421c8931032) (w 0x22dc15283050712 0x21d43b888b315b2 0x11c421834b0742 0x1dac4618781008a))) (q (q (w 0x116449883d1032 0x29ac5b88493079d 0x21e44308c050b2e 0xdfc1be8cb914fe) (w 0xd6465e8887015a 0x1b545fc888f06b6 0x36643cc879b116e 0x25c44f803918fe)) (q (w 0xac3ac873f0e62 0x1e043b888b30ede 0x4c00588f70746 0xf146fe88c3002a) (w 0x20f43b5809d008a 0x2e449809f1032 0x17a2009c84b14f5 0xa431b4015835e)))) (q (q (q (w 0x6bc054403995f6 0xcdc111830c808b 0x2ac137404786ce 0x15f41d8409784d6) (w 0x27e361870e813b 0xaa054c67f0055 0x193c21b40ab9436 0xc3632786f0854b)) (q (w 0xaa1bec64f0871 0x1894015437f8c3e 0xf16372802a8747 0xaa1e7c65d0055) (w 0x197c01544378cc6 0x124e330802a8873 0x98230fc6670055 0x193c12e42618c9e))) (q (q (w 0x189632788a084bb 0xaa32ec6850055 0x1dbc015465f8d02 0x198e32786928cc3) (w 0xaa333c6890055 0x1db4015467f8d0e 0x1a163b3802a8d03 0xaa128c2510055)) (q (w 0x1b7c01546278c4e 0x1a26375802a8d0f 0xaa349c6e70055 0x95c01544338866) (w 0x93e127802a84af 0xaa12cc2590055 0x2b04015425584aa 0xd061a0802a8dbf)))))) (q (q (q (q (q (w 0xaa372cb130055 0x191c01546e797be 0x1bae3278a528c8f 0xaa378cc8f0055) (w 0x358401547679aba 0x1dbe648802a8edb 0xaa40cc8650055 0x2ebc01547858f0a)) (q (w 0x210e6b4802a907b 0xaa425cb590055 0x225c01545cd8b9a 0x21d66b8802a90cb) (w 0xaa43dcce30055 0x2ea4015488797e2 0x223e57f802a9117 0xaa0f4c1e90055))) (q (q (w 0x2bf401546ef8dde 0x225e575802a9127 0xaa44dcde30055 0x211c015455d8aba) (w 0x227e674802a908f 0x7d2450cbf70055 0x312c01541f58c9e 0x22de70e802a9167)) (q (w 0xaa45ecb9b0055 0x2b2401548bf9c1e 0x2396720802a9187 0xaa483cc7d0055) (w 0x21fc0154927947a 0x1a0e341802a90ff 0xaa1a9c3530055 0x204c015493b9afa)))) (q (q (q (w 0x1406280802a9027 0xaa4a2cdc30055 0x2f9c015486990d2 0x92e125802a92af) (w 0xaa4b0ce510055 0xc1c015497b9616 0x1f8e3f1802a860f 0xaa354c64f0d51)) (q (w 0x193c31f48099012 0xae47e802a8c7f 0x17ea151c64f0545 0x14ba2fdc69109ba) (w 0x5dc2f2464f8a7a 0x27944b348fd8b62 0xf601e8af89327 0x224404e86b9144d))) (q (q (w 0x26ee168825a9353 0x2c62052c00b0149 0x2c58049c78016 0x27be0058c1c9393) (w 0x2efa4fac00b15a5 0x2c55449fd8016 0x282e0058b0e940b 0x27124c1c00b1305)) (q (w 0x2c24049c58016 0xfde00583f68903 0x2ac2246c00b0919 0x2c2454a0f8016) (w 0xfe600583f88917 0x2db21f9c00b07e5 0x2c64c4a138016 0x28660058d32942f))))) (q (q (q (q (w 0x22ea50dc00b1529 0x2c40c48bb8016 0x287e0058bc49033 0xc72405c00b1015) (w 0x2c447431d8016 0x28b60058cda911f 0x369a51ec00b1821 0x2c6c24a418016)) (q (w 0x117e005845e948f 0x2a82529c00b1b51 0x2c2ae4a6b8016 0x21e00580868abb) (w 0x241a472c00b11c9 0x2c71149078016 0xd4e005835294ff 0x39f249ac00b1269))) (q (q (w 0x2c6c14a958016 0x258600589609543 0x3da554c00b1d09 0x2c70c40f78016) (w 0x49600581249563 0x392a4c4c00b1311 0x2c6c74ab98016 0x1b4600586d09583)) (q (w 0x1b7206ec00b01b9 0x2c40346dd8016 0x4ce0058132900f 0x1a6a047c00b011d) (w 0x1d5468c400b8016 0x13c4340874e8d37 0x2b263308354958f 0xa8613782a104e1)))) (q (q (q (w 0xb440c180c10149 0x40409540c187c6 0x1d9c5e5834c8203 0x4340524ad384ae) (w 0x2b76086834a95b7 0x2b8e1b483d714d6 0x2bae1f4830f1415 0x201a57cc35f07c6)) (q (w 0x282c1f34807876e 0x1f8c0318a0a95fb 0xf841d98a7e95ff 0x29fc0a14b0195f2) (w 0x1aae2a586aa8287 0x1ea2581c67f0925 0xc7c5b04b09878a 0x10cc0854b0b86b6))) (q (q (w 0x6fe0df89c8961f 0xc8c00e4b139602 0xda45ce4b178642 0x1ba42528e349633) (w 0x188c1fc4b1d8d5a 0x2cde68e8e2c966b 0xc2c5d38a0b0fc5 0x263a59cc25106ba)) (q (w 0x36f24a0c9410712 0x272444742d185a2 0x27d2421cd8d1086 0x223e22f83e103a2) (w 0x187a0e8c1d11b21 0xd8c0514b3f8da6 0x2d363458ab69697 0xf5415786a704d1))))))) (q (q (q (q (q (q (w 0x302458b807b05fe 0xc0472f89410eaa 0x2b44fc8e6f1282 0x397a134c3c90246) (w 0x9a64a082690446 0x257217fc327097d 0x2b9447043d5870e 0x13044ae426984d2)) (q (w 0x250413489a5070e 0xa7c0f94269931e 0x12fe1c5898e83e7 0x2aa51ac2fd1469) (w 0x2cc455640ab95fe 0x56a572ca7f049a 0x275c2a7840113d2 0x4ec09f804b00ca))) (q (q (w 0x1adc084881907b2 0x1d5400e89f90546 0xcec10e822f0e62 0x282460d8b01066e) (w 0x250418f8d5715ee 0x223a0adc269134a 0x223e18283650f6e 0x27a612088411a25)) (q (w 0x14dc20089a91056 0x1424394809d0a1e 0x2bde616895c9353 0x25dc05689a506ae) (w 0xc1448187b714a6 0x250425f80ad134a 0x492529c9f911c2 0xd5c1ef83b3076a)))) (q (q (q (w 0x29bc4ae8c270d66 0x248c004800b0aea 0x2694182890304d2 0x23840568941097e) (w 0x2ca45c24aff93f2 0x59c5378c6919ae 0xd5c18e83b31282 0x24740b74167863e)) (q (w 0x240c4a08c691652 0x14b457a416f863e 0x2a9c2b9801d0bae 0x1cc43998737043a) (w 0x58471a8cd7066e 0x6ec0b7807b00fa 0x240c18e83b30396 0x3514504831f06ae))) (q (q (w 0x18fc66b401d9282 0x1b1414c86e305c2 0x282430a8167003a 0x1d744a083051a8a) (w 0x2bfc18e83b30ce6 0x25dc4d284bf1206 0x28344fc88e1015a 0xf54134892314a6)) (q (w 0x2bfc4bb401d931e 0xf941db897682c3 0xc140b08a0d0f6e 0x250447080ad134a) (w 0x78c504416193f2 0x1974054871513ae 0x38d458e86cd0cd2 0xee437786ad0f12))))) (q (q (q (q (w 0x9a449187b70d0a 0x250405689a5060a 0x3941b741678d26 0x1e620b7ccef167a) (w 0x18bc36d872f06e2 0x14142818c270a6e 0x329c6a48d4f10de 0x1dec42e867901ca)) (q (w 0xd5c55241e38eb6 0x257407e897704b2 0x28221b7c3870252 0x3cc0f1895d03d2) (w 0x59c5068cef06de 0x5840cb831d0576 0x248c4f389bf116a 0x2b44d2890304d2))) (q (q (w 0x250425f89f911c2 0x25da00ec98f003a 0xf24182836502b6 0x2504616895d020a) (w 0xd9464e401d803a 0x586214843682b7 0x107c3328a4f1331 0x1cc46a341678e96)) (q (w 0x4146248af683c7 0x212200ec01d12ee 0x5fc6c5410582a2 0x131c2c285e882a3) (w 0x12dc25d865482ff 0xc762c08d3084d3 0xc2c58c436f93be 0x12fe1c3898687ab)))) (q (q (q (w 0x131e25c84b70a45 0x9a2281c5810bc5 0x30ca296c5230e52 0x175e25b84b50cda) (w 0x27ca31fc67d1a6d 0x89c015466d835a 0x10cc21b46ad8ea2 0x4442846ef8d02)) (q (w 0x72437c01b0032 0x73c00e45478a8e 0x1ee63dc801c839f 0x722a4c5490039) (w 0x17ac00e47bb8f76 0x7360e6801c8bd7 0x720e4c1c90039 0x1ed400e45978b2e))) (q (q (w 0x16662cc801c8f6b 0x722cac5950039 0x17bc00e44d389a6 0x17162e2801c8bdf) (w 0x722e0c5c10039 0x172400e45c38b86 0x171e2e3801c8b93 0x722f6c5ed0039)) (q (w 0x136400e45f18be2 0x136e26d801c89b3 0x722fbc5f70039 0x180c00e44df89be) (w 0x17e62fc801c8c07 0x722ffc5ff0039 0x153400e45f38be6 0x15062a0801c8a9b)))))) (q (q (q (q (q (w 0x722a1c5430039 0x14ec00e46058c0a 0x17d62fa801c8a77 0x720eac1d50039) (w 0x164400e458f8b1e 0x16fe2df801c8b23 0x720e1c1c30039 0x6f400e41c18382)) (q (w 0x75e0eb801c837b 0x720e9c1d30039 0x181c00e46118c22 0x182e305801c8c0f) (w 0x72306c60d0039 0x183c00e46098c12 0x167e2ed859e803b 0x17522e9c5db0ba5))) (q (q (w 0x176c27045d58bb6 0x154e2ed855289c3 0x15522cec5db0b39 0x176c2a745558bb6) (w 0x176e2ed87bc8a9f 0x1b72307c68d17f5 0x134425846dd8136 0x23e1ae808e8963)) (q (w 0x7423dec545161d 0xd5c0f941d186d2 0xf5634883d483e7 0xdea07bc09901ed) (w 0x1d944b8437b8ec6 0x23861af8b12916b 0x2b92055c3690155 0x120c1e0490386d2)))) (q (q (q (w 0x24761e489888783 0x2a0bac1750799 0x1d843fb400b8792 0x15340ea8610879b) (w 0x272434987168fef 0xb5446c4923814a 0xaaa4a0c54b0a8e 0x30ca4aec4b9096e)) (q (w 0x12dc25a89718cee 0x267405688d892ef 0xce4675835b1313 0x1714069498f863e) (w 0x26fe26c8718934b 0x1d9425c84b70a59 0x182c06186068a5b 0x193e219864e8187))) (q (q (w 0x275e32f837f15dd 0x279e3af883d0cd9 0x279e4f386710a59 0x246a4fcc6770a59) (w 0x27cc02a896f060e 0x19dc4fc81ad088a 0x10d43af89e713d6 0x151c4f188d9139e)) (q (w 0x12dc25a853b0a92 0x11042718a6c888b 0x12e425b84b50a46 0x282625f89550eaa) (w 0x181a506c4450cee 0x145a527c4d30b2a 0x349c3364a5389e2 0x1a04529858f10de))))) (q (q (q (q (w 0x2440458a0d01a6 0x11dc23a84710126 0x12fc4aa8755149e 0x28364e789eb088a) (w 0x349c1e28deb10dd 0x1d6c3af89f301a6 0x2440458a0d0eb2 0x11dc23a84710126)) (q (w 0x19b23acc445149e 0x28144f187af0ebe 0x21bc5bd88650d0e 0x1364303801d0b1e) (w 0x111452787590cba 0x18543ae82688eb3 0x27ac3ac8a0d8cd6 0x294e3ad81ac8eb3))) (q (q (w 0x181c582858f10dd 0x293c26c84150d16 0x1d663ac8751088a 0x29be279858f1a71) (w 0x1da4338852d13c5 0x29bc4378d270d0a 0x11145278a5313e6 0x2142222c759139e)) (q (w 0x294c4f947598442 0x12fc222895494df 0x25541158a1a888b 0xd644b74a1b897e) (w 0x278a552c4bf12aa 0x10ec29d852b13ce 0x279c5528a1a93cf 0x26944f949e7888a)))) (q (q (q (w 0x244045875b0ebe 0x11dc23a84710126 0x12dc25a863e934b 0x10d4296883c9437) (w 0x6b44f985c513c6 0x246c33e843b134a 0x144a296c44513ce 0x104a4f3c5610ad2)) (q (w 0x279c43785951502 0x151c20a868b160a 0x14b44e74a818ea2 0x2dea296c4451502) (w 0x18440c8858f1392 0x13641b281d5027e 0x27cc680896e9503 0x12dc29481ad01fa))) (q (q (w 0x18541344aa58972 0x24e410286f084d3 0x22ec4f786b31236 0x22fc34283c505c6) (w 0x1724134865d0dce 0x27ac26c81ad13e6 0x22fe22289a50a5a 0x273a49cc1d5027d)) (q (w 0x11144d288bf1412 0xc1c4b748bf93c6 0x286c48d81ad13e6 0x14ac46c89cf13f2) (w 0x278c45f85490a8e 0x11144d2852d13d6 0x14ae2e2866c860f 0xc1e22289a5060e)))))))) (q (q (q (q (q (q (q (w 0x124e38b827b0925 0x1a1c05285c310dd 0x11b420884930d26 0x151c22284ed08ca) (w 0x1654308441189b2 0x2944f3818710de 0x151c22280670896 0x1b442b08a9a8897)) (q (w 0x1114349844b08de 0x104426c85470eaa 0x112c368846e8927 0x1c5c45d82f90b86) (w 0x151c3aa84450926 0x19b2208c41109b2 0x1a1c38b88bb0b92 0x246c4e784d90822))) (q (q (w 0x19a433c86770cd6 0x269429689eb060e 0x12fc4aa4307888a 0x2cda183c3070823) (w 0x1116278880906fe 0xc1c52987b513e5 0xc8c1908850860f 0x111421a883c8897)) (q (w 0x10544e787510ce2 0x6b44f9844b0882 0xfec20a841f139e 0x278a0d6c4b7096a) (w 0x146c27184f10a46 0x12dc25a85e30aea 0x6b4222c3070972 0x9a20d6c4110ea2)))) (q (q (q (w 0x1d5422242698cd6 0x131a249c4bf12aa 0x11244f1851709c6 0xf1432e88bd1116) (w 0x178c4f989cf0aea 0x12d41348dab0882 0xc1c25c84bb096e 0x124c1fd81ad13d6)) (q (w 0x1a1c12544498eaa 0x13d427983f70da2 0x2672263c4170e7e 0x15d45a585171282) (w 0x112c2638d310eaa 0x19ac48d89cf082e 0x112433486790cee 0x124c0d689eb060e))) (q (q (w 0x158c36844498822 0x3974340843310ca 0x6b44f582690a7a 0x1cd422284110892) (w 0x15d469844118892 0x112e183854b14aa 0x236416a8aa51339 0x9a431388510896)) (q (w 0x124c20b84bf12aa 0x27ac183841113c6 0xb562248735035a 0x1114183c3fb0881) (w 0x1cd416a89cf0cee 0x12d40d689eb0892 0xe2c4c341ad896e 0x27cc4b7816311f6))))) (q (q (q (q (w 0x6b4024875b12aa 0x11c404980910116 0xdbc0b1c47708ea 0x6b43da866c835b) (w 0x150c1ad8a6485ab 0xc7c4ce80ad11b2 0x27cc069896f0f72 0x6b416a875b0ebe)) (q (w 0x24404584bf12aa 0x11dc23a84710126 0x136a16ac16313be 0x294455846d0a06) (w 0x12e425a88a1021e 0x1514219816313be 0x22ac26d846c821f 0x6b42a285c7014a))) (q (q (w 0xdfc44582dd021e 0x43e32f84330682 0x278a1a0c22b18b9 0x12dc08782ab8556) (w 0x43e0b189df0972 0xdbe0b1895d13bd 0x277c05688b71339 0xdbc069826302c6)) (q (w 0x11c423a810f11b2 0x11dc04580930122 0x15744b7441194de 0x244045836f01a6) (w 0x11dc23a84710126 0x43c46c80ad133a 0x104448d816313be 0x1d4c1a2896e821f)))) (q (q (q (w 0x1d621b7c4bf12aa 0x33ac4c44411846a 0x58c4ef8bb91616 0x111625f89550ea6) (w 0x19f425b84b5060d 0x43c4e7836f1236 0x1d3c3c48a6e860f 0x190c364886f09f6)) (q (w 0x11142088307160a 0x25bc330831f0152 0x43c25f89550ea6 0x25dc4ef410f86fe) (w 0x1504232430782c6 0x12e417a836f8866 0x136432e816313be 0x16d425242f5835a))) (q (q (w 0x221c43789fd09a2 0xf1421988651bd6 0x1d7c4f980d312de 0x24c048808b0eb6) (w 0xb5423b847508e2 0x271c30340d38cba 0x25dc4e785410c22 0x1a4c4f987751b0e)) (q (w 0x12a43878719078a 0xb540b189df094e 0xaaa222c10f13d6 0x12e425b846d0866) (w 0xaaa224c16313be 0x10846bc84490a82 0x277c25c84b7088a 0x273a155c10f02c6)))))) (q (q (q (q (q (w 0xaac210c65d060e 0xaae08789eb035a 0x1086087842113d5 0x19dc2008dcd0c6d) (w 0x34c4f989cf078a 0x58c4ef871d0eb6 0xaac08789eb05aa 0xc1c4f540d38842)) (q (w 0xbd44e742d5821e 0x34e15580d305aa 0x58c4ef831d09b1 0x25c44e740d381a6) (w 0x277c25b84b501a6 0x34e08789eb02c6 0x1d74208826913d5 0x43e06984bf12aa))) (q (q (w 0x263a134ca0d01a5 0x43c1348d1f0ea6 0x11c404980910116 0x58c4ef847708ea) (w 0x15043f684bf12aa 0x2fac4b7410f92de 0x2b4134c8d90a86 0x58c4ef810f054a)) (q (w 0x341c38042ab81a6 0x12fc4aa84bb096e 0x1d742eb8d1f0ce2 0x2440b189df01a6) (w 0x22c049847108ea 0x286c134408b88ee 0xaac4ce808b1236 0x34c08789cf054a)))) (q (q (q (w 0x5ec069875d0a56 0x12dc25c816313be 0x22e0d680d30eba 0x2592048c22b150d) (w 0x20447780938716 0x15bc2b8874e8103 0x43e2b48b4281a7 0xf8c1f483b51425)) (q (w 0x2be20bdca2d02c7 0x8f430c41ad91c2 0xaae0eb8a0a84d3 0x25141288b550869) (w 0xbd6269861085ab 0x1f32183c1ed04b9 0x22c426431d8116 0x25604580948823))) (q (q (w 0x1f42210c08b0fb5 0x22c42944458116 0x112e045882a8893 0x1f02238c08b0f95) (w 0x22c23e44758116 0x11f60458d2288ef 0x2122249c08b0b19 0x22c66544a78116)) (q (w 0x12de0458a70896b 0x2ff225cc08b0ff1 0x22c41744bb8116 0x131e0458baa897f) (w 0x216a276c08b1a2d 0x22c0d945038116 0x14ae0458a268367 0x79a296c08b1a9d))))) (q (q (q (q (w 0x22c64041e78116 0x5d604581748abb 0x26a2264c08b0991 0x22c0b7456f8116) (w 0x22e045810482df 0x4162ca858f18f1 0x10422c6c8210815 0x175e20585b59076)) (q (w 0x193e34084f10c9d 0x2c22336c3891221 0x1a1c04f47018d0a 0xc7c330874e813f) (w 0x1f065368a828eb3 0x1f2e2ca858f1b91 0x1f3620a8a8f160a 0x1f46279858f1371))) (q (q (w 0x1bfe3a88df50dfd 0x1eec0eb81c31245 0x11b45e38d788fb7 0x10cc3ed836f0c22) (w 0x1fb626c865d0a82 0x11fa3fcc1cf142d 0x1c4a032c0651416 0x6844d048098d26)) (q (w 0x20ae45d87169043 0x292417c691137d 0x1b144a8483d85ae 0x180c57e48498d9a) (w 0xe6449e484d89be 0x214e709895890a3 0x216e0e181d70149 0x158a437c9ef0e29)))) (q (q (q (w 0x5ea443c6810866 0x23fc418817b86ae 0xad2418c38b1316 0x61441e42b585b2) (w 0x61615c82b10172 0xa1216cc4c5195d 0xd64128867f0602 0x20c44b9483d8446)) (q (w 0x75c04748319316 0x75c1f448bd9416 0x23661c4898a917f 0x35ea1e6c5ad0799) (w 0xc7c56148e185d2 0x246e50583e091f7 0x20c641888d91279 0x248e0e185c70039))) (q (q (w 0x250611e86130c3d 0x1c3a380c5c10e01 0x292250c6430942 0x19c46114955839a) (w 0x1d4c1b3834092bb 0x36bc6d680a48683 0xbe4130496f8212 0x17414a8b0b0512)) (q (w 0x8ac3a98367001e 0xa263a98c9680bb 0x2c7a14ac755192d 0x2fbc1288a07063e) (w 0xbe61b3875d0ebe 0x25c633f82510b99 0x251c35e84870c79 0x284433b84010982))))))) (q (q (q (q (q (q (w 0x121e14a89ff0512 0x121c154c2a91355 0x28445fa8b90890f 0xd9c6ad49778512) (w 0x261e4bb82891422 0xc7c1288db1120d 0x16045a98a06920f 0x2b3a4c4c54d0a8a)) (q (w 0x1b74052498f849e 0x263c17c8a89028a 0x19a41448a110cd6 0x261c4c4836700d2) (w 0x121c4ee829513fe 0x2b141ce894685f3 0xf7c0c783c6930f 0xaa456083670616))) (q (q (w 0x261c4848ac10276 0x19a43358907131e 0x1a41448a1106ce 0x1142154c48713ba) (w 0xa24508836712ee 0x2a9a144c29513fe 0xaa414442958dba 0x121c4ee854d0513)) (q (w 0x205408882948553 0x1a4426c846e852b 0xbe41fd82a90512 0xa2624389dd00d2) (w 0xa261448731192d 0x5f416586990665 0x2ed45b786550f3e 0x10ac30a840115d2)))) (q (q (q (w 0xaa63dd863282fb 0x239c05684c11355 0xe244ca42898512 0xa26144894705f3) (w 0xe3a199c5971211 0xa244ff836318a2 0x1eec42642899712 0x282c5e88a3c86cf)) (q (w 0x1d54638438f8ee2 0x146c2a38424878f 0x11463aa800d1a72 0x13640e4854d0c21) (w 0x327462a8870890f 0x82c62f463394ce 0x1024286846a8d33 0x1f9c07d40f581ea))) (q (q (w 0x143606581070fd6 0x21e226ac32309a9 0x219a36ecc51193a 0x1eec45e479f88e2) (w 0x1f9c3dd83e08fcf 0x1b723f3c35d0616 0x1df236ec75518aa 0x7541f347eb8b5a)) (q (w 0xa84177484d8f76 0x2c42f1486784e2 0x1c8c32887e08163 0x148e2d687290a46) (w 0x1912328c6970db5 0x2c42f246db86fe 0x23441b188c68163 0x152c4dc472394ee))))) (q (q (q (q (w 0x2c435d8cce917b 0x29fa483c537184e 0xd9446d42f785ee 0x25de41c841091b7) (w 0x179200fc01f11e5 0x1c3a4c3c0b10976 0x99c479498989b2 0x26762a68bb2931f)) (q (w 0x18424d0c4d30c19 0x26a62a389a589b2 0x183430584d90aa1 0x74c26d801c9373) (w 0x26fe27a83f689b7 0x7060e981c10149 0x174a055c3530155 0xf3443841d38ac2))) (q (q (w 0x4ea1a9c88310be 0x282c0318283068e 0x43413d813a938f 0x4cc1b08a6b15c6) (w 0x9ec4e383de84f7 0x36e213dc13306c2 0x282c1ef49c78b4a 0x240c14189cf80c6)) (q (w 0x4fa141c36115c6 0x29fc1b081d115b6 0x74613d8283049a 0x74404782f71205) (w 0x18c505834a811f 0x18e047836104ee 0xd845568a7f0275 0x50e556814283a3)))) (q (q (q (w 0x9de04782251491 0x9dc42f82171491 0x23c13c836105fe 0xd2409983de84ef) (w 0x1cc439f81d10086 0x23c13f836104ee 0x9de08481d08267 0x864099c13312a5)) (q (w 0x4ca13dc08f0436 0x9ec42f8229045a 0x4ce04789d304ee 0x9ee0ea85490289) (w 0xf34141c399127d 0x8941528a6906c2 0x251a17bc0ab011e 0x89417b8a110422))) (q (q (w 0x2ac047822d100e 0x256c1e6896285ef 0x8a4403827b05ee 0x29a4099808f06c2) (w 0xf3217bc0ab054a 0xd8413d80ab06c2 0x256c10b828284f7 0x23c13d88831aca)) (q (w 0x2ac1528a690266 0x258a13dc2f704ee 0x201c4a38a110422 0x23c10b821b0432) (w 0x201c43842118156 0x9dc17b827b0422 0xf343f342118266 0x2d5457089f713fe)))))) (q (q (q (q (q (w 0x2ac1b083270212 0x227410b88508437 0x85e0478e4912b2 0x51450583670f61) (w 0x27dc1e681d5109a 0x744403811113fe 0x84410d82170062 0x9fc05583610266)) (q (w 0x50a099c08f04f2 0x1a44099414386c2 0x8461da8adc8267 0x29ac145834707bd) (w 0x29fc1b081d1021a 0xf7a099c1331546 0xd1c1268a7f06c2 0x85e047827503a2))) (q (q (w 0x13f41ea854f0fcd 0x51210dc2170266 0x86c1b0827783aa 0x9ee73989dc84f3) (w 0x36e13d83cd01b5 0x51453f83d905c1 0x29ac14581ad0df6 0x86c10b83610422)) (q (w 0x24fa0f7c08f03de 0x36c4ad8901072e 0x201c1a98229044a 0x2ac04781f907aa) (w 0x50c08480fd042e 0x71c0f7813304f2 0x2ae10d8361028a 0x22944418bc110f1)))) (q (q (q (w 0x71c055822b045a 0x4241b0808f028a 0x4cc13c821b0286 0x4440e840ab83de) (w 0x4c44e740ab8156 0x2ac13e836100c6 0x1d540cd4063811e 0x13e4126896e811f)) (q (w 0x2ae1938361163e 0x36e0318c571345 0x36c4ad80631521 0x2ac09a88f681b7) (w 0x18c1c18aab1262 0xd843b88111156a 0x18c4a6897f1872 0x38241e540ab9872))) (q (q (w 0x2ae06d80630156 0x36e1ad88fb170d 0x36c24487550985 0xc7c4d840db8246) (w 0x150c532413186b6 0x187a099c35b063e 0x137451b4135886a 0x282c5358ba48287)) (q (w 0x15ca0cdc35d076a 0x169400e41898312 0x14c42b485d483a3 0x137407b41ef8a6a) (w 0x85e50583d901ef 0x86e3dd885b07cd 0x2acc3d787890ba5 0x152449c4225876e))))) (q (q (q (q (w 0x236c1c588ea845b 0x9e649781ad0e06 0x9ee27285ad0f09 0x24aa0e8c1d115d1) (w 0x29c505427d99ae 0x2c447e84ba84ff 0x16a43bf83ff15da 0x24ac6f8893c8507)) (q (w 0xb8653384608517 0x1d4c4a18581188d 0xb1e1638a2e85ef 0x181a0cec2210339) (w 0x1974377434989b2 0xcf21a5c2570c4e 0x1d5418f83591482 0x14ec28b435389ea))) (q (q (w 0xb2c122436789e2 0x10b4122c6550cb2 0xe0e6cd892e8597 0x366a1cbc3251c3d) (w 0x1eec41743d58656 0x944333819a88c3 0xf2c624893c8337 0x242298cbed1256)) (q (w 0xd5c0cd8dc10cd6 0x2c6a2a7c6691416 0x15a629880fd0222 0x27222b9c1970a39) (w 0x60c05246678386 0x30606083e08307 0xfa2377c3370705 0x199c1f047039392)))) (q (q (q (w 0xf2c333c7bb07c6 0x216c3dd87028eff 0xf2c3bf83b3076a 0x1e163f3890a8e07) (w 0x2cfa3d8c3d51255 0x14bc3cc83470e92 0x2444385d51142 0x1dc43ad83a10246)) (q (w 0x22ac40a43478866 0x1f1423d831c900f 0x1e6465286b91122 0x674430894303be) (w 0x19cc2ba828b16aa 0x242c1a38009060e 0x24cc444802d00ce 0x1bbc0fc853109fa))) (q (q (w 0x1d6c50580a70742 0x251c49787810e06 0xed440388c9076e 0x14aa40ac3cb0766) (w 0x1ae442e88910a6e 0x16740ef89430aae 0x2d542578861033a 0x242c18380090ce6)) (q (w 0xecc27e89331112 0x14c42c088c90f02 0x251c49783d51256 0x1bbc01883cb076e) (w 0x1a44213846e895f 0x31c49584af051a 0x14c427e84dd07aa 0xf5c4978a0b0e06))))))))) (q (q (q (q (q (q (q (q (w 0x20541d983b5100e 0x242a146c3cb07b2 0x13f4146819b068e 0x24bc3c087030a62) (w 0x201c46483b7128e 0xf2c1d983b507b2 0x21cc3288cec851b 0x11ec18e80950f8a)) (q (w 0x6744a186791122 0x329435c85a51b72 0x15d414587990f36 0x66c219890b0012) (w 0x14c427e89331112 0x282c05383a103f2 0x251c49787810eb6 0xd1e46483cb076e))) (q (q (w 0x245aa818b135d 0x13f44858307095e 0x14c41ec83b30dde 0x2cbc234418b8796) (w 0x1a445d38615084e 0x8ac2a7821700ce 0xf54495818b0122 0x201c146834709ba)) (q (w 0xecc377853109fa 0x1c0c3ad8a0b076a 0xf641db8947125e 0x31cc49f40918796) (w 0x24bc1d080910317 0x1c0c1e583b7128e 0x24bc1d0818a8123 0x62e1e583b7128e)))) (q (q (q (w 0x2baa10bca7f100d 0x225a048c3cb0122 0x138c07e84ed0db2 0x160c63b81290d72) (w 0x65c0e588eb01da 0x1e6c65285a50122 0x29c1d085310f32 0x24bc3c0875b1416)) (q (w 0x232428f83b7128e 0xed4381818b042e 0x23aa048c3cb0766 0x31dc13a824d148e) (w 0x27c4188872d069a 0xf2c48587e51256 0x1bbc38181f90a62 0x62e0488771093e))) (q (q (w 0xd34495831113e1 0x7e429883cb0c32 0x341449542178dde 0x1c0c37781f90a62) (w 0x196440d842c851b 0xa340ce89430c2a 0xc1c13580970576 0x98c3398217047a)) (q (w 0x7e41e583c90316 0x127c28f843b0dde 0x62e3ae80910ee2 0xe0a10bc54516c9) (w 0x19740a14307863e 0xd341a782591bd2 0x23240c58433060e 0x7c4430802d042e))))) (q (q (q (q (w 0x2443778771093e 0x62e3db80c08287 0xf2c57985ad128e 0x24fc04887030a62) (w 0xf2c30c80fd0286 0x22a44a342178122 0x14c4272875f0ed6 0xc4410b828c8623)) (q (w 0x3f40a1893f0e06 0x7e46828530842f 0xc46381828d8dde 0xc7c1a7873104f9) (w 0xf2c10b83111256 0x32a46f042178122 0x232404887030ad2 0xc4618f83cb042e))) (q (q (w 0x23ec3db82790449 0x2443818311128e 0xf2c10b88c90286 0xf3449f40918706) (w 0x24449b86610ee2 0xe1403b88ea8287 0xf2c495828b046e 0x9f203bc53109fa)) (q (w 0x242c03b832b05ee 0x24dc37781f90a62 0x1de1e58a0b0122 0x9442aa82a503dd) (w 0x2b6449f807700c6 0xd441d083b503da 0x1bbc29884fd069e 0x24bc3c087950122)))) (q (q (q (w 0x7b618383cb0286 0x24ac3f281171635 0x1bbc2988263070e 0x10820f7c1ed01fa) (w 0x23245928d4908f6 0x77c2b48799194a 0x7bc48580770cfa 0x282c49780a70f02)) (q (w 0xf2c49988890742 0x24dc37781f90a62 0x7b407e875b0122 0x24ac11a894280ef) (w 0x127c1c381e710c2 0x39cc2b4893f1192 0x14c444481ef1216 0x3f4048893703f2))) (q (q (w 0x1bbc03b81f103da 0x19f466f40778286 0x1de03b892e8287 0x251c1e587b70359) (w 0xa3446441e780ee 0x62c57041e783ce 0x79c495831f0c32 0x1dc4a383b70ed6)) (q (w 0x79e3bf80778796 0xf0c2728bb10a0d 0x67449f867d1286 0x18c16381331216) (w 0x24dc37781f90a62 0x6761e580770122 0xb8c0f6c7bb07d1 0x216c37781f91af6)))))) (q (q (q (q (q (w 0x24dc46480770766 0x1e140f383cb0122 0x1ec40ce80770796 0xd5c1c14077925e) (w 0x379203bc0770796 0x2463c88c0f0d72 0x24b20cec5891989 0x38c4296407780ee)) (q (w 0x7be39484e903cf 0x174a01ac0350849 0x2cca0f8c7ab0326 0x37419f42178e72) (w 0x146c4da8034844b 0x1e4c35d8448806b 0x2b426142798a6e 0xa2e26c871484fb))) (q (q (w 0x102c0138023025d 0xa362a387d08047 0xb1e27a84f10241 0x131a13bc54d04ed) (w 0x38c34e86390b0a 0x13c42a942f7865e 0xc463b88396860f 0xc1e28d83070a29)) (q (w 0x95c330876d0269 0x37440a041358c4e 0x3142704141827e 0xcbe0de8954818b) (w 0x7c637081f11a4d 0x141a1a3c2cd0fa5 0x16a464143518aee 0xe1629d8a568707)))) (q (q (q (w 0x14a42758103096d 0x103a081c42b116a 0xdba1e1c3eb0b6a 0x15721b7c4d90cba) (w 0x2bb466743cb8abe 0xc1403b43d58162 0xf5e05688ca860b 0x12be0728589098d)) (q (w 0x100444881ef0a0d 0x94442344c38cf6 0x303403b42d585aa 0x9044228d1289d7) (w 0x41c01e87ef0c3a 0x16a45768906807b 0x41e3ad858104f2 0x14a657680b10841))) (q (q (w 0x14c604e879f1981 0x153e22488330759 0x155e4af867712a5 0x25322b4c1c10039) (w 0x1a0c43445778726 0x1204245859c8b07 0x187612c80a48903 0xfe2113c22700ed)) (q (w 0x28fc03b46518c4e 0x4400c83f48cf7 0x12b455846838036 0x27843a684f509e6) (w 0x87c03b46ef8dae 0x18342e189c8843f 0x1c0e3dd87db0e32 0x280a396c4d90fed))))) (q (q (q (q (w 0x1db633c8e330866 0x1f6c39685610039 0x210a3bfc4d90a9a 0x11123c2c6850f6e) (w 0x15a2029c5b100a6 0x1d745b5456989b2 0x1ec62c78c5a8f3f 0x124a365c6cb00ed)) (q (w 0x2edc42e44938ab2 0x8c403b4559880e 0x1f461c588ce8463 0x1da3e9c2ed11a1) (w 0x3041a744d789ae 0x128636484a08183 0x1f96237854106f9 0x1f6e26c865d0fb5))) (q (q (w 0x1d3a0cdc19b0b05 0x12fa2c1c9bf064e 0xc8408f4347868e 0x1fde3dd83e4823f) (w 0x3552403cd59119d 0x38dc4af4095812a 0x206e565801e902b 0x20ce14f8d9b1295)) (q (w 0xd945c180dd0a31 0x3e403b40dd8ea2 0x210e418895881f3 0x288447984871335) (w 0x13643458718890f 0xaa61548076908b 0x2532423c1d506ca 0x375c49a4851942a)))) (q (q (q (w 0x20463aa8811172a 0x1da430c88f00ed 0x247403b42af855e 0x8402b48698732) (w 0x3cc61585810a3a 0x15e26080768043 0xa82260cbf500ed 0x11ec17742a180aa)) (q (w 0x90432b809704d6 0x19cc225852b102e 0x300c20242ef8eba 0x45608a851d8b02) (w 0x1da111c22300ed 0x8cc03b43018602 0x8be11780768467 0x1da10ec21d00ed))) (q (q (w 0x1b1403b46578d9a 0xae615c80768d8b 0x1da158c2b100ed 0xacc03b407d80fa) (w 0xade15b80768567 0x8da366ca3b00ed 0xa7c11c4237853e 0xbf617e80768473)) (q (w 0x1da03dc07b00ed 0xab403b46c78d8e 0xa6e14d8076855b 0x1da041c29f0105) (w 0xa5c03b42f385e6 0xa6614c8076852f 0x1da03cc07900ed 0x2aec03b4873951a))))))) (q (q (q (q (q (q (w 0x221e56680769107 0x1da444c9ef00ed 0x284c03b488f9306 0x227650c8076912f) (w 0x1da1bcc37900ed 0x287c03b48a19486 0x232668480769153 0x1da431c86300ed)) (q (w 0x30ec03b46cf8d9e 0x23ae5ca807691b7 0x1da47dcb2d00ed 0x21c03b415d82ba) (w 0x240e4938076810f 0x1da483c29f15bd 0xa7c56a490b952a 0x249e5bc8076923b))) (q (q (w 0x1da495cac500ed 0x2dc403b492d969e 0x10be2178076925f 0x1da307c60f00ed) (w 0x49403b445b88b6 0x24c67048076824b 0x60222ac45500ed 0x16bc03b4181853e)) (q (w 0x97e12f80768b5f 0x28ba153c2a700ed 0xa7c1784933853e 0xbc644f8076853f) (w 0x1da0f4c1e900ed 0x191c03b400b8016 0x1ab635680768c8f 0x1da44fca3500ed)))) (q (q (q (w 0x58c03b41f383e6 0x56e0ad807682c7 0x1da49bcc9d00ed 0x20f403b4185830a) (w 0x24e671d8076907b 0x1da0bdc17b00ed 0x18cc03b42b5856a 0x1b7636e80768c67)) (q (w 0x1da424c84900ed 0x204403b486f90de 0x12a4256851280ef 0x204610e8ab88a27) (w 0x26fa47dc8fb0c89 0x26fc021493d845e 0x24d2021c22f043a 0xcfa49fc323045e))) (q (q (w 0x26fa49ec5af127a 0x146a4a1c22f043a 0x24924a3c665127a 0x23324aac2310446) (w 0x25be4b38973015a 0xd940ad8d630675 0x1004296498392fe 0x1a346fa49af8cf2)) (q (w 0x18a414d86b09363 0x1dd43bd89948c53 0x123c2ce81708d63 0x1e435986cd090a) (w 0x27fc2c083890f26 0x24245c689631892 0xecc50589950716 0xa245c749b587be))))) (q (q (q (q (w 0x26d24efc929139f 0x278662787bb0d62 0x7c6247878703e1 0x235e46b80ad13a5) (w 0x5d233ac6751845 0x17940588aed073a 0x16043ba85ad15b2 0x1ffe36587fe82eb)) (q (w 0x1f324f1c15302d5 0x1b243b747cd8ea2 0x1f345828dc906fa 0x1a2c20a879d051a) (w 0x1b262a384d90ea2 0x1a341ae8dbf0435 0x134c2d5476f8616 0x2844203856e8b57))) (q (q (w 0xdbc23786730d16 0x1c7c1fd854109b2 0x143c50389dd0096 0x294459e812f0a12) (w 0x272c46080ed0b16 0x2e344b182891252 0x11be3fc897c86df 0x1f364d5856f8f76)) (q (w 0x24244ff87f9815a 0x2e344b189ff06de 0x2ca415a861e86df 0x21c21a86610c26) (w 0x18ec24284a900fa 0x11442a388891506 0x34e4436867907f6 0x28444a381f91022)))) (q (q (q (w 0x3024475893d125a 0xc7c4d58393125e 0x165c1b3897d1892 0xdbc3aa82891252) (w 0x26ac7388b8d12c6 0xad636282b8810f 0x21c497cc4912f9 0x21e5c6896306de)) (q (w 0x21c21b7cc491711 0x87411783d9093e 0xd5c19b817b136a 0x31dc4d58909060a) (w 0x1dc41b789ff015a 0x17942d3855b140e 0x258c4be87790af2 0x5ee17c8087171a))) (q (q (w 0x258c4ff836f12f9 0xc8c0ae436f971a 0x24e43a5815c8ab7 0x279c2d7887093cf) (w 0x2e344b187550ab6 0xf2a4f3c2f90d96 0x160433c84c303fa 0x3b43bd839e8797)) (q (w 0xf2c2538d290f26 0x16042f486b90a56 0x20a41b780ad19de 0x5ec20884491076) (w 0xa2449489cb1182 0x2e344b1808705f2 0xdbe675897c82f7 0x14dc50887530462)))))) (q (q (q (q (q (w 0xbe405689ab0b02 0x129e5c68963010e 0x14dc1fd8575128d 0x284433c86b5042a) (w 0xbe4144892913ce 0x258c25389ff0eaa 0x19e469244a7971a 0x141c4ff89e71422)) (q (w 0x126424a87930e4a 0xa2449485850bd2 0x5ec5c68963010e 0xccc4ff4087894e) (w 0x111a0bdc0ad034a 0x7e41fd8d7b1b6a 0x188436186ff160a 0x282a199c67d00aa))) (q (q (w 0x14641f385f9018e 0x1c44df897d06ae 0x8d411086410106 0xa243a981230462) (w 0x65c1b785950b2e 0x1f2c36489dd0666 0x1d4c14489290b1e 0x26ac3dd8b8d12c6)) (q (w 0xdba038c08702f6 0xb8c110c27303f2 0x277402a867d00e2 0xa2449487530d92) (w 0x5ec4d58b8d12c6 0x8844944071810e 0x11bc48442218512 0x15433e82208667)))) (q (q (q (w 0x258c14489290ea6 0x5ec4d582e3171a 0x1504491436f810e 0x15bc4848601140e) (w 0x27241b789dd09b2 0x26ac5c689630f76 0x1c44ff808702f6 0x24241ce86ca86df)) (q (w 0x1eec4ee856f108a 0x5ec4d58b8d12c6 0x13b21b7c36f010e 0xb9602a812b05ca) (w 0xb940f48a2b0129 0x884284871f0e52 0x6640d1860101da 0x1d4c4d580871182))) (q (q (w 0x24a433e80550d72 0xdbc19981a38512 0x2e344b1807113fe 0x15d40bd89ab0f76) (w 0x1fe45c74071810e 0x18041bb42219212 0x1eec0388087032e 0xa2611080ad1356)) (q (w 0xa240d1839b12c5 0x68e05682210b16 0x278c13882e900f1 0x21b4716823d014a) (w 0x10dc3498871137e 0x19841e788b312f6 0x281c21580a906fe 0x277433e875106ce))))) (q (q (q (q (w 0x110c214841f0d92 0x1b244ee867d07f6 0xe4c10f80f88443 0x24e40fc88e081f3) (w 0x3e443881650c96 0x146c3a484f309ea 0x273c49480550442 0x21c0cb81a51212)) (q (w 0x1b244ee875100e2 0x1c64be81a313fe 0x3e64be8d45171d 0x402038c0711356) (w 0xe74154410181c2 0x20420d1c97d06ae 0x251c4a1807d08a2 0x1d541c9807702e2))) (q (q (w 0x27fc48482db12c6 0x65c05681a502f6 0x21c03887cd00ef 0x26ac0cb81a282f7) (w 0x1c403b817b1212 0x26aa038cb8f010e 0xa445914077925e 0x217429b82790f9e)) (q (w 0x27fc2c088910d72 0x23044ca877b00ee 0x2e344b186791396 0x1de0d8807682f7) (w 0x352413982bf0841 0x49c653863504de 0x1dc4ff809d1a82 0x5ec3bc85bd132a)))) (q (q (q (w 0x258c33c89cb1182 0x67c0d781b1171a 0x26d203bc071010e 0x2fbc2dd8357060a) (w 0x258c03b871b0e3a 0x26ac0cb8679171a 0x277c04380710362 0x1dc07c8a1080ef)) (q (w 0x21c03881b11356 0x1de1cd894c80e3 0x645074087803e 0x390c226844f0022) (w 0x226c25281f10f12 0x197445b87850dce 0x3e634283c50f6e 0x1462093c77d0129))) (q (q (w 0x2bb425f417b9286 0x233a0cfccdd0b52 0xe641c3800b038e 0x22c60787dc8347) (w 0x12447e844b0a52 0x12fa045c411062a 0x16a41c182cd0162 0x12447e808b19ba)) (q (w 0x35ec15f80948117 0x23c20d2c4cb0286 0xd5c47741f18712 0x2f8c139c8ed0443) (w 0xa46335814a8513 0x2b8468183b70315 0x23b414488ef063e 0x21e20c5c90917c6)))))))) (q (q (q (q (q (q (q (w 0x1d4c54e8d6f1946 0x1cc415188ee8513 0xcdc10e88791ade 0x2f8c476815b00ae) (w 0x23b414489050d7a 0x1eec145428997c6 0x1dd43cc8cdd0da6 0xf7c0cb83fe8517)) (q (w 0xbbc14583a10cce 0x31b443c88f90192 0x7e4117821d1122 0xc1402b833711d2) (w 0x185435e86b50d76 0x1d7447a88810cd6 0x62c5f188ed0792 0xa2614488c50d66))) (q (q (w 0xcec11a832310f1 0x24143a98a9d066e 0xa265f188ed0512 0x12d41b886d50f31) (w 0x102427f857d0e5e 0x2dd431b879310ba 0x241433586150636 0x1dd43ae88811a8a)) (q (w 0x2f8c47682890316 0x1cb20c5c8ef11e2 0x9cc0c542898f76 0x24120c5c98f17c6) (w 0xd6c5e942738456 0xb363c189b28517 0x3e446284c311f1 0x62c47a888110c2)))) (q (q (q (w 0x3e6182858104c6 0x130c08a83651189 0x19e447a88810802 0x19441e742db8b02) (w 0x1a0421987bd0d26 0x35b41ef890114fe 0x19742c0836502b6 0xb963ba83050316)) (q (w 0x1f3c2f483ff0795 0x2444886b9032e 0x19e447a8881118a 0x14dc2ac84fd0b3e) (w 0xebc3cc42e98b02 0xa0c08a83a10c6a 0xba4091836505ca 0x1d6c61388fd020e))) (q (q (w 0x220407c89090eea 0x19e41e4818b11ea 0x23e42c085370ab2 0x2f94476898f05b6) (w 0x3e633c85810632 0x2312083c77b11e1 0xf941b2819702de 0x23d444081070cce)) (q (w 0x1e32083c7bb0cf2 0x1f6c1f24283840a 0x1eec0c5810711f2 0xb6e50b88ee820f) (w 0x1eec08382fb10b6 0xb6e3dd82da820f 0x23e4484877502dd 0x75c3ed88c513ea))))) (q (q (q (q (w 0x41c16d819703aa 0x62c47a888101f2 0x19e44c78be511da 0x62c0f881e881f3) (w 0x2f9447680f9120a 0x2a7c13988ec81f3 0x1f9c0fc8581070e 0xd7447888f9050a)) (q (w 0x62c33f82511672 0x41e07c88e90616 0x223a0b7cbe511d9 0x1322010c021032e) (w 0x41c477418b8d2e 0x7c61118336820f 0x23cc05680471189 0x5bc07c88e9020e))) (q (q (w 0x3e6365884a808f 0x372083c223078d 0x10543a8854b157a 0x5be2ca860c81bb) (w 0xf92139c29b10c5 0x17d41f2429b90b6 0x88436e42db8a26 0x23fc1c4838711da)) (q (w 0x11e478898f008e 0xf241b48a771219 0x24441b1894a8443 0x94c00942e58736) (w 0xf6453f86190d6e 0x6b439889e1038e 0x1c447389370c66 0x4e1ab82f9060a)))) (q (q (q (w 0x25f2038c1cf008d 0x4e5c389ab0026 0xb1a0e7c39d008d 0x7ba163c06f0132) (w 0x160428e85070416 0xba63aa845483df 0x2e3a08fc753023d 0xa5c61440138026)) (q (w 0x165c023425384a6 0x1aac27a8a9685df 0x145a17cc751082a 0xb4c09f4319937e) (w 0x7260e4804685a7 0x4a032c0650529 0x76c19e42958e02 0x114c09d41db8ea6))) (q (q (w 0x1dc40324333827e 0x1b5a032c31f0fbe 0x5021b7c4f10a7a 0xe2c48843778212) (w 0x335c1c089128707 0xebe19a8911121e 0x244c0568c09123d 0xebc4878357063e)) (q (w 0xe644a643af918e 0x7c48943cb923a 0x93c33f8438889b 0x2522127c7410e96) (w 0x1a4c127444f8092 0x11466a8894c849f 0x266a229c3991219 0x2b448f446f91ae)))))) (q (q (q (q (q (w 0x7545ed44a79226 0x12fe1cd8948896b 0x132633586731249 0xd341a782590305) (w 0x144e2e18a5c8307 0x3ae07680eb12b1 0x1c6438a86630d25 0x25d430088cc8a3b)) (q (w 0x165458a456f92e6 0xd741c7459f8ea2 0x99e2cb8266871f 0x206401787391701) (w 0x1661af8059028a 0x21cc17e8b29055d 0x13dc0b289608b2f 0x1ef444983f70e6e))) (q (q (w 0x13de33084330696 0x1f822c9c593008d 0x159428d45f58eea 0x5ee408817a8bf3) (w 0x18ce44488090149 0x36e443b8a37066d 0x1e5c51e85a509ba 0x1cd444586d30d26)) (q (w 0x1db41a5877519ae 0xc7c1ab80891406 0x27643ad86730cd2 0x34ac6f786790cfa) (w 0x16440e7434b84c6 0x42408b88de839f 0x13ec33080d301be 0x13ee1cd844c89bb)))) (q (q (q (w 0x373a320c39d0899 0xe5a34bcc5b01ba 0x25242b282370cc2 0x1d4406e88bd18f6) (w 0x1d6206ec4f30dca 0x37446588cd0bf2 0x104c582869709e6 0x10543a8837f05e2)) (q (w 0x1cec289821a81bb 0x37a1cbc50106da 0x2584089841381a6 0x10d41cb86611016) (w 0x170c30585490a76 0x1c0c26f8705014a 0x216c71684f30b1e 0x1b6c1bf86930d0e))) (q (q (w 0x1eec3a888c3083e 0x45c27884128227 0x104e3638938872f 0x68e09181a317c9) (w 0x1eec50b82ab0ccd 0x16fc00e42ab86ae 0x12743c945018a82 0x144e3dd87ec893b)) (q (w 0x3a0a0b8c171008d 0x163c28b45bf8e8e 0x24f22e1c4f30a92 0x17e63aa8517042e) (w 0x1d5434bc74d1279 0x316062870e8d57 0x232235bc2fd055d 0x123c2ce423b8476))))) (q (q (q (q (w 0x30d43598125090a 0x117c35889910712 0x28844af82ab06ae 0x72c27e80990136) (w 0x8a45bf4099861e 0x8a63a38b7c824b 0x206222fc31f0d35 0x2cec43b80990546)) (q (w 0x71c19b889d043a 0xe241c58047126e 0xc7c1af80630792 0x32a44af845f13f6) (w 0x1714009409992be 0xec01f826e88bf 0x4b42628bd88b8b 0x1b7c2d280fd0bce))) (q (q (w 0x13c432e864f0866 0x1d242cf469b8a7a 0x1e7458286830782 0x151c20a84d90d16) (w 0x4a146c751051a 0x32c276459f8f6a 0x13b602a8b3d025a 0x2562249c5df0925)) (q (w 0x131443746b18736 0x188434384388d8f 0x12141e046c98152 0x134c6ca43c18ea2) (w 0xc7c06086188db7 0xea43cc40c186ae 0x1b763c0875b08f6 0x1dc408c85c70a65)))) (q (q (q (w 0x17062e080128b8f 0x10d2197c32f008d 0x1b7e05589450a3e 0xb4217ccddf05f1) (w 0x9f40d0427584ea 0xb463b8849e84fb 0x25c21a2c7530689 0xd7c108449f8cc2)) (q (w 0x104e31084128423 0x97a372c0631b7d 0x28140c2425f8602 0x27e054809e830b) (w 0x118226dc54d09b5 0xd740cd44618616 0x94e10f82528337 0x1ada139c48f04e5))) (q (q (w 0x1a3402e46b78446 0x8963a6822480bb 0x23ea1a8c4e706a1 0x15342b446e7843e) (w 0x1961ad80648ad3 0x175a380c755128d 0x1d9433a45d787d6 0x60e33081828ceb)) (q (w 0x148a381c76512b9 0x1b7c16a45238ec2 0x10e19a804285ab 0x1dfa19ac5890ab1) (w 0x18c3b745598f76 0xdde00683768e37 0x1e5a377c7510ddd 0xc9c26e471d8eb6))))))) (q (q (q (q (q (q (w 0xe5e193839689bb 0xe224ec5850939 0x152c54040398c2a 0x5f63b2817c8e3f) (w 0x2b4a01ac7550069 0x1d8c0ba4725864a 0x14a647e852882eb 0x40a298ccbf0a61)) (q (w 0x14f452f4103892e 0x1cb63b58012892f 0x4a39dc7690025 0x1e2400947598f0e) (w 0x1a1634280128ec7 0x4a3b2c7b70025 0xf1400947698f4e 0x1b863708012878b))) (q (q (w 0x4a374c6e90025 0x1e94009476b8f46 0xede1db80128edb 0x4a2e8c5d10025) (w 0xefc00945cb8b96 0xef61de8012877f 0x4a1dcc3b90025 0x1a2400943bb8776)) (q (w 0x1dbe3dc80128d13 0x4a2e4c5c90025 0x1eac00947798f5e 0x1e0e3d680128eff) (w 0x4a3c2c7a90025 0x1e542ec40138f66 0xc363ca830c8bb3 0x1e2a2eac7950ba9)))) (q (q (q (w 0x1e542ed47878f2a 0x54e0a980468bb7 0x11a0a7c14f008d 0x1f4023459b8b36) (w 0x71e0e3804680fb 0x11a0e2c1c5008d 0x1ec02341cb8396 0x1e603c804680f7)) (q (w 0x11a0ddc1bb008d 0x164402341b98372 0x16662cc80468b23 0x11a0e6c1cd008d) (w 0x5b402341bd837a 0x5ae0b5804682db 0x1fa023c169008d 0x55c041407f82ae))) (q (q (w 0x55e0ab81d88107 0x5a62cf83c50e1d 0x2920ecc6630789 0x185438147898dd2) (w 0x1c623c5c6d3078a 0x151c2f9871503b2 0x17ce362886e83b3 0x17ea3cac8bb1cd1)) (q (w 0x17ee45d86910db6 0x17ec03386db0fc9 0x1a4426c80a51176 0x17ee1df896680cf) (w 0x1b6e0e685910c19 0x10d23cec079018d 0x1a243c2861f08be 0x17c0a243a38746))))) (q (q (q (q (w 0x3cc2818b7280bf 0x14d40c885d48a07 0x1a261ce82ee8a6b 0x2a6a3d1c2ef0a29) (w 0x10ac22147a58b26 0x152417785168f4f 0x1eae32e89888f53 0x18ce0de81cd0c65)) (q (w 0x27123d6c07902e1 0x14ec39d845f092e 0xc2c3f147af89e2 0x197422e47b386ba) (w 0xda40e383e888bb 0x6260c881888f6b 0x264a0c8c3211811 0x96c0c887b78b42))) (q (q (w 0x1e141dc85611b7a 0x1d9434283c90efe 0x1d6463c47b9878a 0x25e23dcc7b90ec6) (w 0xd941d7826b040a 0xc843bf87330672 0x272413a89bb0776 0x1ee425182e3060a)) (q (w 0x1a1411e86690152 0x1c3a13ac3c50eca 0x1a0c21a84d1095a 0xf3c3b187590ba2) (w 0xeec313877f0ef2 0x1d9434289c91376 0x1a0c1e74339878a 0x1d0c3b1875909a3)))) (q (q (q (w 0x6442ce45d18d0a 0x15842f68dbd04b6 0x17443bf87850772 0x9d419c84a30e2e) (w 0x6463428765078a 0x64c2b48e05066d 0x1cb41db878284b7 0xbec12d89c884eb)) (q (w 0x96e0ea866707d2 0x1e12251c7bb0359 0x1d646b346278e5a 0x383462c47b98ec6) (w 0x1f2e37487788f7b 0xedc1f3821b0be2 0x167c313421b8f76 0xa5434284d08c4f))) (q (q (w 0x20aa268c59f0ba2 0x1e143bf85ed0326 0x4820c9c67f0d0a 0x4860a2813b0a86) (w 0x1a4426c87bb14e5 0xeec1dc80a48f9b 0x1f7603883e88fb7 0x25e2154c85b0551)) (q (w 0x309c1e2896d16ea 0x1f7e2a4854d1062 0x1f7c00e85610f79 0x1bd425686b30aea) (w 0x211c36586f70d42 0x309c37447df8382 0x1acc2ba87df0fc3 0x1ef42c7896e8fbf)))))) (q (q (q (q (w 0x1acc2ba87e10552 0x1f7e3ef86a1095a 0x269c61382910789 0xa4636586b30aea) (w 0x1644264814b1acd 0xf142ba83951262 0x1a8425686b304fa 0x28c14886cb0fbe)) (q (w 0x1f7c15587df063e 0x6a2148c39d0297 0x2cd461386ff0436 0x163c00880190f7a) (w 0x1be437986b30aea 0x1a84256814b0e0e 0x1ef42d087dc8297 0x6a414885908353))) (q (q (w 0x52c25686a10df2 0x3b45bb414b8dea 0x1644418839511a2 0x1acc2ba87bd0b1e) (w 0x6a635086f5095a 0x86e1c5839512fd 0x12b410d859118f1 0x52c0d4835b0d42)) (q (w 0x143c36585fc8353 0x2d7c4ba839d0a02 0x3b461386e910b6 0x1bd43598575119a) (w 0x6a41b283570dee 0x1bd441885910296 0xd5c35084ad18f2 0xd5c082814b0352)))) (q (q (q (w 0x52e350814b0352 0x134430f867f0321 0x1acc2ba8c270d0a 0x641fc86830296) (w 0x12b42c7801b0022 0x1a2436241a98556 0x1c7c03541a98352 0x151c70d801d08da)) (q (w 0x1ae2c787bb09b2 0x137c1f382bd0fb5 0x1eec2ba870b0bfe 0x1b0c16084d08523) (w 0x12b40a582bd86fe 0x199c61387da88db 0x15d41488717061e 0xa463dd814b0d66))) (q (q (w 0x1a9416086850efd 0x12b418283d10e0e 0xa4614887bb0296 0xf94264c2c10fb5) (w 0xa4438b85ff09be 0x12b415e87bb0296 0x197423642918296 0x1a1419c85cc857b)) (w 0xaf438382ab0582 0x1f3432e8717060a 0x1eec0a584ad09b2 0x57b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,990908476992716841),(5,869282694717415468),(8,128657491853445),(9,9224480053219892379774),(10,436899746758729745),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(15,864744459064385564),(16,435784213415814263568765091865),(17,97926090784102505085403161),(21,9003074083387744747622),(26,586852495510515058780119933106),(27,490932494578032665),(28,486445941273698309),(30,160630559239929295287039611218561517895684),(32,531481937547378695),(33,564565947767606392372151492652),(34,436900842579345425),(35,87971266134044),(36,974901),(41,67959357408044335892045904457857572870),(43,106115020169260),(44,534854479392446216914869461094),(45,70126147015730145602445445),(46,8449424030210529992807),(47,7969898764533436194949),(49,106115154387097),(50,64987179264699294924611702),(51,633887264978744787379294101600),(53,315818760746665409717548455918493420781664),(54,900803498022609028),(55,900812294115631236),(56,106113677393948),(59,105565196386333),(60,79724055724060),(61,77524495597596),(62,112709404557340),(63,918813498284212253),(64,1581238),(65,918811848412078109),(67,864790091011719209),(68,572010484829167641),(69,52250896814489412900045337314082421482343903393508802447131328516),(71,959367338091946117),(72,982957337557420196160755408902),(73,1490973),(74,19344621101943064459608070),(75,468396903785332753),(76,68915892985489166004871220),(78,6107602964),(79,1153050712592744550),(81,117110337872050),(82,11678236816),(84,15638241382),(85,100616656592982),(86,5704785945),(88,53332622934033),(95,8781713156152967176329),(96,9445840957363247833269),(97,9445732885817342435424),(98,77380034168492422027870305),(102,4501537032622733172755),(105,9076897086833690034331),(109,824258248282677313),(110,4706086068967896597405394794872856),(115,50583239565331),(116,184665178854596613),(117,954862078995406869),(122,31435797966661145585754117),(123,905316444572622988),(124,1099004214166470700),(127,481942341511651369),(128,391829112177713160),(129,160630891546948053090477305826039398866960),(130,1053963823135244384),(131,959367338091946028),(133,9076770979995400216723),(135,9076897086833958805682),(137,325349159708378895057096490936897555447904),(138,55617265892057517988159556),(141,819742003801809042),(142,963857191877664914),(143,15369412771),(144,455616946485482163240946434144),(146,106115020169349),(147,240188779739528660224319930374),(152,9076770962402073321622),(153,968374537346556000),(154,1071974371340607590),(160,65289373785574159936569476),(161,328785315336847385),(165,1076490617901981792),(166,10404391531424638001170),(167,87421577486364),(168,38387896309796545851760660),(169,120406926319644),(171,7084274890716094791709),(172,53332622417941),(173,869294244153565228),(174,125906229542956),(176,9076843043634604195911),(177,9445602261634724921388),(178,130307497607301),(179,8449568150896902185082),(180,8707908152262124159072),(181,990879889287643164),(182,120957017735196),(183,77379443769086077819945056),(184,120957017620508),(185,53332488216599),(186,38386973832974675795443718),(187,572024230804463647),(189,73752444949298459689762860),(190,311992325771710000214114377734),(191,53331481927712),(192,8412580081103282741285),(193,57430765657770610062917734),(194,1062954526427062316),(196,9224362949183414722711),(197,21103746050453304569474296750031446022),(200,547227834750364574096108273766),(201,633900866759486182592355287136),(205,8449514115399230496870),(206,59929088598036),(207,21103969179240354066210741959428014086),(208,14227767361),(209,106113140432949),(210,16118532504828590916540500399706284038),(212,71637009232420193872691296),(213,7969961814379738636420),(214,140750441865369),(217,2109620689871344523598971118075908),(219,4501537034272000925731),(220,88521357598748),(221,106113677910044),(222,88521357131804),(223,106114751668377),(224,95668317397088),(225,106113677910112),(226,88520954880028),(227,106113677860892),(228,88520954478620),(229,106113677795356),(230,88520417607708),(231,121510732496941),(232,5192831711501844954797100908585033),(233,1004424227301081185),(234,106113677860960),(235,106113677795424),(236,42540083078351833262565089889638924384),(237,8449437547608159698984),(238,65289890294415920385376392),(240,468400752277348360),(241,135804183290052),(242,6612335433154843671788973482876936),(243,17282012711235815049118109347317071876),(244,125906228920364),(245,135802639540405),(246,869295894964732000),(247,257522057127355560221483540486),(248,101167217844268),(249,7859182270745812500520),(250,94019519832167),(251,51683154108442),(257,3837138964855463813125),(264,869295344537821337),(266,486447590608248900),(267,120960776315059),(269,1572893),(270,99516876611628),(271,125905155678252),(272,869296443176157224),(273,99517145063468),(274,1099004217321234578),(275,125905424130092),(276,1130507972424163494),(278,7859182271293690134624),(279,99516876365868),(280,125906229436460),(281,125905155432492),(283,6641584561993418833965),(284,8412471993069535789101),(285,4624835101245879880234078825381932),(287,436899746289025041),(290,727944410248868925175312482338),(291,1324114368627269666),(292,70126146975197199670255779),(293,9076870068531105128550),(295,98418036121702),(296,100616656707686),(297,8449433042359063699500),(298,96218475946086),(299,100616522457190),(300,100617059360870),(301,77378373727310567582146656),(302,783718705347706983),(303,1153047412648255532),(304,819750800901554279),(306,1324083581831913481),(307,121510329843777),(308,9076667383459068944423),(310,4095645584566042001416),(313,1058471817453338668),(314,9445858987704877244542),(315,7416460413524660781152),(316,15053092658833045274690),(317,4990047234985534171455083749498965),(318,14228119617),(319,106115691372561),(321,454910296507916329),(324,990902431893364832),(325,6752323570481449033864),(326,125908377215072),(327,252559716987517331320455872516),(328,71637415096818612501790816),(329,3837107434709732958216),(330,9445858986051112845408),(331,96218744381484),(332,129204361715756),(333,9445602264932790157408),(335,130307430506541),(336,3837251554846148182041),(337,74355690229874573739974759),(338,13423403111),(339,55617339971801877559967788),(340,869295894829989932),(341,106115154485344),(342,130303202009132),(343,792727003912568876),(344,1062946280492531756),(345,8707655929794820931628),(346,1058442680462311468),(347,1062942981554798636),(348,1062946280089681964),(350,71637009178376998344245344),(352,15906611327),(353,116561655931021),(355,527426234952074045781106040964),(357,54172004148844080555065182664519909410),(358,4353913542086423437362),(360,968378385838825619),(361,77379222318072003598426249),(362,609140252252913194481826996326),(364,122609573044256),(365,348489689988395688226634784537573563170912),(368,9002839869819445411880),(370,869296436800716829),(372,64382384263957957951291436),(374,10201079832),(375,121510329843740),(376,1031441426145919020),(377,106114751782956),(378,9445723876418326364256),(379,17946687563788351765350593908302725124),(380,1031441426146467993),(382,106114751733804),(383,9076626847212990832787),(384,11879653420),(385,130307497607226),(386,12953460780),(387,73752592523261496807063649),(390,1076488965479981159),(392,75566866768464819942514851),(393,572011034249224245),(394,14647012061241271173124),(395,454892702174224403),(396,9003002018649834012804),(397,4501537032622934810643),(398,1783450743219552262),(404,619044377583661507287331553460),(407,95668316930076),(409,7896102781039343247510),(410,6778691661),(411,12349513892),(416,1031423831812808851),(418,125906363785385),(419,19608222563471558035891139796466270214),(420,9445732885817342894176),(421,37887298228606244738238459443971170329),(424,53332421550148),(425,959382731389051049),(435,1098999269787607136),(439,125908511531209),(442,3984965149814021595204),(443,65289373785582407280435347),(444,1044961020786155564),(445,572010484829044758),(446,14362927207),(447,15369789542),(449,11274616861),(450,9076798001594171441248),(455,7932969247040450404496),(459,609140252142318315476933337235),(465,5192915902912079095493477020778592),(467,75566940623005555088785586),(469,572022027821768727),(471,833265448141389864),(472,50583642480660),(475,106115691372670),(476,106115691307134),(477,106115691176062),(478,105015642808446),(479,105015642677374),(480,1044961022799683789),(481,32040223973972566092587012),(482,16040050790),(483,959367338091946148),(485,12886376493),(486,55617339782617703767531593),(487,9076870068534930620518),(490,1416263397510015100891965212185630043409727494),(491,810731501515186228),(493,12215287853),(505,108312768168068),(506,109412279795844),(507,116009349562500),(508,124805442584708),(511,572010485097603104),(513,414377899861417989),(514,53332018757652),(517,11953868503918762827780),(518,11953940561512800755716),(519,11953940565911115702276),(520,1783483732595408962),(521,1058471820808724524),(528,1765436344710070278),(529,954875284611965060),(530,1026932878649892996),(531,125358554259597),(534,179226167279687),(535,1031441426146467884),(536,179227241136199),(537,118210990497894),(538,14362935495),(539,9076843043636752203878),(540,9076870068534930358374),(542,15301640257),(543,1062977069368344687),(546,1841997538375368710),(548,1837526928123854914),(549,1769972933713297474),(550,864783493941952540),(551,12215287927),(552,995412078767800384),(553,98967321157672),(554,73751559365971334055264300),(555,55531511586857),(556,1062977070777671843),(557,1098978926540431404),(558,9445804932963335544934),(559,122609975935072),(560,1062960025931423840),(565,3837377684775725506565),(567,954873085051469896),(568,1806001730732261442),(570,1751958535203815490),(571,1824016129241743426),(573,499956736397221924),(574,2150158272886626212480041504374800),(575,7932955736791659724953),(576,8154415732770865184865),(579,5192772273754867972523330799837212),(580,134152700993689),(581,120407396073604),(582,129203489095812),(584,73753109063630655013429452),(585,262472003748189207586060640284),(587,9076798001594171465878),(589,33551602663442038795665414),(590,67076719484997),(591,129204898570342),(592,77380255538428507475165389),(593,106115154255968),(594,1153052362061488304),(595,954868685393428505),(597,14966546578),(599,2048768510207443320906212068868100),(600,1153052361860161737),(601,56631627194404),(602,9445602257235738828896),(603,262470491963644309505084358662),(604,237703832053155936910962720774),(605,158470228893074475671022075910),(606,1098978926540390553),(607,12215287837),(608,99517144965164),(609,250091696365773243590698541062),(611,30529029805961730265759748),(612,1067474620675252368),(614,1513254010118275088),(615,609133602644441523639749345288),(616,589330189420595642534363709536),(617,14027432032),(618,75566940623001156840759443),(619,1153052360249057324),(620,14027399264),(621,9445732875367754113120),(622,604183051560571944536686379032),(623,14026940512),(624,941364485729419361),(629,1044961020786016300),(630,212947751350578494225288208400),(631,1825629815405912092242252031639556),(635,8449577170192060063846),(637,864783493941952565),(640,77379333097628834548940896),(641,17614238565688349234385713802558775302),(646,212951076117893821544639143940),(649,68916704772859192939429984),(650,120960776315076),(654,633896635150124120166683238568),(657,572013784169455703),(660,970583378696047932070993559558),(661,262470491963644302907209203716),(662,17282012679046653944604089284296753156),(664,262472306053440099685920653332),(666,4990024949650259334720143267717217),(667,7181475932),(669,119311441764448),(672,119311441666144),(673,119311441272928),(675,119311307448416),(676,119311307055200),(678,119310501748832),(679,2150158270166174264548589119586334),(681,977398780306587745),(682,977397680794959969),(683,1026930678283706420),(684,70125778116882415158607968),(685,125906229289004),(686,32039854998554296940249104),(687,31435650392684366317953041),(689,9076793500193768792262),(692,9445732875369163464800),(693,117110270763177),(695,963886880704888861),(697,725126272807804936),(699,105565196288045),(701,572010485097168925),(703,7084364974253111541824),(705,5071211541165059897263096381726852),(710,14499519186090680950788),(711,121510733455456),(712,121510732496924),(713,121510733455388),(714,121510330736736),(715,579414275734836927699702841388),(716,121509792972828),(717,121510330736668),(718,995415378645057633),(719,17248010336),(720,995415378645057565),(721,77682560577619534917451926),(725,9445777926760680521824),(727,134152566628396),(730,1463728159052103746),(733,468429893160771625),(734,7248552027),(735,16845807780),(736,122610244370528),(737,1098998719897084000),(738,57177356402695),(739,7969961829223414095968),(740,122606217838688),(741,122610245099646),(742,1108014716520022118),(743,34636696854536),(744,9261337509270549151846),(745,1004422578033639521),(746,1004422574275289185),(747,32039855012065095822385156),(748,1004422578033639551),(749,141300130111585),(757,122610379333728),(758,122610379268192),(759,141302211256416),(760,122610378874976),(761,9445804951657180807212),(762,69826371133527),(763,122609573568608),(764,990910679572979756),(765,864796142486929472),(768,47834460299289),(769,119311038685280),(770,141301808111712),(771,9445732885817342951520),(772,8191345279406278180960),(773,9445732885817342558304),(774,9445732885816805687392),(775,125907236102188),(776,9445723876418527690848),(780,9076667383459068944550),(782,824250551634100326),(783,9076870065234516426854),(786,100067035111527),(787,9224444015624162623584),(788,9224444023324233981996),(789,1062975421309165769),(793,584377823914807808529235542044),(799,360328107062009881),(800,864783493941952557),(803,8707894634869057962028),(806,1062977070777794724),(807,999917329072070758),(808,124804368728166),(811,15906480172),(814,15638012006),(815,128108474212454),(816,16577388646),(817,1049464070926041191),(818,120960574849203),(819,106115624271968),(822,11274657832),(823,56631627194409),(826,4058747620859629346857),(829,1044961022799421484),(831,15637749862),(832,16577650790),(833,128657491853511),(834,16576921702),(835,16040943718),(836,121510329843757),(841,16040452198),(843,1098995421228212268),(844,3837377653436489867269),(845,64987622022541325113753625),(846,486445941139406884),(849,436889297707253777),(852,68915856024422285364953133),(853,117112149811244),(854,8707894644214906798124),(855,486444290798067732),(856,116560312827933),(859,7121258457454271889452),(860,50583239335955),(864,105011884245086),(866,15906725932),(867,9445804952203580547116),(868,1108014716318695526),(869,15906676780),(870,8707917141872414392364),(871,1031441426414854188),(872,1053962173867958469),(875,1031443076219551945),(877,77379443796107671557111836),(878,4685941401522220113956),(879,8449509606301105332326),(880,16040943742),(882,8560190076241860485289),(883,73753035317191155001876524),(884,16040452222),(885,109962437927015),(886,75566940623005555088842956),(887,619044377325407096303517343945),(888,40878588658308655252281199112474664996),(895,8560320698775345209508),(896,990909029164687404),(897,495452590436966473),(899,1067481769849749549),(902,972895729294418073),(909,69218382739866198042026080),(910,69827176546398),(912,57430765657765662059315344),(913,833265441161150488),(914,4990047222293879285499063180378214),(915,69825297104947),(917,486445941139071012),(918,16577388670),(925,16577650814),(926,1112518865903722660),(940,16846250110),(945,16846119038),(946,17248559230),(947,1071984266945257574),(948,131406606360702),(949,138003676127358),(950,135804652871806),(951,141300197212256),(953,184665178586136593),(955,9445602261634255102097),(956,1153052361390276734),(958,53332622581777),(959,9445859000902036734078),(961,9445859000900962992254),(962,9445859000902036996222),(963,138004414546047),(964,131402243899518),(965,1076429586952806473),(966,454910296507916324),(970,9445804936813304160414),(974,62870636594530326946349084),(975,60480052568134),(976,604179726793211598816805068946),(977,972894630654509084),(978,1098998720098902044),(979,3837386685926861209608),(980,9002970490149880463388),(981,9445804952206466400352),(982,990879888682876956),(983,968391027940376672),(984,70730314867715269238456372),(985,869299193969451110),(986,9445602257235738828828),(987,8154442781860312825920),(988,1130528864486801508),(989,17248559200),(990,128657491853504),(991,747946131526361692699946388740031140545302907005479993348),(992,73752444949314398447247396),(993,14499438098204019703812),(994,14647012050793696116740),(995,454914145738465353),(996,14794586003383372529668),(997,1153043563149647998),(998,1071967225186164832),(999,15089733908562725355524),(1000,10200784920),(1001,12886147096),(1003,3219725),(1004,1098999269787607193),(1005,106115691053182),(1006,9445602261634254635036),(1009,7010591510958192271462),(1011,106115154387040),(1013,572010484828872721),(1016,3350807),(1017,3219739),(1019,869299193499615328),(1021,3318049),(1022,3350817),(1023,8560320693277451386924),(1024,3136275284443231682585),(1025,3350821),(1026,3187007),(1027,12080840728),(1029,108314177724548),(1031,3350823),(1033,7933059328928937877606),(1034,15302295652),(1036,7121267469050499432550),(1037,105559626350633),(1038,3219773),(1040,14228652116),(1044,3350845),(1046,172883715516359266756832274683508545830942),(1047,9445795925764081000544),(1048,140751716917332),(1049,12080021549),(1050,89070240825351),(1052,3252551),(1053,3252549),(1054,824258248953348140),(1057,140751716122676),(1059,869294244153262124),(1060,1067472972682002476),(1061,1099008066819752038),(1062,7121298997547969486944),(1063,3837251568591855493145),(1064,12886376500),(1065,14228553812),(1069,106114550341728),(1070,67076987985997),(1071,900808995714924616),(1074,129207046316134),(1075,752698978318211617057430175752),(1076,869287647553167413),(1077,125357748199527),(1079,9445804952206936621100),(1082,69218936178212807294337126),(1083,1026909785281298532),(1085,855784545454309478),(1087,70124486763724767159984230),(1089,8560158544446459281452),(1091,1031425481080111148),(1092,11879563308),(1093,8781695138458540515430),(1095,6493974536619681030188),(1096,3837377677625947004933),(1099,106114751643692),(1103,9445602264933125660716),(1104,1153027620230922284),(1106,810737003167514676),(1107,3984965149811403989012),(1108,1058471817587605548),(1109,905319193217540233),(1111,38387305919409498479984711),(1112,16577372324),(1113,1044943977483362406),(1114,463922444504809545),(1117,11879653534),(1119,9445602261634255036512),(1121,9003074085041038983270),(1124,6494037630451750895660),(1130,729666712316706840),(1132,14227767341),(1133,1058471818325942316),(1138,7121267459704650645606),(1141,117110136397868),(1147,864780198695960640),(1150,4686022498754461663263),(1153,1099004214502015020),(1155,12885336109),(1157,1031414485225668652),(1163,819754649326493842),(1165,9445602261634725052560),(1169,77379222417164391754752096),(1171,1031411185482768428),(1173,905323042246434860),(1174,1098977826827182124),(1176,100617462030380),(1177,1026913085091373101),(1178,9003002016997143888004),(1179,101167217549356),(1180,8707894651364685422636),(1181,828762947690086502),(1183,604181237950472604105569484844),(1184,9076870049834910638119),(1185,959382731254702124),(1186,1031433178601300070),(1192,1053962173800874068),(1194,815242248974598184),(1195,609138438753350140622057127958),(1200,73753182891128349166551142),(1205,138003206545604),(1207,116561118937240),(1211,1472735358306844738),(1213,1108014716520284262),(1217,9002826343619750215724),(1219,1967626492089252924174547663650822),(1225,12214337564),(1228,8707894651364685938852),(1230,7416419872882147139680),(1231,7859177766045869088832),(1232,9445732885816604360800),(1234,9445723876418057928800),(1236,9445723874768790487136),(1239,2048733842747781322038237747789828),(1240,1099007517063979172),(1244,633892403614634591978979000416),(1246,7416383839136856023180),(1247,117112149655684),(1248,75566940582470409327886514),(1250,8191327264458147430550),(1251,968382783817932895),(1252,12953460894),(1254,124809335472341),(1256,3837377677626752401433),(1259,1062975420436652134),(1261,7969961819327675179072),(1266,12953501724),(1268,7950996749916597936591788721905699),(1270,756693258285949060),(1280,11274821672),(1285,106115691372688),(1290,12080128052),(1294,3984965149811403948052),(1296,121501739647029),(1297,15301640237),(1298,436871705521209361),(1300,1474625),(1304,3984965149814423920681),(1305,486445391383207977),(1308,13422362689),(1310,64986884076261718724296848),(1314,1491067),(1317,53332622442525),(1318,13422362677),(1319,9445732883618118344800),(1322,1098999269854716051),(1324,109964048269357),(1325,1572909),(1328,1004372544080232558),(1329,572010485164728352),(1330,7969961814929763090585),(1332,968391031162069145),(1333,106114751733918),(1338,12886278184),(1339,833265447134036008),(1340,1049449226176331828),(1341,89070240825402),(1342,959364587500781715),(1343,106114550341785),(1345,56631627382820),(1346,32947065962176272769777685),(1349,97318120980524),(1353,125357748953229),(1356,14362001473),(1358,125906430894243),(1359,454914145604149284),(1360,7416419880579332604062),(1364,7416415375880193605790),(1366,869295345141883030),(1367,604179122219364580645621506084),(1371,8560320698775009566884),(1372,108312969625746),(1375,207996898847158477818741964804),(1379,75566866754954021261688934),(1380,7010587004609114587238),(1381,12885426205),(1384,1491009),(1387,138003475005653),(1395,117659959255191),(1396,463922444504834121),(1398,572024230804963375),(1400,9076798002144061079635),(1405,59380540940324),(1409,1071965574308085862),(1410,1099007517265797316),(1411,122608365330550),(1414,125907034874025),(1416,8560320698775009304709),(1424,7933005281335362977945),(1426,328785314464317460),(1427,14631002263),(1429,9261256435132012273865),(1436,905329640255856742),(1438,328785314934104084),(1440,3578997135614385790996),(1442,454914145604149268),(1443,3837377677627759034388),(1444,3726679198787327729689),(1446,1031448573777617060),(1448,486445941273698372),(1449,50583374045252),(1450,968375087236694163),(1451,3579051196402905620505),(1453,70125667490469417988964485),(1454,549494686386659373),(1455,50583374045204),(1457,968371786755547283),(1467,59379802611732),(1469,633895425966095133300089233584),(1471,106115020169380),(1484,7969817698090406273160),(1487,53331682893845),(1488,69826907979838),(1499,67626139820100),(1501,11274723368),(1505,414379000178384921),(1508,144128933380644872),(1509,1076465322825826422),(1511,468418894219214865),(1514,3837377677628765667349),(1515,887268507200036900),(1535,9445602261633785397393),(1536,1490997),(1538,2576128491667288936085706539925510),(1539,633883637500336694137533497496),(1541,1031445275242553477),(1543,414377898519330841),(1545,9445602264933259804825),(1546,7971242015575308086645525475139590),(1547,69825498636350),(1548,436884902143983641),(1551,11990680904179520684036),(1555,8523710556),(1559,486444290798067748),(1560,3984951630217771032612),(1562,67077457846357),(1568,604186074354943536047022768328),(1569,92919000735788),(1572,117110941868213),(1576,117110337872019),(1577,128657491853370),(1580,1053962173263904832),(1581,1053962173263806516),(1584,436871705521192977),(1585,2576128492272046993798200480104454),(1587,7084364968756828586048),(1590,463926292661215268),(1593,572010484828979259),(1596,128657491853494),(1603,117659824472129),(1604,1677885447),(1605,609123930057148783290159931400),(1613,1053962173263708200),(1616,531476438915391558),(1618,572022030372134943),(1619,2474746156930573076588095393259541),(1622,12148170884),(1626,427859558866821140),(1629,4686004451915929427988),(1633,3837233542096906035205),(1639,172881056634402425068398018199786461724678),(1640,9002875898615794270360),(1641,101553347930352102320373776),(1643,134153372098741),(1644,2147688455),(1646,572022030372397118),(1653,1098984424232886436),(1654,486445941138989091),(1656,1031415034175504428),(1657,12886392885),(1659,328785314866995220),(1660,184663529318678545),(1670,3837377657284981891077),(1674,74356059178275094559613072),(1680,3984965149812410720297),(1682,486445941139406916),(1685,1026937274548166740),(1686,6174711875),(1694,12886376512),(1696,6107603012),(1697,58337459990911849834709055),(1698,125907034890421),(1702,84023517447329088113098760),(1713,99517815881786),(1715,1053967671761666148),(1718,477900472245684997228256264279),(1719,1098984424098439315),(1722,1026919682362613907),(1725,328789163828871193),(1728,117658147291287),(1732,7084364974254185283648),(1737,70124486763723117422739619),(1742,8560118009301034123397),(1743,53331682893849),(1745,9002875898615525736489),(1756,999917328065290387),(1757,98967321321512),(1760,70125113998062017867710609),(1762,1053962173263970376),(1765,3837377684774920298501),(1774,3837359656632313913361),(1775,1031449123533430937),(1776,74356059205296692592320662),(1779,828761847036739624),(1780,968374536876777616),(1782,1252047977422446613),(1787,1490989),(1794,60453338465722317271195801),(1795,1572917),(1797,83015275585544),(1798,128657491853377),(1801,14227767349),(1802,128657491853357),(1803,534852968530387177594783252633),(1808,12953501749),(1811,9002875898615794171941),(1812,14362001461),(1814,1053968221517553861),(1817,125357748199465),(1822,4362403864),(1823,1031443076219551877),(1826,10200981528),(1827,89070240825409),(1830,2576168112700570624422408457125954),(1831,900812295524974729),(1833,1031445275444158597),(1836,117655663714311),(1840,1573044),(1842,69826908110910),(1846,7416487432919978786868),(1849,572010484829167638),(1850,584377823914875376269286883422),(1851,117110270763161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc0c883430fb9 0x123c35283a30b42 0x6a43dd814b095a 0xaf4148867f0e12) (w 0xfe430f41a98d0a 0x44341801b0032 0xaf42b28294857b 0x1a140d482ab0322)) (q (w 0x19fc3dd814b095a 0x119a0d4c2c10522 0x1b44008868313da 0x12b40ea839d0d8a) (w 0x163c0a587cd09b2 0x25e2008c54705de 0x441f442918cde 0x1aa008c7bb0e12))) (q (q (w 0x216c491837d16b6 0x1eec38b82fb1392 0x1ae2a387cd09b2 0x243c14886c50209) (w 0x441ab828d0f9a 0x460a581a900d6 0x1ae256829f0f6d 0x6403c8155008d)) (q (w 0xab419f42918b42 0x118c3a08731018e 0x15842b2801d0f0a 0x12b403586c50522) (w 0x1c5c1ab80110792 0xb040a587bb09b2 0xf4c16083bb0fb6 0x272445f401187a2)))) (q (q (q (w 0x1eec61383bb0fb6 0x462ba86b30022 0x1a2c38b830f0991 0x1eec26c814b0022) (w 0x17c43e5885a8023 0x1cec3c1406b8f76 0x117c39d83848523 0x1b141c58c52853f)) (q (w 0xbbc2c784ad0d12 0x117c39d8784855b 0xce61cd8590857b 0x210c10683a39092) (w 0x1acc2ba83750c7a 0x210c1cc83a2841b 0x8362cf820d0802 0x1bdc26f87db0ef1))) (q (q (w 0xab410643a3803a 0x167c0ea83a2841b 0x1d8c3ac8dc48747 0x371419c895287a3) (w 0x83425686a10296 0x1584313896c87a7 0x12b41e883d31b8a 0x22c43c24463841a)) (q (w 0xe240a4446d8b3e 0x1f240fb87f502f2 0x169429280cb0a56 0x26b40fc81ff08da) (w 0xaf44ea84e51146 0x9e20380270b3e 0x9c57d81a914b1 0x274c5a98b5f0d66))))) (q (q (q (q (w 0xaf44ea875f0aea 0x8342cf83d107a6 0x123c2d086c50d2a 0x9e15684ad08c6) (w 0x9c4a983931441 0x8344e984630d8a 0x64c48c4027855a 0x19dc71983c50ba2)) (q (w 0x12b4013866910d6 0x6a44af40278b3e 0x1b141c989a71442 0x167c25682951ace) (w 0x169431389788293 0xaf4501814915d2 0xab44fd89d90b3e 0x52625680270f72))) (q (q (w 0x52c6b3833912bd 0x12b401381490d42 0x5263d88842804f 0x5e601381cf0d95) (w 0x5e436583890605 0xedc08d4027804e 0x150c3bc818f0f7a 0x117c39d852f0a72)) (q (w 0x1ef208dc0190d06 0x17ac05e87790fb6 0x1c5c1f9846508d2 0x594341801b0032) (w 0x167c25686c30d16 0x1ef200dc02709b2 0x5e626c8717060a 0xf920c7c4ad0f79)))) (q (q (q (w 0x316c0c9c01100d6 0x326c0c78afb0412 0x5e4384865d0d22 0x12b435987071ace) (w 0x5e600d80270b3e 0x63e013859f0325 0xf9c3bf872d06d9 0x64c1db8c068327)) (q (w 0x216c1dc806a8327 0xcc04182ee80d7 0xee44de8e17084e 0x153403584d90fb6) (w 0x15341d185c907ca 0x12b40c7806b0326 0x1b14352801b0b3e 0xdf4348870902f2))) (q (q (w 0x1dfa019c0270cba 0x1aa2041c72d077a 0x197434880330726 0x1b1400d80270d66) (w 0x296c362401b82f2 0x1f6c2e487788067 0x1c5c019830f1392 0x13642cf81790036)) (q (w 0x444ad401b804e 0x27dc1ca89a31442 0x272426d8c068067 0x1ac00883bb0fb6) (w 0x15843bc86270f9a 0x9c00d85650b3e 0x441ca84508023 0x5e600d858f0b22)))))) (q (q (q (q (q (w 0x7423381370675 0x115209bc4d90a9a 0xfec4b381370726 0x44410817916a6) (w 0xdf43a087310066 0xa543bc87850c4e 0x15842b2858f0b22 0x9c2cf85750036)) (q (w 0x1d8c3ac811a8023 0x4400dc2bd0e8a 0x2882008c59f095a 0x316c2a389511c1a) (w 0x13642cf84ad16f6 0x1be435086f3004e 0x232a019c0110296 0x15d4510895b1786))) (q (q (w 0x46c1cd88428237 0x1364228806b0a02 0x15a42c8858f0296 0x1ba401380330ac2) (w 0x16441ca859f0022 0x2b40d040118066 0xb04008402785da 0x15842ec87688023)) (q (w 0xce008801d0e2a 0x5c2035c2191b25 0x1f0434d411b9526 0xbbc2fc41378a7a) (w 0xc8410c833e8297 0x2a4c302817082f3 0x175a0c7c51b0a2e 0x46c3d14193892a)))) (q (q (q (w 0x5c405b88188343 0x23941af83270276 0x6a603d8170816f 0x73e1db876f07cd) (w 0x1dfa0fbc4850b39 0xf9a0ffc3c50eca 0x10d2106c30f0eca 0x1e7a14ac3cf057a)) (q (w 0xf2452d42ad885a 0x1acc5a8824e8583 0xc0419082b91192 0x2a4c55c83fb0607) (w 0x199420b89850cee 0xc8c7238c0b1322 0xf2405688210642 0xe046d18a291222))) (q (q (w 0x19941608ab90e72 0x2b441081230646 0xce651483210792 0xe8e514831f1489) (w 0x1acc03d83010571 0x15d41d18793072a 0xf2439c8cd10672 0xc841918e47045e)) (q (w 0xb061608a290246 0x29aa191c45f0f05 0x115c48843398b92 0x296c09283891322) (w 0xe246b143a38aea 0x10541bc43a38746 0x17440ff43798d16 0xf4634283c50fb6))))) (q (q (q (q (w 0x87c49c85831151 0x1cb43bf43d38c42 0x178473a4407876e 0x16a44bb4417898a) (w 0x109e31f85e30862 0x25221eac8fd07a9 0x169430684df1416 0x10b63ad83a11742)) (q (w 0x1c41f288330609 0x2522228c071085a 0x101c4a44455876e 0x134c16d871488af) (w 0x1ccc3a2875918b6 0x17244e485c108ae 0x195c62d42db8ef2 0x1d6c73244578d8a))) (q (q (w 0x137c3fb83a10fb6 0xa444ad44638da6 0x316c38185c90ec6 0x1ba43708615014a) (w 0x1b4c3dd87db07a2 0xf943ad8bca8523 0x1eec4af82910eea 0x13644a986fd09be)) (q (w 0x12dc0598cc28523 0x18fc3d384950786 0x252438d890d00aa 0x257c30d82c90742) (w 0x1e7c32a865b1cca 0x10ac38e85b90b66 0x1d6c446894f0ce2 0x2522059c9530eea)))) (q (q (q (w 0x1bdc1488113128a 0x52430687050dfa 0x2cc349868710b6 0x151c2a484351196) (w 0x256c27e86d30f76 0x216c0a4860a8227 0xa463dd86930d0e 0x1eec00e870508c5)) (q (w 0x5241a480b28787 0x216c0ea86e31196 0x1eec08982910786 0x29844ad84fd0da6) (w 0x44e36987750eb6 0x52605288890a39 0xbfc14582591155 0x19fc0b4429186b6))) (q (q (w 0xbfe0eb8bfe82d3 0xf841f182f310b5 0xd260e580a485e7 0x6ec0e588971235) (w 0x26441c5816382c6 0xf0e21e89a712f2 0x3061db872d0181 0xf0e4c883890785)) (q (w 0x1c5c25284df07a1 0x288c10e4463878a 0xd2e1a5876488cb 0xf0c21e8765134d) (w 0x97423d818a88d3 0xe841d98ba11cca 0x309c50182d116aa 0xd2c234875b0112))))))) (q (q (q (q (q (q (w 0x312443b89fb0b02 0x288c02b8955045e 0x269c19589c31172 0x7e44bc83c3087a) (w 0xf0c3dd833708ca 0x63a0c5c43d134e 0x52c17786970a8e 0x1c07d418f8eaa)) (q (w 0x1f40b840fb8006 0x151c08d407d8b36 0x46e0a582ef0e02 0x1dd42bc85a907a9) (w 0x8fe0d7823e8697 0xf0e30680110e29 0x269c0c5835712f1 0xeec4e4418b887a))) (q (q (w 0xd940e383e307d2 0x2644bc44658eca 0x62c471832b1322 0x184204cc43d134e) (w 0xb4c13b40338066 0x393a0c5c1d50a9a 0x27243bb40bd817a 0xb4e2e0827484ef)) (q (w 0x68617785490341 0x10f606c84ab0c11 0x11a617e835d07bd 0xfa41f183bb112d) (w 0x26604c881488db 0x682231c76f08c5 0x17242b4447b9352 0x13261af884c895b)))) (q (q (q (w 0xc9c13a845f0239 0x934556834d0452 0x18c39681c310b6 0x4761db876f06ba) (w 0x11740e1c4a507a1 0x23da114c7650cba 0x24dc19b8109043a 0xd361ad872d0262)) (q (w 0x1ca4274846b03cd 0x2d4c3c88c2e88bb 0x4cc19b89a303f2 0x1296200896706b6) (w 0x182c09e845f15cd 0x1296252899a827b 0x12942a6834d12cd 0x381c4a6811b1042))) (q (q (w 0x1eaa1a6c1c90132 0x4462c86e11466 0x136430885910b32 0x167c3c6899b0a9a) (w 0x129604c86bd0392 0x29409e86e10105 0x170426f802f18b2 0x182c30884250b92)) (q (w 0x2a4c0b5859f05ea 0x1e8c1778ad70392 0x167c4d4402f8a92 0x129441082ef005e) (w 0x724489834d0302 0x4f66188a38805f 0x19e42008a85168d 0x4f604c813d1472))))) (q (q (q (q (w 0x7e419b835b15a1 0x29209eca29027a 0x21bc37488ab0f3a 0x7400885c91112) (w 0x4f42a684d90c22 0x4f601781c90b3e 0x4f609e8a01005d 0xbbc0e4859f08f5)) (q (w 0xe4c09e882102d7 0xd40a4402f805e 0x180c0de81cd027b 0x21bc32b8c588293) (w 0x6062e086e90be6 0x6f40e68607014a 0x167c4d484d90a8e 0x17ec3bc42f585de))) (q (q (w 0x266c26c886f0b92 0xaf44d18b530802 0x443de87590dc2 0x167c2ba85910b32) (w 0x30bc35d89ae869b 0x10045a380e501e2 0x19e446889971132 0xd3427e800881e3)) (q (w 0x1acc57d865c88f7 0x294374886f0e2e 0x11ec0de81cd1112 0x167c078899b09b2) (w 0x162406589ae81e3 0x65c261812d167a 0x265c44c805508f6 0x32e078820b11a2)))) (q (q (q (w 0x1ef43b1808312dd 0x1ba443785f30cae 0x240de81cd014a 0xd34065899b09b2) (w 0x4f2041c59f09fa 0x180c0de81cd127e 0x46c35585af19a2 0xbbc3aa85f905ea)) (q (w 0x381c4a680831042 0x20e01780990b3e 0x21ba065c0ad05d9 0x73449f80350f12) (w 0x33442a38603037a 0x17e408d86ab0b5e 0xd62cf82ef0eaa 0x20c06588211452))) (q (q (w 0xb8c3784083805e 0x1364078c65d0e2e 0x1a141e282831336 0x19e410288211466) (w 0x28c209ec59f0d7a 0xd9c21a81431282 0x253434283c50eaa 0x8144cd8e071466)) (q (w 0x4f417786bd0cf2 0x1a14078428391a2 0x73405286e90d52 0xa0c26c89a9037a) (w 0x1af42cf813d05de 0x26433c8083040a 0x20e0418393005e 0xe444868035094d)))))) (q (q (q (q (q (w 0x20c489802f118e 0xbe04189130726 0x276a01ac54d1349 0x20e01780770a86) (w 0x385a078c0a10959 0x21bc37483c506fa 0x153400884d901e2 0xfec200839d1336)) (q (w 0x26404189a316a6 0x20e01788210b16 0x70426986e90035 0x117c2a186070c16) (w 0x181c0c081c08037 0x153426c803501e2 0x2d4c200839d1336 0x264041801b1346))) (q (q (w 0x167c01788210b16 0x6c73b89668037 0x2bc200dc02f00ee 0x65c094850901fa) (w 0x130c4cd84d9003a 0x2d7c4d189971132 0x2264261899b0a82 0x268c22f873b132e)) (q (w 0x162c076859f16be 0x17242f685f28107 0x189c4b3413d8dc2 0x1ef43ac86e1027a) (w 0x1ef209ec5950b1e 0x73643781818cae 0xf1430f83430efd 0x138c4a188b5067a)))) (q (q (q (w 0x1d5456b8517139a 0xa0e4cd872d063e 0x65c31f85210259 0x1694303860b098a) (w 0xa0e4cd80550506 0x22240ec86c50301 0x7320c0c5c90b82 0x1de43b18759077e)) (q (w 0x134c3de41cd8c4e 0x189c0e687630eb2 0x10d414181810f16 0x268c4b3813d1336) (w 0x6c46880831042 0x606017809900ee 0x7362f984d70f79 0xf14368837d08cd))) (q (q (w 0x55c05d81cd0dc2 0x26a430381870b82 0x4f40c0854709b2 0x23440418821073a) (w 0x4f604c802f0036 0x6063ac86e10579 0x62430580c302ad 0x6043de87630b1e)) (q (w 0x1ebc278853b149e 0x20c410813d08be 0x26400d88d1005e 0x1d540bd401b8b3e) (w 0xbe1ca802e8107 0x197421c401b8036 0x6c01789128187 0xcb43c7872e8037))))) (q (q (q (q (w 0x29dc4ce402f8092 0xcda024c2630392 0x24c44b7413d94ee 0x34f41318223027a) (w 0xf1c4b341578036 0x6c69e822302ae 0x124243894c82af 0x1e2c1288b028093)) (q (w 0x266c21a867702fa 0x5ee28f80991132 0x12621d80491041 0x2e640788c671541) (w 0x1a4024839b129a 0x2ac1b0817b0a9a 0x208400d859f12ce 0x1a60e481a08093))) (q (q (w 0x55c1cc899f1299 0x12ba024c0490036 0x1abc1ba8637041e 0x19dc35e8d41185e) (w 0x1c3a055c8990802 0x16640088c590dc2 0x17244dc40f18b22 0x19c383417d837a)) (q (w 0x20bc37086e9078a 0x3c40be88bb0f2a 0x268c0bd869109b2 0x259c02481570036) (w 0x2ac41040679042 0x150407886068157 0x2ac4cd869109b2 0x6c04c806708be)))) (q (q (q (w 0x167c02488d102ae 0x134c25481688093 0x7e42a3842515f6 0xd4c1e385170a36) (w 0x381c4a68755011e 0x12417789670036 0x12604c81570d7a 0x126024839d02ad)) (q (w 0x12462180cb1041 0xe4c02440678036 0x5aa033c067011f 0xbb40248067072a) (w 0x116c17440ab8092 0x6c50a80f18eaa 0xb041c8812300ce 0x6e04780490156))) (q (q (w 0x301a024c35f02c5 0x2f40904067860a 0x62c1f189331c0a 0x1c41b283370fba) (w 0xd7c1db83e2811f 0x252a055c76f03aa 0xd9423640bd8736 0x264a090c76f03aa)) (q (w 0x264a0abc3c9076e 0xf240ab82f306be 0x12fa0b4c01b0ede 0xc14264416b876e) (w 0x416370810482f7 0x5ac1cd817b1291 0x48600d812102d2 0xe6c0b4c07107c9)))))))) (q (q (q (q (q (q (q (w 0x232c1db830502d7 0x233400d876f0182 0xc946f041218242 0x5ee086821104ba) (w 0x48400d83b71bed 0x304c047894882fb 0x6c0ea876f0732 0x4841ce817d0242)) (q (w 0x1de433783c4811f 0x1dbc1f389c90b92 0x216c337825882fb 0x232c1ab861902fa) (w 0x233439683b70732 0x6c04c808f118e 0x279400d408f8242 0x135c2f98c788243))) (q (q (w 0x5f626f85c10ed2 0x1c6433185410add 0x18341e28011020a 0x137c0be83c3003a) (w 0x1f6c44b81d70242 0x48c00d876f0776 0x17cc32b8c78820b 0x216c2fb86e910de)) (q (w 0x17242e0889707ca 0x216c45041218ede 0x41409087790dd2 0x5aa082c01b0ede) (w 0x1dbc1db85c9112e 0x48600d808f020a 0x4840bec38b1295 0xedc2e4889702d2)))) (q (q (q (w 0x1dbc04781050182 0x2d7c4ad41218036 0x198c42180eb0a82 0x1c6400e85750b2a) (w 0x195c269885b0c1a 0xe6c62d86e9078a 0xedc3bc80c102d2 0x41413a87590ec6)) (q (w 0x484182801b0ede 0xa6a00ec08f0036 0x25b2082c7790dd2 0x10d430f823d0286) (w 0x28cc2dd86130452 0x1db410286790d7a 0x27241db845f0ed2 0x27241e141218776))) (q (q (w 0x48451984df078a 0x1dbc1dd87db03ae 0x8f40a141218d7a 0x10d44b687430c3e) (w 0x1a141e282290efe 0x172422f89c91466 0x48410286bd0ede 0xf120c3c0990036)) (q (w 0x61c0c4c7791466 0x6c09086bd0ede 0x96414d41878132 0x19743a184350c3e) (w 0x28cc23183c503fe 0x1dbc2e4845f1392 0x26400d81210d7a 0x23c00e81870e5a))))) (q (q (q (q (w 0x6c3b781210312 0x26400e86bd011e 0xca200ec01d0cda 0x31c3ab8281056a) (w 0x1eb42f6859905de 0xe6422a408f80f2 0x75c1dd8a6b011e 0x1dac3b685c10fb6)) (q (w 0x6c00e8363076e 0x31e1c582e4811f 0x6c00e8263011e 0x1f6c00e876f05fe) (w 0xbbc2a8408f8036 0x137c07b80330c1a 0x29ac25a807903ae 0x183400886cc8067))) (q (q (w 0x1e401984df0302 0xeec53583b90ede 0x6c3ed81d7003a 0x166470a4033811e) (w 0xf0c30686db0dc2 0x29ac3b7803309be 0x1f6c0eb801d0776 0x31a019c08f0036)) (q (w 0x1dbc17f808f84c6 0xcc00d87db003a 0xc2c04781688067 0x74019801b0ede) (w 0x6e019801b0cce 0xc8a00ec2fd02d1 0xce40e740338e76 0x13ea047c76f04ea)))) (q (q (q (w 0x31e428801b1452 0x3de00d8acb0899 0x1e44de412195a2 0x29ec1518290830f) (w 0x261449b8337043a 0xd6c06d81150802 0x19e41c083930e5a 0x2641c088cf1452)) (q (w 0x48407b88210036 0x7120c4c0f71402 0x1ccc009418b872a 0x2941de86e90912) (w 0x169439680db0316 0x233c0cb85810bca 0x6c4108a290702 0x36e09080f70312))) (q (q (w 0x24b409c807d0849 0x1d5434b851b0146 0xcda051c5f90a96 0x28c0b8893f0272) (w 0x17e428d854b1526 0x28e47587550d2e 0x31c0908e7701b5 0x1572063c0f705da)) (q (w 0x2d5c19a809d19f2 0x69c2f4853701da 0x16d401140db8b0e 0x18f431c85850c2e) (w 0x3492090c5bd0d3a 0x16f42f485370326 0x1e445eb87008273 0x147c27681730aea)))))) (q (q (q (q (q (w 0x4b415f82eb0aa6 0x1540a18d7b0086 0xe4c0d881230876 0x7e419d80990cf2) (w 0x10e1608755067e 0x4dc2ae85a71319 0x26142f485e50abe 0x1aec35a83810f22)) (q (w 0x2b40d886790242 0x11cc23c81b28243 0x10c090800507d6 0x7e41178e470192) (w 0x1d5434b833f0b5e 0x19e41c98cd91452 0x6c0d882c10132 0x31c07b80ad1042))) (q (q (w 0x1546458142800b 0x1d541d7833a8087 0x129c1c882c1121a 0x31c09180051226) (w 0x34f4111813c800b 0x234207bc263018f 0xcfa063c263018e 0x259a090c1791b12)) (q (w 0x4de010894d1262 0x1413188211516 0xbdc50e41798036 0x1ef42e581d28313) (w 0xfec32b80130e02 0x284374829905ae 0x232418182af0572 0x16bc090874100f6)))) (q (q (q (w 0x1d5411180f10b7e 0x4e54581231596 0x484127807b1191 0x2b2c3aa822301e2) (w 0x19ac34283c50496 0x2a2c69e80130cd2 0x264063812302f2 0xbb2009c0050036)) (q (w 0x4c0028a290982 0x140788a28818f 0x2b441082c10246 0x1652d8013018e) (w 0x29fc106817b0149 0x4e1af83b70e5a 0x9dc3ed40ad8dd2 0xbec1f340c78776))) (q (q (w 0xf840df83e282f3 0xf2409e40c7818e 0x5ee1cc8832827b 0xf841f481cb0fb5) (w 0x1f6c0dd83e28317 0xd8c0c5830914d6 0x1d8c23f85d28327 0x1d9406341a18e8e)) (q (w 0x247c0318972818f 0x6f63a388188367 0x6ec0e589c90385 0xd220dfc3c50eca) (w 0x3044c941c38376 0x1d941ce81c58792 0x2c9a0e6c17b000a 0x4ec0b880470ace))))) (q (q (q (q (w 0xc8411c802d0062 0xd940e3833b066e 0xc617e87b4805b 0x2ec35b86a70b2d) (w 0xfa43ed81850172 0x88c17e8363113e 0x2ee182888e8173 0xe2c05e41cf838e)) (q (w 0x101c0d0877883a7 0x2b600980ad0142 0x74c002835f13c9 0xc140c541a1900e) (w 0x74c0ebc7650317 0x6860e680050342 0xe1c4f2835d1221 0xedc3b283e483b3))) (q (q (w 0x2cac4c2420f860a 0x10c2e98c530aea 0x1d1c3b187590bca 0x262c3bc84070b4a) (w 0x2941db872d0dd2 0x65c0dd81cb07ba 0xdb41c389d1041e 0x76413182090cf2)) (q (w 0x3bc0c441d98246 0x7340ec800481df 0x75c00d81a10132 0x6261cd81cd000a) (w 0x75c486835d1291 0x179c32b86c683b3 0x1d8c3ac85a518b6 0x29437484070ef2)))) (q (q (q (w 0xf940cb81bb0396 0x764131836d02ae 0x48c3b2830503ae 0x10842c6821482af) (w 0x55c00241d9896e 0x6c0c481a1039a 0x55c0c4817c82af 0x62620081ee82af)) (q (w 0x55c00287650389 0x1f441b280c68343 0x31e00281570342 0x1d940eb8193075d) (w 0x7161b183ae8327 0x64a107cc511bcd 0x55c0638123039a 0x2e41c14193800a))) (q (q (w 0x7340ab81930eca 0x107438040b9800a 0x25a406d41938b36 0xcac3b280c11086) (w 0x57c068814c8183 0x215c3eb87f300e6 0x5cc09c86bb099a 0x3a45a08c610252)) (q (w 0x69c52585870716 0x2592039c6791b3e 0x6841c580c11892 0x140ab80c70172) (w 0x1a7a002c0990036 0x132c05a401b8daa 0x155a028c1af00a2 0x2d604c866b1672))))))) (q (q (q (q (q (q (w 0xcda05cc0d50251 0x3060fc8205038a 0x143ba8b5d0131 0x3461c9844c818f) (w 0x4e613181b311b9 0x4e46288c49122d 0x236209cc36316fe 0xb4466414d818e)) (q (w 0x4e40a687551892 0xb60bd8a5b018e 0x314419d83a31269 0x2dfc10c88d90eaa) (w 0x296c0638363024a 0x18fc011412582f6 0x16b424985dd0862 0x11d47268841106e))) (q (q (w 0x161407f863d0896 0x26dc48f8c270af2 0x1dd435e875b1a56 0x8e04c84b3000a) (w 0x3040118c491325 0xf240168123024a 0x2640bd80c714b6 0x9544ab4023873a)) (q (w 0x139432888f70d26 0x3f408681091156 0x299409881451346 0xc7c2a681c900be) (w 0xd9412d402d8cc2 0xaac4c9405f8f76 0x296c1e4817b0183 0x302011c39d0046)))) (q (q (q (w 0x1c344d140c78792 0x14d429740ff92ce 0x8c07b410d8ac6 0x3dc09b87d281ef) (w 0x9f401189131516 0x24ac4a440f7800a 0x4f2092c0630046 0x68c01189530446)) (q (w 0x100408a89488263 0x68c09281310cee 0x3dc04c836900c6 0xc140108e44824b) (w 0x345446a41318046 0x2aa403087310142 0x220c675806b1b82 0x232c466822306c6))) (q (q (w 0x52030c691060a 0x1b643898c63098a 0xf54457879f0da6 0x1ad435d80411a5a) (w 0x18543358c350d66 0x143ba875b0132 0x15c4a440158b02 0x18400a8b3900d7)) (q (w 0x5601183050d22 0x16942d6852f13a9 0x30d435a86bb07aa 0x33ac15287310e6e) (w 0x25b42aa8223107a 0x544a988a3135a 0x1dd43ad80990046 0x3dc09281310b02))))) (q (q (q (q (w 0x252200ac00504fa 0x1ec4e288a5022e 0x14a45a481df0b4a 0x2234465895b0426) (w 0x9e422580571006 0xd445a9802509c6 0xae46968b450a0e 0x7e435986b50d76)) (q (w 0x100454f8555186a 0x49409880150876 0x1dd43ad809904fa 0x3dc1828581000a) (w 0x68c07b40158046 0x19dc2008114804b 0x3f43608de080c3 0x248439885ad1ce6))) (q (q (w 0x243c656806505c2 0x8840ad80611232 0x1d6c04c8025121a 0x5401180f7000a) (w 0x12dc13f8618804b 0x19643b886d9047a 0x16c445789210f3e 0x1aec1a583d50b5a)) (q (w 0x18543358c350d6a 0x143ba875b0132 0x28644289150b02 0x4561688b071b71) (w 0x16b449084331bce 0x30d435a86bb07aa 0x18448c890f0142 0x231c010890d038a)))) (q (q (q (w 0x5448a8885004a 0x8c2c080f7060a 0x1dd43ad809904fa 0xe6c4c94015800a) (w 0x1aa010c3c90fce 0x8601087e70046 0x8c703810710a1 0xb0407840258042)) (q (w 0x8c0128e6112ce 0xab2035c0210fa6 0xe4442840a18da6 0xe440838a1481e3) (w 0x84012896681ef 0x941ca8068804b 0x24ac69e402580d6 0x24ac50a41258046))) (q (q (w 0x940118021024a 0x860108e0700d6 0x840f98bbb1219 0x29d4010890f0046) (w 0x52c42840218042 0x42411640258436 0xcac1b681ec80d7 0xe6c011830500e2)) (q (w 0x282a092c02104c6 0x1eec0b4817100f2 0xbbc011830500e2 0x46a092c39b024a) (w 0x1872098c02300e2 0x74a09bcac9029e 0xf9209cc0931892 0x4c418287bb085a)))))) (q (q (q (q (q (w 0x8c00282ef00e2 0xcda092c1250272 0x1d541b28d6f0106 0x8c092854903a6) (w 0xbbc14480688107 0x3992034c083024a 0x20e3ad83a90db2 0x522092c0690435)) (q (w 0x259c08d818f063e 0x1d540a585470d2e 0x1a409282ef0046 0x1a469e802104c6) (w 0x46c1c880248237 0x1d3a098c0690046 0x184c24184850f0e 0x2a0c31d84250cc2))) (q (q (w 0x1c040fc822f07f6 0x1d54174869719a2 0x98c09282ef0046 0xb0401080990cf2) (w 0x46c00280690fa6 0xe4442881310a8e 0x46a010c11b00d2 0xbbc01080a301e2)) (q (w 0x860348023024a 0x14010827d1595 0x14ac22589e880d3 0x21ba051cb5f013a) (w 0x211c0e940f18da6 0xfa208dc0690046 0xbf41b1889f030a 0xb7c3e641258446)))) (q (q (q (w 0x2d12098c6670552 0x494463891901da 0x26461386b30f76 0x74c03480050046) (w 0x282092c11b0b16 0x112c38a85131082 0x1eec26c84611242 0x34b4300809d060a)) (q (w 0x309c35986b50d76 0x264010802301da 0x10ec2c5800500d2 0x1c8c098409d824a) (w 0x8413e809d118e 0x8c0e9811b000a 0x2204ec12500d2 0x66465a40a187b2))) (q (q (w 0x131c051882d1c9a 0x1ae469683b1168a 0x1d6c0768c890c02 0x309c35d86b50eea) (w 0x27433c800501ea 0xaac466858b0132 0x276034811b03a6 0x8403487bb1061)) (q (w 0x27401086b1013a 0x8413e80c080d3 0x25ba04ec069000a 0x8413e89130982) (w 0xd64002809d0046 0x274011891303e2 0x276002802104fa 0x84060c27d1325))))) (q (q (q (q (w 0x243207ac00500d2 0x27407a800b0fce 0x34f403480710046 0x1404e802104fa) (w 0x348428288a6813b 0x1e440c40f58cf2 0x264a08dc31f02e2 0x1b4c38a84df1416)) (q (w 0x1eec0b483a11cca 0x9f40048011060a 0x1c4011875b0042 0x496002809d00d2) (w 0x9f43dd80491325 0x840348125000a 0x39459e40498046 0x197431940e5935e))) (q (q (w 0x32ec23e412589b2 0x6dc653809709ce 0x26433c875b0482 0x1dca098c0050f02) (w 0x16dc2d9831d007a 0x139c39783710e4e 0x18d4098852b0f8a 0x49430a831b0a5a)) (q (w 0x1e0401186b30d6a 0x1a419782bb12fe 0xcd40cb80e51336 0x1f4c33c875b1122) (w 0x26404e89971132 0x124002802104fa 0x1cd47138638824b 0x1a4c06141398c26)))) (q (q (q (w 0xc72061c66104b2 0x1f1465d812f009e 0x185431b831b0a0a 0x309c67681390186) (w 0xaec072899b024a 0x1e044488197065e 0xe1c4a68069066a 0x98c4bf89971132)) (q (w 0x27433c87d30eb6 0x8413e89670132 0x3012061c049000a 0x8f42148ca1012e) (w 0x21942e6897b1346 0x265c3ad86610cba 0xa4c09640e59132 0x16cc18e803d009e))) (q (q (w 0x1cbc1b887270b6e 0x4c45ea852b0f8a 0x18d436e80e50146 0x1ef4296899b0c5e) (w 0x1e4c29b86b90986 0x242ba85990b22 0x1e0419a89670186 0x22644cb806912fe)) (q (w 0x843ad889104fa 0x1f4c04c809d0cf2 0x79a01ec0050092 0x82c31886350636) (w 0x1bc14588f6809f 0xd6c19b802d043a 0x274131827d12ce 0x1ec0108049000a))))))))) (q (q (q (q (q (q (q (q (w 0x724011817100f2 0x4fa016c069007a 0xd6c2a684d9087a 0xb463689671336) (w 0xf403481c902da 0x14024802104fa 0x1f1c4cd402d8132 0x259c09980e51346)) (q (w 0x1b7401e86b510ba 0x265c44c8775009e 0x1d6c010827d0092 0x26404e8679000a) (w 0xc6c3df80a280df 0x1bc30a8c6d08d6 0x15d42cc859118b2 0x19e4034804f005a))) (q (q (w 0xf40918899132e 0x1dd43ad809d10ba 0x25fc4a680990d6a 0x124002802104fa) (w 0x14b4066850a805b 0x82c318863508ba 0x381c016404f8cf2 0xd6c4b3402d8092)) (q (w 0x91a037c1f9066e 0x2034222809715f6 0x35c23b84490756 0x141427f8617098e) (w 0x18f431c872b0812 0x22644cb806f0dba 0x15f4676877510ba 0x19e461380f5129a)))) (q (q (q (w 0x25fc04c80050eb6 0x309c2ba816d028e 0x274010827d005a 0x1a401e81c90092) (w 0x1eec421402d800a 0xb4410898b070e 0x2c40da40218042 0x11c43fd85a907fe)) (q (w 0x13f413e8825104e 0xb60108581000a 0xf600284fd0181 0x2e7c2d48bcf0ab9) (w 0x126010800502b2 0x334a034c0930079 0x21540fc81b5153e 0x9e423a82b90ffa))) (q (q (w 0x282c66e80a700f2 0x8c0e383df0742 0x34b409184fd04fa 0x1dd42c088fd0132) (w 0xd7c01080050eb6 0x2634032898480df 0x1bc1c580bd00c2 0xc14034835f1ada)) (q (w 0x1aec35a86b30046 0x843ba8581184e 0x186002875b0132 0x5627e80150041) (w 0x16b44d1854501fd 0x1aec0c483d51336 0x1d6c33c8c270d6a 0x11344cb889900ee))))) (q (q (q (q (w 0x13f413e809900c2 0x842c080050eea 0x14a2030c01504c6 0x282c13440658b52) (w 0x1b7466780a7012e 0x8c72288cb073e 0x23f401684fd04fa 0xf43b881ef0c6a)) (q (w 0x6241ea85ad11be 0x19e461386bb0d6a 0x54696887d0eea 0x842c080990eb6) (w 0x1b741cf402d800a 0x157c13c8c631052 0x624027834b07aa 0x13f413e80230a06))) (q (q (w 0x309c35d86b50eea 0x143ad8d2d0cf2 0x5401085810132 0x205c1a8844a807b) (w 0x23413788670c6a 0xf401d803f010a 0x1ad427e827d005a 0x34b433c8c270d76)) (q (w 0x160404c8005002a 0x36c3e8802d8042 0x160404c8d2d005a 0xb603080150042) (w 0x11344cb80db0fa5 0x8404c8061005a 0x98c00284fd04fa 0xb67098015802a)))) (q (q (q (w 0x209440e806508e1 0x309c29b839f0d76 0x843ad80230132 0x14a01dc0050eea) (w 0x45413c826d0852 0x4ec24085750096 0xe1c4ac815b0236 0x7e45d08cdd1cca)) (q (w 0x4444e9893b1192 0x31cc03c89f7137a 0xf7c1d083b31416 0x262c3ad8679060a) (w 0x6cc0e3835f0eea 0x1404c88ad11ba 0x279401180150042 0x24ec6ba88c8807b))) (q (q (w 0x11c2c98b2702aa 0x282c1da807902e2 0x312418283df0766 0x8c0e3835f00c6) (w 0x13e6248806807f 0xf64f2803d007e 0x318a01fc7551305 0x2e8425d86d502fe)) (q (w 0x274c0418ca51cca 0x282c0538079137a 0x262c18283df0742 0xf2400a8021115a) (w 0xd7c002803d0ec2 0xf601189e5038e 0x55400680170475 0x1e40b880470b26)))))) (q (q (q (q (q (w 0xf7c1d98a0b076a 0x18c01e8c49060a 0x279401181c706be 0x3402788dc801b) (w 0x18da006c9e5002a 0x5404c84c7157e 0xb402b8958802f 0x1aec045402d8046)) (q (w 0x1dd40118c270a6e 0x2640028021070e 0x18e4014840a807b 0x20ec2388617042a) (w 0x5404c8823104a 0x221402b888c8053 0x11c06c85a2809f 0xf6443f88a500f2))) (q (q (w 0x19fc3928d9d1416 0x1d6c33082510fc6 0xd740b182fd000a 0x22bc12240538046) (w 0x4a4351804501f6 0x11a40dd872101fa 0x6bc3f4880d1416 0x12dc2388477014e)) (q (w 0x841ae8023002a 0x1854002875b001a 0xdcc73240458132 0x1d6c35a86d50036) (w 0x26430a80050eea 0x15e42c2804480c3 0x252c0308083194a 0x1d6c010890d016a)))) (q (q (q (w 0x65c2344065800a 0x16a466e85e50742 0x1a60108023000a 0x19461386bb008a) (w 0x252c652808300c2 0x13c48680b500a6 0x1dd4010875b0132 0x279401181f3000a)) (q (w 0x282c1ec87ac808b 0x8c1ae81630f66 0x177c05c84ee809f 0x8400280150b5a) (w 0x1962c98c5280a7 0x2444027849f0b36 0x13e02289e5070e 0x2e8457686d50a9d))) (q (q (w 0xbc0a880530e3a 0x2bec01c82f70402 0x1dd42bc85850f22 0x1d6c3358041070e) (w 0x26400280210c2a 0xc6e582ca805f 0xa9c53d40038c2a 0x14e4025807b0232)) (q (w 0x7e4214812b0572 0x1cbc198824501aa 0xc54064800701c6 0x1dc42d28003007a) (w 0x203c41c852909e2 0x9e4208844b131a 0xe1c1ae80691ada 0x1d6c3358041060a))))) (q (q (q (q (w 0x1acc29b80230c2a 0xf2401787930d76 0x14010800d0eea 0x1140278bbb0132) (w 0x1346a6400393ca 0x193c4a940018002 0x10c431f800792b6 0x842d285ad0bba)) (q (w 0x20e4726802f800a 0x143ad87750822 0xe601085850af2 0x15459e8bc90f85) (w 0x177c01780071082 0x1401085a50b5a 0x173c1d6402f911a 0x207c014880500aa))) (q (q (w 0x26433c8023073e 0x76406a8a248053 0x846768015002e 0x2c9200bc0990cf2) (w 0x1082020c0d5019e 0x1f0c27782710fd6 0x5c02a8041051e 0xa46528371059a)) (q (w 0x82c0178ba115da 0x1ad430b8ced0c72 0x542bc85850072 0x26401086790eea) (w 0x5e44680050eb6 0x109c41c81e50349 0x16a4003841100aa 0x19e401185a50b5a)))) (q (q (q (w 0x223400280990042 0x2bb4058849a800f 0x23f435d80070e3a 0x1dd400b87930a6e) (w 0x143ad80990042 0x9947054007911a 0x196424b8a830486 0x5445789530816)) (q (w 0x26430a875b0cf2 0x842d6895b0b4a 0x14340964017800a 0x400b8055167a) (w 0x11dc3f78837101a 0x16b400a847108ea 0x600280210b62 0x6c73282c50051))) (q (q (w 0x1dd435a86d500c2 0x26430a80050eb6 0x5e01085850af2 0x256c000c7710001) (w 0x8400285ad0bbe 0x34342e781268037 0x8433c8023009a 0x1e4431b40298132)) (q (w 0xbe04c86150cf2 0x173c25b877d00a1 0x1d401785d700aa 0x6c5d08aed0052) (w 0x161400b84750faa 0x1c3ba80150af2 0x143ad888d0792 0x8c624800d0042))))))) (q (q (q (q (q (q (w 0x256c0d78000802f 0x142d685a918c6 0x105a000c88d0042 0x17942f1843b0cc6) (w 0x1aec041800107aa 0x1e4c29b803b0d66 0x22340038305002e 0x8413187750792)) (q (w 0x143ad800d0132 0x229a000c0231892 0x17142bc879101de 0x26433c80210412) (w 0x343415f8698800f 0xf435d819f096e 0x1e4c29b88fd0abe 0xe1c2e28007002f))) (q (q (w 0x19e40008209062e 0x2644f283c90006 0x1dd400680210eb6 0x540168001800a) (w 0x3f40f5834e8007 0xaec03084b7144a 0x72c65280a50306 0x24050898b0376)) (q (w 0x48c2ba85790b0a 0x1d6c0068021115a 0xc7c1ab8843000a 0xae200dc01512b2) (w 0x1b7451e81f900f2 0xa601180050576 0x1fc45128ded18c1 0x23f429b8279096e)))) (q (q (q (w 0x843ba87930d76 0xb604c80050eb6 0xb42d48d4319b9 0x35b435989f70052) (w 0xc1400d87930076 0xf244ac8357063e 0x22b43ba89e50046 0x54001891f1a56)) (q (w 0x1d6c00680210002 0xe1c00b401b800a 0x6c1048317000e 0x22b4001891f1a56) (w 0xf2400a87750002 0x84002875b0132 0xe4b48001801a 0xfbc00283131301))) (q (q (w 0x1e624894f07e2 0x400a89b70006 0x2522001ca750003 0x381c01180030982) (w 0x44b3400d8fa6 0xb041748850802f 0x8c0918cf3002e 0x3400080151042)) (q (w 0x2b4400f400d8002 0x360108001001a 0x88c090807b0571 0x11344a68a8b0eaa) (w 0x5441080210046 0x83a00bc0010d66 0x3dc001401b875e 0x3400a88210046))))) (q (q (q (q (w 0x3062001c0170002 0x16a401683a505ce 0x33643c88a630bca 0x7e00280210362) (w 0x7c3e98e771451 0x5441080170006 0x381a001c001001a 0x2532001c0030002)) (q (w 0x84011844d020e 0x5e00a80011042 0x2084011801b1219 0x252a00dc0150002) (w 0x54410801b0ad6 0x400680170702 0xcfc0fc8aae8037 0x19e450a87550d56))) (q (q (w 0x8c17682c10036 0x1404c80151042 0x3400b80030002 0x5c73b8a148007) (w 0xc00a8821001a 0xe0008e070002 0x24540fc86790c75 0x1d54174856b19a2)) (q (w 0xbb41c882c1129e 0x26400a88210046 0xc4cb83f107d6 0x39dc4b4400d8002) (w 0x4410800d0006 0xe444a7400d802a 0x40018997001a 0x252402b890e8003)))) (q (q (q (w 0x69402440038046 0x23f4070852b03fa 0x3a42f48cd90af6 0x5401181a700e6) (w 0x1d6c33c85870eea 0x26401080050002 0x1ad435d88cf001b 0x264001838b184e)) (q (w 0x40108587000a 0x7cc0e9400392ce 0x3200bc0010046 0x367c61385370932) (w 0x1401080010b0e 0xc00b80058132 0x3462488ca801b 0x2b2c000400d8006))) (q (q (w 0x24c448f400d801a 0xc00a8023000a 0x54006895911ba 0xc1cd80008007) (w 0xfc0e980008007 0x8c00180010716 0xddc49d87a08007 0xd7c29f88130222)) (q (w 0xe2c4c5400580c6 0xe00180150002 0xa000c3950001 0x26dc003800112d2) (w 0x40018997002a 0x2432001c62d0003 0x436586ad03d2 0x365868000800f)))))) (q (q (q (q (q (w 0x19200ac1e90001 0x29ec2098c0b0326 0x40ae855b023e 0x41ce81e8802f) (w 0x7e4a489e50037 0x2144010ca5b0029 0xbc4000401f803e 0x1d8c3ac8c5a8047)) (q (w 0xb61c986408053 0x19840cd835d05a9 0x8f40b0402f8002 0x19f41fd81430886) (w 0x254c46181f900aa 0x1d4417886cb01f2 0x405488cb06fe 0x243433088330073))) (q (q (w 0xee0008751005e 0x21ec49a8327026d 0x360403d80791416 0xd9c038816d02e2) (w 0xc1a01ec0010ea2 0xb4a01fc0010ea2 0x62020c76f0ec6 0x25ec0848a7d01a6)) (q (w 0x10d449c89611016 0xf0417886cb0c86 0x19841bf87510152 0x2a41e740458002) (w 0xdfc21a871d0da6 0x44ad85ad0eea 0x12432f80dc8093 0x14091802f0cc2)))) (q (q (q (w 0x4d2024c0010ea2 0xdfc05483c10226 0x1ac02c88a50002 0xd7c024854903aa) (w 0x1260008751000a 0x2a41e0802903fd 0x1241db800106fe 0xee00f86610076)) (q (w 0x15dc3308039000d 0xe60c685d4800f 0x14cc26e8b6304ce 0x14fc0d588a50fb2) (w 0x87c28f84f10222 0x1b2c07c80451272 0x48c330837f0ea2 0x1264a680070002))) (q (q (w 0xa449c880b158d 0xf0436580451186 0x41bf87510152 0x7c01d80070092) (w 0x152c58286ee800f 0x2a43a8841513ae 0x15dc00340498002 0x1d4400040078076)) (q (w 0x13634780008077 0x2027c4150001 0x8ac00040518ea6 0x15e346800080a7) (w 0x202cc6cb0001 0x188400040618cf6 0x1a6311800080cb 0x2035c64d0001))))) (q (q (q (q (w 0x1914000406f8c96 0x1d6321800080e7 0x203bc41f0001 0xc207407b8836) (w 0x22e001840c810b 0x2046c4190001 0x8d400040938d16 0x2663248000812f)) (q (w 0x29e204ec6c30001 0x221c00040038006 0x28e58880008143 0x2053c9990001) (w 0x13ac00040b19382 0x2e66a28000816b 0x205eccf10001 0x2adc00040c1953a))) (q (q (w 0x32639e80008187 0x2066c6cf0001 0x38b400040cf91b6 0x35671f800081a7) (w 0x206bc90b0001 0x249c00040d988b2 0x376729800081b7 0x2070cc410001)) (q (w 0x183c00040e3885e 0x3a6258800081cb 0x202dc05b0001 0xd1400040ef84be) (w 0x3de4b0800081eb 0x207dc1650001 0x2a400040ff9096 0x41e12480008153)))) (q (q (q (w 0x2084c8750001 0xac000411386fe 0x4665a680008057 0x208dc62b0001) (w 0x2c14000412182ce 0x49e1a08000824b 0x204fc09f0001 0x17400041298dfe)) (q (w 0x4ae250800080bb 0x2096c9d70001 0x240c000412f844a 0x4ce36b80008263) (w 0x209ac21f0001 0x24e400041378dce 0x4ee32380008273 0x209ec2310001))) (q (q (w 0x574000413f9152 0x51e6ef8000828b 0x20a4c2270001 0x94c000414b8466) (w 0x53e1398000829b 0x20a8c36f0001 0x1ffc00041558b56 0x56617c800082af)) (q (w 0x20aec1db0001 0x47c000415f8ab6 0x3e607c8000823f 0x20b0c9b10001) (w 0x13dc00041638dbe 0x59e364800082cb 0x20b6c3110001 0x104c0004171851a)))))))) (q (q (q (q (q (w 0x5fe1e0800082e7 0x20c1c3d30001 0x3124003400186f2 0x13d4097401f803e) (w 0x1c00f8020825f 0x1a00fce21000f 0x4c422641858732 0x381a098c39b0732)) (q (w 0x1bb200fc007003e 0x29c28c896b0d8a 0xe6c0c541898076 0x19f4427418b8ede) (w 0x63e1cc8022831b 0x202c03783870179 0x8f42d140bd864e 0x244408b89850286))) (q (q (w 0x7e409a8ab9070e 0x198405480f900ea 0xec09c80bd005e 0xe5c069402f8226) (w 0x4d43438ab9017b 0x5fc07c80c500ea 0x198401d81130152 0xec1cb848a818b)) (q (w 0x63c01780c48327 0x62017c01f000e 0x5fc4bd80f70f4a 0x198401d81130152) (w 0x7c0178553086a 0x66003839b031e 0x62017c077007d 0xe406f401980b2)))) (q (q (q (w 0x13c40c981171b72 0xe6400c4039864e 0xec1c88131000e 0x660038e45000e) (w 0x381c1cd82ef0079 0x660038019003e 0x4b403a80bd0869 0xf6330803b0226)) (q (w 0x6600383990031 0xfac1f6818d1359 0xec0028044817b 0x1c1cc801f0032) (w 0xec09e84bc800b 0x16401180c481ef 0x7c2ed8019008a 0x17b438c4005800a))) (q (q (w 0x14cc44487d90bde 0x16408884f10b8e 0x198401d80a9008a 0x7c00280190a92) (w 0x640ac8162800b 0x8dc12b81668047 0x6ac08781290d06 0x444278853301aa)) (q (w 0x198400c803b14d2 0x2a4089817f0046 0x160c280048047 0x4e40c1803d07e9) (w 0x3e43b383cf0ba2 0xf14054817f00b2 0x14342803b0226 0x14fc011403d803e))))) (q (q (q (q (w 0x12421a40238032 0x5fc1e785d10046 0x6408983c50152 0xf4003832b0d0a) (w 0x502002c005003e 0xec28b81dd058e 0xb0c15c400781ba 0x252200fc0b50033)) (q (w 0x2c70940239c42 0xf660089488017 0x52417e80190275 0x12143c34019800a) (w 0x42421184d50906 0x1d402980971572 0x44c05480ff01b2 0x1a0401e8051000a))) (q (q (w 0x56c1f9806e808b 0xaa024c051027a 0x182015c05100a6 0x1dd461a80a911b2) (w 0x1acc01e80050226 0x2244ba4045808a 0x1d60028973119a 0x1241c481751319)) (q (w 0x48c1b28d6f0182 0x309c3598e5900ea 0x44c02289730b02 0xf4028875b000a) (w 0xb400a8e60808b 0x1dd461a86b30056 0xae73080051042 0xc14388402d808a)))) (q (q (w 0xf14054876500b2 0x112024c833008b 0x12602480458732 0xc3c1e84075805a) (w 0xf143b2822901d2 0x3403a40898cba 0x16045db8c34812f 0x26403983fb0d66)) (q (w 0x644004866c8183 0x2a423281bf0872 0x1a140028113078a 0x25c03a802d002a) (w 0x3984016c0750036 0x208408980c080eb 0xb433f8053000a 0x29c07500a2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,117111478722604),(1,128106594992180),(2,1744998),(3,36558151414462294759229895306456014994),(4,990908476992716841),(5,954869234612477996),(6,12953493673),(8,15906611296),(9,58337423088455539783352423),(10,12147540012),(11,959366230324903964),(12,8707764028830596775980),(13,12147539997),(14,77378373754325563443871772),(15,71335183601386406517440556),(16,12886384742),(17,12953501876),(18,7969952812122715357228),(19,14228324417),(20,1130515668736655412),(21,105561639927905),(22,106115086729313),(23,8117526769114197041249),(24,9445602253386373496860),(25,9445858983856384753760),(26,9445723868168969199712),(27,490932494578032665),(28,334875404102329859011795168327163335139425),(29,2007253),(30,1491124),(31,8117526769117149986913),(32,986394433548173408),(33,4989943235028162985840326029344793),(34,106111328632885),(35,87971266134044),(36,106114952708198),(38,15638012073),(39,14295834821),(40,2007221),(41,100066900361313),(43,1908905),(44,1941548),(45,8560158546095726796933),(46,815244451555352679),(47,869294245160362080),(48,127558516908076),(49,106115154387097),(50,1925347),(51,633883637500336689738950049836),(52,1859747),(53,129757942939812),(54,900803498022609028),(55,1099008066618687652),(56,106113677393948),(57,1099008067021586596),(58,100067638558817),(59,14295801989),(60,79724055724060),(61,14295867589),(62,959379431309541404),(63,918813498284212253),(64,1581238),(65,69825901060143),(66,1459212463857246212),(67,864790091011719209),(68,110513871634534),(69,1459208065542299652),(70,13490495621),(71,619028357102712614083636478048),(72,982957337557420196160755408902),(73,1908937),(74,19344621101943064459608070),(76,1099005867595432100),(78,1941739),(79,140753260642406),(80,101166412267564),(81,1044959372659466373),(82,11678236816),(83,1062973771169169572),(84,1908838),(85,869295343665135712),(86,42539210840643644973725444988363137121),(88,9224480051570021122226),(89,272257964813297280542673154265958534512665),(90,127556503502892),(91,544751954708561191007215730716),(92,12953510069),(93,7121163835125805785132),(94,109955659407385),(95,8781713156152967176329),(97,1044959372659728548),(99,106115019571228),(100,135805525622948),(101,10201243713),(102,117111747010604),(103,129204428759084),(104,864783493941796892),(105,128657491927237),(106,118761551708293),(107,90170557825068),(108,129757942816931),(109,86870814924844),(110,120960776315013),(112,73753182904654543158083784),(113,117111478624300),(114,13154721836),(115,50583239565331),(116,140753461944521),(117,954862078995406869),(119,140751448383532),(120,9445795929611163263020),(122,12282405033),(123,959367338091814956),(125,15906586757),(128,391829112177713160),(129,160630891546948053090477305826039398866960),(130,77379443679004187721449568),(131,8560118013149794607267),(133,9076770979995400216723),(134,609133300449902632736692101217),(135,9076897086833958805682),(137,1859686),(138,64987068543702453739053174),(140,124259109773476),(141,129757540425929),(142,7121267464103233831008),(143,1482915),(144,959365137927544954),(146,134156191072452),(147,99517144965267),(149,9445831974905823641805),(151,134154714505397),(153,118761551708361),(154,11074297900),(155,9003056067343256150060),(156,1062973771168653356),(158,12148056108),(159,129203690422316),(160,65289373785574159936569476),(161,328785315336847385),(162,12148162604),(163,124808865587353),(164,11342749740),(165,11074052140),(166,824256600089059372),(167,129203556155436),(168,14430150857),(169,120406926319644),(170,1153049061714428000),(171,1044953875101548588),(174,828761849185058856),(175,12147908652),(176,134156190556324),(178,968384433085423718),(180,9445602264932789518364),(181,9445602264932789518389),(182,9224471033375448555683),(183,77379443769086077819945056),(184,14295834720),(185,129206911541292),(186,38386973832974675795443718),(187,572024230804463647),(188,9445602264933327036576),(189,1474605),(190,12080021533),(191,127558517170381),(192,1153050711652548704),(193,5071211541165428931240256458760236),(195,60755016410209124541104156),(196,4990032377290495037991294738923564),(197,7121271944058998530092),(198,328801260268757017),(206,59929088598036),(209,106113140432949),(212,990879887877570588),(214,140750441865369),(220,88521357598748),(222,9261134820345860194406),(224,95668317397088),(225,106114550341660),(227,106113677860892),(231,58336315882933569058078748),(232,5192831711501844954797100908585033),(233,1474589),(235,869295891608338460),(240,468400752277348360),(241,135804183290052),(250,94019519832167),(251,1058467423098404961),(255,9224480028478732746854),(257,3837138964855463813125),(262,7121298997546895679614),(267,120960776315059),(287,436899746288967697),(296,100616656707686),(304,819750800901554279),(307,121510329843777),(317,4990047234985534171455083749498965),(324,990902431893364832),(330,42540367076656659825509152104693678176),(331,96218744381484),(335,968391031161602144),(336,3837251554846148182041),(338,13423403111),(344,1062946280492531756),(345,8707655929794820931628),(347,1062942981554798636),(348,1062946280089681964),(352,12013019161),(353,116561655931021),(364,122609573044256),(365,5192886182375948663015697455775796),(374,10201079832),(375,121510329843740),(382,106114751733804),(384,11879653420),(386,12953460780),(390,1076488965479981159),(396,9003002018649834012804),(409,7896102781039343247510),(419,19608222563471558035891139796466270214),(435,1098999269787607136),(445,572010484829044758),(450,9076798001594171441248),(455,7932969247040450404496),(467,75566940623005555088785586),(475,106115691372670),(482,16040050790),(485,12886376493),(486,55617339782617703767531593),(487,9076870068534930620518),(490,172883715516359265245601222190628667408390),(491,810731501515186228),(493,12215287853),(505,108312768168068),(507,116009349562500),(508,124805442584708),(513,414377899861417989),(514,53332018757652),(528,1765436344710070278),(539,9076843043636752203878),(540,9076870068534930358374),(543,1062977069368344687),(546,1841997538375368710),(550,864783493941952540),(551,12215287927),(552,633891798155447435563205296156),(553,98967321157672),(555,1067472970534256684),(559,122609975935072),(564,7121298996997743968300),(567,954873085051469896),(580,134152700993689),(582,129203489095812),(584,73753109063630655013429452),(590,67076719484997),(593,106115154255968),(595,954868685393428505),(597,14966546578),(604,237703832053155936910962720774),(607,12215287837),(608,99517144965164),(612,7121298996998213673056),(615,609133602644441523639749345288),(616,589330189420595642534363709536),(620,14027399264),(623,14026940512),(624,941364485729419361),(650,120960776315076),(657,572013784169455703),(664,262472306053440099685920653332),(676,119311307055200),(681,977398780306587745),(684,70125778116882415158607968),(687,31435650392684366317953041),(697,725126272807804936),(703,7084364974253111541824),(712,121510732496924),(713,121510733455388),(716,121509792972828),(717,121510330736668),(719,17248010336),(737,1098998719897084000),(744,9261337509270549151846),(749,141300130111585),(762,69826371133527),(768,47834460299289),(772,8191345279406278180960),(774,9445732885816805687392),(776,9445723876418527690848),(786,100067035111527),(788,9224444023324233981996),(799,360328107062009881),(811,15906480172),(814,15638012006),(816,16577388646),(818,120960574849203),(822,11274657832),(826,4058747620859629346857),(834,16576921702),(835,16040943718),(860,50583239335955),(866,15906725932),(870,8707917141872414392364),(877,77379443796107671557111836),(878,4685941401522220113956),(880,16040943742),(882,8560190076241860485289),(884,16040452222),(885,109962437927015),(897,495452590436966473),(910,69827176546398),(913,833265441161150488),(914,4990047222293879285499063180378214),(918,16577388670),(925,16577650814),(940,16846250110),(946,17248559230),(951,141300197212256),(956,1153052361390276734),(963,138004414546047),(978,1098998720098902044),(979,3837386685926861209608),(980,9002970490149880463388),(981,9445804952206466400352),(989,17248559200),(993,14499438098204019703812),(999,15089733908562725355524),(1001,12886147096),(1005,106115691053182),(1011,106115154387040),(1024,3136275284443231682585),(1029,108314177724548),(1037,105559626350633),(1040,14228652116),(1049,12080021549),(1050,89070240825351),(1064,12886376500),(1065,14228553812),(1069,106114550341728),(1071,900808995714924616),(1076,869287647553167413),(1093,8781695138458540515430),(1106,810737003167514676),(1113,1044943977483362406),(1114,463922444504809545),(1130,729666712316706840),(1150,4686022498754461663263),(1155,12885336109),(1174,1098977826827182124),(1178,9003002016997143888004),(1192,1053962173800874068),(1205,138003206545604),(1219,1967626492089252924174547663650822),(1225,12214337564),(1232,9445732885816604360800),(1247,117112149655684),(1251,968382783817932895),(1254,124809335472341),(1266,12953501724),(1280,11274821672),(1285,106115691372688),(1296,121501739647029),(1300,1474625),(1308,13422362689),(1318,13422362677),(1322,1098999269854716051),(1325,1572909),(1332,968391031162069145),(1356,14362001473),(1387,138003475005653),(1424,7933005281335362977945),(1427,14631002263),(1436,905329640255856742),(1449,50583374045252),(1467,59379802611732),(1501,11274723368),(1509,1076465322825826422),(1536,1490997),(1543,414377898519330841),(1546,7971242015575308086645525475139590),(1547,69825498636350),(1551,11990680904179520684036),(1555,8523710556),(1562,67077457846357),(1572,117110941868213),(1577,128657491853370),(1581,1053962173263806516),(1584,436871705521192977),(1603,117659824472129),(1618,572022030372134943),(1622,12148170884),(1633,3837233542096906035205),(1640,9002875898615794270360),(1641,101553347930352102320373776),(1643,134153372098741),(1659,328785314866995220),(1686,6174711875),(1694,12886376512),(1725,328789163828871193),(1756,999917328065290387),(1757,98967321321512),(1760,70125113998062017867710609),(1774,3837359656632313913361),(1780,968374536876777616),(1787,1490989),(1801,14227767349),(1812,14362001461),(1822,4362403864),(1826,10200981528),(1840,1573044),(1842,69826908110910),(1846,7416487432919978786868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10e203ac01500e9 0x1a1408983c50152 0x14c01680d0812f 0xe7403a402d80ea) (w 0xf5c4a6402d805a 0xf142cf829480a7 0x174203ac6850226 0x44c1e2859f0256)) (q (w 0x1c6203ac0750e66 0x1eec26c830500b2 0x3162cc8c5a8183 0xa2426c8559013e) (w 0x312068c65d0f76 0x1eec03340c58b22 0xf945e5871080cf 0x2a43dd830500b2))) (q (q (w 0x20cc3ba807101f3 0x3e207fc44f005a 0xb4038844f0eea 0x3fe73080ff0732) (w 0xb4054808900e9 0x167c02c87aa8213 0x2a403a4129878a 0x3fc08488508257)) (q (w 0x166451089508213 0x3fc022412d8b22 0x4a409540458212 0x3fc0848045120e) (w 0x1acc00c4045805a 0x5f40224019984e 0x3fc1cd804481ff 0x7e02c801e808b)))) (q (q (q (w 0x3fe00280a9060a 0x1364074809f09a1 0xf14054859f00ea 0x3401040758226) (w 0x19b400a400d808a 0x314c34387aa8043 0x1664008838901c2 0x1408980090b22)) (q (w 0x17c3dd807100a2 0x4605480150042 0x8648984a71c79 0x296a00ac0150089) (w 0xb4022800d0022 0x36022801b002a 0x46028813d19a1 0x56046814b00d5))) (q (q (w 0x1b4c45289c70f2d 0x256c736888b1166 0x334a016c65d0226 0x21640cb8c61033a) (w 0x233c048800901e6 0x28841c38911112a 0x9ec3598015005a 0x1dd461a817b1a5a)) (q (w 0x198408988530b02 0x2ce432e843b004e 0x1d6c002800d1cc2 0x1160028852805b) (w 0x35ec36e855f0129 0x254c33e80ff03f2 0x2234465890d1296 0x23f40bd8019004e))))) (q (q (q (q (w 0x143ad87750b02 0x1542b9800880bf 0xe1c4c28911119e 0x5ec00c805f1442) (w 0x1142c08005004e 0x2eea00cce61005a 0x260138a210012 0x10c05781770971)) (q (w 0x3e2016c75b1af6 0x1d6c4a587750712 0x14709404380e2 0x1144348008808b) (w 0x640388043000a 0x74c00280271a7a 0x25a021c0490033 0x34514844d04a2))) (q (q (w 0x6403a80430032 0x10c41080530736 0x9ec4ad4019800a 0x1974330811302ca) (w 0x3400289590eea 0x10e00c80d10032 0x10a41bd80fd0665 0x27dc2fa86d3079e)) (q (w 0xd7c33080050226 0x340b281c7001a 0x10c00c81a30cba 0x136404f812c808b) (w 0xf2400287bb006a 0x640218045038e 0x7dc36640358112 0x13e406f8153016e)))) (q (q (q (w 0xecc4528079064e 0x3fc1ef814b1416 0x4444a58389060a 0x2a413d872512b6) (w 0x71c1af86610226 0x1acc3ba800512b2 0x640068775186a 0x1d6c01a800512b2)) (q (w 0xd600c800d0946 0xe640e380050015 0x6f2005c0350032 0xd7c33081ff041a) (w 0x640e3800b076e 0x2e73081d3001a 0x3400580b90055 0x44c52d80608033))) (q (q (w 0xb2015c65d0172 0xe84164809903f2 0x1b4c0c68e6507f6 0x8f421b84390852) (w 0x44c05480610542 0x1d6c18f80510cc2 0xac237867d0eea 0x226400c80f50042)) (q (w 0x1401380b90fa6 0x144244800b001a 0x113200cc00d0016 0x2e400288210196) (w 0x1d4006800b01ea 0x14400684890032 0x16005801b0016 0x4e40b98657074d)))))) (q (q (q (q (q (w 0x1d243a284f3137e 0x1cfc01d851b0cca 0xe9a005c03b0a36 0x363a1874b00ca) (w 0x316c00cc0650235 0x2c2cd859308ae 0x64629401b809e 0x661c38c270d66)) (q (w 0x1b143ac818300dd 0x64396800d18a6 0x2c2ba859b0b26 0x2e02783870076) (w 0x1d742918347182d 0x2c00d4019800a 0x6e07d811a8017 0x863a484f3137e))) (q (q (w 0x16b461386bf07a9 0x9e002875d0eea 0x2c4193801b0919 0x1a54013872d0052) (w 0x166c2c98c5b00ca 0x256c010851b0aea 0x10ec4a7888d02a2 0xe64005804f0076)) (q (w 0xc061400b8016 0x6e4198069026a 0xe6403481350231 0x2e01e800b0036) (w 0x200dc03b025d 0x60058c491bee 0x2e44b9400b90a6 0x11a2000c0010016)))) (q (q (q (w 0x37041268a0b0386 0xbf40a4835d050a 0xa5c452400b809a 0x256c1aa81171bd2) (w 0x7d403c8b531416 0x5406483fb1016 0x24c05a82b10572 0x86002800b060a)) (q (w 0x2542108c1504d5 0x157c6968083194a 0x142c086730eba 0xf9437481c2804f) (w 0xae1db87650e22 0x674661883f0115 0x9c04a8445080a 0x157c0158083194a))) (q (q (w 0xc182802103f2 0x19cc3bd8c350d66 0x2234465890d1296 0x1604005843b0792) (w 0x22a001c0050eba 0x67410381fb183e 0x3cc6078b77080a 0xe1c4678911112a)) (q (w 0x1604696800301ce 0xf4000800b0876 0x41cc88330003 0x1ac00a83f28003) (w 0x4f402c809301b2 0x1a449683f88007 0x2e0af80510e96 0x335c6fb815f0005))))) (q (q (q (q (w 0x6000801580a2 0x13d41d3813f0311 0x78c03e87a50e9a 0x152c0a3813312d6) (w 0x71c429803b009e 0x4943d28c5a8043 0x13c2a5814702fe 0x24c1cc89590076)) (q (w 0x2ec4a440218042 0x9e01081c70792 0xc141ef81871415 0x9c000835f038e) (w 0x1d940bc40278002 0xedc1af80630026 0x22344ad8175000a 0x48c1ed8b210732))) (q (q (w 0x40108027038e 0x14424489e48027 0x302000c0010026 0x441980138126) (w 0x31c00080130732 0x600a81d30002 0x152c027809302ad 0x3b430085308027)) (q (w 0x4741ae808e802b 0x189403682868043 0xae403b82b100f2 0x402c80e50292) (w 0x7a013c0050616 0xbf400fc14900ae 0x1d2c1c7402b8002 0x454452805b0146)))) (q (q (q (w 0xa944a983cd12b6 0xc2c08387610002 0xb6002805706ba 0x1dc036830d017d) (w 0x394050805902c2 0xe64002803b0292 0xd7402b830b0dca 0x8c0008063005a)) (q (w 0x25641cc801e805b 0x7e000802d0616 0x36e4006856d01bd 0x1ec4058039022e) (w 0xa94017803f126a 0x143b884f10076 0x5cc01c848c805b 0x166c2c98c5b001a))) (q (q (w 0x1dc401d82a5005a 0x37a40ca4035800a 0x15c40878a0b014a 0xae43c381c300f2) (w 0x4d40b680cf029a 0xd401ec069064a 0xec00084f10ee2 0x127436a8102806b)) (q (w 0x1e9c2fa85ad1bba 0x20c01a895b0856 0x1dd4465894f1296 0x143b0800112a6) (w 0xd60e9830500b2 0x1c7201bc037184d 0x63422386530bba 0xfa021c00500aa))))))) (q (q (q (q (q (q (w 0xdc2ba804307f6 0x1dd402a80350542 0x254c465890d0dd6 0xb201ac0050002) (w 0xec01e402d8002 0x1dc42788059060a 0x23f41218094807b 0x1dd42af81431af6)) (q (w 0x217c46a883503f2 0x144409c8039014e 0x166c2c9810d001a 0x1dc401e802d0aea) (w 0xec15283c909e2 0x143b0800100b2 0xb601d8318801b 0x33406787a50921))) (q (q (w 0xc1401d802f005a 0x2612016c0010aa6 0x377400c402f8002 0x1471488950856) (w 0x1dd41c388fd005e 0x15d400287610792 0x2eec006802d1c8a 0x7c01a80010dd6)) (q (w 0xd41cd80050046 0xd41cc801f0046 0x256a006c01f0046 0x660028953079a) (w 0xf7c1d08c171c51 0x29a41af81c7060a 0xe6c0028001054a 0xd7c1528a690032)))) (q (q (q (w 0x6200fc0050002 0xd7c1528a690732 0x3400f80050002 0x19d2006c8530046) (w 0x7e00288b50e52 0x108404a81e10f85 0x243402a894b0106 0x253c27e83c90056)) (q (w 0x1ae43ba88fd111a 0x1d84338823f0806 0x44a988cb0b02 0xb64198005001a) (w 0x2002017c0011499 0x244678911032e 0xac01784fd070e 0xe64016800d09fa))) (q (q (w 0x53c3664009805a 0x14e403c80db07ee 0x169450583b3076a 0x20c0e3898707be) (w 0x4443b8894b0716 0x25241af8019022a 0x48c15283c9060a 0x23f461386b3111a)) (q (w 0x1d843ba85810002 0x73a00cc833000a 0x2400c83c90736 0x3400c8399001a) (w 0x9c01540098012 0x75c1b68057001b 0x9e25f80090033 0x1ba438a82d90ef1))))) (q (q (q (q (w 0xc141f281970386 0x9c1db876500b2 0x20cc013c1d30012 0x2b2013c0270732) (w 0xedc1af80630eca 0x240138023000a 0x74505800c8013 0x3bc26f80570062)) (q (w 0x245dd800d8f76 0xacc007807e803b 0xd7431282dd04c2 0x111c02580a1050e) (w 0x5541fd84c509be 0x39407781490e22 0xc1402c87bb00ae 0xe6c00e400f800a))) (q (q (w 0x19c4007800c803b 0x140008953121a 0xf6a006c009003a 0x3422980090fce) (w 0x3ac67b8014801b 0x111c50583fd02d2 0xe1426284df12b2 0x1b4c36a85a50e2a)) (q (w 0x1d7415287990f36 0x254c02a86730eea 0xc1402c87bb0002 0x5a200ac0050ee2) (w 0x252400a83a102fa 0x1eec465800d060a 0x564ad88330012 0x2f446940279802)))) (q (q (q (w 0x1e6426f80f08057 0x1eec1d083b51416 0xc140b5802d80b2 0x143ba875d0f76) (w 0xe6401380150012 0x1b4c0594015802a 0xb40b487150c02 0x1dd40008059060a)) (q (w 0x1142013c0050f76 0x9c01b85750f76 0x244a4863f098a 0x1d744a9842b1196) (w 0x140008015001a 0x18fc2628027073a 0x254c465842b1292 0x54006875d0012))) (q (q (w 0x19a00ac0050002 0xb40b4402780e2 0x9c017c7bb060a 0x98c3ba875d0012) (w 0x541cd8005001a 0x264a006c0150732 0x1dd43ae83c9005e 0xb42644015800a)) (q (w 0x1dd43ae83051292 0x5600a839b000a 0xe643dd81ad1291 0x360068009002a) (w 0x3e004800f0031 0x1f6c62d84df0db5 0x1dbc22f80330302 0x20cc00740158052)))))) (q (q (q (q (q (w 0xc2c0aa80290042 0x254c486867100ae 0x24006876f0002 0xe6400e800f800a) (w 0xe640c5400f801e 0x3c131836d1292 0x133a00cc009001a 0x117c01980eb0e8a)) (q (w 0x16940b7401d853e 0x1ba400f8c5b10b6 0x131438a86d30dc2 0x180421589590c7e) (w 0xc140b4801d12b6 0x1543b782a508ae 0x86002800112a6 0x60400a80c51341))) (q (q (w 0x56038876f08be 0x183436985a5003d 0x254c3b782ef05b6 0x544ad80710002) (w 0x25642a881d0804f 0x10ac31f84c5004e 0x1dbc038801512b6 0x44a98009001a)) (q (w 0x41200ac0051196 0xb6a013c3b70ede 0x9c2d2801f0da6 0x44a983b70ede) (w 0x1f3c41f8084803f 0x7c171820303c2 0x1e9c4ac863f092a 0x256c300842b0202)))) (q (q (q (w 0x1540108015003a 0xa9444689531196 0x3c339802b0ede 0x10439683b70002) (w 0x1400680090032 0xe6418281688003 0x6400483b70ede 0x41cd8001001a)) (q (w 0x405580228003 0x202000c009001a 0x34f4000c0010172 0x138404d830c8013) (w 0x38c03d81610e22 0x3bc07281490602 0x1402b803b00b2 0x3e0008a5a801b))) (q (q (w 0x4200ac00b00c1 0x5469e40118002 0x34f200ac00100ae 0x3c00080150022) (w 0xbb200aca290023 0x5400881450582 0x48c008c0110726 0x244c1cc800c802b)) (q (w 0x36ea00cc001129a 0x176c00c8393001a 0x1d64314400d8002 0x14641f980d30dc2) (w 0x14fc06a810b0f4a 0x16401d873b09e2 0x140088013054a 0x440098a388033))))) (q (q (q (q (w 0x131421f87028027 0xfec03984410c26 0x15c18080e50292 0x14215867100b2) (w 0xec64380131b76 0xe54004800d0032 0x3600483930012 0x345148001010d)) (q (w 0x1742bf815c801b 0x43918913024e 0x4e00a80050022 0x4400984c11401) (w 0x4e00680130726 0x4e00980011035 0x5143bd81211959 0xe541c9813d002e))) (q (q (w 0x34a006c00d0026 0xec0ab814902c2 0x4e008800d0a92 0xec52a8367000d) (w 0x1e008800d0a92 0x170c02b83cb0025 0x4008800d0076 0x532009c0091b76)) (q (w 0x18241b581c10726 0x110407e84c50282 0x22d421585a50a4e 0x243ae895312b6) (w 0x5c4009867304c6 0x37449a821706ce 0x138c28a83fb14aa 0xec00685490a2e)))) (q (q (q (w 0x5600280010022 0x1e000836b000d 0x70437d86fd0c21 0xec0a681370c52) (w 0x4404e800d0a92 0x34c00a8007071a 0x145410b89cd126a 0x152452a80dd15ae)) (q (w 0x98c01d85c30012 0x4400681710026 0x1e006800904ce 0x400380f712cd) (w 0x6c3d440098022 0x1c01d8009073a 0x92004c011001a 0x1c00685490656))) (q (q (w 0x241c980110002 0x1c0008820800f 0x360008e608013 0x12009c00112fd) (w 0x44d14005854a 0x1e00382c28003 0x22008c1b90021 0x2a64000400996a6)) (q (w 0x12ac59385390012 0x6a4023848f0aea 0xae41678011053a 0xfec1f982b701ae) (w 0xc0378005000e 0x2c0af811f00b2 0x14419f874d0e82 0xe2c000c00d027a)))))))) (w 0xe5400040038026 0xf0006 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h27 h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h120 h126 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2480542 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z4140,Z873,Z873⟩,Z1726,Z2477⟩,⟨⟨(R Z296 u69 69),Z3897,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1010,(R u101 Z1890 101),Z2676⟩,⟨⟨Z497,Z3972,Z497,Z497⟩,(R u120 Z1221 120),Z2124,(R u120 Z2893 120)⟩,⟨⟨(R u71 Z733 71),(R Z4051 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u62 (R u30 Z1504 30) 62),(R u62 Z2341 62),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3599,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1759,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z330 71),Z3914,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1087 30),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨Z545,Z3991,Z545,Z545⟩,(R u121 Z1270 121),Z2188,(R u57 Z2922 57)⟩,⟨⟨Z768,Z4070,Z768,Z768⟩,Z1553,(R Z2380 u126 126),Z3251⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,(R (R Z1839 u44 44) u164 164),Z2583⟩,⟨⟨(R u71 Z368 71),Z3937,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R Z2776 u56 56)⟩,⟨⟨(R Z596 u74 74),Z4010,(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R Z1340 u74 74) u94 94),Z2254,(R u121 Z2938 121)⟩,⟨⟨Z791,Z4090,Z791,Z791⟩,(R Z1601 u93 93),Z2411,Z3318⟩⟩,⟨⟨⟨Z183,Z3706,Z183,Z183⟩,Z969,Z1862,Z2643⟩,⟨⟨Z441,Z3953,Z441,Z441⟩,Z1177,Z2059,(R u120 Z2834 120)⟩,⟨⟨Z680,Z4029,Z680,Z680⟩,Z1428,(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z814 1),Z4115,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1654 u94 94),Z2444,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z879,Z4147,Z879,Z879⟩,Z1732,Z2483⟩,⟨⟨(R u7 Z305 7),Z3901,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1020,(R u101 Z1896 101),Z2683⟩,⟨⟨Z522,Z3979,Z522,Z522⟩,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z742 71),(R Z4055 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u62 (R u30 Z1509 30) 62),(R u62 Z2346 62),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,Z1765,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3919,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u101 Z1937 101),(R u101 Z2738 101)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z3998,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1282 u93 93),(R (R Z2195 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1568,Z2385,Z3258⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1846,Z2591⟩,⟨⟨Z387,Z3941,Z387,Z387⟩,(R u7 Z1146 7),Z2026,(R u120 Z2791 120)⟩,⟨⟨(R Z620 u5 5),(R Z4017 u27 27),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1386,Z2262,(R u121 Z2942 121)⟩,⟨⟨Z797,Z4094,Z797,Z797⟩,Z1606,Z2418,Z3323⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,Z982,Z1867,Z2647⟩,⟨⟨Z451,Z3960,Z451,Z451⟩,Z1193,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4036 u27 27),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1437,(R u101 Z2313 101),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z827 1),Z4119,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1658 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4157,Z884,Z884⟩,Z1749,Z2487⟩,⟨⟨(R u7 Z315 7),(R Z3905 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R u120 Z2692 120)⟩,⟨⟨Z529,(R Z3983 u93 93),Z529,Z529⟩,Z1235,Z2154,(R u120 Z2907 120)⟩,⟨⟨(R u71 Z749 71),(R Z4059 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u62 (R u30 Z1513 30) 62),Z2359,(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,Z1791,Z2548⟩,⟨⟨(R u7 Z343 7),Z3923,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1124 u94 94),Z1957,Z2748⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R u121 Z2930 121)⟩,⟨⟨Z777,Z4082,Z777,Z777⟩,(R Z1579 u27 27),Z2392,Z3262⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,Z952,Z1852,Z2606⟩,⟨⟨(R u1 Z398 1),Z3945,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R u120 Z2049 120),(R Z2804 u126 126)⟩,⟨⟨Z629,Z4021,Z629,Z629⟩,Z1391,(R Z2273 u124 124),(R u121 Z2980 121)⟩,⟨⟨Z801,Z4104,Z801,Z801⟩,Z1637,Z2427,Z3328⟩⟩,⟨⟨⟨Z191,Z3823,Z191,Z191⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1873 37),(R u60 Z2655 60)⟩,⟨⟨Z455,(R Z3964 u93 93),Z455,Z455⟩,Z1209,(R u121 Z2093 121),Z2858⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4040 u27 27),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u30 Z1448 30),(R u101 Z2322 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z845 65),Z4123,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2465,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,Z1754,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z320 71),Z3909,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1053,(R u37 Z1908 37),(R u37 Z2712 37)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R u57 Z1253 57),(R Z2167 u74 74),(R u120 Z2911 120)⟩,⟨⟨Z759,Z4066,Z759,Z759⟩,(R u62 (R u30 Z1518 30) 62),Z2370,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,Z913,Z1817,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z362 71),Z3927,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1128 u94 94),(R u37 (R u7 Z1973 7) 37),(R u62 Z2762 62)⟩,⟨⟨Z591,Z4006,Z591,Z591⟩,(R Z1336 u94 94),Z2222,(R u121 Z2934 121)⟩,⟨⟨Z785,Z4086,Z785,Z785⟩,Z1588,Z2401,Z3300⟩⟩,⟨⟨⟨Z178,Z3691,Z178,Z178⟩,Z961,Z1856,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z424 65),Z3949,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R u120 Z2054 120),Z2824⟩,⟨⟨(R u30 Z664 30),Z4025,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1422,(R u37 Z2278 37),Z2999⟩,⟨⟨Z805,Z4108,Z805,Z805⟩,Z1642,Z2434,Z3382⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,Z1000,(R u37 Z1882 37),(R u60 Z2662 60)⟩,⟨⟨Z461,Z3968,Z461,Z461⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z716 7),(R Z4044 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1473 u157 157),(R u62 Z2332 62),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z864,Z4133,Z864,Z864⟩,(R u101 (R u65 Z1704 65) 101),Z2472,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z4141,Z876,Z876⟩,Z1727,Z2479⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1017,(R u101 Z1891 101),Z2677⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,Z1222,Z2126,(R u120 Z2894 120)⟩,⟨⟨(R u71 Z736 71),(R Z4052 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1505 30),Z2342,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3601,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1760,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z332 71),Z3915,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1091 30),(R u101 Z1933 101),(R u101 Z2732 101)⟩,⟨⟨Z546,Z3992,Z546,Z546⟩,(R u121 Z1271 121),(R (R Z2191 u44 44) u171 171),(R u57 Z2923 57)⟩,⟨⟨Z769,Z4071,Z769,Z769⟩,Z1557,(R Z2381 u126 126),Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,(R (R Z1842 u44 44) u164 164),Z2588⟩,⟨⟨(R u71 Z369 71),Z3938,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2780 120)⟩,⟨⟨Z597,Z4011,Z597,Z597⟩,Z1372,Z2256,(R u121 Z2939 121)⟩,⟨⟨Z794,Z4091,Z794,Z794⟩,(R Z1602 u93 93),Z2412,Z3319⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,Z970,Z1864,Z2644⟩,⟨⟨Z443,Z3954,Z443,Z443⟩,Z1182,Z2064,(R u120 Z2836 120)⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,Z1431,(R u101 Z2307 101),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z821 1),Z4116,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1655 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z880,Z4148,Z880,Z880⟩,Z1734,Z2484⟩,⟨⟨(R u7 Z306 7),Z3902,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1021,(R u101 Z1898 101),(R u120 Z2685 120)⟩,⟨⟨Z523,Z3980,Z523,Z523⟩,(R u120 Z1226 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z745 71),(R Z4056 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u62 (R u30 Z1510 30) 62),(R u62 Z2348 62),(R (R Z3155 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1773,Z2537⟩,⟨⟨(R u7 Z340 7),Z3920,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,(R u101 Z1938 101),(R u101 Z2742 101)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3999,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1288,Z2201,(R u57 Z2927 57)⟩,⟨⟨Z774,Z4078,Z774,Z774⟩,Z1569,Z2386,Z3259⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z947,Z1848,Z2592⟩,⟨⟨(R u1 Z389 1),Z3942,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),Z2029,(R u120 Z2792 120)⟩,⟨⟨(R Z621 u5 5),(R Z4018 u93 93),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1388,Z2264,(R u121 Z2943 121)⟩,⟨⟨Z798,Z4101,Z798,Z798⟩,(R u30 Z1608 30),Z2420,Z3324⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,(R (R Z992 u28 28) u148 148),Z1868,(R u60 Z2649 60)⟩,⟨⟨Z452,Z3961,Z452,Z452⟩,Z1199,(R u57 Z2076 57),Z2843⟩,⟨⟨(R Z700 u74 74),(R Z4037 u27 27),(R Z700 u74 74),(R Z700 u74 74)⟩,(R Z1442 u124 124),(R u101 Z2316 101),(R u121 Z3038 121)⟩,⟨⟨(R Z833 u145 145),Z4120,(R Z833 u145 145),(R Z833 u145 145)⟩,(R u37 (R u1 Z1666 1) 37),Z2462,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z4161,Z885,Z885⟩,Z1750,Z2488⟩,⟨⟨(R u7 Z316 7),(R Z3906 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1044 u5 5),Z1905,(R Z2697 u124 124)⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,(R u57 Z1242 57),Z2164,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z751 71),(R Z4060 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u62 (R u30 Z1515 30) 62),Z2362,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3612,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z1799,Z2551⟩,⟨⟨(R u7 Z344 7),Z3924,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1125,Z1958,Z2753⟩,⟨⟨Z579,Z4003,Z579,Z579⟩,Z1316,Z2219,(R u121 Z2931 121)⟩,⟨⟨Z778,Z4083,Z778,Z778⟩,Z1584,Z2394,Z3263⟩⟩,⟨⟨⟨Z160,Z3670,Z160,Z160⟩,Z954,Z1853,Z2613⟩,⟨⟨(R u1 Z401 1),Z3946,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1163 71),(R u120 Z2051 120),Z2806⟩,⟨⟨Z632,Z4022,Z632,Z632⟩,Z1392,(R Z2274 u124 124),(R u121 Z2981 121)⟩,⟨⟨Z802,Z4105,Z802,Z802⟩,Z1638,Z2430,Z3359⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3824,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1874 37),(R u60 Z2656 60)⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,Z1210,(R u121 Z2096 121),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z710 7),(R Z4041 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1449 30),Z2325,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z847 65),Z4130,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2466,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3551,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,Z1755,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z321 71),Z3910,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,(R u57 Z1254 57),(R Z2168 u74 74),(R u57 Z2919 57)⟩,⟨⟨Z762,Z4067,Z762,Z762⟩,(R u62 (R u30 Z1519 30) 62),Z2373,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1818,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z3928,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,(R u37 (R u7 Z1974 7) 37),(R u62 Z2770 62)⟩,⟨⟨(R Z593 u74 74),Z4007,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R Z1337 u74 74) u94 94),Z2250,(R u121 Z2935 121)⟩,⟨⟨Z787,Z4087,Z787,Z787⟩,Z1589,Z2404,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z179,Z3694,Z179,Z179⟩,Z964,Z1857,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z427 65),Z3950,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),Z2055,(R Z2829 u56 56)⟩,⟨⟨(R u30 Z668 30),Z4026,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1423,(R u37 Z2287 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z808,Z4109,Z808,Z808⟩,Z1650,Z2435,Z3384⟩⟩,⟨⟨⟨Z290,Z3868,Z290,Z290⟩,Z1002,(R u37 Z1883 37),Z2663⟩,⟨⟨Z465,Z3969,Z465,Z465⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z722 7),(R Z4045 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1501 30),Z2333,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z866,Z4134,Z866,Z866⟩,Z1712,Z2473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z4142,Z877,Z877⟩,Z1728,Z2480⟩,⟨⟨(R u7 Z303 7),Z3899,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1018,(R u101 Z1892 101),(R u120 Z2679 120)⟩,⟨⟨(R Z514 u27 27),Z3974,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u120 Z1223 120),Z2135,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z739 71),(R Z4053 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1506 30),(R u62 Z2343 62),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1761,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3916,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1094 30),(R u101 Z1934 101),(R u101 Z2734 101)⟩,⟨⟨Z547,Z3993,Z547,Z547⟩,(R u121 Z1276 121),(R (R Z2193 u44 44) u171 171),(R u57 Z2924 57)⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,Z1562,Z2382,Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z938 u27 27),(R (R Z1843 u44 44) u164 164),Z2589⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),Z2011,(R u120 Z2783 120)⟩,⟨⟨(R Z598 u74 74),Z4012,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1373,Z2258,(R u121 Z2940 121)⟩,⟨⟨Z795,Z4092,Z795,Z795⟩,(R Z1603 u93 93),Z2414,Z3321⟩⟩,⟨⟨⟨Z185,Z3752,Z185,Z185⟩,Z973,Z1865,Z2645⟩,⟨⟨Z444,Z3955,Z444,Z444⟩,Z1183,(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨Z687,(R (R Z4034 u27 27) u93 93),Z687,Z687⟩,Z1432,(R u101 Z2310 101),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z823 1),Z4117,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1656 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4152,Z882,Z882⟩,Z1735,Z2485⟩,⟨⟨(R u7 Z312 7),Z3903,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1022,(R u101 Z1899 101),(R u120 Z2686 120)⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,(R u120 Z1227 120),(R (R Z2142 u58 58) u170 170),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z746 71),(R Z4057 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1511 30),Z2351,(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1787,Z2541⟩,⟨⟨(R u7 Z341 7),Z3921,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,(R u101 Z1939 101),(R u101 Z2745 101)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4000 u27 27),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 Z1293 30),Z2214,(R u57 Z2928 57)⟩,⟨⟨Z775,Z4079,Z775,Z775⟩,(R Z1574 u27 27),Z2388,Z3260⟩⟩,⟨⟨⟨Z155,Z3665,Z155,Z155⟩,Z948,Z1849,Z2593⟩,⟨⟨(R u1 Z395 1),(R Z3943 u27 27),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1149 7),(R Z2034 u56 56),(R u120 Z2795 120)⟩,⟨⟨(R Z625 u5 5),Z4019,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1389,Z2267,(R u121 Z2944 121)⟩,⟨⟨Z799,Z4102,Z799,Z799⟩,(R u30 Z1609 30),Z2421,Z3325⟩⟩,⟨⟨⟨Z189,Z3816,Z189,Z189⟩,(R Z993 u148 148),Z1869,Z2650⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,(R Z1205 u56 56),(R u57 Z2080 57),Z2847⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4038 u27 27),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R Z1444 u124 124),(R u101 Z2317 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z840 65),Z4121,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2463,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,Z889,Z1752,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3907 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1047 u5 5),(R u37 Z1906 37),Z2700⟩,⟨⟨Z532,Z3985,Z532,Z532⟩,(R u57 Z1244 57),(R Z2165 u74 74),(R u120 Z2909 120)⟩,⟨⟨Z754,(R Z4064 u93 93),Z754,Z754⟩,(R u62 (R u30 Z1516 30) 62),Z2366,Z3211⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,Z1813,Z2560⟩,⟨⟨(R Z360 u136 136),Z3925,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1962 7) 37),(R u62 Z2758 62)⟩,⟨⟨Z581,Z4004,Z581,Z581⟩,Z1329,Z2220,(R u121 Z2932 121)⟩,⟨⟨Z779,Z4084,Z779,Z779⟩,Z1585,Z2395,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,Z956,Z1854,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z402 1),Z3947,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1167 71),Z2052,Z2817⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4023,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1393,(R Z2275 u124 124),(R u121 Z2982 121)⟩,⟨⟨Z803,Z4106,Z803,Z803⟩,Z1639,Z2432,Z3372⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3825,(R Z272 u5 5),(R Z272 u5 5)⟩,Z997,(R u37 Z1879 37),Z2657⟩,⟨⟨Z458,Z3966,Z458,Z458⟩,(R u120 Z1212 120),(R u121 Z2100 121),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z713 7),(R Z4042 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1450 30),Z2329,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u65 Z849 65),Z4131,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2468,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3560,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,Z1756,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z327 71),Z3912,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1075 u69 69) u93 93),(R u37 Z1911 37),(R u37 Z2719 37)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,(R Z1256 u27 27),(R Z2169 u74 74),(R u57 Z2920 57)⟩,⟨⟨Z764,Z4068,Z764,Z764⟩,(R u62 (R u30 Z1520 30) 62),(R Z2376 u126 126),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3639,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1819,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),Z3929,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),(R u62 Z2771 62)⟩,⟨⟨(R Z594 u74 74),Z4008,(R Z594 u74 74),(R Z594 u74 74)⟩,(R Z1338 u74 74),Z2251,(R u121 Z2936 121)⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1597,Z2408,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z181,Z3696,Z181,Z181⟩,Z966,Z1858,Z2641⟩,⟨⟨(R u65 Z431 65),Z3951,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R u120 Z2056 120),(R Z2830 u56 56)⟩,⟨⟨(R u30 Z671 30),Z4027,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1425,(R u37 Z2291 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z809,Z4113,Z809,Z809⟩,Z1651,Z2437,Z3385⟩⟩,⟨⟨⟨Z293,Z3895,Z293,Z293⟩,Z1008,(R u37 (R Z1888 u5 5) 37),(R u60 Z2667 60)⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,Z1219,Z2117,(R u120 Z2891 120)⟩,⟨⟨(R u7 Z723 7),(R Z4049 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1502 30),(R u62 Z2335 62),(R u57 Z3116 57)⟩,⟨⟨Z868,Z4135,Z868,Z868⟩,Z1723,Z2475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z4146,Z878,Z878⟩,Z1729,Z2482⟩,⟨⟨(R u7 Z304 7),Z3900,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1019,(R u101 Z1895 101),(R u120 Z2680 120)⟩,⟨⟨(R Z519 u27 27),Z3975,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u120 Z1224 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z740 71),(R Z4054 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u62 (R u30 Z1507 30) 62),(R u62 Z2345 62),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1763,(R u121 Z2529 121)⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,Z1108,(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨Z557,Z3994,Z557,Z557⟩,(R u121 Z1277 121),(R (R Z2194 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,Z1563,Z2383,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z943 u27 27),(R (R Z1844 u44 44) u164 164),Z2590⟩,⟨⟨Z386,Z3940,Z386,Z386⟩,(R u7 Z1145 7),Z2022,Z2786⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,Z1384,Z2260,(R u121 Z2941 121)⟩,⟨⟨Z796,Z4093,Z796,Z796⟩,(R Z1605 u93 93),Z2415,Z3322⟩⟩,⟨⟨⟨Z186,Z3754,Z186,Z186⟩,Z976,Z1866,Z2646⟩,⟨⟨Z450,Z3959,Z450,Z450⟩,Z1187,(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨Z693,(R Z4035 u27 27),Z693,Z693⟩,Z1434,(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z825 1),Z4118,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1657,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4153,Z883,Z883⟩,Z1737,Z2486⟩,⟨⟨(R u7 Z314 7),Z3904,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,(R u101 Z1901 101),Z2689⟩,⟨⟨Z526,(R Z3982 u27 27),Z526,Z526⟩,(R u120 Z1228 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z748 71),(R Z4058 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1512 30),Z2356,(R u62 (R u30 Z3168 30) 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,Z1788,Z2547⟩,⟨⟨(R u7 Z342 7),Z3922,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1123 u94 94),(R u101 Z1940 101),(R u101 Z2746 101)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4001 u93 93),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 Z1305 30),Z2217,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z776,Z4080,Z776,Z776⟩,(R Z1578 u27 27),Z2389,Z3261⟩⟩,⟨⟨⟨Z158,Z3666,Z158,Z158⟩,Z950,Z1851,Z2594⟩,⟨⟨(R u1 Z396 1),(R Z3944 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1158 71),Z2048,Z2798⟩,⟨⟨Z626,Z4020,Z626,Z626⟩,Z1390,(R Z2270 u124 124),(R u121 Z2945 121)⟩,⟨⟨Z800,Z4103,Z800,Z800⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2424,Z3327⟩⟩,⟨⟨⟨Z190,Z3820,Z190,Z190⟩,(R (R Z994 u28 28) u148 148),Z1870,Z2651⟩,⟨⟨Z454,(R Z3963 u27 27),Z454,Z454⟩,(R Z1206 u56 56),Z2086,Z2850⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4039 u27 27),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R Z1445 u124 124),(R u101 Z2320 101),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z843 65),Z4122,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2464,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1753,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z319 71),(R Z3908 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u37 Z1907 37),(R u37 Z2703 37)⟩,⟨⟨Z535,Z3986,Z535,Z535⟩,(R u57 Z1245 57),(R Z2166 u74 74),(R u120 Z2910 120)⟩,⟨⟨Z758,Z4065,Z758,Z758⟩,(R u30 Z1517 30),Z2368,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3632,(R Z87 u74 74),(R Z87 u74 74)⟩,Z911,Z1814,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),Z3926,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1127 u94 94),(R u37 (R u7 Z1971 7) 37),Z2760⟩,⟨⟨Z589,Z4005,Z589,Z589⟩,(R (R Z1335 u74 74) u94 94),Z2221,(R u121 Z2933 121)⟩,⟨⟨Z782,Z4085,Z782,Z782⟩,Z1586,Z2398,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,Z958,Z1855,(R Z2616 u179 179)⟩,⟨⟨(R Z410 u137 137),Z3948,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1169 71),(R u120 Z2053 120),Z2821⟩,⟨⟨Z652,Z4024,Z652,Z652⟩,Z1421,Z2276,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z804,Z4107,Z804,Z804⟩,Z1641,Z2433,Z3373⟩⟩,⟨⟨⟨Z284,Z3854,Z284,Z284⟩,Z999,(R u37 Z1880 37),(R u60 Z2661 60)⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,Z1213,(R u121 Z2102 121),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z714 7),(R Z4043 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1452 30),Z2330,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z859,Z4132,Z859,Z859⟩,(R u101 (R u65 Z1703 65) 101),Z2470,Z3449⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,Z897,Z1758,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z328 71),Z3913,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u37 Z1913 37),(R Z2722 u181 181)⟩,⟨⟨Z544,Z3990,Z544,Z544⟩,(R u121 Z1265 121),Z2170,(R u57 Z2921 57)⟩,⟨⟨Z765,Z4069,Z765,Z765⟩,(R u30 Z1521 30),(R Z2378 u126 126),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z918,Z1831,Z2577⟩,⟨⟨(R u71 Z367 71),Z3930,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R u62 Z2773 62)⟩,⟨⟨(R Z595 u74 74),Z4009,(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R Z1339 u74 74) u94 94),Z2253,(R u121 Z2937 121)⟩,⟨⟨Z790,Z4089,Z790,Z790⟩,Z1598,Z2409,Z3317⟩⟩,⟨⟨⟨Z182,Z3703,Z182,Z182⟩,Z967,Z1861,Z2642⟩,⟨⟨(R Z436 u74 74),Z3952,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u71 Z1175 71),(R u120 Z2057 120),(R u120 Z2833 120)⟩,⟨⟨(R Z674 u142 142),Z4028,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1426,(R Z2299 u173 173),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,(R Z1653 u94 94),Z2439,Z3386⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3896,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1009,(R u101 Z1889 101),(R u120 Z2674 120)⟩,⟨⟨Z494,Z3971,Z494,Z494⟩,Z1220,Z2122,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z725 7),(R Z4050 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1503 30),Z2340,(R u57 Z3117 57)⟩,⟨⟨Z871,Z4139,Z871,Z871⟩,Z1724,Z2476,Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
