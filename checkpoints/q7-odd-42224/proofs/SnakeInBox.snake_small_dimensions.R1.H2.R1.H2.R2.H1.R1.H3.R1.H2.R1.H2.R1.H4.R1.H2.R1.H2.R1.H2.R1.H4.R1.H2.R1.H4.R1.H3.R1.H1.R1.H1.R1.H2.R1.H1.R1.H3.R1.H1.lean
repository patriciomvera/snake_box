import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2460368 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695672361) (lf 140202699579551) (lf 3187075)) (node (lf 5435957261) (lf 97926090784102505085681668) (lf 66527500738601) (lf 10469965852)) (node (lf 270231922305826828) (lf 14027432133) (lf 1974385) (lf 13423370312)) (node (lf 15503581351) (lf 122060287959238) (lf 3285391) (lf 126459138850916))) (node (node (lf 4630585349) (lf 1351829) (lf 141302345375905) (lf 14227767303)) (node (lf 3025491222364862709779) (lf 98530627489893313900199942) (lf 7449960491) (lf 16107044904)) (node (lf 2080595991) (lf 1958095) (lf 9445818464106941382832) (lf 2064579)) (node (lf 10994736881380318609451) (lf 423388948615282714) (lf 3277083) (lf 10994736881380318609451))) (node (node (lf 1237127) (lf 35738221912093) (lf 486445941139456036) (lf 327704)) (node (lf 14295474325) (lf 119311039013063) (lf 139104127639781) (lf 16912842796)) (node (lf 123156108132508) (lf 132505178546321) (lf 2072795) (lf 15033172047)) (node (lf 95119232770189) (lf 123709890977949) (lf 3195205) (lf 95119232770189))) (node (node (lf 112711552966797) (lf 35738289143856) (lf 130857454854342) (lf 2064408)) (node (lf 1269787) (lf 1925325) (lf 1957999) (lf 139650460008506)) (node (lf 55528357437477) (lf 46734747664404) (lf 17249067199) (lf 14228062292)) (node (lf 11879702699) (lf 1826911) (lf 3178845) (lf 11879702699)))) (node (node (node (lf 1106053) (lf 35737416572945) (lf 53332690051153) (lf 10469212167)) (node (lf 360314359609655304) (lf 112713432342661) (lf 66527500509225) (lf 12482723880)) (node (lf 88521223397517) (lf 15906480325) (lf 508967238281003088) (lf 14362001475)) (node (lf 57727649128457) (lf 122060220711062) (lf 3178765) (lf 139653278580836))) (node (node (lf 10000375941) (lf 1531963) (lf 9445746397716005126304) (lf 15301927012)) (node (lf 84672462880915) (lf 7896134315035445444742) (lf 62129722712165) (lf 102266124582956)) (node (lf 10805829787) (lf 53331750395921) (lf 974899) (lf 116561655005256)) (node (lf 129204361732267) (lf 1810525) (lf 3260711) (lf 129204361732267))) (node (node (lf 22541666164741) (lf 35738356244511) (lf 129757943210148) (lf 548888)) (node (lf 17044108140563) (lf 8560226109437932765320) (lf 132507057823949) (lf 13087752250)) (node (lf 2617548835) (lf 5839167571) (lf 2089147) (lf 16107044943)) (node (lf 1062946280693907596) (lf 123709890928845) (lf 3342663) (lf 1062946280693907596))) (node (node (lf 9961593105864873607174) (lf 565315) (lf 130857387475110) (lf 102265050841116)) (node (lf 10404368998033204142098) (lf 1925315) (lf 62129856897071) (lf 647232)) (node (lf 125905692565667) (lf 120960776315028) (lf 141304359002353) (lf 125358687682646)) (node (lf 11745452199) (lf 69825498701911) (lf 3277151) (lf 11745452199)))) (node (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 141302345490653) (lf 11543830572)) (node (lf 14026940553) (lf 117111747289221) (lf 132506789388489) (lf 13422362664)) (node (lf 88521223348365) (lf 8707854109071898083468) (lf 141303419363561) (lf 15302418532)) (node (lf 468400752277372936) (lf 123709622493385) (lf 3244303) (lf 16107110512))) (node (node (lf 13221666949) (lf 34638576115739) (lf 6778806307) (lf 16107233392)) (node (lf 46731190509587) (lf 44535120453641) (lf 62129722662957) (lf 13892943916)) (node (lf 10671579287) (lf 101553310987325458780586000) (lf 64877763379250) (lf 126457259802696)) (node (lf 1053944579064422562) (lf 53332555767885) (lf 3178801) (lf 1053944579064422562))) (node (node (lf 79791760605864921497911300) (lf 69823216705583) (lf 1892455) (lf 1695768)) (node (lf 10671546515) (lf 745549) (lf 132507057627309) (lf 116560715481146)) (node (lf 3615787041520735256611) (lf 102157552558725185994768402) (lf 17249050845) (lf 2064463)) (node (lf 3288719399) (lf 123709890863261) (lf 3260747) (lf 3288719399))) (node (node (lf 1695889) (lf 1614019) (lf 57731273498665) (lf 109961632350236)) (node (lf 102814874558611) (lf 6241787981) (lf 69826438291503) (lf 15033172032)) (node (lf 15369281669) (lf 1761367) (lf 141304291885296) (lf 16913186902)) (node (lf 8781505959783715651750) (lf 69825364451359) (lf 3195245) (lf 8781505959783715651750)))) (node (node (node (lf 1597603) (lf 131953275027600) (lf 141302345490593) (lf 1105984)) (node (lf 1543675923) (lf 8412670170696942895236) (lf 7449976939) (lf 14362001448)) (node (lf 990879889489084556) (lf 909391) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 32438613270563) (lf 123159866671304) (lf 3211543) (lf 17046683768))) (node (node (lf 188423) (lf 104466155389082) (lf 1876069) (lf 2064519)) (node (lf 46731190509573) (lf 468414498119122952) (lf 13429720636300764741676) (lf 125355869110316)) (node (lf 14966841503) (lf 132505178579145) (lf 8523800679) (lf 139651399532616)) (node (lf 2213825486369090469900) (lf 12839366271999406604316) (lf 3277117) (lf 2213825486369090469900))) (node (node (lf 9887797112474236461060) (lf 17114325167) (lf 4353927054535982596166) (lf 15301640216)) (node (lf 1677901844) (lf 12175328519692063703106) (lf 139104127393965) (lf 126456320278586)) (node (lf 1351717) (lf 46734814781461) (lf 69826908110942) (lf 123159530176596)) (node (lf 4228243495) (lf 139103053717661) (lf 3211601) (lf 4228243495))) (node (node (lf 1695903) (lf 55530505183301) (lf 66528037642341) (lf 123155772080156)) (node (lf 981886983952629915) (lf 7315497029) (lf 140203907735787) (lf 983104)) (node (lf 56628003282983) (lf 531472590289027094) (lf 3187075) (lf 131956428636256)) (node (lf 62125695688745) (lf 140202833862875) (lf 3285391) (lf 62125695688745))))) (node (node (node (node (lf 286739) (lf 35737416605713) (lf 8265145767599913156766) (lf 3219847)) (node (lf 3288473609) (lf 97926681079912863791333380) (lf 57731139051561) (lf 16912711708)) (node (lf 414364153013288980) (lf 14832771277) (lf 62129856946225) (lf 1695939)) (node (lf 1035923583015338118) (lf 999917878962077846) (lf 3326211) (lf 131956697071716))) (node (node (lf 4630683653) (lf 1343636) (lf 9445746397716005191888) (lf 14228185172)) (node (lf 10134659219) (lf 98531217785703672605851654) (lf 7181459499) (lf 983080)) (node (lf 4228112411) (lf 1712209) (lf 9445818463007429755056) (lf 17046683715)) (node (lf 10994736881380318601250) (lf 1810651) (lf 3178789) (lf 10994736881380318601250))) (node (node (lf 1368199) (lf 1423171021246398492) (lf 468429893160960036) (lf 11543085080)) (node (lf 14295408773) (lf 128107668906183) (lf 130307900350637) (lf 139649520484396)) (node (lf 123156108132496) (lf 132506252353681) (lf 2072763) (lf 15034081376)) (node (lf 130303739076749) (lf 139103053766869) (lf 3227973) (lf 130303739076749))) (node (node (lf 918828891648401540) (lf 4362584124) (lf 130857454854310) (lf 17046683672)) (node (lf 32437539397651) (lf 1794255) (lf 69826572574827) (lf 548928)) (node (lf 55528088969221) (lf 50583239688212) (lf 17114718431) (lf 16913170516)) (node (lf 11879702695) (lf 53332690034775) (lf 3277149) (lf 11879702695)))) (node (node (node (lf 1204357) (lf 62126769446953) (lf 6510329948) (lf 10470088732)) (node (lf 10805715085) (lf 125908377215173) (lf 132506789404901) (lf 524328)) (node (lf 121506840682651) (lf 13758931085) (lf 508967238281003056) (lf 15033172035)) (node (lf 216195324652584968) (lf 123709622509781) (lf 3195149) (lf 15436021862))) (node (node (lf 11074117765) (lf 34638710399027) (lf 9445746396616225063072) (lf 15435874311)) (node (lf 1220629) (lf 8486430125394151096454) (lf 62129722712109) (lf 11543248940)) (node (lf 10805829783) (lf 62128917192777) (lf 811091) (lf 117661166649416)) (node (lf 102815948431523) (lf 53332555817045) (lf 3195179) (lf 102815948431523))) (node (node (lf 22541666230281) (lf 69823350956091) (lf 127558718357668) (lf 1597464)) (node (lf 47830433718291) (lf 8560262138234951729288) (lf 132507057823917) (lf 109963645616186)) (node (lf 3422855203) (lf 6107603027) (lf 1925307) (lf 16107823216)) (node (lf 1062944631225090188) (lf 139103322218709) (lf 3162443) (lf 1062944631225090188))) (node (node (lf 1187975) (lf 581699) (lf 1908841) (lf 10469507100)) (node (lf 10404369013426501148690) (lf 1053962173398220994) (lf 69826572574767) (lf 1695808)) (node (lf 15369281699) (lf 118761551593620) (lf 141304359002337) (lf 126458199326806)) (node (lf 12819226795) (lf 53332690001951) (lf 3318163) (lf 12819226795)))) (node (node (node (lf 1335431) (lf 91882494649641645491191824) (lf 123710025179345) (lf 12482723847)) (node (lf 11879587985) (lf 125908377182341) (lf 128108541542600) (lf 647208)) (node (lf 121506572181645) (lf 663631) (lf 132507192074417) (lf 15435874371)) (node (lf 468400752277356552) (lf 123159866687700) (lf 3260687) (lf 16913399920))) (node (node (lf 13221798021) (lf 279256166205636634) (lf 7181492323) (lf 983047)) (node (lf 15944596496389) (lf 44535120437257) (lf 62129722466349) (lf 116559775957036)) (node (lf 12819095707) (lf 101553901283135817486237712) (lf 8523817079) (lf 131954818023496)) (node (lf 1417261) (lf 53332555767837) (lf 3309873) (lf 1417261))) (node (node (lf 79174032212100) (lf 69823216705567) (lf 61029808365639) (lf 14227767320)) (node (lf 14429642899) (lf 876621) (lf 139104127590605) (lf 117660227125306)) (node (lf 11476967587) (lf 1744981) (lf 140754468831452) (lf 2064591)) (node (lf 4228259887) (lf 139103322218653) (lf 3293515) (lf 4228259887))) (node (node (lf 1302663) (lf 1630403) (lf 66528037642343) (lf 13892812828)) (node (lf 120407060603027) (lf 7315529805) (lf 110620845065368920025317422) (lf 15301640256)) (node (lf 1026915284114751620) (lf 52232641372183) (lf 141304291885280) (lf 139652339056726)) (node (lf 1450033) (lf 69825364418591) (lf 3309933) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 3959840803) (lf 141302345474265) (lf 1597575)) (node (lf 1812127763) (lf 8412670172895966150788) (lf 7315742819) (lf 15033172008)) (node (lf 990878240020267148) (lf 1712335) (lf 9445818464107210014896) (lf 983107)) (node (lf 58826892337187) (lf 1794139) (lf 3227927) (lf 17047715966))) (node (node (lf 319495) (lf 35738222026797) (lf 55531981545509) (lf 17046683655)) (node (lf 10537312403) (lf 468418346611163144) (lf 132507057873125) (lf 126455380754476)) (node (lf 123705863954589) (lf 132506252353741) (lf 8523800663) (lf 14227767375)) (node (lf 3984766962290204688420) (lf 12839352759550854397980) (lf 3277119) (lf 3984766962290204688420))) (node (node (lf 9887797121270329483268) (lf 17114325151) (lf 4353927054535982596134) (lf 15435874328)) (node (lf 13745371906056) (lf 1695949) (lf 9298240007368016167116) (lf 131953878499386)) (node (lf 24741763391523) (lf 51132995510293) (lf 69826908110910) (lf 125358553464916)) (node (lf 7449468967) (lf 139103053652125) (lf 3244369) (lf 7449468967))) (node (node (lf 1695919) (lf 55531042054213) (lf 62129454227529) (lf 125354795368476)) (node (lf 981886983952621714) (lf 7315628109) (lf 140203907735783) (lf 2064448)) (node (lf 10847144907794660253702) (lf 531476438915268630) (lf 3195139) (lf 15033368672)) (node (lf 62126769446959) (lf 140202833862871) (lf 3309935) (lf 62126769446959))))) (node (node (node (node (lf 548883) (lf 62126769446957) (lf 9371954918371161129118) (lf 196615)) (node (lf 5435957257) (lf 117111747322053) (lf 66528037642281) (lf 139648446742556)) (node (lf 414364153013239820) (lf 15906513101) (lf 62129856913457) (lf 14227767363)) (node (lf 26940786663433) (lf 122060287959190) (lf 3350935) (lf 15301804132))) (node (node (lf 4630814725) (lf 1564823) (lf 8302034753247350751392) (lf 15033171975)) (node (lf 10403094675) (lf 98531217821735768159698950) (lf 1941739) (lf 2064424)) (node (lf 4228112407) (lf 53331750395977) (lf 974947) (lf 17047249022)) (node (lf 96218878664867) (lf 14967070875) (lf 3211559) (lf 96218878664867))) (node (node (lf 1630343) (lf 1564735) (lf 486445941139210276) (lf 12482723864)) (node (lf 954848892909928580) (lf 8560262142083443769540) (lf 139104127639725) (lf 12482773050)) (node (lf 123156108116112) (lf 8265082710607389065360) (lf 2089195) (lf 15302516836)) (node (lf 792728653582860428) (lf 121510733455517) (lf 3227975) (lf 792728653582860428))) (node (node (lf 253969) (lf 4362584112) (lf 1071984270166769830) (lf 10469310492)) (node (lf 50031738724379) (lf 1925327) (lf 62129856929839) (lf 1597504)) (node (lf 10773348923200854310916) (lf 119311307415701) (lf 17114587327) (lf 139652204838996)) (node (lf 12819243183) (lf 69825498701915) (lf 3211615) (lf 12819243183)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 6510329936) (lf 327687)) (node (lf 11879456909) (lf 117111478853765) (lf 128108608659657) (lf 548904)) (node (lf 121506572230805) (lf 15906611405) (lf 508967238012370992) (lf 15033983072)) (node (lf 468400752277372964) (lf 119311441764553) (lf 3162383) (lf 16913317990))) (node (node (lf 13221601413) (lf 34638710399019) (lf 6913040483) (lf 15436144742)) (node (lf 15944596496403) (lf 8486466157489704943750) (lf 59930565189677) (lf 13087637548)) (node (lf 12819112095) (lf 53331750363153) (lf 811059) (lf 123158724870216)) (node (lf 129204227498147) (lf 53332555816989) (lf 3244331) (lf 129204227498147))) (node (node (lf 40133852274697) (lf 69823350956079) (lf 129757741613220) (lf 13422362648)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 139104396091597) (lf 12482895930)) (node (lf 2886000675) (lf 5704933395) (lf 1794235) (lf 983119)) (node (lf 1062946280693858444) (lf 123709890928797) (lf 3195211) (lf 1062946280693858444))) (node (node (lf 1302673) (lf 680003) (lf 62129454243941) (lf 10469531676)) (node (lf 87421711769747) (lf 1679437) (lf 69826438324327) (lf 14227767360)) (node (lf 11611185285) (lf 120960574849172) (lf 141304358904033) (lf 131955757547606)) (node (lf 16040452267) (lf 69825498701855) (lf 3342687) (lf 16040452267)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 123710025179297) (lf 12483354682)) (node (lf 14027071633) (lf 7822338331541218279556) (lf 131957033566408) (lf 1695784)) (node (lf 720662262378037388) (lf 647239) (lf 141303419314385) (lf 15436636262)) (node (lf 1400875) (lf 119311374647496) (lf 3293455) (lf 139654083887216))) (node (node (lf 7231862348606289805445) (lf 270248416591036442) (lf 6913024035) (lf 1106040)) (node (lf 46731190542357) (lf 57729796874249) (lf 59930162339885) (lf 117659287601196)) (node (lf 14966579355) (lf 101553901350691461298487312) (lf 8121147495) (lf 13422755912)) (node (lf 33538393350181) (lf 53332555702301) (lf 3227955) (lf 33538393350181))) (node (node (lf 1155085) (lf 11732696719070832476190) (lf 61029808365607) (lf 14362001432)) (node (lf 14429708439) (lf 876611) (lf 139104127590573) (lf 123157785346106)) (node (lf 11476983971) (lf 51132995625029) (lf 2089087) (lf 17046683727)) (node (lf 7449485359) (lf 139103053717709) (lf 3342667) (lf 7449485359))) (node (node (lf 1433735) (lf 1613893) (lf 62129454243881) (lf 116558702215196)) (node (lf 120409073885339) (lf 5436448781) (lf 110621361574202983892762670) (lf 15435874368)) (node (lf 1368103) (lf 531476438915366982) (lf 141304291786976) (lf 125359358771296)) (node (lf 26941189365801) (lf 105784551419033653416149022) (lf 3342701) (lf 26941189365801)))) (node (node (node (lf 1409359877) (lf 3959840787) (lf 141302345474209) (lf 13422878792)) (node (lf 3422740499) (lf 1630279) (lf 7315742763) (lf 15301640232)) (node (lf 990879889489035404) (lf 1695943) (lf 8892402629997261095088) (lf 1597560)) (node (lf 58827831861283) (lf 6376104027) (lf 3277079) (lf 58827831861283))) (node (node (lf 581639) (lf 35738222026781) (lf 59930162274341) (lf 17046757502)) (node (lf 14295408787) (lf 468418346611146760) (lf 139104396091627) (lf 131952938975276)) (node (lf 123705863938193) (lf 132505178579089) (lf 2089213) (lf 14228774996)) (node (lf 3984712917445207425036) (lf 123709890978005) (lf 3350935) (lf 3984712917445207425036))) (node (node (lf 95118293082253) (lf 1144019321196232862) (lf 4353900032388126785574) (lf 16107044888)) (node (lf 1677901832) (lf 1679555) (lf 8855504637150434525356) (lf 12483231802)) (node (lf 55528088969251) (lf 50583239802948) (lf 69826907979838) (lf 126458065109076)) (node (lf 7449600047) (lf 9298167940976811344028) (lf 3342673) (lf 7449600047))) (node (node (lf 927837191354318982) (lf 55531042086981) (lf 62129454227497) (lf 126454307012636)) (node (lf 1286173) (lf 7315496973) (lf 140203907735727) (lf 17046683712)) (node (lf 10847144907794593103878) (lf 122610110881943) (lf 3227907) (lf 16913268832)) (node (lf 35737416605737) (lf 140202833862815) (lf 3342703) (lf 35737416605737))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695672337) (lf 1843297) (lf 1105944)) (node (lf 5436219409) (lf 125907840344261) (lf 62129453998121) (lf 11543085096)) (node (lf 88521223397525) (lf 14832738501) (lf 62129856716849) (lf 14228676692)) (node (lf 26940786647049) (lf 118761685827734) (lf 3178761) (lf 16913301604))) (node (node (lf 11074084997) (lf 12752044182) (lf 9445746397716005191840) (lf 15033491552)) (node (lf 10403111059) (lf 127008023060679) (lf 1941613) (lf 17046683688)) (node (lf 6375596055) (lf 62128917192781) (lf 974931) (lf 13422420040)) (node (lf 102816082665643) (lf 1794203) (lf 3227943) (lf 102816082665643))) (node (node (lf 1122313) (lf 35738356244527) (lf 129757943210180) (lf 524312)) (node (lf 1237015) (lf 7969930299079227113608) (lf 139104396091621) (lf 12482797626)) (node (lf 1335331) (lf 8855378520966094717072) (lf 2089179) (lf 15436734566)) (node (lf 1062946280693907620) (lf 139103053766813) (lf 3260743) (lf 1062946280693907620))) (node (node (lf 385055) (lf 4362567728) (lf 127558852591782) (lf 94568469331996)) (node (lf 50031738707987) (lf 1794243) (lf 69826572574823) (lf 13422362688)) (node (lf 11611185315) (lf 120960776315076) (lf 1153061708313116862) (lf 123159664394326)) (node (lf 16040468655) (lf 53332690034719) (lf 3244383) (lf 16040468655)))) (node (node (node (lf 1597573) (lf 62126769446929) (lf 6510313552) (lf 1105960)) (node (lf 10805715081) (lf 125908377247941) (lf 132506789404873) (lf 1597480)) (node (lf 121506572230797) (lf 15906480269) (lf 508966138500743216) (lf 15301640259)) (node (lf 468396903785332744) (lf 123709622509769) (lf 3211535) (lf 139653412798566))) (node (node (lf 11074183301) (lf 33539064487979) (lf 7181475939) (lf 16107044871)) (node (lf 46730922074131) (lf 1646665) (lf 62129722662989) (lf 109962706092076)) (node (lf 14966595743) (lf 62128917192721) (lf 679987) (lf 125357748158536)) (node (lf 129205167038635) (lf 51133398294557) (lf 3309867) (lf 129205167038635))) (node (node (lf 40134926082057) (lf 69823350956063) (lf 1062977070777794724) (lf 647192)) (node (lf 10256777031044682629126) (lf 630851) (lf 139104396091565) (lf 13893058618)) (node (lf 3422871587) (lf 6107619411) (lf 17249050861) (lf 1695864)) (node (lf 1433647) (lf 139103322218701) (lf 3244363) (lf 1433647))) (node (node (lf 1433745) (lf 811075) (lf 66527500755045) (lf 13087506460)) (node (lf 102815008792731) (lf 5436448837) (lf 69826438324271) (lf 14362001472)) (node (lf 15369347237) (lf 990910679573102740) (lf 141304224686305) (lf 14362280022)) (node (lf 16040452263) (lf 69825364451415) (lf 3178861) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 132503030833297) (lf 141302345490641) (lf 524295)) (node (lf 1204243) (lf 8412634141899923931268) (lf 1925227) (lf 14227767336)) (node (lf 990879889489084564) (lf 778319) (lf 141303419314353) (lf 16107044931)) (node (lf 32438747504683) (lf 123159866687688) (lf 3326223) (lf 2064504))) (node (node (lf 73735) (lf 279255615845777434) (lf 7181459491) (lf 2064391)) (node (lf 46730922074117) (lf 468418346611163204) (lf 13429734148749316948012) (lf 123156845821996)) (node (lf 14966579351) (lf 123709085556937) (lf 8121147479) (lf 16913072200)) (node (lf 59927477755949) (lf 51132995575837) (lf 3195197) (lf 59927477755949))) (node (node (lf 42334217805837) (lf 17114325179) (lf 61029808136231) (lf 15033171992)) (node (lf 963857191810515078) (lf 876635) (lf 130307497500845) (lf 125356808634426)) (node (lf 93469629776035) (lf 51132995624981) (lf 69826438225983) (lf 17047347326)) (node (lf 7449468971) (lf 121510330736797) (lf 3178833) (lf 7449468971))) (node (node (lf 1433759) (lf 46734412161093) (lf 66527500754985) (lf 117658213859356)) (node (lf 120409073901723) (lf 6241755205) (lf 132507192090855) (lf 16107044928)) (node (lf 56627600613411) (lf 531476438915366934) (lf 141304157569248) (lf 126458870415456)) (node (lf 35737416622121) (lf 105785658223678075989245982) (lf 3211631) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 1378133375235407890) (lf 141302345441441) (lf 1695879)) (node (lf 5570224147) (lf 56630687899719) (lf 7449960547) (lf 15435874344)) (node (lf 1302559) (lf 1827023) (lf 9445818464107209818288) (lf 2064451)) (node (lf 10994736874783114616866) (lf 6107586587) (lf 3195163) (lf 10994736874783114616866))) (node (node (lf 1122439) (lf 33539064438813) (lf 486445941139456068) (lf 10469212184)) (node (lf 10537312389) (lf 128106595147973) (lf 132507057873069) (lf 11543707692)) (node (lf 88521290514576) (lf 132506252353737) (lf 2072811) (lf 14362992726)) (node (lf 3984766962290204639244) (lf 139103322218715) (lf 3178821) (lf 3984766962290204639244))) (node (node (lf 95118293049477) (lf 35738356260913) (lf 4353927054535982366758) (lf 983064)) (node (lf 1677885448) (lf 1794253) (lf 9298240007368015970476) (lf 16912957498)) (node (lf 24741763391493) (lf 50583239802900) (lf 69826371108926) (lf 131955623329876)) (node (lf 4058562945784431853606) (lf 9298167940976408625308) (lf 3342675) (lf 4058562945784431853606))) (node (node (lf 1187857) (lf 55531042021381) (lf 66527500738633) (lf 131951865233436)) (node (lf 51131384569877) (lf 3984911095072614285324) (lf 9372026984762365821102) (lf 13422362691)) (node (lf 15503515811) (lf 122609976533143) (lf 3252619) (lf 139653010145376)) (node (lf 26941055115281) (lf 140202699612375) (lf 3252619) (lf 26941055115281))))))
set_option maxRecDepth 524288 in
private def p2460368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60a202c31f08090a5e1388296853309c414c44ff864213fa201c31f08050ab613982ac855309cc15442ab84e60aaa3d0c53d0f410e9618f83a48bf3159c2fc842890df139c436c42d08b521ae153846090d316742c9c59300d11fd600387f50b3115ee2bd800690cf09ec15c4865890212143c1412d812604b210ac217042a01f22fbc1ad02ad173616c84f30b9a180c2fb48638082010c11346158d9e1852227c4cb089d21861f983ef0f7d217e428835c90bb139c36c45f98646138428645938bf2164a370c6d50dc20fa4369485b89a2147a14dc2710535216624784fb0a41215e27c84bf0a3d0b3602382cc90ab0fec1c7838490a70d241ae48518a560d64221484f89c2156a2c3c4e10b0d213612c825b00f90de61a4837887bf124422343dd87be0b7c1ee46158c2a01f2424c0c707c20e121a7c34f07c60dd22e1c5ff0b85203e1ec836c8bab175416c47db82ea089a1b7c3cd07220dba3e5c1e9044d1ede21984350f4d1eb60bb845c8f4b1e9403447a18af21d9433180c10d0a05142a780ab0442203c353458f828a153c29e87570a7e1c942bc87650f5a1f6c31e828f089a0db405e87b6847f163c03441458a7a1d5c29f87250af21d943d687db0a861b843d0836d01821a143e5814509b21e54361823f0dfa206e10282668f4314f42bc87650e4a1d5c3d087da90330a7c40ac42d08b1202e13a82b88f430c243e545798a7a15e43cc475583fa099a2bcc7550af214f435386fd0e4a1d5c3ed85430dc214fc34287a10aa6051426c87950d861eae10588268af31eac29e86a7109215e439c87250eae1f6c31e854f044620643aa8685017602fc00d880b102a0914113817502aa063442586c302c2206a425c06103952056424853d0dfa1c943ab87db0a86205437048199092153c29e86a70dfa1c943ab87db03e607f436188131031212629e86a70dfa1c943ab87db0a86150429f88490f42088442581f3041607f43ca86c3099a018408d8153039220240f481eb044d212e29e86fd04ca150c2a088490a7a1c9429f87570f4208843ed86fd0dc2212c11d86c300c2046c40481590d4e0914113879902ea1eac0c6484b8a7a099c37e48498a7a20663aa86848f5714f435385790e721c943ab87db08d612043c484d310311d5629e86a70dfa150c370823d0af21c943ab87db05da18ec3aa88430f2a13343d5877f0766099c10481f704c6103c12488478666211603485d70c021632421c23d1083082c133483f89b2204a3d5c56f0f5520ee037815286070c141818552906f0d241af45798a7a1e6429e86fd0a7a1a9c29e87250eae1f6c2bc878909a620ec41b483d82de088a41dc1f303fa1b0c0b781cd10730c2c22648378a7a198c41ac04f0912064c419c15910631ea406f482f89161122416c0b5103915e629e857908fe1e622bcc53d0af21e62415c04f03252096195840e8af314f43538579103a198a2bcc53d0d4e15e413d87a902b20794331878f009e063c15c8175053a119a2e7c23d04c515e613d82af0af1172e2e782d88af3209429e846b08721c943ab87db05da150c37087230eaa088c0ac86a7092a14042668443088a14ac217835d0752154c2b786fd0efe0eac16c85cb0af217bc25b882983fa209e11d8266904b02ac29e846b08721c943ab87db0d4e1254266822110420d8c0b083a90d86154c28b856f039a1dfc03087c70d0911ee13d847b0889208e0ba818c9013029c4044821888614ac1b0481f84f60d8a40ec04f01bd206e3e1878890330a1c2234289851200a4188415f82be064a40bc2050ba308ec130458185b216042e8481584c6099411d81f30d86204e03081cc901f0364063880f0df92046142838d06cd203e2a186e10a7e08f4133826303e607f412286c3044e071c406c1e902aa06c2405c663018e02ac06c4809826203ea403c04f01b5201612282269007121c19582ba8f57154c29f87aa90030a9c24684668b770c9c19782d900b2172c300858884ab01a412a85930bf216ea3ffc28f06cd112e145848d08951ff625d84468ff70a141b347f98af2172c16c47f7885a11023fac6030af51f66197850e828b154c25e84cd0fb105060a0806d02891fce04182648fe3126424f843e874b04d41d284048fdf0d241bb47ed8ebe15bc3ac47eb8516111a284c4e70a111fa615383888fcf03c405447e58b9a0b623f1c23b0dbd128e25182368fc30f641b447df8a8615243cd47dd87d215723edc53f0fb3150417547d78d061f5629e86848fa7059c11147d182de135422445c78bf2171a3e7c2a7070d1f36145844a83cb10b42378442825b0794096807c8f97154c29f87ac8f930d241b047c787660d8a2cfc6030b3d1f1605e80a88b57180c2d547c3850e1132383c70700351b26364861500351f062b586f08b5317e42d447bf80d20b642c786030b991ef61e683688f77139c28547b987d2102a3dbc16b02e2006a2c3c3e10ab1014603480510b1a18042c347b58182088a2cbc5c90b0b01a42c285968f67132c0b7844882a707340e4815303611ec61a184288f5f002c00a81728aff001c034857b0c06163a2bec0070afe15f23d6c3c307aa0baa3d5c3bf079e0baa3d4c0ab04451e9e00382d90afa17fc2e747a58b1a18042d847a3827a04ec03e42e985d2006a3d0c3c707b60baa3cfc3ad07c6102a3cec28b06cd) (ReplayFast.packedGroup 6 0x1404487c55511f3101c2ba48e184da09a41b048df81be012440e889f0b1a16fc11f84850a6623e4470883711be1f2206dc24904c5000644f858d0b2616fc2ce82830002012406780da91e307dc123826091db1bf42b486f684ef121446688ed113e08fc2c188f50af61704027880706560af415d834d019609dc15288f10a6124362f28334921703a443a490991920362483c20904c9241609380d8920716dc2f48335106e0bdc3e4490186960e741af48ff849623bc2aa8407114a03642ba881d01be0994280804903ee164c2ce80cf000608741a6809b11ea14c4216887491fb23e405780b711f723a42bd48f9919a238a47bc349069a1fd63fa80ce9193049c46448f58b1a08fc2df857b069a0d7c1b088f385ee0a0a478c4330b6d23be18c83170ab123b6136826f0a610226025820d065e0222474c21b11d1238606c80df119a221c024823f0b261654471859d11c2033a475c3ed119123a60ae843110a214c2449c50f0a160c9c44948e784a213ac2ad48e391c614bc10d821d06c209fc2bd48e38876233c4718820887705740b1857b069a14c421d836091cb233c22288e384fa16da470c34d06be0d8446fc3b10505209e41386a291af1a5446b48dd8d2a045c08e87d300c2017c2ef88db81e614fc00b48d98496157246bc00f0032005c2ef4827904e1e5a46ac5a702f9234e27385390ab1234620685070abd233e254842f088123361a583ab06bd232e27184a90a152326129855c87bf0a1c1ef48c78e9e154c25e84cd0a821c1a413c6dd104e05143a086bf0df2231612585d0904f209c37c48c3850e123422348278dba209c3c885690f32092c46188290d7d230e36e84cf1186173c34048c38a7e1d3c2a0870700c2047408c822110ee02ec40480fb109604cc441c155044d209e36e820b104e082c36e88830d02230611e8266811b05d40c0817f031a06c40ac81c70396023410c48bf8a761dba45ec18d02ea118a441c5010e9e14fc2a0854f0e0e018408e8119044202ec07d8883117701dc45cc06d043122de1258890916b11f42204827904e1afa30fc00f0c3d22ce12585ce8f77154c25387bb028922c60ba80c7044d21ee375887a8e23003c38848af899e131426c874b0a8221c400b80190035227e01c803701b50e1e44f8386915b0a74270846091570934127858291530ccc3fc85d6914f202408c48a584961f72451c1610881228613d82bc913f03542028380913b02d41d9835e913709d422148998756225e1d885d4912b0cb419288889127138c2db47dd8a761f72448c53909ce156a447c5830b820a8a446c48304f6208238ac00f0e29222e26785528e0f003c38347418e9e21c43a0488987ca0fb43df48878096037a442c04f090e064a441c74f0446204c00c88769103066421a815090ff1ac435e84cd0ba7003c2e945f1802e17c243ec34d06bd21ee00c8017001e180a43cc5410aa6136426286eb10e2006430d4877817e02ec30747198d9e1c6223dc4b108f521d62ad823703ae128403485fb09e51c6643887188e4b21c43924873864e1efa433c48310cd21c62a9853f0a8213640074803823a046405d80fa8ba7005c00c85d28fef013c243832b103a0af41ad840e8fcb082c13247a982b21ea22e8c1fd0ba11d062a9853f0a82136438347258aa614fc2a084d90e43006438ec0170c0d1c662a9853f0a82136438ac019002e1b22388c019002e17fa386c04f1005187e00c861e8e17103c20683ab07e91c1e00c80170c1d1c0e100850e8e030c542cb82a48dcb1ab4333823b0cd11ab611e82410d511a3e0b081928cdf1dd4240869a8c971a4c346857e8c7b1c2c3a086250afd18d62a580188c630e8c1eb862d8a96005a212c427084a0cfc2b84629861a0c241b64627885e14c2311c4310a61187e00b860a8c3b09c41b6461b802e180a00dc6310035186631386ac8c2318e434746078c0e192a307c6350cdd180e30c86028c17188c38346018c5a18022ffc60b0bfd17c631485f08bd718f42f545df8c1e177a2e9c6110ba5171630e85c485d7187c1754273808a09ca156c31d05590aa618e82a885570c7415545bd8c3e16f2152c31505490a8e18a82a285430c5415042a584d60a92151c26b05450a8613582a085d7186c175401980320baa007c00f05d5005e00b82ea80371c6400d46ad8e1a006a347c7210035192e325801a8cdf1c7400d46038dca006a300c715003517fe337801a8be31c4400d45eb8e4a006a2efc68f0035174e356801a8b8b1c0400d45bd8e06006a173c2e7003509ce139801a85bb0b7400d427184e2006a003c5bd000d0b662f582d880d317ac034421f8bfe087a2d3c5ff0b4d166e2ff859a8b8317fc2e245b78c061f922bdc6030af516d630185f08b2b180c2e045918c0616da2c5c6030b151636300858c86a3177c1a842d98ba60b6210fc5b5043d01a62ca80688b1b163403445838b2201a2003c583000d16ee18985ba8b9b0c642e647b784de1eda028c03700a113d623787f682fb00ec0be417b807605ea1a8c26d06a10cce1898332850709a414144f3863213ca1fbc31909e90fd618b83f6866b0c5c1fa428184d20a02152c03d05490a8e01e82a2854300f4150433186260cc214ac3130669033e01c80ce80a709c414a403f807e014a1a3c31b068d0d1618d834481af010406b41838086)) (q (ReplayFast.packedGroup 6 0x184c3678485041622140c6826503261b2c0ec824f009608fc13385910af6090c0a3814d02ee06cc0b986c9037a186c36c408d8a661b3c04686db0ade1b5440e86cb0296120423b86d706731b64263853f1186087e2a087148297207436580df0092036436d88870d9a184c367814b03fa07dc0c386a9099e14fc2a0871505da0ce41ef86d7104209d418880610cd20ecc205840f120a211a0a5c0c70d9a184c1328245049a093c455822708a605d404e821f02960632046c5550a0215d4203808d0fc916c6481855c811b082c2428501110e1b3430986cf048a093412788ab0b0a170c2ee85b1094e14fc2a0871505da1c7413380d9103a1ab40638331044e1434046885c8e3b1b3c25385410a7e1c5417686130d9a08fc24285010a661b1c33489030ab2139c27186d90b6e0d2c1b0827512161c7435484b10dae0a0c226815911091c760468061114e089a2d8c24d0416143c285893109ce093c10588ab0b0a169c2ee8331009e22142d8819080c7018c38e86468e43194429f85410e41224e2878893065e08fa38ec5790496236c32e88c50c86173c31f84cf04ca07cc29f85410ca224f41d0871d023924f60b3881300311c7638e8222922f08741a6853105ee127c2db8265041207dc11f48db837e15e238ec02b00c21c7244bc24b04c916c60a4817c89cb24041af82f7122d007e0c6801f03210e8605d80bf0c0d08be2bd857d047e13942e54063904e0e8405580b5015e02dc03185790b62088c11788c5112d08be117856f0cfe1d2c35e811d022e1f4c030816d11b6006a117c7430cf21adc08e87d300c205b430c853f045d1dd635b816f0ee916c605584850b62012c106893c8b6314cc473848511de02ac0df85b10402244633586e30b62088c30b811d022e056402a802b110a063437389110af6169411f817d04a62242488c15903661bac0a3819902ee180c0b981bd0dea186e079853f094e230c00b41bf84961f92031c0b50156101c2bc85550a6623ac4a28911037e01fc025861b127a120424484770cd615d411186e70b621bcc37a811d005606cc26388c300c5186e05581ff0b6319ac37582230d56047401587d300c214fc2a0861a837f02d42aa80ab0cd61bac2ba8223023a00ac0df848109121bcc373853f098e05ac30183df045f150400b41bf815602dc29988ef016a19ac08b80e1023a088c01581590aaa15d430b80af037e08bc29f8541101216c412888f383aa156a2d8c6eb0dc6185c05b80af047e16342bd85b1028e086c47488f30c061bcc11b8017048a0f7c11386e702ea24fe027818e845f1b8c30b80ab127e131c0fa88fb0de506fe05a853311de155405b80af015619ac37585750446045c0ac8193031a013c0ba86e7037e14fc2a08809044e0914099825d0ab603ec0e78941002e0f7c37941bf8cd6045c070811d00aa088c0ac853311de129c49f84c7037a06fc379822f045a13d443a49498756102a4a2c53311de23ac05780b5049622942ae89070fca09941f281f7128608fc2c9859f0b3a03a44a28189128f033c06e494591de250c2c185c10b26167403485fb047e156c05b80af019e03740278185054225142bd826f05aa1174279494591de086c43a843508b925064748940928700e401b80dc928308fc034857b0bf609a416a81e509e523ee47d823e927f19ac11186ab038604721f3c3e7081524f60c9893b82b2088a49cc333081d0e8641383a10af11f063e086fc926f24dc3ca856f0efd24de2b585690ef124d618983190a1924ce12487e492630bc4177836290d3227c06c87e5048e21a449045e38772178c2c984e50b0124be26a8782925b012406f492b903a249c2c685930bae17a419983f5081907e60fc850d0a1e076c21e818c92530ccc2ed85d90afa16dc10d819d046d128e25185308b7f17543fc80070b7e086c3118282924f07dc492c24704c9248e18983170819247e2c6823f0b26160c2df85d70bd2167448f892186920d34067491f919a23841b082f70b6e0ccc141840d085e0fd429880cb043615f248ec3270762143c17c83629237076c286490b809200940c9441785ee16da1d0c53311de227c48488e10742092c2ae855b120e173c480841711fe240c27884ef12320cd42f2859f0b6e0bdc297834d12150bde1af82f706c1246647083490f920d7c17b89178b02178c1dc4903920216342c985e10bd20cd41a487c906be0bdc1dc48ff8496241c4708909113e23fa20bc53311de155428088e709c615d411f8593080e240a1d0c8870742105c44bc6f10ade1bda20bc53311c2242444f88ef119a207406c80df0092105c128855b0fba075c2778917046e14bc10d821d06be001c44b4917919a238404d80cf0b32167c2db80e907621f1c489c2ef081d105e47088ef047e105c229c8ef0b0617042c9859d119a244c067834907d20dd4298855908a60a8a489c23f11c2000c1a688f506c214c413e842f0b6d23ce0cc814d042606321d0c53311c2242444f88ef0aaa239c11f80d9103a037c02380490742105e10d821d0af50e862c9859d0b1a16fc11f84850a0223842ba83a1019e15ec41b87c9122623ca1d0c6e7018e2384001834d019623d41b085310dde09d4216838f0dea0a9c1638417070503961a580e5075e24041d0491591c20d7c29883b7086e16da489c8e111c610c41a585309223) (ReplayFast.packedGroup 6 0x210449288cd0fca037c434822b0b0a08fc02485310baa238c21b827680031e6c443820b12661d4438f86370a4e14dc1b08771121600043be83fb0852109c191838f0a1a143c39b8499009e11540c840018c6e1c7c3a887ab0d82149c1b082750a6a1e3417b8537110e082c460868312661fdc49288cd01b21f9406f8593047e000439080c7048a011c2ce8159044e033c0bf80970c2202fc02f8034803f209c03186df003e052637d84810f0e12143c9846b10521ecc360406d832605240c8401f904e018c3b186df00da1bec330801f029602ac05a8683022e038408e811f00ca019c3c986390ea6092421d88090ba207cc3c386c100ba01f40f884a30f3615cc464855d01ba0f841f9804f0ee21cdc1c78424894703843c9856d0efa0d6636081f3016e02bc38f863711d215f42d685db06b214b412c849d088610fc0ac8187094e03740e380c70f95127613e827b06b624e21acc237033e127421784a306b210fa0f8c6390ea614a42998535046e1e6c3c68195109a13f40c081f0829701943c987510e3e18dc272879b0ada1df4466814b01b224142b8881d01be0484205840d00920bc449444e58a66242221dc24904c9007e330801f087602ac05a80af016e1a0c08b811d09ca1e1c37d880983fa088c0b786c089cb1a0c3a8871f0c6e139437d85e7841207dc47d44e58c721d4c3a8871f0c6e14a429285330f361bec0fe820903ee1b042c6858300ba017c2f7857d109a05742f284410886067413e84b688771e4c21d87510c6e1df42b686fb0f36221c0fb85331166092c2d8443b8ea218dc44388090df6221c06c81f711fe207442280de803f10ec3c3801f01561bec19ac22304ce05bc11d86c0803f1e4c33087510e3e18dc43c877d0ada1bec3cd88c1110e14cc462824b0d061b042ae855b02de240448184ef044624640ed84e5017e02ec19a801f069a18442f381470af910ee330843b0156198405a8683022e047405b80af117222f402587a9032520164028906917b02dc05787510e3e18dc47d89250df522e63a8871f0c6e14a429285350df6099c132823b048a091c11686c100be17942be857b0b061694025888382fa06422f2c14702ba05443088175014e089a21dc7930ea21c7c31b88790efa15b437d879b1182221c299824b0aba156c480890303b613bc48c818d09ca0cd4297843b0bc921e63a88637110e202443c86fa8dc30574370843a90f3221c47f80d904ca207406f8247108b012448f4809919a1d4431b85270a6614dc17b892b0df501b603186df00da1b043d586fa8ff3080425881610a1622140c68193088211140ed804b0a4a09f411f88fd0bc51eee02788070e7b22c40c8406d80c601b437d47258b0608fc47180af016e23a42be4721919e239425785b68ae302bc06480d880db140403186df041615c4460868300da1e1c0f0c16f044602ec2a381e10a8a06fa0f0c4d703c1136e26d81d786960b5a073c2d1009e012c19885db0bae15f42c6821d01ce091c0eb8236877312bc254843d0baa001c1a680af06c101b621c8063104e198436f87630416230434185010ae215542bb840712661d4c3a8871f0c6e01b41dc839b06960b5c0ac8223017e02ec30881e10a8a00620f0c0611026212c08c81e1117203ea16bc2d705a2082c442818d0326012402584550a1a0cc42eb89250b1911560ed80690b0617ec1fb853508aa05dc29886e1843a15f22f1c50b0a1e076c2b0c84506610ee610583b9119e22140c681930096136e26d84af0b6e176411f83311235136e28588e503b608fa1dcc20b02b2058c0ae82230156221c11784af095210f43fc83630bc20ee2117c50b0a1e24c42f1887d045d06fe3a98019001e005c308406d8a0215c42a285610a8e136c187811d023202fc05d880901f6184403b806d02ce086444181c480c7018c0df46518a82023230fc8c50d6506fe368853d0eca06fc29f8541011a1bb412588c511660994359867503e601844098221023906fe29e8765037e1acc46286ec837f14f43b284cf0ebe06fc376408d8e7a187a031c063011a19142bc86510e4a190c46286468607150429f8651001e1c82046c063104e0234367853d0a7e15040a287150a66154c38c8303094e133426986a90db61b5c1008161090a1eec2858885031a110436c84e10d9605d429588bd08d20a7415382c30da610ac3708374811b023443c8578915f14fc2a0887a8be321742f848798aa622bc29f854110fe231443c48a783fe064a43cc87b099a1bda423c4cf09b2211a42ec4c709a6211e3a58019001e005c00d45f18f061d142668019001e17c238ec4cf125d1b2629b87ee882f1af426386b8811b15e420b80b5015e02dc0558533090a23bc47381bf0446056404689110c37012c0c944178a6612144778909113e239c44385850bda08fc30d84170496154c253808d0d91105e47088ef0aba156c480833509c60d2420b408d90f20232364c89f0b0a17742878931103a0cc230dc53311ce2424477888711c2237a229c8790d550236100820b0d55018e4138063011a1b1219cc15d0881052e09280d8811b19142bc86cf011a02ac05a80af016e088c334811d022e0154015814b0db6114c240848908ee1b5c19c86ca88a702ac11181590d9e14fc2a087151012018435481fd04ca063412287da8297056433486cd0d8e))) (q (q (ReplayFast.packedGroup 6 0x1c6605580de8dc302bc05b857a8c4702b42be45f987d60f8c3df45e783de159a2f2c24d049e1efa2d8c27506d916b627584e30f7d16ae236886e8a7714ec27388188b4705fc1134597865610322c5c5070ab515fe1a4837483f709340fd82648ae70ea41b3452987860da2277c32f10e5121e19584870a191396258850a8247139438c84c5024513962a9853f02471b3c1e1812289971b3c2a0853f09961c541e7855289b7082c44244cb8d9e1304269871482470f5438a410582060414091805b0b1608fa251c2a10b82172a22ac45b08b205e422a449d81b2212420544558b2e0a8219ec36706d200c414b40b3809202cc06f4339895a0ce2066c0cd019615fa10bc217067a216a227c53b07d2156221ec53b06ea22b42ac443b82de113a213c43f0a560d72212c0d30f9d0ffe05d822286b3127c29843478eaa1aa219cc42f11450cd6093840a85fb02fc05d860a85af086c3114277843a0d34298423183b607540c6422f83aa1732116c5cb086215f2109c21b046907e62d5823e83e3123c0bf846283c309fc0b1882083af14cc46c41cf8b66084a0ccc2d90be5057e277855a8293092c13141218412099a08fc26d04d20d72044c90b0505019e218833880cb227c47087be80ab209c00080550d11018e102868680ab015435280630d42154c26684bd0a82235a031c0550d4a1a2c2a9853f0a82051446b824b09b2205c34340558d2e1a9434a80550ad21a2c353824b11660994131866503e608ec34388dd099e02ec05f85df0a7e150449e40558d161a8432086a500aa02ac05a866511ba011c34340558d421a9430686930af2155429988e70496139445985750aba101c48187f301bd000641380630dbe052403180010df5007e024815e8003209c03186610ec6007c31c86df0ea6000402a80ab016a1a0c044806700ca047c124843b0ba207cc3608117023a2024070805d0f0e01f40f881210f3623ac2ae877d07c208b421441218d8202d434180ab023a018408b80e103e614041ac877d045a10a442b83f9037d022633080b7015e02ac3a8871f0c6e02243cd85330496066413240898cc202dc05780ab0ea21c7c31b8089024206662f388090f0d048633080b7015e02ac3a8871f0c6e24941328245066a1e1c47d804b01cf1cf406e40898cc202d434180b7015e02ac28086390ea61d4438f86370a4a14dc29a87710f1a13ec073877d011208240fb858d0b06175c2be88090f0e057424e84428113099413382450476159c08e86c107fe151403081be80ab209c0318763003e000433086df110e015408f8905049210ec27285d1103a036406f81f30f361b0439b80cd0242061c0c28089033206ee3c381b989221eca0ccc771103a208413e8199081a1df411683fb0851066639b850106460ccc42c85db0f1a1704216816585421172044c6390ea614d43c68859068207c403e4055904e018c3b1801f0002198436f87510e3e18dc0448055124e092c2ae89010ab622cc44385931206167406c88a5122e033a02ac82700c61d8c33086df003e000404485010c721d4c3a886370f36075c3be81e10f0e01540e781f7048e23042e886830d82132c0b781f9044610a405f833f0676014c22640558cc224b43b1871f0ea2198431b88870b26167411f85830f0e05940f981fd10121b04265816f039a015401481990d06031411e85cf01ca040404b80d9046215f4490891483331e1c0b781cd00521d4438f86370ec602ec4098611028e23d422682af00a5059633088870ea218dc2c685890e3e230434181650d8208ec2e8824503321eec47a419982b606640dd81b905fa01620b2c7510c6e16342d187870cc21c7c0d9816f044602fc05d8611028e23d40b2882a83c318dc3a886df0a0202240eb877d0f36221c31c8753045a10a41fd87710f9209fc0f081cf03ee091c46085d10d0607e4360422d86460cfc39b804f114107e61fe83f900fa017440141e18ea21c7c31b85850b0608fc2e486e1111a1cdc19f842907c20fec3b8834906ea1fbc06582a30afa10b410d853083af221c06c881d01be0124493891e811314cc29b85350f1a207404440e787f61ec4426856681131e6c27d87710e6e00d6247886a8003198436f87930416230434189330ea21c7c31b8001015602bc05b8117023a015407387870ff200d4360805d01121df40eb879b11ce092c48388fa83af198405b80af041618e43a987510e3e18dc0eb807d039e23ec025819101ba05d4063880483af0ff409985f8811302dc057820b0112249447d40e78156088c0b786c1008f08ec40d40358a6e1dc4299879b0a4a14a402a87930416230434189330c721d4c3a8871f0c6e1fe4360806100ba017c42680350efa0fec2148427071e0d1a01ac20b12661d4438f86370112210449287e5045a160c2f2857c8003198436f87930416230449987510e3e18dc44380010a66239c12580350b61000633086df0f26082c46086830ea21c7c31b879b0002011c3c387ab03c21b02023c0350416011c073814b8092058c0c940e7841624cc0738807110a09ec0ae88f706c1039e443820b118224cc07388cf09b60632073c20b02ba052c168834b06c207e421e850b0bc6039c0c8414b877208ba023c035110e24cc39280470696058c16b4047910e24cc11f8583006a1c9437081d6806b221c1058933123a) (ReplayFast.packedGroup 6 0x103a18cc319062e157a4a4c6f1128b23144a0c5430da908ce1198222927b079437a44dd86121372277c4ef09e617342fe83290b09066617981988b5b16b42ad45b3845a110a2c5c08700d2162c2d9821090e30f940f2827d0ab6224448f84ed10e224ae101826482c7058c495493982d605c4307493382da088a3b5c7dd0ed521c627a81e504fa06660cc84b6868b0f0c4384301888e0c041a242e38a7e1504147836c805b00b414b42a385c60a8a497c27d10a60bec222492b84fe110a494c3ed07ca09ec221881f085e0ec42ad85b704ca08c4104823e924f206c019836a87eb0f0c1fa4125824a0dda492c323081d24861f28948923f156c40c84ed10ad213610a81cc83d307a4426426d84d609b438483e906e92476120875486f700e401e837a9237166c4554919898e1244224423583fa0982119c16d0c3107e61f486c8833f14c41198235085e091c0fc819e922f102c18f83ab0b6d24562178499088124461f4857e911f0c54447485f8b0622ac0fb8264903f09ec42f881e80a71fdc2638053006620ba485c8890b9a15621d2c0d301520e9441c490381a61f9a2e4c0d30b9202a2164c02700660b2247fc0c10fc122fe45f879891fb15142a3801880f700ec03d44c38986113247dc1b1039123de26c830291eb0f2438348e38a8e0a3a46ec17f08cd23061e383db0e0d21c61ea887082570d4c18d831c822f045c08d812b0116050a44bc3d507860dfa438c017001e006430c429389121204397428f85260a3c411c2eb0ff3005c00c82708983005c00c800f0c011196145848d0fee1fac3b684c10786119228cc33f0a311e8e2b5856d0f25146627d848f0a311d5e06380dc8ea700642e2473389121214399474b85560e023a3c75907a619d23a1c12501b90fd61ea887a82d3103c1ce83f480e301c40b4473f80e22372375c07111811b3e038893c801f01c4007401780e2005a358c07110e118c603886308c5b01c4316401980e20062096c07102590856038821480fb01c403e469580e21e8a2e4c3a5070916f61b3803106d111961c6879c86431d8434083d90f2d0c7e20582f108190c763b1868307ae0f140df431b87b20f0c1ea867285cb00cc14b42e3800e1722038c0710d290b6e05f805f023505f6105826080e301c437540ff81fe102a03dc7f902f901c63a9853d00e2082c13282e305ca0b6c3ab824b0e9d01e6033817c80e31bac3a9807106361194190874b0ade147c0f982e305ca0b6c29e8757112e1d3a038c6eb0d621d4c29e87570a8601c40a486ce80e31d4c3a18465063a0b8c03d807900e20b9418f82db0a861b3c452823d04961cfc33988390b7a088c3da814304ca01540f9811302a51ac6375875305c60b9416d86b10e8e08ec3a7c5430e291d1e37586b104ce07f434a474583e609920e0c1c1022916f60b3816d0b79119617188e308ca1a543a286eb0e9e1ac40b087468e9f1d2c17188228e8f1d3c3a2846b094e0c7419081fd09ea1d1c0c6817508d1239613d844488cb1d3c34a88e50e960b8c23288238e3a21a2083c1070445119637587450902129c358816103fa13d43a3882308c9239617188e389821d4a46fc6a110ca1e4246ec21509a2072246bc6970eb612043b04635818e03620b4c1690a9a18d4460879682d315340b48635118221a43c94635835618d446b41698a9206ac31a816902ce071246dc8d5115505a60f981670a9a06ac31a81690396129c46087870f3611e428584e70f1a05fc0ab48d782ce072a45cc1c9038a129c0ac844082d305a445c81ca8ef31a6c10587789173130c45c46358a9a018431a48c189b2131400c48bd82ce1ed245cc4d7003121f605b81e08b7702bc43e40a181960282290c5bb0379146e03081c8860b1484182851a915b0aac1c448a182d6088a44ac4bd0aa522262ae81dd0ab1220602580dc90ff164c2ce80ce90f3013c06e44bb899212ec0df487382ce05b4308486f89061a3a434c4d1097e06fa2f1c03b0bc5128e13584a28c9709b43254465863a0c8423245bf84d216fa430c8e111e9178e49a85e290bb0c5c481485b862e22522d6c3190b5913be18984ee8bf30c5c2fc40cd8072033242cc31710c1215e18b888889470c5c251464b807223da29dc60d0c9511b6236853a908f086c44043df89920f7a380c03d0e01202638e887e89ef123c27b47f7898e1fda17ec0c105f91c7626288468983130442e44178e3a105a2e9c6b10ba51c5636787148e0f1d3c38342ad8a962022022c04505590aae02282aa821f03840878237032a07221bfc757001e0dfa426c1550305212623a820b03190dfe3ab8019002e17aa1bec37f06fa0b1a251c3e907ca128a154c0450551211617082969073034c1c4482b865a103a414c0f10235209e19682bc90370dac1b48307052d035e05380d68b0f0a9c43585870701206629c824d09e313c42ad471187da15722d5c42d08da1102098c5390b55035e09880d68ce719cc38848098a8615340df430f861e20e2402c3610a5610fa401c52d088120061d683e5081508b6217822c8247048c35447f98b4e160a3fbc48b088d1f2e24587b289ef13dc43547bd8dba1ef436b84810d111ef636f86dd0d12121423b84890db61b6436584c71186087e367853f043d1eee40086d28f6302ac1b147ab81060214287473d816a20da392c0c10f79)) (q (ReplayFast.packedGroup 6 0x93c455823f0b36169c06780d901ba02dc370805903fa0144159885b05620ad41ae819b086e102202cc923049e093411f811f0b76102c1f488ab0b36033c06c86e1016e02d406e858d0b1216142ee85a70aae103c1258059064a0bd41798051037a05340d0818c80b3047c42b8059033610dc0de84ab0666013c15982b1056a0d74204c4590a5e05ec0a84189806a092c0c482118a861b720c4c03504960c0401a824b05920624104804b032606862a187bc83130b240d083b3006a092c4a1824f049a248c2c985b90486099c455859b0b860eac1d8820b0422036406f8065103a13bc0c48049081a1e941f4842f1042033c1aa82d3813a14c2108c2c903420ecc01a824b1286093c12689230b2616e41218267041622ac2cd83ab076202ac05b80af06b6088c002840d03f60f841f480cf01ba0624108816f0a2a1af2108c5430dae1b1c2d9400586ae248c2c285dd047e0eac1d88409066613bc2ac848901ba063c00287bf0dc2127c0a7853083430b244a18035003b093c2dd89230816103c1f4801d016a036406f80cf010a246a00ec40b07d2103c2dd824f04960074042808701ba099c06782430b22166200ec40b07d2103c49185bb023e0934127824b1156164c034823f0b3616e42d780cf0486036406e82670dc2007410884ef030a0b4c17781a106ba14bc2958150803b210400e44ef8b0a1774108804f066500d627780350a0f1e44132815f84161a8a01ac4ef006a0b2434083b3016a103c49883b3081e252c4a689210a0218cc38d874d02be20b435144ef806a0b24131894304ca13bc28383630482081433f450792420ecc1d8866d0aa219fa1b1c921023e103c1b183270aa113be1328263006a13bc12081fd0cc913be28082c9128600d40a083630752150c02a436392420c6408f8363129a103c4a580b50f8e24c406f82b302bd00d616480350aea13bc3c884f30d7e081413244f38e8214fc46044ef8aea098c4a18265124213bc1d483b10a86154c2a0853f09e6081411d86da89e720243f2868d0aa113be132826301fa0d8c102823b0707150c36d436388160fa4207894d023e252c49082650632098c2ad85070b16075442f823f0b82166c2c88363009e216c1c1824286c70c6411f811f02be0b4c17784ef05420d8a01ac2c9006a1a8c349860d0d1a098c13285ad0d2215741f083ed07d21a64279892b0fe6145406e869d018e21c43f4869e89e71834349850109e617ee47982108b5b0b2401a82630a020abc1cc855d07c20fb41f4869909e6099430686930ab607541c28211018e1fcc06e44f384760c062a1868885ab25344aa42cf8906207a0afc3330bb2175c2db815f0b1902560fe886e806b0b24491894301fa098c13281fd03ee082416783b1012a0c041f083ed07d2164c2dc82430a2a0fa44a185010ab613842d682d50e361dbc48f80350f150b562ad892307da01a42fd858d0bde193416a84f28c9b156c49183ed0b2616842c1859b047e0fa44908857123e127c13b80e910ea086c06786e101b116b639a86ff05261cbc48a88568a2b14fc2a0851509220f7c3d985d28a2b0e64357872b0f961d2a180c9230a02103419985d90bae16442c688eb0485025616482cf07620ea4132820903ee250c04a855d0812156c0fd871b0f0a215c241827b0fe107ee0278489103a0d6c15e4095855e0e6402784c70aa6150c2ae81fb0002145404a8300859f099410481f703fa098c49089231286140407e894d0816103c2c185930b1a08fc1f483230b8216e42eb82430b5a0ccc15082cf05a60bbc179864d0caa13bc2ad465586c61e14238844486c711dc1b1835d0dc214ac3d6464d83fa07cc263864d0922213c28e464d8d5e05bc3d882228b5b099419182af009e0c941cc81fb064a250c10481f700d217ec2c685ef03fa14042ad85ad05aa1c6c279c70f09e612dc27a45ad8ab6013c4a1820903ee160c2cd83e910b60e0e24f8277128d07ee1f48265041207f40f98943098e07ec38486b5123e1f2c3b541fb87c2156c270851d09160aac3ab8382803b093c0fd840b081e16ec41283e9065e22ac2cd80cf01ba036400e80508aa3099410785ac870f154400042c98c82257416480ab0cae197c4af865d0c0a19243278925076618fc1d083870cb2223432689630cb61f742478655054e23721c3c657098e05ac2a0882f12321f741cc82ab070e1952492c0ab119a197430286490c9e252c1b1835f0a56156c1a086590902258c13e8441046212642e64341815615741b182750c0a19243fb865b123e24c420742c992be19744ae86570cbe1814324864f0446258432c8481124a0ea41d9863f125219344b1865b0fba123c32a82a712ca00ae01582c9023604741a08129028524a6494855c924b197c4b086590902195c11186050c92193c40f864d12c6196c3ee848f0caa0a9c492896591ba0e943034925924a0b224b1c8710ab92586111816f0c8623144ad495f92222576125895b8a861912488c7e50c8107660ec845a90c3136443d43c787b60f1c43d47a590c2000c06783e90f920c7c141400584d6001448880ce84231e94108495984fa0d8a468c3b1064e103a2d6c2650b5a0fb44684957929a192c1af49558b16156a4a9c3e50ab9254623f87f0929f04bc202481588de20524a6c3ed0815162e132840f03aa162a4a5c265010e) (q (ReplayFast.packedGroup 6 0xd8400e82b591661a22108c3a1113e0e84299820f00b2101c1a0409f8d4600763f2801d0a6614641258210803b00743f2407986f20374027804b09dd007602c84070742082c28c8353048a093c126824b056a11441b086dd0c261b3424280e7009e012c277858d0bae10242ab857f003a19a41e98001027a04ec133861500f2060428a401d890a082c1d08935086e093412780b5108220b41cf888711c20d5c00e809f031114be05a839f110e06340ae80cc856b092c1b086dd0c260ad436c43618a86146200ec88706c20bdc00e88aa856b121410583a1126a016420382b48a33140417885330f2d0e861d085330cbd145636c86d70f761b2a1d0c501074224420bec17d0c8100de189803685ab11fc47242b19246245a01bc037056109be2b782d483330c4c0cc422d84de08b20fdc56f03f513be01e888e897715b428c434587960d12238c4cf10d1116626384ba805b0c2c0164243802e09c203cc25f049e093412588ab0b26169c2dc8243031601e221bc03700761834105848503211026285850d05e60cc21d0c24b0c8a150c17843418aba24141a0439f816a03621b1c90512020192107c20f04c90d062ad855d09d62172178c3410f26198435287e50f2e1214105878d0ea21c7c31b8059080e0914125824d049e1b7c42080e7009e1cdc1ab8787091a0bc425388c305590bc60278737090a1d4431b850f0a160ac427082f105de21ac429877086af093c126820b090a0914073804b047e164445585a7013a092c4658357048601e60b084b100f206321abc8ab049e091405a80d9018e089c0ba818d02ba15f432585bb05ee0ebc2f24355916203721a0c059080e198435286370ea21e4c15ac4e708ea082c285850d05e6224440c824f056220cc15a426b84d6092c36d4329802e003c3a94319809e025218bc6e505ea0c0629f85410ce50bd61e784d90aa50b562678553079e0c0a164c3d30aa501b60368882806b1a0c05d803484d701c4135408182b202042208445012e10c413f853a858709a4137843e8583025c2be426b80a2088c0b6826b00350ad623a820b1092064c0bc82b18096013c2b042a1806e00ec0c8426b840620a4030854d0c59080e1e083d10c59034606880ed015107ee46383cf077e14fc38341ed82da059c30741bd84d609bc22c418b82c212c42d5414d885a11c44514089873e0d3407540818d0e05b40b385de80b3001434d8089000a02042e8805881031554002865701120d4c3be814d0a86020436a411781e2045c0544089800a092c02cc6d5004b150c3be401d8b860222002c01d1276001200ec005037a00940c5894301560164470801c80b3098c0da8264803b248413280df0fe600741d885510aba0fb402c418b800a06f40128159044602ac0c540258c8200940dd8644804b00140ac8661037a088c012863f0742174432182650a7e15040f986eb0d9d0096055864f0c9218143e383b3120e00943f2894d06be197442f834d068215f40ae8658806b00d434141bd800a056412581ed0c8a184c0de868883db07b42a186a483db00140dd894302b206f611180ab12460274127824d0496207406c888701be22ac11f81870b86166c2c882670f4a05840ae82430766255a0ddc5430cc1062e06f818704c900162aa83530009062601c887e813b02dc496404981a60e1201ac0bf0c2100762ae831705a9001601a81890cc2001435281fd1286093412782450e3e1d443cb826704821a0c00e81a103161e5c12586df0ea21c7c126824f115616142e1859b0bba02741d88899066610341f487710092120419c40498ea21e1c0dd80ab01b2012406f41bb844605c40b589030c2106860278489032502762dd840f08160fa404e82ed055900764908485112623440c984ab00961efa002c6a5000a0ecc4a1801c813b093412788ab0b0a166c2ee80cf10f20cca002c943049a093c125871f0ea21e5c00e83b1075606840908267108222ac3df85850b36177400281fb081a1cdc1f481bb090210bc221835b06aa0364298809d019d06ee3c981bb0d8100161d88005103a0cca0d0c24504be090c2dc85930317012c44088b10315062601a866103121a940fe82648313250c352818907660d8c3cb41898312098c132820903ee250c18c855d07da164c2dc871f0f2e0d8c12183b10c99066e179840e83131f94352408583da054a01ac035029a02120bdc91d0d3505364598940810b00d404289490d35021601a85430daa092c01a85430daa0b24040c2650ab613842ae869b0c4a07cc3bc820903ee0204055890510b9020635b84cf0d361dec11187d3107a1dd40b6866f0c3221f404b80810ece0d241f982d70c7902061d285c907320b0c160851c80a302ec0284059863217ea028c0bf003500d601a82c912860624028824b00b207f4180405980b2092c2a187bd0c361a2202cc92307560ec4126824f049622ac2e1859b00b201942a187bd0d12036406f892306722074024c0490f490166127824d047e161412583570a861ef436385d50dc210dc2988689029e0632028c189059200d44a1824d049e092c08f85bb12462484205840f07d2155c028882b0652080c042808101be037405b80cf0b3216742ca85b70dc216a42e3819b086e0a840de84ad05060d7429781510342064c22c817a80a3102c2ab83e9081e248c2dd811f049a) (ReplayFast.packedGroup 6 0x97c11c81a70356089c0ba81830a5e123c3b8838f0b0d006e002853300b20074050801b0cfe1a0c2b783168037028402880050a66016400e8353007e0f4c07787830e921b6c125823b0e2e18bc2ad855d0d7a0f8402280ab0fa603d4111815902da015435088df003623a41328231014e03cc37082090e3a08fc2a983f3083e081207ac7d305b6046c00d80610a7e150400b4045803a00142998059014200fc07786db0476011435e40ef87a615bc2a988950a821334404823b0e290116002853300b200fc05080d91286101c00e81b302be221c02286db04d623242ae826503ee2172022c3d3037100fe0508051000a14cc02c801d06a60bc4107871f0c6e1e1c31c86df049600fc070804502b221cc07980ed0d4a11c410a848110fa03bc02a81090d2a07240ca81a9046e06fc296833b11360c42077c0f3012e06cc1e8810f002e14b410d8803092e110c003827d0bea12da022c03f01420d4c022810700a9011601f810d044500fe0028533014218e410782f100b20d4c01f8167008a015409d8695042a06940e28111044501160b383c107a211c400c81ad0396044c111403f800a14cc02887870d4a120443e80a10dbe092c2ae83e10ab6138431c8751041e0bc402c8353006a088c0ac887302da08c404b80f5027a04ec132803f042a08240a78737067e011408d83c1083a03ba022c1c300c20a6c022414f84f6013c15c80dd06e623240c440f5812e056435284810dbe18dc3a8853306a601541d483c107a2005c24b80a901a61dc41a4892f10a60fbc13d85be81df11c428f4045867e147428f848f083e0b1c02480448143150c05080510ea21c7c31b87870d821a940fe8265000a07f4299848102c2064c025818d067221f4127824d01de10c4033814f096a14c41a587be81df093c126823f1156001429986e1042215f406c842d069a0b4a015c02b05a5028634180050a660bc402c80ef097e13440388035037e0f0407a8364805723bc296852b085e10b4116802b015e0282077c0050a66016407783c107a2080c03881bf10e618440d7805f039503c611c81a704461a540e040ef800a14cc1788071006a0d9407780f1059618421b2c11b00c20ab2190c0bb0fcd0b56025820903250b2e004805f02da21320dcc56f1115014602881b90d4907ee3d9820e83730014299805105e206e411e882d0dbe0b5439b41b9800a14cc02882f103f606e40fe82d50e6e0b2c13242d587be0ab2165c00504be20d2137c7a9103906e60dc80510d8106e6002853300a20bc40dc883d015609bc40e867084df07ec41e80ab02de01c41ff80bf103a17120fdc05103f6083e3f186c083f70014299805105e21f2c0b782230156221c0fd87b30922207436541fb800a14cc44f8059080e092c2ae878d120a206442e4051800a14cc02c81fb003a014411e8382840b0e143b64051800a14cc02c81fb003a19fc2a1853f08721b6c125823b082e1af4132816f0a8207cc11186cf00a107ee263856f0a86154c26583d311660c5a029c0530ca5057e350856f0d0e083c33240538cc2014c00e865d0a8609bc3228643118a1902029c0050a660164329402b91de16dc486890a800b014c340815f0ef61e5c01580050a861b74452876f071a23fa0f6c40d063e0cca031c1b30482018a0afc79707e2057c13281ed005708143b0801d0f221e5c002855505961a040fd80590a7222fc3c5848f084a0a9c27b88dd118221dc01542cb8ec2197c05a82cb0ef601641d9852706bd0b2e3cb8761003a0fc2102c761003a1e443cb80050cbe15540fd80590726149c29c878b091e0a9c27b88dd0596081434042cb83f622743bd4205918221dc1d2802b844600ac30741ed800a0e4412586dd0a960b542a68367050a1c1a04fc5bd06ce0a144114091854e1e32013c28b05960b14048803f004e1f32002c797000a027c2a186dd0496173c1a98204813f00141a987350cbe1a8c02783650f2e1e14241845d0d7e150c029868106420304279836d044614fc2a7802d02b207b408e819301a2050c0f9883a80a7027c3cb400586ca1e5c00287350cbe15543b08399003a01643c885390f1610243c284c70fee014c41782df060e24e40248543129e0152204c6a3009e120c40e80ab044617240ac81ed032607f435f43658f2e07ec3c8801d0ec200141c587250d02027e2a188b30db9001621b86dd0812155445f8797013e1dec00288b30ec20816340832101820b8a04fc797081207ec3c8809f0ec20f2c22386bf09aa05bc111844d06ca0812223c79703f61e4421b86dd0496205a204c447072e155445f840906a610dc36e88b30d020c84060836888bb07f434744478f2e155445f84090e6a197c35187850796111c2b7804f1116025435f4447886e1b741258506886f150c3cb42e584460db431482e488131e5c3b0801d00b20fc60fd8790840b14fc2a08204874300b41b642958b1a175c14a43798992111a1b0c0c3017a18621abc54d055a11c4409434190e61b0216ac3bd11e90b2601982708423093446d420f899e0b22102c28f06cd045e31881168103030c05e8606807b00f401d845c80c721040318266803b0d041b0809f0a660e8400e86930c1a1a2412588e7041e08442ad855d015602bc05b84e304ca088c10285030a0a0564343816f0d3a111416a808110a209f41f885be8683))))) (q (q (q (ReplayFast.packedGroup 6 0x50c431806f0126016a03bc0eb01820db41b48397050a23f403b40f382c21a92075c3d7078a151447e801701d503be32185d10c8103ae1ec861107ae0f1407540a584b6096412b80c1014a03bc016829705be0b841eb8309023603ec0088015025a23ec0b940ef84b203bc34a80f18a7a18e2077c0ef117a029411280c106da01dc08580a904e615941c440ef814a03040b9836d07ae23f2052c257048a0304019816d101e1bec107826280ef03043da8077072e249a03bc0a5078a0f5c03b80eb8a8a003a03bc7b502e602941eb83c50a7a01dc43940e780e6034413840a58f6a03041b68033050a151c2a282eb0485028649e86f2813b079436b40778a8a005a028c38b0e4900ae14783788037006c015805080b7054c02e807c8057006c2bc805b0056152410786df047a1a0c35285470a8a06fc2a487e50f2613443a280611026054c0e48873044201bc03b81eb101a089c053811b022a0f440a1409187620eac1ad8044811f0ec44ac4089832e077a041c7b708b612840a8407f82ba15ea03cc04f10dd016e131802b803600ac028c5790f3500d61ed84d900c204740e4811b0252024c0a1402b803615e4015825f048a18dc3a8871f00b60dc41a485490a8e1514052820f037e08ec115823d048e092417686830f2e018429b86a50a6201443be807f00f21e4c2bb84850ace039c270804b0a1608fc24d803480f31a943cb809d069208ac29b85310492091c38f875104be091404480e7009e012c39b83df0f0e0b5c21680cd00f101fe1f08403081604d409783a9023101462a38545037e02941768249048e1d4431b82450036101c028848501ce012c01b858d0b0a143428785ef0bfa127c1fb842d0971016e3a886370056097c122801b06a61dc43cb85490a8e1514052820f037e08f4123824905da1a0c03086a501061df402d807f0aee140404480e7009e012c2c685850bae17b4199870a811311ac24081fb0f0d016e0528549041e08f434186a50a8a151c0df809d06a6091412f82470492020c3be802905da1c7c3a8863709c2158c02d8793090e1214286850b0e6e0cbc2538585047e02243c384a911320ac42dd83630af6051c47486110a6a024441c408982de1f0a02dc20f037e1a0c030863909fa11c427d81530f1a144c10a853508ee07ec06a8787044e05d402d407f8efa0bb438f87510c6e0d4c2b383e10802102c20683a907560c8c02a8143011e024c03f806f042e054c3df8793094e135c1848597090a142c3c38737093e0df407588b8810700a42a28547037e0bb42a48639080e0fec05083d10f260154242869501ce013c01b87370a1e0e3c253804910e618440d2884a805703bc01540358bf20ac2015c02b0f2e031401a405b89c213ec436878c806b151c2a280a5037e00d4341839f05da0924123871f0ea218dc35280b50a6e0d24443823f0b2a20b405987c905060b5c06640358a8a151c0df82ed014a0924123871f0ea218dc12280fd00a21df413380350d92036406e83e3015e020c3df823f0b3e016a028c5450a8e06fc2a487930a6e18e41b883530f4601441f0856307fa022406387ee81371a942408786811318e411386a502ea2034044809b07be1b043c381fd02c212040c6403583a603f429b871f0ea218dc1a4801b0d4a04840fe809d04aa1b040668147006a20f416b8786805700ac077c01b0af103a623e8161031903860ad8177108d00ae0528771018a08a435287930a8e15140df8639048a0d4c13381f303fa1b04238802b01d203f407080610d9e00d406980d10e7e03ae406822680571e4c2a38545037e0fec05087a30ace1a0c27d80b50c6a00aa074c14107ba0152070c8730052088c30880ab0c6a089c2d181e9038e151c23840c590821a92052c53d0a921b7a050c56d07f6159c02884fb008200aa028c33b07a2014204dc4d1042a146a044c3d106760e54215869503c60604182851f0992124a02dc6e101d2067410940518ace10a427e869480570fec42a88ac805302fc499401b8036098c015802904961b7a015c01b04c600ac014801b007f1d54352402b80360014299805900520bc4114802b048a099c0f98051015600fa022c22d088500fe34186390d82011407880a7007d0146002801b0a66099c0f98229005600a417880d9018e011634186c1064200fe4398356805700a4352801b016a098c127894300521d44126826701be020c2c985a1007e0e7c3aa809d005500fe1db82f70112040a015c58d0b12164c2d0810500b60ebc080809b01d500a600d80050a66016400e8543005200ac0a48688805705241a34029829200fa00dc0050a66016400e801b005200ac11e86ad007f1b6c2b782f5043d00ae2a18029800a006c1cf80c700a21e1c3528029090201140ac824504be1f6c0c640298036090436080510f0e1d4411e86df000a14cc17880b512860e7c07e8059080e00741a986a5105a027444384810e6e0cfc022824f049a22ac01f80e10a96088c05280c5005600a41d485bb106e0622015c8e1094e11c44028067073609f42be864b005500a60148639039a0a2410a80f7037d0116028801b0f0e1d4405a80df04ca061c0fb80050a661204410827d110e156c2ae891506c500fe00d80050a661a94416873700a21e1c24080b5013a08f436f82410d821d44178839f018e238402c8245049a) (ReplayFast.packedGroup 6 0x5c00c800f003a180a051c0050df101c6111858f014601c40d6810b0d15028e03881ad0d2d01c60d784d3089a0c1c14382750b1e06b403880bb014602ac2a18553070e05041218271070a0714394881d0ca50716055810b0f921bba038c58f035a06bc269844d050e02ac038810b0dce20743234071835e134c22683070b1e06b42248031038a150c2a9830f0a821b44376824b0ba21acc0e681f30a2e01c4130823d0ce906be2a0853f023106b62a0853f051e06bc0d6844c835f14fc2a0828f005e06bc1ea836d02d602f40e041af8a7e1504147802f002e00640d7421984022212017c5410a7e00bc00781e387aa0db20d6c4d3023321ec07dc0170032003c0d4407180e222ec07d81ad00320c3c42582b9023106b62fb81ad03c6072c02e821881f70e9c07d42b99176024c0d2807c8563190c00d86aa84d7045413582c48107020c3a842ab845a08ac00641b182221faa0bdc1150361020e327869301061c9c3a68315062605ea074c52906d20a6c0fd40838dd203a4491809e8007000c041402b85be00aa06dc23d01b503ce23a80f2813f07ac04f42a783f61d1a0a1c40702850a8e20383968283101c0a0429b880e1012006c42300190a46215800c827704ec006428d877e0032144c3bd00190a0e1c5800c84e3107c006426b871e003212fc413001909761a1800c84ab10840064249867e0032121c419001909061fe800c84730fe4006423787f60032119c411001908b619d800c84570f240064225879e003210fc337001908562b6800c84270f34006413d827a0032108c3d30019083e20d800c840b15bc00641f18ad600320f5c3910019027e29f8541013d07a608a80f081d303a4327417b8912013c15d40e980361cea052c2b9053a043428880f0806b030c499402585de0a040748330801b1dec378869b004a1cb432b804f0e32195c00d87590d360094396804f09121df400686b7044605ec0ac816f02da206c1cb80d30f8a063c0ba8227026614f42a0853f0a86005c07c825d03d600d2012c0250daa1df40f8800d0d3602940f4820386da14fc2a0800883d307ec3be40a58efa1adc06083610cf207a405281fb8a7e0d120f4c23d1166210449b417b801a1adc3e98232801b07a4006817b0cf1003600681f18cae006c3ac41e98d361df44a2877e83bf0e3409a41d5836e111204fc345013d040614e880a8013002408041d380120b220e3c0090e7d071600482708387002417341c180120b720dcc009042901f6004807c807300e43fa41b1871a0e020d7c6030353181c0d3c611034e06a2013c38d004d06a629e85ea834f0024308801b0c160b7417382e9035218740d3831a8353002400d82dd05ce0ba417e85ff034f22cc3a7419d8402142a0cbc5330009028622880a081ef114407b400b88ca002a0cac7e90015060e3e5800a830321ac005417f8fee002a0b9c43d0015057e212800a82b7230c005415183e2002a0a7c44b001504d63e7800a825b0604005411782fe002a08ac2a70015044e228849282231234005410f891e002a086c46900150426231800a81e3119c005407588c2002a039c4fb001501ae22882aa8087122c005404182de130a009c4790a190026035822900ea01cc0218041001200462aa81088013004c004801101e217aa084c25d044d01ae03a807300d6042430a410b8036014a084c5430c71041e0ac889a820b0cbc106850e80b30ecc205400b82121e3437a865b00361d7408280bd00161a7c3c580590eee0f2c41e83690d760e440fe873112760682005c1050dea196c00d875d017a002c3c780590eee006c3ae81070722042c33e83cd06da0a5c01683090f1a154c20f811c820f0da41e5878c820b1bd408281070cfa1e3c085c10f0f19041637a878f0f1a041435d810b0d3d01663c686f5021a0164087867c80b31bd4203878b021a14cc02c875d022202f434f87130c560f64171836d0f0209d424081170db2150429f824b0ab615742608265120e07543f882ed10ad044634f86f5021a101c3c5853300b21d74088867d0182041435d810b918a042a088c10d0dea043e459810a821b04243c7410b8a861b62084c53d0f1904160828222820f03043ae801b0cb504160b681670c01040e1bb837501960a8a05bc0b71041021e025840f010e064a080c28d050a1fe207bc6b903ca1aea07ac8650d3a11e446f40eb81d61aaa079c4e902f2117a075c4c510c10246241887d059e2234057809081d3170c2ed405f8596017c16d81290239039e1ec855281af1d9400d8662814b154c2a086ea80b7080407440518a86150407d40158de61aac0b0868a801b03ac060853d001a1a8c37c865f0a92151c2a2836d002a1c1c3c28629050a0a441858735009e025435f88bd0f6a0144073805a80ef01bc0d8400d801a03ac060801586da1514471400d8a92003400a88bd0f6a05b402883910e49014602880eb01820db43928547005a039c08d811d01ae03ec09e80a5083e1054008807d0bce089a00ac6c1001a030437d87870d4a198424080f303fa068439b836f04ea11140f284a709621e3425d8792801b03ac060807706da0da41c6802d0a9203d400a800d052e0b7c08d811d025203ea07ac0eb01820db407a8033044503d603b854901d603041b68369071a00b414b80e705c218a4111805b81d6030408e8173014a)) (q (ReplayFast.packedGroup 6 0x234148853f028a03cc1d486f902b60f1c17186e30d8a0bc4299866b105a02d443e86e71212036441b85bb0816031c06786ef07c20652043c083011a0a4434540838a7e1504079805187aa0462024c7230f321404353830b061a02b402482d10f36014404186850eca0ed404387890902103c0cc82ef088a05643d08222815b020c3b2879b092e1a9c3cc801d112e1e24240842f0f42088c083836c810f0c343538087015a17ac17382dd0156124440e8738815b030c17e4087817a0bf2024c7230a021e64185830d00920a842f982870bd21a9c31d879b096e014400e86850f1202cc240806705a602b40658887103a036416c80c902d101263cd830d0f320c2c353850100a2020c3428765075a00740a2878911da12041f3840b0f3e0f843b9830f015602b4173822302b205b404381a900920e3439c804f03420b7c06e430f903a12741c68738861b1e6c35380510dfa247434240cb819602b406c430b8f3608140a2430981660332183c66100361d8a178c46b09020bc437940b1869a02c41af40b784fe02da182c221124d0b8e17186f283a7059c0e941ff86120c341b340a583fe0292042c085014900d601a80a48307060c0524303907e02920d9c1b30f5d00560d98014805300a405242fd907a029217bc43b01490bd636780a485e31f4405242eb8d620292174c1b30dc906e60dc80a485cf1f4c052405d80ba02920d2c1a501490a7e0d984de835706ac052415382a602920e5c1cb0149018603080a48503135c0524273897e029210bc4d10149078e26780a482cf059c052416d82da02920ecc65d0ebe006c37b41cf8096229a044c23103ea05e40ec808882d305a4206406980d2073a0e3c0b5110e0d7c17b83af00c906ee13085dc832f014c323417d857208fa0b7c20109c90526258870281df03bc073814481df07c433180e781de191a00cc29f0031034610b80a480ef05bc052405380a606ec0a4864480a71984029823b12b5017e25e84cd0231014e33080ef00a6155405281bb0c8a08f431f83d9018222f402f88f911ee039a02fc4cf00be14fc181860700c2034408e81c700ee050a077c66100a6065c0fd801d0a860c0c322824b0ab6138407784cd09b2153c32e81e3112203da077c5430c8a092c07785430c8a014c18181fb0aa609cc31f823d02fa081432e427383f6154c060806105021f820bec5430c8a092c0be40f391160292020c0410149006629a8814802f234c23a84e706560cbc19383e907da0b242198857094603ca007c019001e005c13942e38036196216ec7b3014904961f5812482cb14cc1f9855c819f033c01c859d086a05dc2e38164856f0f942ac41b7836e06d427a42b387560d720eec35d069a0d2c16941d983ba0762129c13b04a5081e10387d8850309c408e404d84ea0132049c28306d1008e0f5809280430a04011802101bd0ac604f801d074101360ed847f12a2216c15e82b7009a115c38041e38aa614fc26e8366831f122449f417f871a0aca07bc1eb050612540bf40a58d82078c35782b10d661aac29e801d0a8614fc2a086c30d52174c12583d50d7e1ae423f86870c86013c2e7866705ba03040ac862906da136c0c7855304ea1af40ba80f701490b7e0fb818883c70ac435986c105be088429f85410012078c2e942df8d560ac435986c105ba150c35488b305bd07a608b810f03d10b7e29e86c285bb1ed433342b3822a04d4159838085b709d40f242b3826e0a6a14ec3c306cd05ce1a483e902e50a4600d835300a615e2146c1eb04920a420e0c0bd01860702028c50100a2198a129c13d00f9023634b808d0dd9072616c840e811b1d8c04686b303fa099c11d81ac821b05d414e810c804b11e425881610402064c222850f0f560084159802482ff0aa403a408d811a1d8a042c0850391023612981450aa614fc2a0808d07b619d40bf86d111661bb2129c76309b2131432841ff8372147a0d6c5430da105fe2a1876282b70a3411281188203235c00e876281270a243ce405181061d943ca83d9018205141028223003a153c2a1853f0a820db41bf830b02360474094814300a201bc04981530f5d020e00d86fc80e30a042e181cc806f15f40e2401d80e200dc0b5801c806f05c4038401d810600dc37c868b00e205bc3558647003a14fc2a0811902b61b9c244807102b2013c10c818f0dee05d4021817f020203c201bc0830d16020c29f8541023207040d686ed0df2150c362853f0a82163c08c807102b205bc35584770dc60bb432381ff07be1bdc44888d304a600da0ffc4770a661b8c30b806b0dce068402781f503fe063c0ba817705b609141298227047e031c370880685b71b8c30b855d0ab60f84276883910b21bba041c58f035a020c08586968107163c03881ad0a8605bc085861f0da101ee041807a85b3020c454409181060242001c08300050b4e04187a6852b020c14a404581060112167c0830bc906260418188833f020c0cf42cb81062262066c08301990b260418454858f020c1dc42c58106224a15dc0830f7d0ae6041872080cb020c03242a181060b62143c0830b0109860418584847f020c11f4069810601a2116c0830b19073604185ca838b020c2c14141845a0a4201bc4e7040206340c982a10a1614340bc804b096612ac42b8036803b06b42c785410a7e10e426985f1011a) (q (ReplayFast.packedGroup 6 0x622019c0050d4a1984079804f044600cc0ac824501270d540c74033800a01d43528661120e042c3c3804f012a00cc36f8035055e18dc111881b02b20d0414184db03421dc40fb809306da0a24115862c81270abc0028275052e0af41768165052900ce002853300ea1a943c38661009e0254157871f0216092c2e780330ab60304041822301260db40ac816d0ee209d414b84db031e07941f782ed01cd026e016810080eb026c002400b8036002a007c1d10386003c03a410983be04dc0bd4057896a0ed402b827905fd039e0ed87f10b9900c601886f680b7058424081cf10fa12c423d820100b6052403380290662178c2ed85710af9024637c84810a66045c0e786e30c2e23ac04886e7010a1bdc08781730dde060427082b702ae156a042c53311d61204258820111ce24841624055835e06ac3738109010a233c43e86e30c2e041c3e080e70a861b1402a88af048609c417680e500c20c4413a82bf10420e0405788e910a21bbc022811f073a040a072c8e7016a0394443890902f9039e3e0820f0466039c37781150701042610f88ae810b06ac3738085029205bc02d84b1039e00a4198823100ce23542ed40858356233c0d781070f82021405a882104ea09ac37783490a861b144738909038d0216108854300aa22bc29f813b027a018403e812d0212079c04241ff80e210fa09fc1ff067904de09b8214817702fc05d8602823709cc052411383d6097c28f81130a450066270801900e5044e089807281fb03f409f40f981fa03e2026c11b009904ee09d804c827b04f402642118422013202ec05d009902fe05f804c817702ec026406180c20132076c0ed009908562aa829a8427155427f40498ace0122102c241009107c612c804883bb096c02441d789f20122039c073009107462a3804883871514024410386f6040a08fc11f03b900f601e82c8802f14e400b41bb8a6615620cec485033901c61348070829311f40a4416f88fa05ba0dbc34b0565027604e86dc8067075c002402f806600ba013c293004d042e085800a835f002c37641ad838218a20d5c05f03b106a6286832b0e6d064e129804c830b08ac07d417f847201220bcc28901f505ae0f8804880570b84015400b8ec6002c0b4c53d0091059e12b804880171d8c00581ac82bf057c0ac82230156207444380e882bf06840c9804b01d1025e0ac818710610236027881d01ba02640c4402985de0bcc222400b800a08a434b86d10496098c368824b0fca1b4411e804d047615540058763049614cc04687050c4207643f681e311b2156c3ee88eb12a6241c13284e103e607dc11682610bc2057c20783230a3a00a4021849109da216c39440298ec607640f187050c421d6c299853f0a8200a417a80fb03520bb4181809710ae05641a8849910060d620afc3bb05da06ba09ac215009104c61c6810f02f6045409a83e1018e103406e83230599047611b80488203047402640e983760cca06ac16b0f99009e39a84830f09002e013800b0df1009e013800b003a1bea018c05f0df5009e24086f3001701240028481090a002c01380490f0e1e0c02f8543114a1b5a013c049000a1214013801d0f25009e0248101000a11dc01381b10516053c22c816b01020e8c1b640278912007439b400b804e1dc4024800508ee12040138769090a1224395800b0201009e024800508ee12142408489004e007402481310e5e1e0c02f838d03be05ec0f4817f02be0354074829d0062070a013c049000a12043c38049000a11dc235810102ce0454013416780920404002848908d61ccc16e8167118a1b2a0b3c54b005615341944101821604020b1c22b0ffd056e18386fa80f707d403d405f8a82017c29f815b040a154a073c211009a0ea439e80e682af094415d41318de6042c3ad4117885e12b422040e5816a0392060c0c10099041e2298225115d020e109804c80931bf404187390d4e198c024879504de136a079c0ab1039035e0ac80ad8f6a0132041c6fd01ae1e6c3318049028a23e404f404d8cd60134133866b015a1a0c2a182e8809b19ac041867b01e61a1405686810d0601340db82630496150c33440f38a7a1a0a056c6830cd601343eb80ad03c619fc2a188b70cd102b607980ad0fae0a9c335804d0a86154c3348205116e19fa079c0ad0cea1a0c33280c90cd603cc05580ad0cea18fc40e86710d06150c18087a10cd22044452867681e71a0434180ad0cea0134041867b044605640f2827506da032629f812a81070074341404d8cca0134335810702621a0a026c04d0cd6059c332863f022e055c0d586690d060b9c29e80ab0d0a207412580f30ce1013633280c90d06058c05686750a86020c10286810cd619a42b48685049603cc33888a50a6623ac2ae855b030619ec040866d0c12088c29f863f02b204ac0c7804d06d9058e33586830cca150c098c66905d208d412587d48193199433f80c9020f150c34140c98cd219ac10580c904c903ce34085330aba0f84056867502f619dc3ee809e8193092c3eb4081817a030c0d38080815b19ac00d863e800710b40b182d711d2019c10d817702ba0d2c41082f9108e000c043c4b7054217ca009c46f0a6a139c0988017056e05e40098509041a061425484af11221d0c15d4069865a063c0d081d100d1020e041808d0522191c043801d0106) (ReplayFast.packedGroup 6 0x17c0068009006e058410c81968033003400d850101ea017c2588019006e05841008093004a0634161803b00b5006601b802f00be0034004818b000a1bec37186170dce1bbc00c81af0a82042201bc009000a1a2a017c05f00360034004818b02c2140407a853309620fa40dd84eb0fba00bc45a4019801a080402f81610012006c28080f50962248400c808500ce0ce422282a1033a081c0a4827f0b5e13ac42b81a300b21482017c2070a560dd409284ee802b07bc109400d801a00240028030801b003400480050ded0036017802100360024002800d00be1b8c30b80150d16120405981cf0672200401b80450dce01e4028807503ea08bc12288570abd0116004805f100212040598617035e0abc09886ef0f72032c1da8071008900de2408339029a079425a81cd00e2063c40e81770c450036004835302161b8c017801b00be0084006868a805f006c0108009000a14cc02f86fb002a00dc0d780c10192088c34581b30902073c0148543040600bc36286e70c0623ac03c818f028e01ea014c5b1005100de00480050df6006c010801500be00dc345848100320124004809100bd00de00a86170dc6006c004853300be10b423780b70d16073c01b80498a861b1201bc0e111d6022413b8036805324ec0504021832e002200dc0a3001100661d884b504fa109a004c169001100362408161016a208413e83b3105a221c46681170391002635286fb001a247400686610df61e5c004805f090202cc00d871f0c6e1f7c36f823d0b9e036c4208267024223c412281c504c2025c2e185f5003201d401083b503350066240823d11e2036c11f880300ce110400c857a801b198437d800d03fa099c3ef87e2801b1bec0ad80c100be1e5c111848102b20b5402f801b0f2e1204060822302b2002402484a706821f7c36f804d0e6e00343cb84810036103c014805d0666176c2ec85c30b6a008202ec481081e00a4205871f0c6e082c3f284a9031a091412385f902ea089c0698770809b00243ef816d02b20304157804f0342063c18280dd03e607dc0ba82a3018e0dc43e28227011a03b40f8833500fa0ea402e836d108a054a024c0c1088a070c13a831d06d90066292852b01c6067a006c3a906da0a14006400981de0134067891d019e0134004816b026a02943c9400980be026c067808b009a05140688793013a1dc402481d7003200240534049809a033c0a280d100921e4a068c145014b1f7c42186de8093029404580cf009a0124006820501f208ac0a080d101f900360e880e6801307ac1248009055605e400640a583e2077403e825d01f605fc052400982fe0614004408b819e03a40d74009851a092409780fd02fe022c07d81d70232002410b8310813b047414182ab0386027207dc11b01a20462052c04903a2070c0ee80a481f308140bf81b9022609cc07c40a5814a03e610b8118809b0134077c1690d490136067805f009a024c00d81af010603bc0f580c106d103be18c80a782d21cda049c0ef0cc1013602f809b019e03a40d7808301820da4049836d044607ac09d813d04ea00b40ac81d300fa01340f280a703e204b411340e986a6006c077815a81cf070c07d40cf82d21bea04ec1d10231026e0b4879680bf017c3794099819e0652049c0c10132020c1b681eb013501be09980f880bf1e1c002816880af124414582f680a30c9402b4035890a1a92019c5530a8214fc0284005806600d4049805f0a86042c04e800500de1b2a04ec0c101920b94064855306d20ac41388100800b0014037c10b018203241318265047607cc1b6802d02020134094814300de025431481e3052e243c17540958a7e054a002c10b0182032400286d708fe098c132836d04ea027404a8688813b06d40ea4095800a14cc4a986c70dae042c06080c906da048c13a890f0a02088c132853f0a8205640fb855b023202743f882ed0b99017e04980350066025415a890701ce017c131826503ee065c027881d01ba03fc09383e90119017e02f88b30fca1b6a073c5cf0d9502562a18032812700d4019854304961b2c344809300a703cc0294093848a0014111815900a601d60278092806b00cc03a80348103018c48e86a080eb00140198053021614cc03a837107d222943dc826d0752001429985430406222434480ab0102030406c8887028e0c2203ac10b0a8614fc2a0811900120f54408836d0da622cc0604035813e042a019c03300ea1e1c01a810a807b088c1b5815905b500d633087370d4a00d404a81eb0132173c01e40998182020c1b440958e6e1a943308035049600f636f81eb055a08ac3fd402180421114221849b096d00d638f8637000a00d4126824f007a0fa4206831f012a057c10480e8812b093c12680050a66004c105832f119613bc1a782ce807b092c36f80050e6e1c7c31b8771007a004c2a68108807b1dc412780050e6e1c7c31b85330f2604c4216803d110e220410480990296033a01ec24f049a0014299822d007a175c2ab81ec806b001439b82650fca1e4c3ee8771071a04c404b803503ca02ac13a8573093900d61c6813105b60daa019c0050a661a9408582af0cc203cc0198035120e09940fb8223124e0a8c1b88711011900d615780050cc21a94027803301ba207404c810b01e61e1c04a824d049e00d4111881b02b20a8c0d083710412)))) (q (q (ReplayFast.packedGroup 5 0xf40638159054600a41c483c300ea04e410a401180be10b437d8001000e1b9c00a801900220ed4489843e8033000c006805f010e07fa00ac0010012125c27683f5089e1bbc40888ae8027003437d80090d16065c0038013103a013c05580dd05ce088c063815902da01d430185430f8a150403740138012000437381310dde1ee41d4844f09c222bc101815103810046000800700122004006808703320bec20740078012028c00181af000200340048533000e0324002854308a6185c362890f0a0203041b6822304061a2c0cb827502b21b9c013804f11d601a415e40078012001437d40038002002402f835302160044299802509021b8c00183b3016200bc0cb882d016a1ee4373840b01b2006c377400380220d4c009800902161bec30b86e30a66017c00080250902008443e85430d8a23ac016842d000609dc2bd80070072220400a823e800f00241a9810b0dc60044299805f0002004c01286fb0042150c36284810c2e00b4001887d085a09dc00383e9089e0064205402d80120044299805f00020d4c012810b0df61b8c01085430d8a23ac240802d00621b9c13d804f036e219c41382bd054a1c0419285c104a207343f8855a806300241a9810b005a1bbc00686fb0002004c01881d9022a07a405d860301a602a441c854101da0852016c00906a6042c37d80110dc6000401280210a66017c2a186c5090221f41a483e903f20b5c4448103019a09ec027882680370f841f680c70131006627682ca802700241a9810b0d1600241a9810b0dc6185c37d804900120044299805f000211e40108013124221f447388eb00360ae400c815d058e0d34057821d020a189c04780648037169411f804b041a01b200cc07f05710046004835300310006004801102161be400080090022042c2a186fa80030024008810b003600b400686fb04220004083819304aa153c006802d00be006c00480110216065c0188211090214cc4578061062209d414c82af006e088c0ac81e500a900de05d8221034a072a018c16d017e088a00dc0090022006a017c0b903c100b6008800902161a2c0048011021600c437d85430012065c0d7805f016a11e443e810b0c2e1b8c29986c501ca239c48480df01b205740c3864b1196071a00ac25109e1004600480050df600c4280805f0a7e004414181eb0dde1b9c24a846d03d60a0c154800901ee005407840118012001437d81fb06d202ac11080c3017a180c0cb8543013e002400286fb03f60d9c0188501006e0034373813f005e00b44038155034a025406388bb002100be0068367027e00b40e540258012006e085868a8033042c37c400d8032) (ReplayFast.packedGroup 4 0xc00a40118022005600c815a8023003c00880078032001c05181970c6e1c7c3528477123a07f4060822300662064132801f02b20054127818d039e069c0e281770581004600780310002006439b801d0d49003e00c86fa8013001c23984e70a6a06f44a180170a19001e00c815b00321bec00d800903a2008400787930d4a1e5c01a866100c6001c008400f8062003a00dc6fb00361e4c01086a5004a065c1058737110a018c06b402580621a9439b86fb003b014c111401b803a009c01586a5055a231436f401183a20304041836d0386006a007c1c300360464008800e804300b40108025006e00c40d684a5053d000602b8000805700ac000403982c6000201bc0d5000100ce4508000806301dc000402f80820002016c1b10001008e011800080531ff4000402783060002012c111000100860a78000803b010c000401b851e000200cc01d000100560b8800080271244000401185020002007c44d0001003614580008013000402180730056003a003c2010e6e06a4027870d09c204340c8400585fa0002001c00100ee02b2000c0090146000c3718000800700140044001800606bc000800d00121bec0038501121e00cc2a080ea800f00040048197000e017c37d868b1002120405986f700260044157881d009e01ac05580dd0446)) (q (ReplayFast.packedGroup 2 0x2c39b800d00121e4c02386df06da152c18e400b801e001c00587e304460564352816700e9002e01f800e801303040068013005204ac1b640078022001c0048081001d002600880a3032e003c005801900361a94012820b001a0024017802303d600e40df4007832e005c00780070015006e00c8792802f) (q (ReplayFast.packedGroup 1 0x600c80010e6e001407986a480030064001800f000e00043c9800b047a1f7c36f400b818a003a001c0030013006433040038006030400783530032) (ReplayFast.packedGroup 0 0x400c8796800300540048003001e000448e80190d49))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460368 : (runProg 6 (evenMask 217) (s2460368,get4 s2460368 0) p2460368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h44 h58 h62 h64 h90 h91 h92 h94 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460368 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1195,Z2427,Z3866⟩,⟨(R u7 Z338 7),Z1734,Z2662,(R Z3977 u124 124)⟩,⟨(R (R Z673 u16 16) u142 142),(R u101 Z1932 101),Z2859,Z4080⟩,⟨(R u91 Z961 91),(R (R Z2217 u105 105) u123 123),Z3324,Z4153⟩⟩,⟨⟨(R u1 Z39 1),(R u92 (R u90 Z1328 90) 92),Z2481,Z3921⟩,⟨(R Z410 u137 137),Z1787,(R u37 Z2716 37),(R Z3995 u84 84)⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z2000 71) 101),Z2910,(R Z4100 u62 62)⟩,⟨(R Z1047 u5 5),(R (R Z2299 u61 61) u173 173),Z3446,(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1514,(R (R Z2563 u58 58) u178 178),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u90 Z485 90),Z1849,Z2784,(R Z4015 u62 62)⟩,⟨(R (R Z807 u76 76) u96 96),Z2056,(R u125 (R u121 Z3137 121) 125),Z4118⟩,⟨Z1108,Z2359,Z3633,Z1108⟩⟩,⟨⟨Z293,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),(R (R Z3958 u62 62) u76 76)⟩,⟨Z599,(R u101 Z1892 101),Z2806,Z4064⟩,⟨Z877,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u125 Z3241 125),(R Z4137 u124 124)⟩,⟨(R u71 Z1158 71),Z2382,Z3742,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1199,Z2437,Z3897⟩,⟨(R (R Z360 u16 16) u136 136),Z1751,Z2667,(R Z3983 u84 84)⟩,⟨Z680,(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z4087⟩,⟨Z989,(R (R Z2222 u105 105) u123 123),Z3372,Z4157⟩⟩,⟨⟨(R u65 Z66 65),Z1447,Z2485,Z3928⟩,⟨(R (R Z436 u89 89) u105 105),Z1813,Z2754,Z4001⟩,⟨(R u71 Z733 71),Z2026,(R u57 Z2922 57),Z4105⟩,⟨Z1053,Z2329,Z3503,Z1053⟩⟩,⟨⟨Z155,Z1556,(R (R Z2589 u113 113) u122 122),(R Z3946 u76 76)⟩,⟨Z494,Z1867,Z2791,Z4052⟩,⟨(R u1 Z814 1),(R u57 Z2067 57),(R u125 (R u121 Z3144 121) 125),Z4124⟩,⟨(R Z1126 u94 94),Z2366,Z3651,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2646 u113 113) u123 123),Z3964⟩,⟨(R Z621 u5 5),(R u101 Z1899 101),Z2813,(R Z4068 u96 96)⟩,⟨Z897,(R (R Z2166 u105 105) u122 122),Z3292,Z4141⟩,⟨(R u71 Z1167 71),Z2388,Z3754,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1205,Z2464,Z3902⟩,⟨(R u71 Z367 71),Z1756,Z2685,(R Z3987 u84 84)⟩,⟨Z689,Z1957,Z2890,Z4092⟩,⟨(R (R Z995 u28 28) u148 148),Z2260,Z3385,(R Z4162 u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z1459,(R u57 Z2497 57),Z3932⟩,⟨Z447,Z1825,Z2766,Z4007⟩,⟨(R u71 Z742 71),Z2033,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4109⟩,⟨(R Z1075 u69 69),Z2340,Z3545,(R Z1075 u69 69)⟩⟩,⟨⟨Z164,Z1568,Z2594,(R Z3950 u76 76)⟩,⟨(R u91 Z531 91),(R u37 Z1875 37),Z2795,Z4056⟩,⟨(R Z833 u145 145),Z2086,(R u125 Z3187 125),(R Z4128 u62 62)⟩,⟨(R u7 Z1135 7),Z2370,Z3666,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 (R u65 Z1692 65) 101),Z2651,Z3968⟩,⟨Z631,(R u37 Z1907 37),Z2824,(R Z4072 u96 96)⟩,⟨(R u90 Z910 90),Z2170,(R (R Z3312 u96 96) u124 124),(R Z4145 u62 62)⟩,⟨Z1177,Z2398,Z3811,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1233 u84 84) u96 96),Z2471,(R Z3910 u96 96)⟩,⟨(R u1 Z389 1),Z1762,(R u37 Z2703 37),(R Z3991 u84 84)⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1974 7) 37),Z2906,Z4096⟩,⟨Z1028,(R (R Z2275 u76 76) u124 124),Z3424,(R Z4166 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1494 u89 89) u94 94),Z2541,(R Z3936 u62 62)⟩,⟨Z458,(R (R Z1842 u44 44) u164 164),(R Z2778 u62 62),Z4011⟩,⟨(R u71 Z751 71),Z2049,(R u57 Z3010 57),Z4113⟩,⟨(R Z1097 u150 150),(R Z2353 u62 62),Z3602,(R Z1097 u150 150)⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1597 91),(R Z2615 u179 179),(R Z3954 u76 76)⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z2799,Z4060⟩,⟨Z864,Z2126,(R (R (R Z3232 u61 61) u64 64) u191 191),Z4133⟩,⟨(R u7 Z1146 7),Z2374,Z3690,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1724,Z2658,Z3973⟩,⟨(R Z649 u69 69),(R u37 Z1911 37),Z2834,(R (R Z4076 u96 96) u124 124)⟩,⟨Z924,(R (R Z2194 u44 44) u171 171),Z3318,Z4149⟩,⟨Z1189,Z2411,Z3823,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1196,Z2430,Z3868⟩,⟨(R u7 Z340 7),Z1735,Z2663,(R Z3978 u62 62)⟩,⟨(R (R Z675 u16 16) u142 142),(R u101 Z1933 101),Z2863,Z4084⟩,⟨(R Z966 u84 84),(R Z2218 u105 105),Z3327,Z4154⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2482,Z3922⟩,⟨(R u65 Z415 65),Z1788,(R u37 Z2719 37),(R (R Z3996 u84 84) u124 124)⟩,⟨(R u7 Z719 7),Z2011,Z2911,Z4101⟩,⟨(R Z1049 u5 5),(R u125 (R u101 Z2310 101) 125),Z3488,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1525 u26 26) u62 62),(R (R Z2565 u58 58) u178 178),(R Z3941 u76 76)⟩,⟨(R u90 Z486 90),Z1852,Z2786,Z4016⟩,⟨(R (R Z809 u76 76) u96 96),Z2057,(R u125 (R u121 Z3138 121) 125),Z4119⟩,⟨Z1121,Z2361,Z3635,Z1121⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),(R Z3959 u76 76)⟩,⟨Z605,(R u101 Z1895 101),Z2808,(R Z4065 u96 96)⟩,⟨Z880,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u125 Z3251 125),(R Z4138 u62 62)⟩,⟨(R u71 Z1161 71),Z2383,Z3746,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1200,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3898⟩,⟨(R u71 Z362 71),Z1752,Z2674,(R (R Z3984 u84 84) u96 96)⟩,⟨Z682,(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184),Z4089⟩,⟨(R (R Z991 u28 28) u148 148),Z2250,Z3373,(R Z4159 u124 124)⟩⟩,⟨⟨(R u65 Z67 65),Z1448,Z2487,Z3929⟩,⟨Z440,Z1814,Z2757,(R Z4002 u96 96)⟩,⟨(R u71 Z736 71),Z2028,(R u57 Z2926 57),Z4106⟩,⟨Z1054,Z2330,Z3519,Z1054⟩⟩,⟨⟨Z158,Z1557,(R (R Z2591 u113 113) u122 122),(R Z3947 u76 76)⟩,⟨Z497,Z1868,Z2792,Z4053⟩,⟨(R u1 Z819 1),(R u57 Z2070 57),(R u125 (R u121 Z3149 121) 125),Z4125⟩,⟨(R Z1127 u94 94),Z2367,Z3661,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u1 Z1672 1) 37),Z2647,(R Z3965 u96 96)⟩,⟨(R Z625 u5 5),(R u101 (R Z1904 u69 69) 101),Z2815,(R Z4069 u96 96)⟩,⟨(R u90 Z899 90),(R (R Z2167 u105 105) u122 122),Z3293,Z4142⟩,⟨(R u71 Z1169 71),Z2389,Z3756,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1206,Z2466,Z3907⟩,⟨(R u71 Z368 71),Z1758,(R (R Z2697 u84 84) u124 124),(R Z3988 u84 84)⟩,⟨Z696,(R u37 (R u7 Z1962 7) 37),Z2892,Z4093⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2272 u76 76) u124 124),Z3386,(R Z4163 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1470 u61 61) u157 157),(R u57 Z2499 57),(R Z3933 u124 124)⟩,⟨Z451,Z1831,Z2769,Z4008⟩,⟨(R u71 Z745 71),Z2034,(R u57 Z3000 57),Z4110⟩,⟨Z1076,Z2342,Z3550,Z1076⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1569,Z2606,(R Z3951 u76 76)⟩,⟨(R u91 Z535 91),(R u37 Z1876 37),Z2796,Z4057⟩,⟨(R u65 Z843 65),Z2117,(R (R Z3210 u94 94) u122 122),(R Z4129 u62 62)⟩,⟨(R u7 Z1137 7),Z2371,Z3668,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u65 Z1698 65) 101),Z2652,Z3970⟩,⟨Z632,(R u37 Z1908 37),Z2829,(R Z4073 u96 96)⟩,⟨(R Z913 u84 84),Z2188,(R (R Z3313 u96 96) u124 124),Z4146⟩,⟨Z1182,Z2401,Z3816,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1253 57),Z2473,Z3914⟩,⟨(R u1 Z398 1),Z1763,(R u37 Z2706 37),(R Z3992 u84 84)⟩,⟨(R Z703 u94 94),(R u101 (R u71 Z1988 71) 101),Z2907,(R Z4097 u124 124)⟩,⟨Z1030,Z2276,Z3425,(R Z4167 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1502,Z2551,Z3937⟩,⟨(R u90 Z472 90),(R (R Z1843 u44 44) u164 164),Z2780,Z4012⟩,⟨Z788,Z2051,(R u57 Z3011 57),Z4114⟩,⟨(R Z1098 u150 150),(R Z2354 u62 62),Z3610,(R Z1098 u150 150)⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1598 91),(R Z2616 u179 179),(R Z3955 u76 76)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1889 101),Z2800,Z4061⟩,⟨Z865,Z2135,(R (R (R Z3233 u61 61) u64 64) u191 191),Z4134⟩,⟨(R u7 Z1148 7),Z2375,Z3691,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z332 71),Z1726,Z2659,Z3974⟩,⟨(R Z651 u69 69),(R u37 Z1913 37),Z2837,(R (R Z4077 u62 62) u96 96)⟩,⟨(R Z942 u27 27),(R (R Z2195 u44 44) u171 171),Z3319,(R Z4150 u124 124)⟩,⟨Z1191,Z2414,Z3824,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1197,Z2432,(R Z3895 u76 76)⟩,⟨(R u7 Z341 7),Z1749,Z2665,Z3979⟩,⟨(R (R Z678 u16 16) u142 142),(R u101 Z1934 101),Z2866,Z4085⟩,⟨Z976,(R (R Z2219 u105 105) u123 123),Z3328,(R Z4155 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),(R u92 (R u91 Z1373 91) 92),Z2483,Z3925⟩,⟨(R u65 Z418 65),Z1791,(R u125 (R u101 Z2734 101) 125),(R (R Z3997 u62 62) u84 84)⟩,⟨(R u7 Z722 7),Z2022,(R u57 Z2920 57),Z4102⟩,⟨Z1050,(R u101 Z2317 101),Z3500,Z1050⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1553,(R (R Z2567 u58 58) u178 178),(R Z3944 u76 76)⟩,⟨(R Z488 u76 76),Z1865,Z2788,(R Z4050 u96 96)⟩,⟨(R (R Z810 u76 76) u96 96),Z2059,(R u125 (R u121 Z3142 121) 125),Z4121⟩,⟨(R Z1123 u94 94),Z2362,Z3645,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2643 u113 113),(R Z3960 u84 84)⟩,⟨Z609,(R u101 Z1896 101),Z2810,(R Z4066 u96 96)⟩,⟨(R Z889 u26 26),Z2158,(R u125 Z3253 125),Z4139⟩,⟨(R u71 Z1163 71),Z2385,Z3752,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3899 u84 84)⟩,⟨(R u71 Z363 71),Z1753,Z2676,(R Z3985 u84 84)⟩,⟨Z685,(R u101 Z1939 101),(R (R Z2884 u64 64) u184 184),Z4090⟩,⟨(R (R Z992 u28 28) u148 148),Z2251,Z3382,(R Z4160 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),Z1449,(R u57 Z2490 57),Z3930⟩,⟨Z441,Z1817,Z2760,Z4004⟩,⟨(R u71 Z739 71),Z2029,(R u57 Z2927 57),Z4107⟩,⟨Z1056,Z2333,Z3521,Z1056⟩⟩,⟨⟨Z159,Z1562,(R (R Z2592 u113 113) u122 122),(R Z3948 u76 76)⟩,⟨Z500,Z1869,Z2793,Z4054⟩,⟨(R u1 Z823 1),(R u57 Z2074 57),(R u125 (R u121 Z3150 121) 125),(R Z4126 u124 124)⟩,⟨(R Z1128 u94 94),Z2368,Z3663,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1677 1) 37),Z2648,Z3966⟩,⟨Z626,Z1905,Z2817,(R Z4070 u96 96)⟩,⟨(R u90 Z907 90),(R (R Z2168 u105 105) u122 122),Z3298,Z4143⟩,⟨(R u71 Z1171 71),Z2392,Z3757,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2468,Z3908⟩,⟨(R u71 Z369 71),Z1760,(R (R Z2699 u84 84) u124 124),(R Z3989 u84 84)⟩,⟨(R Z699 u94 94),(R u37 (R u7 Z1971 7) 37),Z2902,Z4094⟩,⟨Z1023,(R (R Z2273 u76 76) u124 124),Z3388,Z4164⟩⟩,⟨⟨Z87,(R (R Z1472 u61 61) u157 157),(R u57 Z2503 57),(R Z3934 u124 124)⟩,⟨Z453,Z1837,Z2772,Z4009⟩,⟨(R u71 Z746 71),Z2035,(R u57 Z3001 57),(R Z4111 u124 124)⟩,⟨Z1087,Z2344,Z3557,Z1087⟩⟩,⟨⟨Z247,(R Z1579 u27 27),Z2607,(R Z3952 u76 76)⟩,⟨(R u91 Z538 91),(R u37 Z1883 37),Z2797,Z4058⟩,⟨(R u65 Z849 65),Z2122,Z3211,Z4130⟩,⟨(R u7 Z1139 7),Z2372,Z3670,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1712,Z2654,Z3971⟩,⟨Z635,(R u37 Z1909 37),Z2832,(R Z4074 u96 96)⟩,⟨Z917,(R (R Z2191 u44 44) u171 171),(R (R Z3315 u96 96) u124 124),Z4147⟩,⟨Z1183,Z2404,Z3817,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1254 57),Z2477,Z3916⟩,⟨(R u1 Z401 1),Z1765,(R u37 Z2710 37),(R Z3993 u84 84)⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1997 71) 101),Z2908,(R Z4098 u124 124)⟩,⟨Z1041,(R u37 Z2278 37),Z3427,Z1041⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1503,Z2560,Z3938⟩,⟨(R u90 Z476 90),(R (R Z1844 u44 44) u164 164),Z2781,Z4013⟩,⟨Z799,Z2053,(R u125 (R u121 Z3132 121) 125),Z4115⟩,⟨(R Z1099 u150 150),Z2356,Z3613,(R Z1099 u150 150)⟩⟩,⟨⟨Z287,(R Z1603 u96 96),(R Z2618 u179 179),(R Z3956 u76 76)⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R u101 Z1890 101),Z2802,(R Z4062 u124 124)⟩,⟨Z868,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u61 61) u64 64) u191 191),Z4135⟩,⟨(R u7 Z1149 7),Z2378,Z3696,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1729,Z2660,Z3975⟩,⟨Z652,(R u37 Z1915 37),Z2841,(R Z4078 u96 96)⟩,⟨(R Z943 u27 27),Z2203,Z3321,(R Z4151 u62 62)⟩,⟨Z1193,Z2418,Z3825,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1198,Z2435,(R Z3896 u76 76)⟩,⟨(R u7 Z344 7),Z1750,Z2666,(R Z3980 u84 84)⟩,⟨Z679,(R u101 Z1936 101),Z2869,Z4086⟩,⟨Z982,(R (R Z2220 u105 105) u123 123),Z3351,(R Z4156 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2484,Z3926⟩,⟨(R u65 Z424 65),Z1799,Z2753,(R Z3998 u84 84)⟩,⟨(R u7 Z723 7),Z2025,(R u57 Z2921 57),Z4103⟩,⟨Z1051,(R u125 (R u101 Z2322 101) 125),Z3501,Z1051⟩⟩,⟨⟨Z141,Z1555,(R (R Z2588 u113 113) u122 122),(R (R Z3945 u76 76) u96 96)⟩,⟨Z493,Z1866,Z2790,Z4051⟩,⟨Z811,Z2060,(R u125 (R u121 Z3143 121) 125),Z4123⟩,⟨(R Z1124 u94 94),Z2365,Z3647,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3961⟩,⟨Z618,(R u101 Z1898 101),Z2811,(R Z4067 u96 96)⟩,⟨(R u90 Z895 90),(R (R Z2164 u105 105) u122 122),(R Z3262 u123 123),Z4140⟩,⟨(R u71 Z1165 71),Z2386,Z3753,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1202,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3900 u84 84)⟩,⟨(R u71 Z365 71),Z1755,Z2679,(R Z3986 u84 84)⟩,⟨Z687,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z4091⟩,⟨(R (R Z994 u28 28) u148 148),Z2254,Z3384,Z4161⟩⟩,⟨⟨(R u65 Z69 65),Z1452,(R u57 Z2493 57),Z3931⟩,⟨Z444,Z1818,Z2765,Z4005⟩,⟨(R u71 Z740 71),Z2031,(R u57 Z2928 57),Z4108⟩,⟨Z1058,Z2336,Z3524,Z1058⟩⟩,⟨⟨Z161,Z1563,(R Z2593 u122 122),(R Z3949 u76 76)⟩,⟨(R Z519 u27 27),(R u37 Z1874 37),Z2794,Z4055⟩,⟨(R u1 Z825 1),(R u57 Z2076 57),(R u125 Z3186 125),(R Z4127 u124 124)⟩,⟨Z1129,Z2369,Z3665,Z1129⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1678 1) 37),Z2649,Z3967⟩,⟨Z628,(R u37 Z1906 37),Z2821,(R Z4071 u96 96)⟩,⟨(R u90 Z908 90),(R Z2169 u122 122),Z3304,(R Z4144 u124 124)⟩,⟨(R u71 Z1174 71),Z2394,Z3810,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1224,Z2469,(R Z3909 u96 96)⟩,⟨Z387,Z1761,Z2700,(R Z3990 u84 84)⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1973 7) 37),Z2903,Z4095⟩,⟨Z1025,(R (R Z2274 u76 76) u124 124),Z3390,(R (R Z4165 u62 62) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1473 u61 61) u157 157),(R u57 Z2506 57),(R Z3935 u62 62)⟩,⟨Z455,(R (R Z1839 u44 44) u164 164),(R Z2777 u62 62),Z4010⟩,⟨(R u71 Z749 71),Z2048,(R u57 Z3002 57),(R Z4112 u62 62)⟩,⟨Z1091,Z2347,Z3599,Z1091⟩⟩,⟨⟨Z267,(R u91 Z1592 91),Z2613,(R Z3953 u76 76)⟩,⟨(R Z541 u76 76),(R u37 Z1885 37),Z2798,Z4059⟩,⟨(R (R Z859 u89 89) u113 113),Z2124,Z3231,Z4131⟩,⟨(R u7 Z1145 7),Z2373,Z3689,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1723,Z2656,Z3972⟩,⟨Z641,(R u37 Z1910 37),Z2833,(R Z4075 u96 96)⟩,⟨Z921,(R (R Z2193 u44 44) u171 171),(R (R Z3316 u96 96) u124 124),Z4148⟩,⟨Z1187,Z2408,Z3820,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1256 u26 26) u27 27),Z2480,Z3920⟩,⟨(R u1 Z402 1),Z1773,(R u37 Z2712 37),(R Z3994 u84 84)⟩,⟨Z705,(R u101 (R u71 Z1999 71) 101),Z2909,(R Z4099 u62 62)⟩,⟨(R Z1046 u5 5),(R u37 Z2294 37),Z3443,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1508,(R (R Z2562 u58 58) u178 178),(R Z3939 u76 76)⟩,⟨(R u90 Z483 90),Z1847,Z2783,(R Z4014 u124 124)⟩,⟨(R (R Z805 u76 76) u96 96),Z2054,(R u125 (R u121 Z3136 121) 125),Z4117⟩,⟨(R Z1102 u150 150),Z2358,Z3632,(R Z1102 u150 150)⟩⟩,⟨⟨Z290,Z1608,(R Z2619 u179 179),(R (R Z3957 u76 76) u124 124)⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u101 Z1891 101),Z2803,(R Z4063 u62 62)⟩,⟨Z876,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3235 u61 61) u64 64) u191 191),Z4136⟩,⟨(R Z1151 u151 151),Z2381,Z3706,(R Z1151 u151 151)⟩⟩,⟨⟨Z334,Z1732,Z2661,Z3976⟩,⟨Z671,(R Z1931 u166 166),Z2856,Z4079⟩,⟨(R u91 Z958 91),Z2214,Z3322,Z4152⟩,⟨Z1194,Z2420,Z3854,Z1194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460368 ok2460368)
