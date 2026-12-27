import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2401443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640244) (lf 57349) (lf 57349)) (lf 16040583343) (lf 53332555767837) (lf 3187075)) (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (lf 1531963) (lf 57731139264581) (lf 3391789)) (node (lf 10404369013426501148690) (lf 1630279) (lf 8389500973) (lf 3539303)) (node (lf 30239321546787) (lf 14430150867) (lf 8121147495) (lf 13087473688))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 3959857203) (lf 123709890863261) (lf 3383707)) (node (node (lf 10470228114) (lf 138553766936676) (lf 10470228114) (lf 10470228114)) (lf 2072733) (lf 108203214782563847118569510) (lf 3277119)) (node (lf 4228112407) (lf 127557309071496) (lf 7449960551) (lf 3539321)) (node (lf 127005875364007) (lf 1761367) (lf 136905574121656) (lf 13087506460))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 20669964338) (lf 140202699612375) (lf 3490067)) (node (lf 87421443301523) (lf 17114325151) (lf 7047258153) (lf 3342667)) (node (lf 18144022470681) (lf 7315628109) (lf 860209) (lf 425991)) (node (lf 101716168335497) (lf 53332287348821) (lf 17114816699) (lf 13892911144))) (node (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 855785096552530086) (lf 1013431976714698912) (lf 3178785)) (node (lf 1261056275853262856) (lf 811075) (lf 16040960235) (lf 3178845)) (node (lf 15100813457) (lf 1695943) (lf 2007251) (lf 15301927012)) (node (lf 1351106279510458380) (lf 14967087323) (lf 140204511707358) (lf 117659287601196)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683700) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703017) (lf 51132995575837) (lf 3252619)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 11585104751532957909018) (lf 1603338648727339076) (lf 3375413)) (node (lf 1286173) (lf 8486466157489704943750) (lf 59930162339885) (lf 3408241)) (node (lf 56628540153895) (lf 14430134419) (lf 8523800663) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 3691405331) (lf 8265136760400524181660) (lf 3293449)) (node (node (lf 17044108140563) (lf 139653412798566) (lf 17044108140563) (lf 17044108140563)) (lf 34638576148511) (lf 1071984270166999206) (lf 3195205)) (node (lf 10805829787) (lf 1794253) (lf 140203773485287) (lf 3416479)) (node (lf 1384489) (lf 52232641470487) (lf 8389615723) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 15302418532) (lf 24740957921293) (lf 24740957921293)) (lf 30239992635415) (lf 9371954918371161129118) (lf 3277079)) (node (lf 118208171548823) (lf 140200551833775) (lf 15638257893) (lf 3195219)) (node (lf 10625756950164884652048) (lf 14832771277) (lf 974947) (lf 12482723847)) (node (lf 128105521160329) (lf 53332287348761) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 1433735) (lf 15435874383) (lf 1433735) (lf 1433735)) (lf 855784546461073558) (lf 6913040483) (lf 3211559)) (node (lf 10268893321) (lf 1859779) (lf 16846282987) (lf 3408225)) (node (lf 1466531) (lf 12396644407632502292496) (lf 2056371) (lf 16644104312)) (node (lf 1941677) (lf 16846151899) (lf 1148555359906676926) (lf 136350985551916)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 11879702697) (lf 123709890978005) (lf 3326211)) (node (node (lf 1466515) (lf 139652339056726) (lf 1466515) (lf 1466515)) (lf 9224227823600260169882) (lf 16443547845) (lf 3506485)) (node (lf 1279072873855819788) (lf 15638077639) (lf 139104127639725) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 51133264076869) (lf 7986667575) (lf 136349643374616))) (node (node (node (lf 13745036271621) (lf 126456320278586) (lf 13745036271621) (lf 13745036271621)) (lf 12282388643) (lf 105784551419033653416149022) (lf 3326221)) (node (lf 47830836387863) (lf 69823216672799) (lf 1908841) (lf 3227975)) (node (lf 10671579287) (lf 1925315) (lf 1076488969238724782) (lf 3359103)) (node (lf 1333122667527872550) (lf 103367511432038939215052822) (lf 8255266875) (lf 138548935098396))) (node (node (node (lf 9887797112474236461060) (lf 16644595832) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11437512784544503578662) (lf 6510321697) (lf 3522841)) (node (lf 118209782210711) (lf 1564833) (lf 15638257833) (lf 3490133)) (node (lf 15100813471) (lf 13758931085) (lf 1007699) (lf 1695879)) (node (lf 32438747504683) (lf 66526426865689) (lf 16980484317) (lf 139649252048936))) (node (node (node (lf 927837191354318982) (lf 16912449615) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107875993) (lf 6913024035) (lf 3375401)) (node (lf 1269787) (lf 55531042021381) (lf 7315742821) (lf 3391845)) (node (lf 15369314467) (lf 15101206673) (lf 1126034062429536434) (lf 17046757502)) (node (lf 3154468903) (lf 9224371956933029675162) (lf 1040505) (lf 12482723892)))) (node (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 11879653521) (lf 123709890928845) (lf 3482023)) (node (node (lf 10537345171) (lf 138553498501216) (lf 10537345171) (lf 10537345171)) (lf 16980074669) (lf 61029808365607) (lf 3473719)) (node (lf 2214846487) (lf 114362498449544) (lf 139104127393965) (lf 3408249)) (node (lf 100617059377319) (lf 1531274456747122756) (lf 136905641238713) (lf 94568469331996))) (node (node (node (lf 9739988966106397196292) (lf 1597519) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 837769598262853778) (lf 140202833862875) (lf 3260687)) (node (lf 47832447049751) (lf 12819292335) (lf 8121032807) (lf 3195211)) (node (lf 14966579351) (lf 5436448837) (lf 909361) (lf 10470088732)) (node (lf 11879653543) (lf 122060220809366) (lf 16980599003) (lf 100066832859176))) (node (node (node (lf 253969) (lf 14227767375) (lf 253969) (lf 253969)) (lf 101717107859607) (lf 123710025113761) (lf 3440925)) (node (lf 1253401) (lf 104465954111648) (lf 16712016041) (lf 3490135)) (node (lf 15100813469) (lf 647239) (lf 679987) (lf 14362402902)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 115457101795695841518534718) (lf 13087637548))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 16711622825) (lf 15772475619) (lf 3195179)) (node (lf 50029859659795) (lf 15369609413) (lf 68726792478765) (lf 3359079)) (node (lf 15302197410) (lf 6107603027) (lf 16980549861) (lf 10200973336)) (node (lf 12819226795) (lf 68725718605909) (lf 8389599329) (lf 1695796))))) (node (node (node (node (node (lf 155653) (lf 15435874356) (lf 155653) (lf 155653)) (lf 1450033) (lf 53332555702301) (lf 3195139)) (node (node (lf 14026940553) (lf 138552693194836) (lf 14026940553) (lf 14026940553)) (lf 34638576050203) (lf 13134568226422340206660) (lf 3440941)) (node (lf 837756402579759250) (lf 12027664488512300269574) (lf 7315497005) (lf 3441003)) (node (lf 56627600613411) (lf 14698586323) (lf 8121147479) (lf 10201194520))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 3557187619) (lf 139103322218653) (lf 3178761)) (node (node (lf 14228357266) (lf 139653278580836) (lf 14228357266) (lf 14228357266)) (lf 138550948757660) (lf 131407277777095) (lf 3350935)) (node (lf 6375596055) (lf 876635) (lf 8523735143) (lf 3187075)) (node (lf 6715398561535624495238) (lf 48934106587159) (lf 16712007864) (lf 13892812828))) (node (node (node (lf 11342651529) (lf 15033172035) (lf 11342651529) (lf 11342651529)) (lf 20669964338) (lf 140202699612319) (lf 3162391)) (node (lf 100615582834835) (lf 105015911309487) (lf 66527500738601) (lf 3539277)) (node (lf 18143888220177) (lf 6241755149) (lf 663601) (lf 1105972)) (node (lf 11879653513) (lf 66526426882133) (lf 16846250171) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 855785096552530070) (lf 123709957996704) (lf 3277089)) (node (lf 10330573015638421454856) (lf 1614019) (lf 15906726115) (lf 3211615)) (node (lf 2886000675) (lf 1827023) (lf 2007219) (lf 15435874311)) (node (lf 1351139265060642858) (lf 14832853203) (lf 140204511707326) (lf 123156845821996)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 3288702993) (lf 68725718556701) (lf 3285391)) (node (node (lf 10109185075051814371347) (lf 126458199326806) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11585104749883086422042) (lf 1603340847750594628) (lf 3391797)) (node (lf 51129505521677) (lf 14027382981) (lf 68726792233005) (lf 3441009)) (node (lf 30239724199971) (lf 14698569875) (lf 8523800631) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 9298154428528259072156) (lf 3178765)) (node (node (lf 30238247673875) (lf 138555109113976) (lf 30238247673875) (lf 30238247673875)) (lf 69823216705591) (lf 1044962122311188646) (lf 3227973)) (node (lf 10805829783) (lf 1925325) (lf 131407411994799) (lf 3441021)) (node (lf 57727649128487) (lf 103367511432038939215151174) (lf 8389615707) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 15435874371) (lf 24740957888517) (lf 24740957888517)) (lf 34638307581975) (lf 9371950412022486253726) (lf 3375385)) (node (lf 118209782161559) (lf 140200551833759) (lf 128108608659625) (lf 3375445)) (node (lf 10625756950164884619280) (lf 15906513101) (lf 974931) (lf 12483354682)) (node (lf 8560118009301034123400) (lf 66526426882073) (lf 16980599021) (lf 126455112319016))) (node (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 12416639145) (lf 7181475939) (lf 3227943)) (node (lf 10805780617) (lf 1613893) (lf 16040943787) (lf 3490145)) (node (lf 11476983971) (lf 15101206733) (lf 1859795) (lf 16912449543)) (node (lf 3288719399) (lf 14967070875) (lf 8523849849) (lf 138550008840236)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 11879686313) (lf 139103322218715) (lf 3350935)) (node (node (lf 1728659) (lf 125359358771296) (lf 1728659) (lf 1728659)) (lf 1532077) (lf 9003074085041039229124) (lf 3522869)) (node (lf 10805813403) (lf 15637995657) (lf 139104127590605) (lf 3391859)) (node (lf 88859811120685952352403462) (lf 1531274456747122770) (lf 2039929) (lf 138548666662936))) (node (node (node (lf 22541129293829) (lf 136351925076026) (lf 22541129293829) (lf 22541129293829)) (lf 12282388627) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 47832447000599) (lf 11732696719070832476190) (lf 7047274597) (lf 3260743)) (node (lf 12819095707) (lf 1925339) (lf 1144045712696787118) (lf 3383707)) (node (lf 1333122667058085896) (lf 103367511432038389123694614) (lf 8255135803) (lf 139648446742556))) (node (node (node (lf 112710479126669) (lf 16912449603) (lf 112710479126669) (lf 112710479126669)) (lf 11437512784544503578646) (lf 6510288929) (lf 3195163)) (node (lf 6715326495144419672198) (lf 12819308705) (lf 16712016101) (lf 3539285)) (node (lf 10805813401) (lf 15906611405) (lf 1007667) (lf 14227767303)) (node (lf 32438613270563) (lf 66526963769369) (lf 1139548161054703836) (lf 11543150636))) (node (node (node (lf 1187857) (lf 16913129596) (lf 1187857) (lf 1187857)) (lf 136901614297257) (lf 15504023779) (lf 3408169)) (node (lf 32437673631771) (lf 11953868503918561476612) (lf 7315742765) (lf 3424613)) (node (lf 15369347235) (lf 1008921229322190992) (lf 16980582645) (lf 85772107743256)) (node (lf 11879702695) (lf 1810525) (lf 8523817057) (lf 548916)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 797232803100295312) (lf 139103322218709) (lf 3490053)) (node (node (lf 14295441555) (lf 139653010145376) (lf 14295441555) (lf 14295441555)) (lf 16980074653) (lf 108203214782563847118798918) (lf 3522871)) (node (lf 4228128799) (lf 1044949476048404616) (lf 1067481769849749676) (lf 3424633)) (node (lf 127005338443943) (lf 14832804051) (lf 16712106216) (lf 10469408796))) (node (node (node (lf 9740061023700435124228) (lf 1695939) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 20669964338) (lf 140202833862871) (lf 3293455)) (node (lf 84022336846697872777953286) (lf 12819292319) (lf 7047274537) (lf 3244363)) (node (lf 14966841503) (lf 7315529805) (lf 893033) (lf 11275395112)) (node (lf 11342766217) (lf 118211594469526) (lf 16980598971) (lf 102265856147496))) (node (node (node (lf 385041) (lf 14228774996) (lf 385041) (lf 385041)) (lf 105015642841255) (lf 123709890896033) (lf 3473693)) (node (lf 48929945346057) (lf 565315) (lf 1117020816129425576) (lf 3539287)) (node (lf 10805780625) (lf 778319) (lf 13651140118577370775602) (lf 15033171975)) (node (lf 837765199746654370) (lf 6241869851) (lf 140204578824415) (lf 11543371820))) (node (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 16711622809) (lf 15504007331) (lf 3244331)) (node (lf 50031738707987) (lf 15369674949) (lf 8389501029) (lf 3408231)) (node (lf 15302230178) (lf 5704933395) (lf 16980549845) (lf 100065759117336)) (node (lf 16040452267) (lf 51133398294557) (lf 1024097) (lf 14227767348))))) (node (node (node (node (node (lf 286725) (lf 16643981364) (lf 286725) (lf 286725)) (lf 3288719401) (lf 68725987057693) (lf 3219847)) (node (node (lf 14027202705) (lf 139652204838996) (lf 14027202705) (lf 14027202705)) (lf 67623924883483) (lf 1603340847951945826) (lf 3457325)) (node (lf 981871590655615122) (lf 12027736546106338197510) (lf 68726792429645) (lf 3211631)) (node (lf 30239724216359) (lf 14295916691) (lf 8121147447) (lf 13892780056))) (node (node (node (lf 581639) (lf 12482895930) (lf 581639) (lf 581639)) (lf 3557187603) (lf 139103053717709) (lf 3211529)) (node (node (lf 14228357272) (lf 136354877866086) (lf 14228357272) (lf 14228357272)) (lf 1564735) (lf 131407277777063) (lf 3547567)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 7449927727) (lf 3219847)) (node (lf 8486285992611741450374) (lf 52232775720983) (lf 136905574121656) (lf 116558702215196))) (node (node (node (lf 756688309946753158) (lf 15033983072) (lf 756688309946753158) (lf 756688309946753158)) (lf 2523189) (lf 140202699579551) (lf 3211543)) (node (lf 118207768879251) (lf 140200551866551) (lf 8121032745) (lf 3178833)) (node (lf 53328528777241) (lf 100344827939109294114897932) (lf 13577299093589848621104) (lf 12214255623)) (node (lf 15637815465) (lf 48934106603545) (lf 16846119099) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 15301640271) (lf 1433745) (lf 1433745)) (lf 828762948696850582) (lf 123709823778976) (lf 3359011)) (node (lf 1261056276323049480) (lf 1630403) (lf 16846266603) (lf 3277151)) (node (lf 10699552943005631823907) (lf 1958095) (lf 2056419) (lf 15436144742)) (node (lf 11068532859376786292748) (lf 16846135515) (lf 140204511576254) (lf 125355869110316)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 3288670225) (lf 68725718491165) (lf 3293443)) (node (node (lf 1237139) (lf 136353804124246) (lf 1237139) (lf 1237139)) (lf 12819325099) (lf 1603340847951945796) (lf 3424565)) (node (lf 1279039888305635340) (lf 15637995717) (lf 139104127639781) (lf 3457393)) (node (lf 56628540203047) (lf 8043744303020015894674) (lf 7986798679) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 1826911) (lf 3195149)) (node (node (lf 47830433718291) (lf 139654620758136) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705567) (lf 1071984270166769830) (lf 3342661)) (node (lf 12819112095) (lf 1794255) (lf 140203773485231) (lf 3473789)) (node (lf 57727112241161) (lf 103367511432038939215151126) (lf 8389615675) (lf 126454307012636))) (node (node (node (lf 42333143932933) (lf 15436636262) (lf 42333143932933) (lf 42333143932933)) (lf 65424633159703) (lf 1843297) (lf 3408153)) (node (lf 100615985488019) (lf 1564857) (lf 16712016103) (lf 3391829)) (node (lf 10805829785) (lf 14832738501) (lf 974899) (lf 1597575)) (node (lf 1400875) (lf 66526963769429) (lf 16980599005) (lf 136350717116456))) (node (node (node (lf 1695903) (lf 16643981391) (lf 1695903) (lf 1695903)) (lf 12416639129) (lf 6778806307) (lf 3260711)) (node (lf 12416458905) (lf 55531042086981) (lf 9224444023324234498218) (lf 3514795)) (node (lf 12013854883) (lf 14027432081) (lf 1859763) (lf 16912539772)) (node (lf 4228259887) (lf 14698569883) (lf 1040509) (lf 139649520484396)))) (node (node (node (node (lf 106663500726406) (lf 117659958689846) (lf 106663500726406) (lf 106663500726406)) (lf 97318390276241) (lf 123709890977949) (lf 3416479)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 1532061) (lf 1892455) (lf 3359031)) (node (lf 1319069) (lf 15638077637) (lf 139104127590573) (lf 3252619)) (node (lf 100616656707747) (lf 1531272257522516036) (lf 8121147497) (lf 139648178307096))) (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 12550824099) (lf 105785658223678075989245982) (lf 3211535)) (node (lf 30238650327059) (lf 12819325111) (lf 66527500755045) (lf 3342663)) (node (lf 14966579355) (lf 1053962173398220994) (lf 909421) (lf 3178881)) (node (lf 10920940892388331929608) (lf 122609976533143) (lf 17114833147) (lf 94569274638376))) (node (node (node (lf 94568470151309) (lf 16913031292) (lf 94568470151309) (lf 94568470151309)) (lf 11437512780695877238806) (lf 106389051217826615441096736) (lf 3244315)) (node (lf 7895918115861830975622) (lf 1515681) (lf 136904835899561) (lf 3359063)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 811091) (lf 14228185172)) (node (lf 58827831877675) (lf 12691900407449987481624) (lf 2089087) (lf 100067101294636))) (node (node (node (lf 1140957193) (lf 17046683727) (lf 1140957193) (lf 1140957193)) (lf 136901614297241) (lf 15772459235) (lf 3457321)) (node (lf 32437539397651) (lf 11953940561512599404548) (lf 68726792478821) (lf 3457381)) (node (lf 15369347241) (lf 1728595) (lf 16712114405) (lf 92369177608216)) (node (lf 16040468655) (lf 53332555817045) (lf 1040481) (lf 1597492)))) (node (node (node (node (lf 1170973287317045253) (lf 136351656640566) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 1466419) (lf 123709890928797) (lf 3514795)) (node (node (lf 14295474323) (lf 126459138850916) (lf 14295474323) (lf 14295474323)) (lf 1417373) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 2080595991) (lf 127556637982856) (lf 1135037413930401964) (lf 3449251)) (node (lf 127005875314855) (lf 14832804037) (lf 136905574121656) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 20669964338) (lf 123710025162911) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 17114325175) (lf 66527500754985) (lf 3260747)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 893009) (lf 11543085063)) (node (lf 15637749927) (lf 122060220711062) (lf 17114816747) (lf 13087604776))) (node (node (node (lf 647185) (lf 14362001487) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 123709958095056) (lf 3490077)) (node (lf 1261025489527685128) (lf 581699) (lf 7315742763) (lf 3211609)) (node (lf 123705863905425) (lf 909391) (lf 2056437) (lf 15033491552)) (node (lf 1053937981860438178) (lf 6107586587) (lf 140204578693311) (lf 13892943916))) (node (node (node (lf 9731940489) (lf 125358553464916) (lf 9731940489) (lf 9731940489)) (lf 136901614182553) (lf 15772442787) (lf 3309867)) (node (lf 10404224882845128286226) (lf 125908377247941) (lf 7315693645) (lf 3457383)) (node (lf 15302230184) (lf 5839151123) (lf 16443547861) (lf 102264782405656)) (node (lf 12819226791) (lf 68725718605853) (lf 991329) (lf 14362001460))))) (node (node (node (node (node (lf 548869) (lf 16912449588) (lf 548869) (lf 548869)) (lf 26941055115281) (lf 68725718556749) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957909034) (lf 13134568226422340206660) (lf 3522861)) (node (lf 981886983818403986) (lf 15503909063) (lf 68726792429613) (lf 3285391)) (node (lf 56628003282983) (lf 14698602707) (lf 8523800679) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 13893058618) (lf 1122439) (lf 1122439)) (lf 3959873587) (lf 139103053717661) (lf 3227913)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 34638576148527) (lf 1071984270166999238) (lf 3178821)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 8486322024707295297670) (lf 48934106488855) (lf 2056315) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 15301640259) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 8265145767599913156766) (lf 3227927)) (node (lf 100615985504407) (lf 140200551866543) (lf 136904835916005) (lf 3244369)) (node (lf 53328528744465) (lf 14027432133) (lf 1007735) (lf 12214919222)) (node (lf 128104984289417) (lf 66526963769431) (lf 2072701) (lf 123156577386536))) (node (node (node (lf 1302663) (lf 15302516836) (lf 1302663) (lf 1302663)) (lf 855785096552431766) (lf 1859683) (lf 3457315)) (node (lf 10805780631) (lf 1728707) (lf 16040943843) (lf 3318163)) (node (lf 1368227) (lf 1712209) (lf 2056403) (lf 16643981319)) (node (lf 1351139265060642828) (lf 14967070931) (lf 140203706269886) (lf 126455380754476)))) (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 105181121531399715726983244) (lf 3318163)) (node (node (lf 1269907) (lf 138552827412566) (lf 1269907) (lf 1269907)) (lf 12819325083) (lf 15906676963) (lf 3473717)) (node (lf 1279072873855819802) (lf 13356277897) (lf 130307900350637) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 1744981) (lf 7986798647) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 69825364418591) (lf 3244301)) (node (node (lf 30238650343447) (lf 139654889193596) (lf 30238650343447) (lf 30238650343447)) (lf 69823216672815) (lf 1071983720075411622) (lf 3211591)) (node (lf 14966595743) (lf 1794243) (lf 140203773452463) (lf 3539325)) (node (lf 1333091880732508168) (lf 103367511405016791359471638) (lf 8523833403) (lf 136349911810076))) (node (node (node (lf 42334217805837) (lf 16643981379) (lf 42334217805837) (lf 42334217805837)) (lf 11437260579116744491030) (lf 53332690051105) (lf 3490073)) (node (lf 118209782145171) (lf 1564849) (lf 136904835915945) (lf 3424597)) (node (lf 123705863954585) (lf 15906480325) (lf 1007715) (lf 1105999)) (node (lf 25841543503907) (lf 53332287332377) (lf 16980549853) (lf 138549740404776))) (node (node (node (lf 1695919) (lf 16644694136) (lf 1695919) (lf 1695919)) (lf 16711622839) (lf 7181492323) (lf 3309863)) (node (lf 828750302635278472) (lf 55530505150469) (lf 1941613) (lf 3375461)) (node (lf 11611218083) (lf 123709085556881) (lf 1728691) (lf 17046683655)) (node (lf 7449485359) (lf 16846119067) (lf 8523849825) (lf 12214255668)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 11879686289) (lf 139103053766869) (lf 3449251)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 2072763) (lf 57731273482279) (lf 3408183)) (node (lf 1810589) (lf 127557309087940) (lf 130307497500845) (lf 3375481)) (node (lf 127004935774371) (lf 1531274456545771588) (lf 1693419988264484952) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 139650460008506) (lf 22541666230281) (lf 22541666230281)) (lf 12550824083) (lf 123710025195735) (lf 3244303)) (node (lf 47832446984211) (lf 17114325179) (lf 57731273498665) (lf 3162443)) (node (lf 12819095703) (lf 1679437) (lf 7449976881) (lf 10201653272)) (node (lf 1333122667527872520) (lf 122060220809414) (lf 16980599019) (lf 11274715176))) (node (node (node (lf 112161730035853) (lf 17047249022) (lf 112161730035853) (lf 112161730035853)) (lf 11437512784544503480342) (lf 123710025212113) (lf 3277083)) (node (lf 7896026205551422750854) (lf 1450145) (lf 15638241449) (lf 3408215)) (node (lf 123705863938193) (lf 663631) (lf 811059) (lf 14362001415)) (node (lf 10994736874783114616866) (lf 1794139) (lf 8523735103) (lf 102266124582956))) (node (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 12416524441) (lf 15369789603) (lf 3522857)) (node (lf 50031738724379) (lf 14295867589) (lf 59930565189677) (lf 3539301)) (node (lf 11544101026) (lf 5839167571) (lf 16712114389) (lf 94568200896536)) (node (lf 11745452199) (lf 53332555816989) (lf 1024121) (lf 647220)))) (node (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 3691421747) (lf 139103322218701) (lf 3547567)) (node (node (lf 14295474329) (lf 136354743648356) (lf 14295474329) (lf 14295474329)) (lf 2072749) (lf 108203214755541699262988326) (lf 3440955)) (node (lf 4228112411) (lf 127557309087880) (lf 1957999) (lf 3473785)) (node (lf 127005875298467) (lf 1098999269653364932) (lf 16712106168) (lf 10469531676))) (node (node (node (lf 10268844169) (lf 14362001475) (lf 10268844169) (lf 10268844169)) (lf 20669964338) (lf 140202833862815) (lf 3358995)) (node (lf 84023517546408279781031942) (lf 17114325167) (lf 8121032805) (lf 3293515)) (node (lf 1318945) (lf 5167947789) (lf 892977) (lf 11543830572)) (node (lf 97318121824393) (lf 999917328870719638) (lf 17114816731) (lf 11274936360))) (node (node (node (lf 9961593105864873607174) (lf 14362992726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7010591510958326464662) (lf 123709958095008) (lf 3440927)) (node (lf 1261056276323049494) (lf 680003) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 15100813465) (lf 1712335) (lf 2007267) (lf 15301640199)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 140203773386943) (lf 116559775957036))) (node (node (node (lf 10805715081) (lf 126458065109076) (lf 10805715081) (lf 10805715081)) (lf 1116994424628641944) (lf 1876069) (lf 3375405)) (node (lf 10404368998033204142098) (lf 1026937276964839618) (lf 7315693613) (lf 3506535)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 8523817079) (lf 10201096216)) (node (lf 16040452263) (lf 68725987057749) (lf 1729451534465302624) (lf 15033172020))))))
set_option maxRecDepth 524288 in
private def p2401443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc00b801900e600c401980a702fe016402d818f049a01e4124828503ca1adc12086910c3a1b440178073014e1cc400c86008dc31c9432946b78ef21adc370894883cb079449bc23b03c21b2649b868c83cb1de435b86c909b2079440246c98e861fe436441e589fe12fc246893d03c924de38e86828d6f09dc3fc87431002135c35b437f8bfa1ffa142c28506fe24dc019803100b601640c782490f6e251412049438aee169249bc05b00660a141bf80590062063c124894300621ddc02d8033126e05fc00c802f000a0004109877904821a3c30c86f50912122c25884dd0396075c13c86790f22181425a86690321250e02d8033050a0dfc02c8031031e09244a3805b006624dc00c8005000225244a1824092931f4c0b787f50e8612643fd494780b600cc142837f00b200c40c78249049a05fc0538019005e251412086e0928b016c01989370032001400089438d1e186437a8489091613740eb86790c0a19a42598190926f0014000846908d606440eb840f0cd11b8613b87d30426072c25884d109b2200c402846909121bc430a87190b2e0f34077815f0ffd0dfe142805900b600c4019818f049201dc00b837f0dc21ed43e48775126e25063e1873b0f7a24e604d8173002924de120868d0c2e1964088840b0e6b0a7c3e746e180620a14370877702ea1e32370c2850dc21cc6398817502e21f7c3ec873f09311cc63f28761109221f40b784988dc30dfc142805900b600c4019818f049205fc12086910c3a1b440538073003200bc300c60109ae05d439f87dd0d9309dc35bc1cb0c870844307c071029a03ba300c7e504ee084c36481cb080213641cc83cd113d121e322840f8e4a19e2201c8d30e310e9630b865902210dfe14280330f6e20040ba87d28647016c0028679064624e216bc83d00290a16053805900b600c4019818f04960924000800306fe02f4201824d00f201dc02e8019002e00bc00380050c8608ec49b86890d1a1a4435b86b90d7a1afc31086170c3a1804302860b0c1e1c4439886590d061b4437087350cd2195c33e811103ce06441918101050a121c24a83a102fe029c1d282d70f0e1e343c087370f0a25043ba42d78a02103c2fe82d70f9a1f24340c57509a60ea613d85a485af09dc16b84d707510b5e0e582d701dd17fe3aa885b00e1126604d8014874b102c2008377072a156c1e183a5093217642ff4643814e016402d80310066063c124800100060dfc05e8403074201e403b8019002e00bc002868107b624e43028669032212543218943090f11a427f84b303ce24f424349438fea1fe43a187b710021fec4a0c309127f0bec26b831c8c8700cc00080a700b200c4001837f017a00bc00b801900ee01e434084010c8524f6341893b8e3a1bca384c8230e9600521d1c3a301dd1b2633f80ee8d030e8408886590cb6185c30c86cf0d0a079c34084ff09de14043fa87f90e861edc40388010ff615ec17d84d709260c7423983088d030ddc1cb467f82be224a201c07900ee00cc0188017005e100c11d868d0c2e196434181110682079a201c50303ce1a1430c865b0222100c321c7790f6e1ffc13b849782be03ba204c15f08c90dfe02c805b0066001400180010c86191432486010c0a182c32986790d9219b40c88323020224e4142807900ee005c1bf81110cb61864342850303cd0ea626c889e8747057c3e3437f80b2016c0188033031e0924126824b00f601e400b800700060d042018409081a079c33f86810c42185438887310e121c6424b837f07520e8c49d85230bb124ee39a893b0b2e17fa49dc4b90e6a17fa24bc55b0932125c2a24323864603dc0ec49398d72194c02e8059000e000c08081d5064924de11d868d0c2e1964341811103ce0d041ed84dd0649063e0028003000202ec0c786490e0e19b248fc5b50872174c286891e898f131c2cd4935814e24d412a4135826a041249ac0df0d2a1ccc325493380be0c9431a87250d7124c61308265026e0352497c4c70b391bae37686ea925b0e041dd469b8c3e1a6a495c7330e611c6e38e871a925311cc26584a8924f23b438b492582d2248e119801492430e041dc491f8a260cd248ec3670a89246e0c4849c923308fc48bc61f0d2524561c083b692271a2c394864c922323f4348490f82ba01c2486c21f11b9240e10f890292171c442ad462380be00ec31987230c4524262c7849d0aae095231ec6b50c27017c309863c920f05440b08070920b1a4c2cb861f0e41240e2c7818904a2240634a86210d1208f247fc2210b9208fc462872a91fb187436847278e521c9a47dc27511f315dc2cf48f791d61c5a47ac38b0ae123ce2c78469031223c6242849d11df1bbc476c7330df123ae399869491d30444087804b01ea03cc473c00900be180c39286348c0f0024304860691cb1214471c68f11c31c3c37a48df8b2e237638c88db8c2a1a2c11e48d9844208f246bc21f047d235620b84250669234e39486cc91a3104c20f8334919f11a424248c39186165a466c009064a181c38a86ba9197106c2e948c98e32165a463c3330855231630b868c91871c6430a86f10909230638c88bf8e521a2a45ec5bd0b7e0cd2198c331002922ee0c4849d0aae0942292c18d0a4a127245cc3ad0ab2094a45bc3c707a61e2245ac879078e21ea459c2fb073d22c625f84b91139) (q (ReplayFast.packedGroup 6 0x1e5c053802f12d51826304803112ee063c329877292fb0dac23246558b6e16e419a46538542191e2fb87928c1325dc0c780a7005e0f7613b896b092e0f6e2fe87a881fb063c01880590006000446b82410176088432380fd0c12195207fc18f0062016400c80030002254405e86450c0a194c07f83dd07b60e5a4bbc18f014e00c4017897692f70afc160807092f3059c0e5497792da25d63c8897389b225c613c85a292df0ad4131496d84ee25a43d7896b82a603ba4b4c27712c9259e0cc807092cb13642d14939848a24441ca46f38da218743488244849b027c3d7415582aa03ba124c9110485063e0c78033005e005c00c8077014e00c43ba824d0f6e0e8c12487cc874712c413d84cd09a60e8c3e587c908d2122437986170cb224e43e789638ae6167a4acc489129b1bd430c868f048909360c780330f6e00bc00b801900ee029c01887750cda0926124824d0f691ef623984928cdb1f3413d895507461f3c20287b70cda1ef24a5c2cb04c5250e1a7834d0ba524962bb859a9247087c46d483d8ae6166a39ac5b50ba51ace2bc85d28d2b1c1c35945a58c321c7a24cc30707750c8e2ba85a4831f063c053803100320c8c3c087370ef21a5425884d109ae13643c7878d0f22160423484990dde1bd431086190df21a3c24e88d70a461dec3ca826b057a099c131819512451a560188323107a00643bc869504f209ac3c8877b11ae1a3c30c86f502ea252c3c6469580620c8c41e8213005e005c00c807300ee063c3bc87850e6e072c0b381750f1a1cd43c8892500e21a543bd819d12851a562c2821f11ae1a2434686210c2e1a5432c8251054a0b6414f81510f1624e43c9494380621cdc03b80590032005c00180010f1e069c24c82470de61bd405d86170c32191432c868f0c0a0444121865307b6088408049259282066c3bd894d0f1d1cd639a89430f0d20f601883230ef209243bb47358cda102c4aa87928e5b1c3c3964731832a08c4132449988d212d424443a58e6a1bd2191c2770646029c03b80730032005c0178497074a0dfc4ad849906e617f43ae45ff857a178a1b9c4d112c606f413b849703be1cc40b78373107a25642ff89250576097a4b1c27712a601a424b81df0e6225640b7837381360dcc00a495b84ee125c10981df039605bc01584990e62258c4b285ff029a256c40982bb05b1256e10f82410d1a185c32c829f12b525964a0819b12b1258e04d8961802a257e17182e506392566409887f129b087c23484b504821ade4718488893309dc24b829f12ad0dfe13b849706fd0e9601780a704ee125c191807700e6006400b83a5129a13643b488970d6e05bc24c46b780ee006400b86b6929b029c13b8213039605bc0158959129a25044af849990a21264440495f892e25544a1881312b6087c4aec65d04821874348495b90f624e44414959892e256435b889692b3125c4aa89578d6e19b4205889892ab15cc2d243a5805e029c191807700e6006400b83a509b220121d2c277092e084c0e5817502de00ac40087f50ffe005404d894d0ff6066c200880312aa0e94379495588d212cc2444953833220ee15c8266825b04b4038437385c60b94193883b06e60c624a6c0ef029a1af403849458442236a4a0c2110332072a39ac2430de3186434746bd86be0d8418f46b7880219b608886590c2e1a3436782430ab20e5a32bc70f0d090c8e053807700e6006400b802f064609dc24b87e30cae13642fe87e88caf09dc24b87e30fba1cfc32b87e90cda11fc0f287308cdb1cfc3ee82770cd9195e13b893d0cd9182e10880708647029c03b80730032005c017824904ee125c3ff83230c160a1426c85fd1009190e39486f08c171d0c3fc864286471fd43a186b7092e1ffc0b8801501361fec0f2c1e5128909260c7807900ee00c402e8059002e001c0018001048a1a2434686210c2e1a5432c86830222079c0f083db0682137419283230d7a181430586450cae02ec05e81010b22092235bc93d100919b6077814d00e20844142c1cb02ce05ea124c227050609420f2c6cf08020e920c7c28503ca063a0c8c31f063a0d1c17f418f806600c43ba805900b6063c12480a700f201dc00c8017005e1adc3da87b703221f24120868d0d1e185c30c86590dea19b4258848d09f61cd2336c24d0cd924e620281108cdb1f3413d83a30cda1ef64a187c28cdb1004088424d8bee1cd20c8c03300621dd439d87bd032224e43e1419180b2016c0188033031e00bc00c80a7049a1dd43db8249128209ec3e682410d221874368868b0c2a1c640848005000600041c789450f8e028c049894d09720644336860b0c9202f44a8c3c3129f0ddc1ca494d8b2e17c41e187d10c021f124a0c3a3127a1f3412086910c3a1b444a28940927b15d449bc4d30b491ade49b87b68c0310ec1dc41e5805e005c00c8073006200cc03c80a702fe016402d818f049a092414281e50d6e18043bb821302ea1e34120868f0c321bd449e81cb04f21e444a5c4bf091a13ec14f87929293102c2e4493d8962134424484690f1d18060178017003201cc0188033014e05fc02c805b031e093403c8249050a079435b860104821a3c30c86f504ee24f24a3c3070955251620083cd073124f649e84b109a213642448469114a17f4077815f112924f60e5821304221cfc3ee860e8c03) (ReplayFast.packedGroup 6 0x155c2e486510909264e021831c8de30ffc1c946cd815e02ac473468b8d161b341208559072519d63788674800b1724002839293230654498472d8166164412946f5842e083c03846518e5a1bd230fc61f0ca118d631a805e931f0e94242423b8476244c072498d88d2126a4c5c27b11f104a62da8481025222124c4c4cd0b3516962d286748c33186433a46c580be1b143918632930f23dc2cb4985833a09824c1c5550909100e2c183770b2e100c1c9497f82fe0c04255471d819e099237cc58510411aee35d83248da3190c339468d8802195612483928c43159c30bc0cb0775113e22780de8903172c2404615891215541ca44818b6a15742dd883710ae21dc32a8809090222b4110856705421ecc11f86890d161a4431086150dda1be432686d112fe1e5430b83f3083e226c1e781450726037c2a5855506ee029c448859f0b3612641dd827904de12c445483010fa21c7441046178b6a120445685bb106e215c43b865510120a843d98221047e1a4437686d112fe1e5434686170cb21a2c30a86e90c9a159c4c082d512fa226c20083cf028a0e641c9811101be0bac1bb8047014e0d544488367077210b422a467989fe19e24c0c55d0b3d25fe2ae897784f6167a4b6c0cb04c525ae175839892bb134c2cd495784ea167a468c581115118764a28718890316d440488d1115216d4240889110ae21dc32a85b90b6e159c18389570f2a12641db80c90c3a11224abc5bb0b6a20dc1108481112208fc34786190dea1a2c30a871907a2255c25884c90b2e228c2a4848509fe256e14f87ec92af0c1c2da88770b6e159425584a703fe14ca468c5b5101216ec41b8221047e1a2c30a87190b0223443ca83d10972165a468c5b510ae21dc32a85b711a225462fe889a91a3215c43b861c890316d42dd883710ae21dc32a83c30b0608842408513114612fc46f44818b6a16ec41b822109011c4612483948c3b23440af897c89030ddc1e185830b4e15942ae823f0d121a2c34886210c2a187438887190da2156c2cb8951090212c41758493114504a62da885710ee19542db85670aba04a248fc0cb0931243e0ca826091ab061415382508e3b062424f43a38ace15741d1464f8dda193a36ac68d0d1e185c30c872b0dea17242a784848d9f053c48746bd8196099235cc473060e132425546a1899a0172342c58f0312094233cc4b1091919b625b81890361197639986d48cb7056c10c827705b1182631c87070d41181617e839e89f310f406483b881ff03fc2fe87a909621e8c3d084bf098a12e43d587970f5a17dc2f887b10f6616d42bc850b11a2247c27c450b8b6a11cc294850d0952178c276819703360adc0ba81da89f3117c16885e489bb0e1c1db4487818e01c21eec383073d0f6e23a849284bf0674255412991aa0e8a07fc3db025203fc2f887b281ff165c3d187a104be1e9c1e383cb07861ea43b987a507ba03fc243841b0bee1ec2243c15f08bd0f762ae8567117a10641d1c2f7073d03fe2cb825f0f4e0f1c3d4843f08720f0c3d283cb0ee61e8c3d087390bee03fc3d8815f083611942e9836b06e20cd403884e106ff0afc2f1425f87b61e8c39c843b0bee1ec42da85e10bca0804160807102c205561b88462825317c43d985830b0a1e9c3ce843b0bee1ec4086c2bd04bd03fe2c185970bee0f0c3d8857b0f4903f62a88392817b1c9430140bb89a20c2202ec307093215ac255405986ee0eb2019c23f0ab20e52018c5af050d001e0ff81f503950016395871d0d9d000e2c582ab04a5000600c80bb000a00cc3db80ff0f9e00bc053801700ee03f40188775021a18243cb8079013e1f0c13687b911ae1a4430e86d107ba0004001805912a202f432286050d721a3430b868300ba001c094829d0f6904a60f384f90a160c92086c6090f2e05542fc87c681ff001401987b701fa01dc00b860905421e5a05dc033000a00bc00b801900ee029c01887750f9a09ec07781530f2e0e8c3364005806201e4094801706fe1e4c3bc80050ee60a7414a87770efa0884121868d0c2e1a0c28081e6800b00c4094801700ee01e407e805b00b200140018001021a03fc32c865b0efa185c30c82930d1a1a143bb88d709ba121c05d465383fa072a307c2fb09250f761bc83f9072d0dfe0188129002e01dc07e8779052e0a843be80ff0ee50dce35c83248587187432e425f8b6a17920f2c2210491078621d85e4831f159c1dc4129825200bc05383dd0ca504a613b802f014e194c1bf801700ee029c07e812901fe1d2c015810d0cb2185c34688d704861d1c10e82b504bd03fe11080fe8253194c0178017003201cc03b8079014e03f4018805b00b200140018001021a196432d86170c321a3434288d7048602ec10e82210c8a181433c860f09ba03bc09487dd0d7a125c1b981e510c504a609485bb031e25bc3ea418f892e256c4ab837282530a4c0c787d502520b0a0c7c1e1031e053403841e18faa0b440f081cd0521183e413880b12a6183a329c02f0ca60424053896c8ca703f403b801712d220143d78609821a196430b868d04890b0e038818f83320b0c12f40ff92ba043207ec0330c121edc01980310c121dd40c787970ca61f3407e86910c3a1b4407f896a8ca700cc01886090eea09ec32944dd83c2079c26e81d892d7027c3e14653806600c43048775031e))) (q (q (ReplayFast.packedGroup 6 0x21aa519c021003e0382518c39500360cfc0284a2f8c761a3a516c469096e1212515c5130a1a1b663fc86d8945313842984a27811a035236fc8110026004436f4a258cba192a511c3cf08020e4a510c4a7095607fc2994a1f860e11cc35c8a1d894e07fc50dc167034528660fa8530942f13342d143af8166164411386890d2223ac32e864f0e5a09541d780e105520a9c0c48037142b183433b8304889f02cc1bb83cf0d121a4432e864f11fa1c342278392942713342544a118af2227a507c2a10f5d283614f87e8828f00dc0a380e4932b26541df499783a611c40b24993806a06ca479c51f11e5042e1e2837701660e4c08580de92cf0dec055808a9203081c02481e6916f0dec1c946d98026004436c48b3814e000a42bc3bd077200b41c3838900260b9a004c0090cfa075a42ac01100261a8a428c01300221bb2384c01300221c22358c01300221ac2389c0130e2521060c28840909b1cb438682a5085a1792424c01300221b9a422c1d111cd21060c086cc907315cc403482380c6086a406c58b04a11fd629484a68fb314a423c84ec8f431bb41e586c28f0322dc44383cb0f151d5610f89010e451d4645f86968e9f15f43a6c4750ae11ce62be88b28e6f088c11286068e6715fc468819f0d491ca6235890a8e4b13ec3e44723843e094a38ac21f04a11c4e00882d68e1f209c411450b8996142a386c59113250ea62b983a8802b1d7400a46fd8eda1bf2376c7370dd91b9e3b486e68dbf1d1c36f46d98e861b6216bc75505ad1b0e3ac86c28d7f1d9435f46b18e721ac2354c7610d511a963b886a48d471cfc35147038b72265a05dc36101750cd63a883348d0f1d3c34342e5805a0b92184c36106110c161ac830486070d64181430585ba0c12181c2dd06050cd63a683348027004c19a401180220cd200ac84500291bf642a80148ddb1e0400a46e790a2005236fc80d00291b663fa80148d87210400a46bf909a0052358c7a100291aa642480148d4b215c00a46a38fb20052343c83900290cbe197801485cb0b9400a42e785ce0052193c32700290b8e171801485d30ba400a46118d461842318c6a30c610c96373832480bf1b9c02f40098dce0022314c6e70c5119ae38a866a8cef1c5435843738e4a0dca301c7250c05199e39286a88c5b1c94316461b8e46186a332c6a50ced197e35286868ab71ca42ad46338dda18ca00ec6ed0039190637686d88c6f1c3c31b463f8e1e1c3231dc70f0df90f7e39983de82cb1ccc0b2408b8e66022a2adc7130ab5137e38184de87bf1b7c1ef43458d860d12192c6bf0649059633281648c6f199c0b241278cbe049a045c63f011518ce320808a80bf18ec02f461b8c66017a306c63700bd007630d801c8013183400446118c2200224afc27112cd1b3601086cc8323257c0c848f3896e23ca311c01f0c45264e1e289928a4b163c29249978706265a505c4b5119d02ee17280ba8007089c001494184d625024f1c27b092d064e011819285eb0b6c17a452786ba149a21ac35b086910c61ad843088670d6c21942f385b60bca01dc01f007500e600f8038860b00941824303804a0c0a1b4c35706d102fe01080be898f15d426340d58052035206bc02901ad034e01480d2834b00ac0d2453186ca14c20d1c02b0345069e01581a6916b278c45a444986c611221c6c2e7071914ce1b2853288970d8c225444786c6111a184c2e5061124be2ba892e808b009c0224a0986e201c2503c523140b11a424e4a03857a0b62500c43b08bd27fe18384a693270ddc05983ac8c8b0c1c4c946398c72017a05ec009017a1912301c603001127f614486890d3b1ccc34e49fb819e098a4fcc4850aae0902485c733121527de1e183d10f1127d6068826293e707fc16a826087cb0f941f085e493e300a40158268936f26dc2f2819913df15a413049ed83ca0e4a4d3c827134d27ae0b685708cc3017c31987230cc127a629485e286bf0d8c1af8462917b00a4013849690471d2c41188bd1055279e00580a28d271a94349823f11b2087c4054707860e0ef2304c205041a0ace159860900bd18e638386388df315fc37c49e5843e1a124f1c3cd0786221a4f0c5830b0a205217fc2e305fd10ae084842a93bf1f144eec21f0b0a130c46f49db843e19524ecc43b031e17924ebc307076d27560c489d3848219d40d849d1818a0ee24e7c2eb072d259e1318261018e259a4e6c9a91397165c4e4c7190d171ca434549c786ee0e4a468c57f11a1271602180ee93870d341a4831693830ddc1e18392937f045c05149bd85760ae403849b18d4a1a4c46b48bd8876118c1a48371117a26c2201c3c3080526ee2838650935b26b439049b9852a1e72305c2190c1526de2f385e506ca15a42748261033a14c24dac2c9059601c24d9c0cb01dd26c64bd85e4935f00f404349ad8d4a1a4c12248c78656231a4d5c377075d194636a8651048526a62a6854b0ca9269e3a58070934b01040e5425f8abe097a355c7150d55268e0ce89a18086072a4cfc301075d189e38a862692a709ac4a9407f87760ef41c38448808b01fc0758044922722a42c788208d831b0419240dd847e244c06e423b879e08ea4cec4c1036d25762ba895c8da311a425b866d0da212124cdc913047d266610f8254932f105c1f8412d84ca098c0fe812c932b15ac25746518aa6) (ReplayFast.packedGroup 6 0x7ac24e4af988e62bde2bc8492952311cc35c8a9113fd2b061f083e515821782307c57d0c1d2bd630485f710652bce2a785c895cf165c38c864314152af62c28ab7843e237a51ec4d90b35182630487bb09b218244b887ba91e30f14478497f81661d52219c6e30865182651e8831099a1822473c1850302239a478c0b3157918262cd8ae71016182455b80b30b2223c451e88310abe15dc41487f1078a235c34488eb0cba09544bf89aa956f28f4418860915ce06a406c882b156e157c2b084cd15df0c1c24c8a93076e003c564c13901a52ade51e898910612a66175839e947b12ec51e87f0923324643804a3d95ce202c54c8835156e235c4718ade91e32b9c564880a8e9310ec1db83bd0ace0e2406981370bc9182657787bb0efa2b9c4058a99106a1d24412827b11e225742d1882f099a1fc4418821f09f6163c0c48a3d0da21bbc475871504aa048430448f195de1eec573880b153220d42c58af30962134c266882f106213ec0c4852308d223c2579c77d15e309ec2d14aef92d21df2124c21f04910c8e26a8322936326c437b4aed89f6267433988bf0c8627e2575ca2704cd2ba62ba827309aa1672573c26f0b3e157454c883515ce20ac5748837057a07842fd882c95d32a642f6883495cf167c2ba882f0aba158c2d184b1153220d4266883109f611a42c684850dde23b457382bd0bfe0984530c51f14c12b9e2f68836919f12cc4674ae5898206c249cc47309260bac49c40e581ca18ce319864c95c713642d04ae187021ce256fc4fb119d281e2598a0686270c4c0ad80ee95bb08c40cf826895b70eec1db81390c570234069407f877a0eec03f856f027627d230dc61b0c56014256cc08d01ad2b5e1bb83aa95ab029c0774ad3836a00bc0774ad187020e7a567c0a707792b361328acb846608c41724ac9843e1fc2563c6910c9e037a562c6f315151ade35b88d69337266c06f4ac3899e1672356c6110d592b0615f8530957f13fc14f87d6907b136441e4abd81c2248c3264abb86ee0e4c1d588d30dad2ae622788d68c8319043484ab792ba20ba54cc5730b3612c414f87d70fe2258c13c87bb0a86202c10f820913a6062454c4ab5848a1d4412a4ab3840214c251ec4b114792ac64858688955f13542cd4aad843e2752554c23104c1298e25d81890a460954554849c92df051406f493582e60cc2472c47309551bfe148829502091bc612486f083fb07f40ff85e28da710ec325c59f0ac20eda0eec1f703b9006600c871083bb05ac0ee453d8a7a13643e7453d8a7a2ab231ec22f12dd14f629e84cd114d14f629e84b108d218f440f858f03121b4c24e88070c96235c29b88e48da71c0448b88d7100d1b2e05980de8c97087c4e9463d84de167c41c855d0ac611a4439876d048a1a2434788ed1256238424284ff0fd60a4c41a82210c7a0a9415e82b9137a22bc48383710a46161c2d785d9085a118a31ec8730eda09840bf89d3040614dc16c849d120e161c0ff85ff115d14f631e88a10a7a207c44c84b1099a229c2348145079e17d4457826f057a167c2b1855d04c609842ff80a702fe147c06f864b0c9a23b4469849d0a96288a31ec53d103e15d42a1c26f0b3d14f65568899028a10041e784b110e21dac26c87cf099a229c234858f031218f45118a8b06ea156444789350312163c23483bb07720c04216849f0dfe1bac22a853d0a861b4231ec1890b1e1b2c36988ed0c3e149424f80df14c602cc057863d06052ab626988a089f315bc27c4aab83121a142508aa98c761a62550c26d01962a8424b4a0988be119421f8a08954f10644be4aa5882210e422f4a45806a0392243c26d137a098413181a1090d13de27b8a44954708c411982e2816302c405688e6954309b40af803f137a0b6254fc20909fe1b4254ec52d0bc52a6e2c78189093a147c52e8250953313344184a9784de28dc2b18262952b141c2424a938956129c548c1ff03452a3e14e87a8951b033c1c48498929f0f144a74a8b878a271a544c0f30282043a543c4cd10052a161e786f095070c1c44348d5844e2352532c227015e2992540c1b102fe098253fc6bb08da181a53ec47b033e12a230ac64311a60bc430a4a7b88161f4c14e879a94f3089c3424a77857a098a53aca5305e929ce236848494e30af40f04a6f870e15c2536c521093529ae0c081b090830944420825294d310ec2304a678606127a532c2a904a529262788a4909fa0dca362c6c506d1216e439801300221bf2389c85b0e25081e10381b694c700dc0a180e494c305fc24e40598b06016252fc5850fdd297615285e285630ac4157863494b709143f848518f0a16dc2dc885094b311c424f4a578d560bd252ac2e705d215c2529c035036d29461c9833d0729293e1bc80f707f60f641ef4a4d85be0b6c1ca4a1f8992287a1ecc37907b20e4a353c37706f602f605e80be8cc3186c31a86a70c060dec1c98395067a0bd20a4c6610291292e16f82e112152926278848d05da0dca523c66b032513c62788a4588d612121fac37907ea0e4a521c2f90992124a520c4850362119c0bf84a8851703d41454a3f848a1a3c32b86911202079c0f1804f009602a251ec485099a11a44184633917e0912054c22103a607440ea86bb0d82181c309837b01ea02a43194a3b85ea28e6355862e946f09bc2ce4a35895e)) (q (ReplayFast.packedGroup 6 0xd7c3c2858b16de2654396885e849f0d8c1b288770bce2e8c53f82a51022159c51a821f12461a5c128824f0b22029c1dc885e924721dc5d1892310212ec61de838901a5192e1b083630c952ebe2e98bad87e6100a5d5c0390c4e18325d4c189049d28d62b2836106ca05fc0c48a34901b089c406499586c20d8c1b2868504a2094c435817f014e26525d3c29710e52e9643b8ba386c60d945d1435f82be0d7a256c36100de0d9425384ad08f6068a5d1c2bd0bcd2e165c2868e974308844c74229845202ac12a4b9f945a238c46c4b9d874a28b25cdc36506c6178443b4b99843e2c925cbc12101bd095e26082f1170d093e12b854d049d2e3617f8b8c972b09bc5a94b938c8628b25c8c89f09f622aa5c7c31109520c225c6c321063213341844b8b843e1cb25c4cb89098212ec44e4b898f9212cc3e54b8789f61232406c2ab10192e164708a0a97070ffc5c140e3806e038a5c1c50711ff16b447f4b81804e10ec231808312f527461c489d096ff18e432480be96fb15dc2a14b7b84da098a5bcc5c11065246625b84690b1e087c0c48919093d2dde200837707821952576c1290af62b0620b85d282af01940ab4aab89822bb2353c5bf15550b7e16f86a6895b0d841b284ac8cc329343304939899224e2555c333158122e62c888b891cf008c47348bb8b1e22ea531c58b14c502c601080b0949f163c5554a0986be28222d9c5b3149d251e1358946819b002c0664adf89762b7a353c0210d4d04b6591812c932300344c84a9189922a424cbc22b132d259e114896687b715f41ed425f84e6097a5bac273160d290e2398a4280b30f0c02c47338e661be25b9c57713111f662de87d88feb11e43fa48558fba2152424c86f109102ee01680ba861300b418448338c1220ca536c37906f6184435a86c1060629b25b8c08d01dd2ad610f8ab496df248c34b4b6d84821fb45b5c68f11c22ce25b4c0b3079225ba5b3c18916cb087c5b1c20913a52d86031803d16bf035c0774b5d8822106400948c790ee004c00886a482af14c41b8846308ba055c4634b5b91020e044464131852204c437f4b59876a0c625abc263019e1b9a5aac09d0f5d2d26452819d04c2243c5a44b53856a2d461178260969f08c45a4c2330dcd251e268819d060e251c255821904222d2258cca0d1155251e0ce84d1128e15b40ce84d116312d3626b849287b70bec26b83da91cb132c47247a389961e8a5a5c1710df92d262b68b3e968f229c15087ac968b229c5a1c29f0fcd2d0614f87e092632c8c4984b3f937a27d40384b3d88f60ba259dc08d05d12ce627f88ce966f13ec2424b3585421e72599c47b032e12a24c8c00f13212cc639385c8965f099409b8260965b23bc24d45218b820b142f144df8a42075426f4b1d86562c72198c23104660cc21c6c38d0ae12cae09c8a2696530884592c4ff16492c9e11980d4964b0e94467413b8bc6178409d8446964700a4015826496430664164826089cf139c2b8499184622642487c231121d2c7e2ce855d0bc92c6658c8261039601044de4b1d866610a258dc23104661bf258cc0270056072a58bc8d904422ac258ac4fb119d2c4e2c38a06819b08cc0664ae38aee2b8a066c9bd00e203341314b118aee1fea587c4390b7e1792586c231033e0992585c2ff062d2c262058a8a960f133c2d149c78802271a38ec2330e391e8e239817105ca12aa358c7a30d612c0e1f9865484bf133c12f85a0960317f457ec5f111352bd6437850d0a262122537c5bf14dd2a860098aa0811f0e2c04783f0957f00440504aa180220cd411c8a5494ff0d941b185e0918715342ab88c28e131824419870915f911ae2358a7e893b148c24e495984ee086410889bd00e224b606382668e97032c496470f89f61942384cabf0c1220cc413874b135a2bd45818b010b2e256410c8211120e01c42f888370e1e2c1c4bd843f083e104c2f384e10e11256657a8b03135a18244198b010b2e2afc413874b161220c42348b0b0efa09dc0af82d9054a256441483c31056010c55080ef1016029c3aa49598836256422f8381070604ec22582bf160d2c2e57a8b03135a18244198b010b2e0f441e5882910560e044ac4b09960618244198597104e1d2c5848b0b120e057c0cd877d07a20f2c414882b09a2232c183856509552c2e30488330be21c3e3048833106e04a4465882907861c3a584c609106617c441b812906fe1744583c74b104e241c5044b018c1212fc4194af595ea20d255fc60910661eec2618af5106a2c044168b03157e2c164d68596957f182441987bb09862afc3be8b01105a2bd441a810907a20f2c414882b0702256423488310142023424c4b038c1220cc2c185850afe20ac4058837025229c2580c6090bfa20ca55fcabf0f752bfe0d885a58b4a165a55fc60910662afc57ec5fd10592afe57e883115ea20d40af86091066130c413874b0be220dc09482450d1e238455f84850aae152446f870f078620a420d8a0906ff14bc1bf470f8e1e20aa57ecaf5106a057c30488330986209c2348afd10522a9c4ac829f0ace0e0c3eb88cb0e122a7c2f884e1101617fc41b4afd8c1220cc2c0815f0986091445f87190b2e0f0c41585f1106e1c3e3878a0095f709c406380ee92b315ec20d839f05d62562335c66b0c19232e2bd88ca83df10ec1db41eb83de) (ReplayFast.packedGroup 6 0x5da228c33108a217f443d4b818bf22252228c4510bee0cc217ec2fd167b0cd459bc01100260b8a228c451066215342fe8a859126090434788e10f0a2ed226ac01100261afa228c4d5066211442fe889888a311441984a0f8afa1094378c5130e6911462c1858101b217f444a888707021ce420b845089ab0cc4037889b110a135409486f089ab01bc198889b09aa1bc62fc88ae8a93152459b44d580de160c44888d10df215ec1c084d50ae22a3411886a48663055c2a5854d112e0cc4120869111fa2a1451186a1941e22aa335c54b0a9a1a8437888aa8663055c44b83310cd52c1e23b85708663055c4408b0700de055c456854d0b6a0cc444f824110e71a3c47088728cd7055c44b888d0cd62cf25a2c5fb112d2cf60ab8897160f055c4fec5fb115519ae0378157115a164440e82bd0b1a22941e4854d053e0a843d7823d028a1a4432780df014e2b740bb454786d6117208ac43b0702106c1dc845f011a0452147c88d092a0c1c335874881e316d42a3854d11962bd458784390e060a94078828f047a27f44194a35846208cc00a4451860e0e0439c84c9084a109c3fa8a7e86630e042cc873908a2109420b88a51092163c3a783311039114626484730c1e2bd40e0c383082e1ce20abc973146a07045a285770ae615842ae8b0708a216640f0843b12f6055c2f0445188a207045a2857517021fe45cd4b0788a22d142ba8b0711261fe43e34b078bf6114651a81c1168a15dc2b9855d0ac6153459e8bbd110609bc15e824103c2098c3488899014e193c1e780df08a226a251ac1c100de22a42c7882104de25945e34599805200b41dd41c183822c1c2cc41c1968a157c2ba8577146a16642678307095607040c84599942e28d45a285610abe03642cc826f15dd28d651a84cf0b4609e451aca17168a15d41378ba517622d142b987f914692f1e5a285750ae601bc45787d10ff2228a5a2cb450b3d2f16014802b04cd2f0e26c87d0978322a42c68890977f22542c78816976f16d42f04a47948e18ba5a2c26f0b3612c42a4854d12ba26245db823f0d1e238424284ff09f62d125dec8a70b1e207a5ddc4fb17392d165a2858f1773207c14f87d4976f22742c7881896bb2cfc5ae4bb591322ece14f87e2976309bc5d14ba784de205a5d2c7c504de16443dc4ba3903216444444b9b8f9616343e24b819112163444e4b3f8b1e2cfa5aec81b0b22222a59ecb3d111d2d563f0858d0fcd2cfe2c68814967b16344534ac995920eda59dc95d11452afe0b986a480db01b45c0494780da251a305c06d0c152a860368b5c92b301b44ac4a7f80da2afa531c06d1541033603680cc946f01b459f407f80da01fa243c06d090d004603680108deb01b437a485780da215a009c06d002526f603689bc936b01b44da497b80da25ea4afc06d12bd04b6036812c8d9f01b4367490780da241a038c06d00e128d640f8591111d1f062f788aa80df162c2bf806f103a161c45287c10f9a1624446819d09a22a3418384ab08f61b9a503c2a10141264620b825f884a2122037c7c10b16161c037881b0f72133c4b8406f8f82161c037825992e61f2a10ac26f0b4501be06c85870b1616243e0825900da1f14037827304be133c0ce855f0ac615d44c8802d14260984597820100e201040bd8215039526061838ada80df1f144458815099e01ba491c00b014121de1cf82f715461b9c424847b07d215c2437c86f10e71e14506486f8a9a0e92435cb550dcd219e2db85b91091209e09f80dc8fbb1a3c30c81b28f83162c2c387c10fba206c1378827127a227242fc2a1114d209e3fc88a7102315cc2a147dd8f8225743e085890b16192c3ee87f91112096440c47f98a92153426084fb131d1f764478259103d1f062bf85ed115628342a682410afe162c40e85890b0e1a3c47087850cd72234452866b0ad51e162a484ff0dff130424246a193521004507466b951a067c3734259899a2a34335859b0b46158412c84988cd70c1c26686a1095600a459e464b8ae6262208ac115014116860bf89d28ad7229444686b9113d135623d856b093200a459d436387a2165a036c06d10de0d8c43985f10dfd01be13985a080db01b413c806f0c96217a037c7c100de01b426c84d510ce1e14335882706c621cc2b9806d04f22b0c43587c1146e2044155829f0ff21f7434b88638c862ce226ac36310e601b413c84d512a91fe64088b8b0ff11f061b188730dff21dc2da8b9a8c23184435a466b86c62e9a1b2c4b915790d8e335806d04f20d8c1b285ed10ee26042f0406d80da1f02335c5f710dd0d86473825480db01b443785f706c112b60c48a0686c301b44378361102221cc2628297053e1fe441387dd041223643478619036217c451a8b9a86c301b443785f117490d7e3358192865b0a54419424f8c4e00e20d1c38505cd01b63fc824f00da1e14037c35f0bea218a036c24f00da150c2b985ed10e501b61278811043e01b40d4836106c60edc42f8a6310d61334256406d81b2248c152824f0b2606a41b0832d00de01b41b2856b0ade15842b385431022087c155883314fe217c531886b095e068c0b5800f0dfd298e0598a6308d22574433416b82d6068a53fc36100da0d8c5d84923849e164c2f68873124608844cac2971065248e12785ed10e615cc49185431021248e12785f510c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c42b6852f017526d64da86cf02a927ce20c884893e3067c255495f964626d44af4275887609d4065859f0ac20ee22c6c7890b1a1e3a4ebc2750b4526a601f80709227244c2c3858b1035266e3ca858b0ef509ce139896493030264373495b8ac6167a38ecbc10b0e162444545db8f2a161c3c7415788821792078cb4f16ad01be0ce85da80a7055c02980f1130216042c2806f12b6097c40d843b057a09ac2f2890f0ad21c744d4495b81e201bc4c0805301b2266c4ad89e080df26042c1805300de1dc437c88d1128e22424c0c0f100a6055c03788ad0ed2260412f88a50876163c40e82bd04d617942b489a9964228dc483821914052606078806f02ae22b402980d91302266e21d8951051d26064468591103a256e0ce82bd04d625441338261087e2c9a4a8c19d057a09ac4f785e48cd717dc40f40bb895e02ec254433188220cc20bdc52908f212ba078c17b0cd61604078887f112a0f444d483ff08022d1a38ec00b0d7d03c633585850b0603c4029871d110e205c0ce82bd04d6099c01489468e3b19ac2c2817b07a61c7440989a907fe100459a881e8e3b014c0ce80f1057a09ac130856904ce00a4053866b07a615342f281390c160b6409f899a8cd7055c0bd8881112e0f3c335417b8e3a05ec2c0889507a6161440d80f11702014c13582bd121e153415087ad028a08fc348864f01be029c13182330d7d1c760ab889701e205ec38e89fc90ef0274373471d82ae22942c7881d057a097c2a685b5053e17943f48441047e1a3c470871d1672227a38ec5b5114a163c40e825f0702283c4248b4f0e9d097e12f85810b06222a12fc88d0b1a22920bdc0f100a621dc12f858512a2205c0ce826b0e3a1e8c0bd85f7113125462fe825e82f709ac15e890f053e05ea2edc5db04c1097e43b80f102ae097c44b4939812208e22a3c4411091097e0ab89fd00a6055c06c825f0a8d21de078805301b221dc4f0819d057a09ac13082670ad208cc06a81390bc921de0298157111a164440e819d057a09ac5a782608ff311cc2ed85708e6710945e545db833a2b2c47245478702260212fc3810af61da418384d1151a0edc3fa844104be21da078c06f02ae2544456405382ae01bc02987cd0fa2160c2c287c50f720af407881e10b6a0e562fb87ce81e3055c02987cd01a317f43e3405381a2014c2fb80f086631064550801105ca245208acb910b9103c60ab87f9113d014e06885f70662045406881570ed2014c2de85bf109203c42ee82bf12f6241c1b7c36f08c503c60688331022a014c2de81570b7e21242b480f1114a163c2c6881d111a10ec2f385470692118c4f9853081e30344198811500a616f40ab85bf10921da4078843b0bce14bc48383950b330d2423143958ed210ec2f3852f120e2802078c0d1066204542cc80530b8220cc46c869111fa16f40ab85bf109215742a5888d0b220f14545881d01e20fcc3d7815909920dac49c84610a2e176c5cd405382ae036402982bd103a163c2c888a5051e2232029c1570ed2166423f854b0a9a078458785e50bc6223421f858d078a2294078837f0a521ebc0388849084201cc029836f066e0be41aa84ef0a2e1fa411e82090d221a3c47e8657072a079c00d8a3b00a116660ab80d9110215f4399888d16b616642de85bf10920bf420c8ad08b3310ec1dc85990afa078415e82c1056e0afc0698907012a2804552874f0832298a399c157110215f42c8881d057a2c3c4ad85670b7a1ccc424495b82ae164440e82bd161e163445288810afa17fc1bf852910920bf420c895b120e0e7c2b789f092b72a9c440486f969e15c208ac0d102ae01bc2fb88ac81e3152c2a68a8481a30cc406880f1022a16042c1858510de207c453888f057a10ec0f0856713ad21be2c285b510de10ec0f082bd05820afc3a3890702aa01c2437c5830a9a1a3644482410d1e23843c28b40822b03440ab88ab022a227a147c3070e9104560ab886e81e30cc4068806f0a9a22bc45182410d1e23843c2895a81a303642a5854d01e216042c18585051e04541e8868d0ad215742da85bd0b7e207c453888f0eda216c15e843b0bce14bc48380d1160629a2068c36f06960d1c03887bd01a21294134468d8b0a160c34687a98b0a16042bc82a10de21ea421d81e10bc20af416082b7103611cc29486df08260e1c53783f1012e040a3d4c5830b02278444582bd0bfe2c3c29484508de315e420f86f0822b04542ae85670b6a16f42df888310b61cce17e86c388320e7a08ac5850b060454346c81f14e2223a08ac5850d1a04540f082bd10251a362c1887913c2283c46582bd0a1a2c3c228c01100261b0a147c0f100de23442c188910df21ae4546873281e311fc0ab806f01b222b445585b501e2220415087af08a20f14147888d114a07842c782bd103911460ab806f115a15e43b3884f10da26a41f983fb0e6a13bc28a82970fd220cc1048a3e8663152c2a6833108a20f445e4868d0bf21ea4542c40b0ca91a362a6868d178e2a12346c68d066211441e885850b0616045e38895110e205c44c82bd0b6a15e42ff85e50a5211045e585130e6a0fcc4d44bcb8022004c00a468d97920cc422883d100de152c2a6889b0d1a1eca5e4c3310bee2f1c1508898978f17f41984bb5854222ba5c0cb81114d2ec60098176974b0fcc47f4b9b94fa) (ReplayFast.packedGroup 6 0x1b621d80cb0772159c1de802d176e078410089b480a701b42c9807f04be16042c2881b00a61e3c06588d1057a2dec11982310d7d01fe036858500a601fc18e80d113c21dec1a387b881a301fc068839502da10ec4a8416d872a01fc036858300a61e2413882bd02da196c5e280c7146d0e56068831d00fe01b42c180530eea1f14065843b0772159c27c84cb07290346036858501a21b3a26ecaef0bc90d1e183804309a219143fa831f068e1b7c22084dc81a301fc18e806d00a616342cc82bd019605b4068454d85ca1d2a18ec07f00da160c029831d0a9a168415e864704da16542fb888e8b43153403685850cd5165606585dd03c1153603f831d00da1614029854d13c21dec21d815f176e118c22f85290692104c36f454d863a01b403f85b50f52160c2a682bd03c21a3218ec06d0b0a168418e88170bf2207a18ec06d0b06168437c80530da6165403f854d057a09b45e280cb04ce0c740bf82d90406274a37cc8870bf2223a369c78b0bf21e4a2d0c06d0b0a014c2ca858d0b321684367c5fd102d168603f85b506fe153415e826d178a152416c82030196168413345998b0617f4443458d8bfa1e2a2bfc01314dd132e21d8bb70a52132a27cc52f059217a2265c43b077a00b43678a01083e215a1afc02306bd01fe036857f0df2014c3ca87710b062244065807f063b09b42a481a1107501fe03686f90afe014c3ca826d0b062244065877101de01fc3e8816d007a26f203fc06d0afe014c3ca86f904da160c44880cb01de00bc3b8854d00fe0c7426588a3098609043478619036605fc41d89a8899701b437c857f00a61e542c18891019609b403f831d01de1dc44cd436f8bee22ba18ec26d057613e44fa407f80da15fc02987950b06224437c80cb04da0c1c03f43138bb61d2a0dfc271033a2b34472416d84e20674133406d80a60c4c3b4879100da097c45285870b1e22b440e82bd04da032c13182670ad208c42f281fd034a111432d807080db014c189879102da22ac036815f1689055e46b881c80db0c4c036889f0b1a132c456816d115613ec0ab82b7106621cc44b8ba51401055e2c68313099622b42c48157109221cc44b843b0b322802036c313099622b42c680530f220c7403680c510e6225c4df8a0080db0c4c0298791099622b42c681bf06de05b4455806d01dd0c761b7831300a61e4426588ad0b1a06fc15b816d063a03bc062809f0dce05cc151431d8626132c45681bf0b1a05b4455806d80da2d120dfc313099622b42c4858d02ae21241b782d900a61e44369847f074212542b5831d037e2c9a38ec19d12b116361b7831309961c74456436f859a0c4c029879104da20742c8888d099622b40b688ab0f0a0c4c26588ad00a61e44136881d0b2222342c6858902ae212406487690bce14bc038887306de225a439c31302da27f218ec4c9060e0be418e41578b7e055a2c6c313099622b4029879104da20742c8888d02da22ac2c6856707721e1621d8b448b1b07845a245898b7a27a2265c31302da08e62f688aa82db0c4c02987910b121da42da837f0a92163440e859110e605b41c7888d047225ec26580c50a8f0a8405144cb80a60c4c3c8803f01dd08e643983130b1a20742c8888d0ed2014c3c885890b6a0dfc2a484cb113e0b642f2829f088a1fa430587cd0f0a235a0b6c88d0b6a22045ad857b0a8e14a423c85e30bc215c415b8499018a0ed411c816d02f521ce189876900a61e442c485b506fe152426582770f9a163440e889f10e6235a3c2c8e30f09132e26583130ed216242da837f00a61e442c6881d0b22223458f80c900e200f459544cb8626163440e8591111a014c3c88b1f018a032448987691656132c30589790dcd2cae189881d0b222c9e50f888c963f1634489831300a61e442c4881d0b2222342da837f0ed203bc58f82c113352c7e16c85e501022bbe222807094e3140c02781e692270c4c0298791103a16444468277143d16362c4805306261e4413689128b130c4c456805306261e442c5881d04da162444680cb14e21da42c680ef007e26f2538c76902b626f42c64a69833a25640e5499b88e6132435c89ff007e07fc038471d911a164440e82bd00a61c743c84913857a1c762c680c30c951b4e15e80cb0b19192e5a786e7033e09822edc09b05c916361368b4f04c515260ad814d00e10c4e02985490626163413d85db15e2057c13a8b5d08761b4c188846284eb09ec2cf85750aba158c0af898b057a09d45018b2316f617fc0fa80c70a6201c41b8832b007e2e322edc58d04f6014c2a4831312c6167c2b1855d0bb62efc2fd8bbc8bb70af45bd85ff04c2179406580c703fe111c19985308b1b014c2a4831314e2163415e826f0bb6167c2ae81e08bb7014c3c580530a9229c4137896316690c4e4cd85db0e3a244c065859f0b46158c2b08b2316f6185c18989bc8a9313345788a1700a6131c3c6826f0ef6192c3c98a6909621522534c27904de29a44c4855f0ac22bba534c4cd00a62c9c534826f057a2a5c5958b1e966b17ec3c94b2780a6285c4cdc27b04de266a2a3c5b5070226441cf83071286151c48a4b0382e21b9a550c5170a1e2122126c24d110129c63bd858f0f1d29be00886ec94d31dec2c887888a9326c42a44a3b8022004c35445dd8ad2159c13185dd077128de0ce827112be)) (q (ReplayFast.packedGroup 6 0x3741b58aa510920dc43b480eb03df16f42f2890308ae2822075c76912f503761c781ef01ba118c232843b073a0c5a06ec13f039203ac06e879083df0c8418f839d061210ec22e40dd900a207410f8b7f01ba1ccc01782a5063e276418441c7871e071c5ad888d03de10ec1dc831108c60726073862a838f1da40e3837106d625ec0e4845902be056448385e70a5a2c3c53f41c9838e0dac552884906e212c44528805103a1da44bd81c90f9a136c556820304120b643f4827f01361be20e4c80509ae2e4444f88d70d1e238446741c787420c2425888a5100a20741c787dd09ae2e4444f8469038e0c6417589b10905071e402881d043e1da401780430392071c020879116fe25ec41382d88fbb0e8418484b1114a20743e684db03120bec18c802f0fba235a54ec4fb1247087c5ce42f785ee2cda481c5bd15391be63b489348d0b1be40b882e48a3314643a1880710021fbc40187b7141216b427d82270d0a0fcc59886968a33202c28c881910361ee45dd881e8a33146445e897f0f8922f648188d711162e3434445198eea240c3c7450980a6160c3fe412f883604a42bd85090a322024465812f09de0a5c14f833f106e1fb4271850d09c2088445182430d1e238459c88a9131222b425f848d05d60e7c56883850d4a05f40b380ba825f106c2bd894312fa0dac1cf8ad1025d1466491841b0af6232c28c815f154e0cfc28684e1117a09dc0be48bd82be106c2328371117a25ec2f14923883615ec1508bdd067e2f6c15f82d1124628225eec2a1083615ec4a18bd697b7232c27085e28a33106c2bd85190a220cfa5ecc4bf11852f5e1cf83850141142620d83830e720ccc194812911960a7c28d433f866a004c00882e305ce0e7a106c50903ce0cfc24641b5841a06d25eac39f07e617223ecc4ef0fb12ea628f854496b304e45ac80d496af0f2c4ee4361844e29941b04b2d80a611a425b8b2d1459297652e8ba8956708341028932871b1aac36341a38e7205c40d1412f88ba04bc5ab428d851a2acc587428d88722eda0fcc00f08f60c1c1c641db851a07e40ed4bd387a6165a28bc4bf0b2d143e28b850f00212f4629b866c979f090c49d85570dfd2f3619483330a351afe1048ae48d531afc25a86a8825704ac06a4bbd8f0222345de8790979316fc1f84aa982ce2aa2091c1230e451b2e390861f0d9518ae095862a8adb06744c2856d09552f1e2bb8a3c978302cc44749fb846627ea5dfc3f3008e0442563cac711ad2ef61e4889696d3253459c46338c662da25d2c3530a392e6e053873283df22345ad81ee972f08cc3514b8d91d62e2a55acab511ad2e0645f88d710092dfe05380b3111a2d6c30048f78b2e23dc3964b5d848a20221f4c3e908952d5e1f3844a94232d5c2b98a1096af22ac2ba88a0968f20742b9881e968b20e44024927924e165a4b5c3f312d50c5e184831681ff26b407f4b418de21434531480b843e08844054b35966a223233ac4430bc906be1228675035d2cf62de86d882af055c4024b35900a25fc40e4b2b858a098228cc41f0a321cd2593c9430a262be2461c8c311bd13ae1b88464863712c418d41fb89d607ec29846c5866a1b1258fc37907251b1600886c4932f060c4cb4b178f62108444c4aef8802043a567c5b50b8220d2512c95d11250e561e283a1072a2894519411b82362e5a566c95d10012afe46b83c5156b02cc5634ab191ae10b4344865d0e192a8638686418c82235a54acaa10fd10fae1ac8ad710b904d61f5813483bb13ac0ee4a6f8456074c0184a6d848a1f4a534c8d710011bb600586ec946f0e7c50ec2f716790bf62b385b70b720bf250ac5c50ae1281608480a093e710444f9464b8c96229217ec2fd073d26d64a68a2c91c70094011849e8113047404489b48ff3042405246c5802629522a5c3770a9511ae2c788e286af0d5c362401f803e11aa279c57d0ff1137e27984de91a3163c46849c78782271a322c4d10c89152e2a58a6c8d8b007c362461b84d629a2235c0750c350b86170846a89bf16c426f48df80a6237a468c4b711a1257e138895e92ff16444bf44ad8b0e12b23aac05315691cce029875482ab05740aa43bd804a0ef2391c0530e451c56029871483ef106c399416b83ee05aa4d1c2710962268c45849f18aaa0e5a4f4c27d12a92156289885493c30b6c17084828d8b00dc36240f1921e03c216ec2dd05c2126a4dfc227106526d60108b7e819f0e2406783b8935326ac51280e08c37005c30d499b85c20b6c245884686f708941bd4341867a0d024c7c7ed01362afa4c6c9ab0d5e0c124a8c4b513191c46178871092270bc4488c24112220e6247ac23711e923964a2869686f70dec32a48e3831212f4250890906022b3a468c189140921ce0c4880c90af235c3fd4733882e1cca308c61106090d061a0848c90532874255448985e212223d4c5ad162d1e1652486250071026604c86a48e9706743d146f9808624fa36fc0930ae11b4e2a9854f131d1b3e23a84ec8d1b0914401466b88d212dc54a4347868e1c82304c56f1596185a2eecb390fd9168604d86e68b332ac446c4347922e0d1a2cac401080516360108025076113e601389a889971c2441743bd86b228521cac021004a26ac3ab434791b220a218ec8d91069097e46c860882db077c0bb40d181321bf203fc47b13e1) (ReplayFast.packedGroup 6 0x47c44a835704b107be047811f112a17c40f788a8811b047c44a808f011a222c17e887f0d0222942fb88a70be222a424083b1059a07821d8c5f7114e023c08f889502be200c3b288a9090210ec03681e108c6206c152897b0e66020c56a408d811a21fc17ec2fd0762229a17ec331114a15f4047811f112a057c20d82fd1196117c289850d09aa17c421c88a8876303ec198c681011d0236047808d0d022292046c803071e02343e5824510060f0c029830d917e1c641d8408d823e22540478277061a010c4528497011a17dc42f80a2861b25a4047428d854a2e6a054c3330519023e401808f114a1e3c02980a90f960c3443f83d106620ec62628596861b0c341d888a68153023c452825901520ec604788a5023e22541abc5f1025d09662fb88a6815321fc12c878f011e22941e88803023e225402981750fce0c34453857906ae17c42cb824511520a84240853b0a821a4434786f10f5a23f432b81e303ce0124025804f0152135423a850d0ba625ac5a640a9900621a4425876307ae02a428c43578c02200a186c08f01f50966401878f113a023c45283d100a6091445f87190a2d03ee2fb88a4811f096407d88a7011e2df4186887e811f023c43f80fb114e0c361d8811f112a0d5c07d88a70eca2574069830d057e102c58789030f5a13540ac897c811f03ec4538593023e22542f6808f11510ec62f688a886af0fcc07d88a712ba0c360d48803113a2e2438740fb8ae603ec08f889510fe2df420d859b061a0e844b182790f960a5c418881b0f1e200c09782ab11790c36186887e81f703ec454857312e6150c40d87cb12ba166c44e8b89053e200c3c788d70d1e2384278863f0c321a44327868911d6087c08f805310d2212c3b187e708a613fc35f820905da0bc42428a73030a06dc2a78555006e21041d883570bae151207dc11f112a25cc2ea896301f62d0a229c6790fcd109e4c183ac8727010c06589b312a61522159c0c30261047e2fe88a5023e18443c7411f8bf6229c2fe88a50ae618ac1f9880310d2212c3b182b3023e21fc1bd868b0ce6109c3e584530d221a3c47e88e107ea0e4c1cc85550b3e2574137889d1712206c17882ed09e21bfc466853f03022b92229c5731006235c2a1881a884f17ec45385fd107a229208fc803048a17d42fd88a70bfa22942b9862b053e1f9c21387ad028a0fcc34486910d1e23ac1618619021e200c434884b0ec625742cf85430b36227413c881b09621f2c104811e856717f445285f50c5617ec453857307e6200c434884b0ec60f3c229859f0a86166c43f8279103612c426984270f9622743d688d7053e1a24348868f0fce23ac16186190412043c08fc21f00a626745728a53006e0614420811f056603d447346c9853e229a315c62b0bfa2292315c62b0c2202942fd885e8c231844361c57312ed1a361108b768c5718ac2fe88a50aee166c4c585430f1e0f24186c88b07020c34568462b8bfa22942bb85fb0bea229c454812913160a8439a878f0f5a0514315838115a2150c186859a8c571e3c401888b156a206c13785ff145201ac0ff8a2710750c361868ada8c2317ec45344dd92f61372300c721122e236428cc297106113ae0298b0489cf087c5bb445b8412294a071c14301c51166057814101bd07be21d876502be0554500846312f61a9c1a481ef09a90ef6031808116bd03ee3e588a912ba22743c7859310d2212c3b18b89041213fc13788031036023c029821f10fe09044e986890d221a3c0c0818511d6193c30c88e1133a294c37f84f1091a00dc420854f0aaa0bb41d888e712660acc07d89668763047c08d812512ce0e441ef88cc86a310b41de83b086631c8448b868c815b0eb41d580ad0c210c7e0a280e4862f0a9439142f7815a2632169c35105fd0b1e02982210b5e242a0e3c20904861b240f34135871203141dd41138b5e0a2401880f301ea211206ec47f02f9034e4838a08811f04bc047857712ba24945b984d91316034c06e841d02b22a9455384eb08ca0cfc08981ef0e861d843b687470e762a743b24113854a25ec00687430e8e1cec45e86ec81bb023c492812f09b2262c06988f916e625742bb80dd0e8602841c2809102260a9415b82bf05a614644194113961e03ac17b86c314fd03ae2de84e70bc5034e1c087490c020c3404680d3026e071a06ec12f011e25745b9892509b203744c58053043e03ac3c988a10f9e229c46b818912321a2418088eb0e922f0412a40eb92ba014c4c5892509b212c45b9857701d61f243e587250eea11a446b868f118a23843958b3909061ed417581130e660a94163839f0ade0dd42b383850f5217942f18135106607ec14842c787e617242d681cd852620ca0e3c5770876078456885bd0661044e05380b30f8a0e0430040eb81d6087c029889d0f1a062446b868911d6279412a82a5014e02cc4ec888881d713ec46b868f118a2384395848d090a0bac2a785c907e62f5a06ec8190fde206c3dc881f129a2b7a047c12f11562014047881d043e1da446b8689118a1a7439580dd054a25ec15b837102c220cc23285ad050e0fcc4f981cd0fb2172206ec7690b122c3c4f9884912fa241c1d1837e811f04bc3b481c701ba0dc41b5831708b61164483806b01d621242df83831792023c0898103058e1792075c52d01d6179a18bc12f038e))) (q (q (ReplayFast.packedGroup 6 0xeb4216810d16011dc613b800b116914ae178807883fb1d6c44b84c503521e2c02988990f1e226c09487710e42165c45a87a9057a09b4065896d04ce15bc11881fd034a14aa3d4c053098a1e2c3b887210b2e22d440b82a111ae1a3c30c87a911260a7c3f1878502fe062423d47a9898a21ec3b880530e42165c1e188d70d1e186445a87010f5212bc09a80a28f5319b429c88d08f4715e428687348f431cec2f2478f8eb617c444b4785841206c23b8c9170edb23643b4c29710591d9637c8bca8eb722642b9859f12ba1d943c588930eb621845d382790f8e15cc25281eb898207aa3b2c8930ae62ecc4b48543094a1f1c54f88168ec70be42698af6899b09e426646c190c61bea191c279064518c63c58b3909f6210c43082fd048a1a4434788fd0c32195c2d18279174e1f1c10f84c10dfe08244dd81c7091a13dc2aa899d041a0fe420583910d8200dc3188a3080f3062410f805304aa2794090866d036607b403c8baa83d70624234821f00a61d5446b891913a602cc05786890d1e0c0c47686190d6a07ac0d980370c251d8610c89ae87270e042b8400b80160e4a26ec00b09b9068e00581a281a7002c0694679801619e22a4c00b0a91175e00585d68a5f002c297460b8016182a3aec00b12b11d660058aa28e97002c49a474980162822243c00b090d1d1e0058a548deb002c37a42e380160b8a174c00b05d10cbe005832e8e87002c4b042e780160b9a193c00b064d1cfe00589bc8e77002c4bd41e18016241a038c00b00e10556005843b03c205544bd471d82ce06922a9c30314b102f601080bc892b2b241dd40fd881600141218691118a23f439580fd0b9100162a98559000907ee24a8a1883f312540fd408d83f20232383c495145115b62b6808c8df32c9c04646ed96660232364c98501191ae63a5808c8d5320a404646a7961a023233cc71d0119191650b808c8c5724a4046406f80de0232147c28f0119186e24a8b548b13162404646118f7a02320bdc17b011913ce279808c80ff01fc04646018c8a02322ebc61b011906fe0df808c817702ec04645418e0e023229dca13011914c624a8b888a5f251c046452b923e0232294c7a301190dfe1bf808c8a332dd40464517892a1a9a288c9ff0119142e510808c89b72be404644d595ba0232268ca910119133e5b9808c899b2b0c04644c995260232243c4870119131e546808c895f2a0c04644ab94860232254ca7d0119129e520808c894b262404644a38fea023224cca1f0119017602e808c88f71ae404644798a160232239c4990119114e263808c83430684046419b833602320cbc1970119067e0cf808c860f0c1c0464409894a02321e3c52f01190ec6294808c866b14ac046433188f602320cec19d01190c6e251808c861b133c046430989a2023217ec4cd011909d6264808c834b12540d24265892a14c20d3c495034d05e6257808c823f12a4046408f89560232034c4a70119019e24a88b080c311e4046402d88e60232015c495061100a624a84da801b24bc046400b801a1cec00589730ed100360058769001a25743b0400d88fe00340d481788017002c13a4027843e2e14120400b80160034030802d0056009c3a1821f0be21a940bd808d00521444286873f164a1d82014c067004e16dc01485d280cf002c2fe875d08360bf2013c027066a0034005806700d20b5c1f08413002a09941e683f300c2276c3a14027801a002c033806905ae0d241a6841f002a0f3401380610b0a047c2cb4027805a009c18d4069882e01a2033c067011d0bf617e80a28053002c0068061005a00ac2af857b0af21d0c16b8029157a12c425586a880cf002c00680610b0a1d0c033857b0af20b5c3b084bf156e00a61e180290eb1019e2fe875d05fa019c005829702060c3417e84390e06279a186c30d05a21cd42fe875d066a0d2c232430d8b6a1d0c2fe875d00160034030873509de0a5c12381e1161e0cd45a0834b0ec22f6420487a085fb0a8413ac5f70ed907be1fc8b1e805300b401481ee84cb00b4014837506ee0efc3ac41ef8ac20eea08fc061121a1d0a07dc221078e237a034c42506690186006800b00c200543a380690d4a0af45e2826f0bfa1da2034c00d001601842fa801480c31d1c015802900c215a413482cd16450186034874700c217c4408876880c3003400586a500c21d1c07d8769057a1d0c5e281e100a60884135826d0f4208fc186873a81f700ac014826f057a099a047c5f10ee101a63a3876d00d203ec0158027005209b413382bd0ee217ac2f7808f0ed103ee07d85f70ed103ee015800b04de24c42b18542811f278c3ae40698eda1d1c015802900d21da4137895b04c901a60068029001617e42f5875d0d4a0af44ec40618e8e01a40338061134e00a4015822f056a09a2046c08d0fce1b2407d808d0fce023c14f829d114e1eb40f7840b023d096647e839683df0cc444e808d0fce0a7c45382931062200c054c4fb11fd023604780a9114a023408fc98b10fd023604780a9114a09ec0468963114d023605488a5023e2254046889d100625cc3e5820909fe023c57884b101b221a442585ed115209d440d821f11ae071c4dd8aab0d1e0fe403a801711c21e12054c25903de222c04682fd10fe22c45d6811f112a023c2f888a902be1d944be80d301520afc48184d485fb) (ReplayFast.packedGroup 6 0x1b43c188dd093501b625c835d06b2014c036880f018209dc3df818909421c0433287850bee14ac3ed40c180da203c0af85f110ea07042348865035e01ac03182c105b20a340b881c30d0e0304077428d84360a7c2fb8870835f12e40e08557035e0b6430586f50f7e00543ed41af851a17c443a81c10aae0d741ac81af054a293c3d487be835f0b64101860b0f7e06240d7406d82be17c443a84b9038215542ab835b06b2014c1368a03040615b43df85f7047a21c4344868f00da197430c885d076606dc053802f092d15b615e89b7087e182a295c29f10e1070602984b9001a1c0448b85f7038221c224dc4b900a62f4c1b185f70be2001c42c812f10e1070614b88d9104900361ac835d0935001e0e087c7000e17dc44b87ff0a56205c006895d153a224a006c0070bee225c267800c8a57001c00685f716fa225a006c52b105a0a4c006452b801a2a3c43d87ff000e2364462872b0bee225c2d6894909f62892257c8d70d1e186434488eb08d212dc29586b688fb0c1c264800f092907060e08973112d03ae2df80ea801b00343ff4443834a09821c6c33905e60e341b441af81de00bc0d743db8612010c2eb43b58ad22dea006c00d0fc6070444b8a25102e0ed4003850109620bf426c8b150f8e1bdc1048b9d0cca06c4110817f172a20b21dacba70b450e961a6834906410c8e021817101361d0a006c21f000e1f8c280800d0382225c4ae8893047a1a3c4708631119e133c43d41fd8aea166a006c007001a17dc44b400d8fc607f43e388d704121a3c47083230aea09ec2ce800d09622ab2191c0070fc6224c335827d84f619120fec27d03fa0c8c44941fd800e087c0bd83a5162907de13b89a0838317dc003417b861a168a09ac02d0ae1001e00387fe804f0c1c09a4007913207f43b88027000d03ae39d867500e1037654c848c804f105c2dc8333065215ec0e0851b0ba5001e3b887e303fa1d6c44c800701d6205c01387c708fa05ec03080dd1126143413a860e82f7009c3e38817112e15ec0fb8bcb02f6224c1da82eb0c010ed644b878b16ae2b44443417b8af604ee28984aa804f205c44b8b010af6014c2da88d70d1e22fc4708719004e165c25884b9097e224c37c84791795009e3c5878107960e0409b813b1672009c342413b861212bc25140eb912e1f8c02980eb0f8e04ec5de8245117e1c642cb84b104d62c0425c82bd0ada2b2c364413b870204dc29785b71602110c2ff84e107b608fc5b5889281d728d407541378af604ea075c897026e15ec02984c50eda22fc38c85f10b2e226c3c0838101d604ee0fb8a36800f1dc444c81fd0eb604ec1368897000e1f1c3f184c50eda1a3c30c878502fe2c0415e8a3504c104ee40b821f047a22643ad81fd0ee2001c3e3847d0fc6225c3e3868f0c3215ec26282090f0a17c40db817f113604a4017837f0a9219e42e981f70b120ec40bd82cd027617841da80ee8cf319e45e58a0f02f919e6270817b027617841da8529870211ca23ec21f0ee21f8c3ad8897097a00560c48b62800f001c50e800705d609dc3f188970b6e005439888170cf206745a9882d044213cc44989a308f913ce0ce84f3070a14a2398c2eb0c02224c23c8afc8c03087c25f847d89fe1d9200ac007112e11f400a881688fb0e742db847d09c217fc57e447d8b6e15ec2e940158b6e15ec44b80270ba60e74003c7e3112e1e3c00381f7002a205c300802708f91a161ed88928c0307dc3c78b010762180409d45898b122c02013c4ef0a1a009c449447d87b6224c27f8026864f29bc0894015873607dc2bd809b002a11f43b4407d8c160b62003c8970fc609dc2bd8007179601f440b839f070a1cc400a407d8af60e7c1c286851126005427f807d004e2c041d886ec800f225c3f1878f0f5a0e141c08327065609dc0b8889309fe001c03e88170e63243c09bc2bd15f901f60138308800f13fc003807d102e035c013806b026e04e437685e50a6501f613b8195121e1d7415c873f12f2152403e8083135d001e13b8731102e13fc13b80270dda010c00387bd8a9203ba3d6c57b073d1e3e2da8afc8ee30a7c44c4769846215c23b2c3a509191c1e2bd85b9158111ee486836283fb11ec3e3875b112e07f443d8053098a13764d6836288f71d6c44b81fd10f6014c44c84dd102e087c3c78707054a235c4bf8689117e221c475871904a20d8c0bf84b9097e11ec4494707843e014c46b85b5117e1c1c38c888706c612c425c84bf0bca162444984410af21d92383c68911d6197442644dd8eb6225c0fe887b1132110c3b482bd0e0e084426e47698eb61e3a383c26b07a2014c16c813f047e1a4445f864f0e32037c1b180a70972067413344dd854209ac30582bb1602043409c826709ba0672221c2210ed107f63ad889711321e2c0fe87c704ee1dc430582110886205c1508679018e2bf426ec5b50bfe252c13287070ac62c7439a44438ee2182c1088219112e014c3c785b50582137445a88d7117e1c642cb84b1097212fc2c488930bca15e422187648ee309dc3b8881711ae1a3c470878f0b6a1ea414f82d90fc615241bf8b391126010c26b80070bc51ea613b82a50e66029c15f873b0a9200f4077478f9602225a3b8c297105a088413b887b112e1dc43c782d9057a2c023c7c0530a92254c05380cb110e0ddc12186890cba)) (q (ReplayFast.packedGroup 6 0x6ec01e873f04cd034615080d08fb309c416c8afb0c151f2e2d088808f8f20245b688a28f7f1ea43d6c23911591ea62f8836e8f47227c3c7c5f111451bc62fe85f511590e4e02180a0817701842708393017505761c086f0829f05740a7807085cf0e14173478b86e201c23c1c15d06e2001a3c0c371083d1dc602986170962272a3b6c371086d1506198819702a90df60aa854102fe029c3ad407780ee118a05bc37d016e0eb23b4c7f1052e201a0a4c0df029203823b1c26b033a2d4a293c5270a89154e05980af094611f433b85528ec30bc44f884888dab1b5446b475d915e0a5c14f883710121fb4110859b09a60bf459288a28eb7014c4cc41b5806e06d2330c3cd0cc110f61c08890825b26cc065843d02591d3646c87088d7315ec06085d28a4314845308b94837f06fc06186b880bb05fc053805c8e93104c14787128e63108c1a480068e3b0a3c2e940f581ea03dc30646f38272108a378c35b076d1b360a8816100e11aee42b88128d6f23945c5469386b61792343c15f05b2178c15181f50436021408b841e8d0b0f2c43c4679819609b40af80ef0c1200fc39f896c8ceb0e0c20887388cc3130c46f46398272112a31ac5bd0e9918c617986ab0a55188e3d186c4889f014c110823f0d1223ac532844f0e5a2afc47882a7029301dc0a4461795ee0bac3798398895f15e40898aaf0c2e05cc08985cb0b7216dc2b284d3095e2bdc00882e28c2f16e42db8bb1095f044c2e585650ec5003600684ae864f00341934079801a01e20f5c00d03d50d7e006835e8c2700345594361801a0d82306c00d119902260068088803f003400f42e1801a0b822a5c00d0a9502c600680b0829300340a44601801a1982158c00d0561175e0068a3e8b9b003449945bb801a2922192c00d06490dce00683728b130034309456d801a18e2297c00d0c69017e006805e875f00341d7452b801a1aea251c00d0c1911f600686cc88c7003431143e9801a23a21b6c8dd06c5044e23e81a90b9604a42dc85b70b7615e414f8bb1093620cc402822104861a244758113103a21cc2554113853e16dc2dc847d03522ec42e585790956118c24d88050b7620cc11082a10f5e2204121869111fa1a2447685b70b7211f40d4829f176217342e581290b6a15e4089826d00a6159c2b282f9092612c4291836d02fe1c7425082b903e60c0430b82d9111a271c0af436d84da15a459786bd04c222341f4873f05a2271c1b684368227126c40285bb1066088415087af04861a3c30c86890d3a0a7c3f485b70b7211f40d48bb102ee17342e581290ad215942bc879102260b3416a82f9092612c410487850bea06dc0bf81e1005e09a45ac8436822700341108767109e0be424984b104121e1452981b702fe060c01b8261054a044a23ec12908fa17c43e64177801e05da23ec47d0b9615942bc82f91699126e2f8812888fb04a42f8886688f32dec061864a88cb01ac41144638b6e16e409485670bea04da1f7c37106310fb61f683ef0ae111860a880708193010c0af80ef05b20324305445f86e20584003445d87120b9a1f3c359083d0ece1f083e7073d00363fb800d076621c222bc275005a183a006c00d0fed11360af841e88930bf423e444789fe2f6221fc15b0ec1002e136800a887b01942a44429889a10a221dc44d089110e62268446800f118c003443788c2001a211c45f000d108622e8006883f1194003415d82ba001a0b0c161000d053e0a7800682a30544003441d886e001a20ac415000d104e209800688231044003415f82be001a1b8c371000d106e22b8006883310f400343eb887e001a1b5c439000d0d6e21d800686b3106400343578842001a147c41f000d07861b5800682b31074003412f8846001a060c41b000d01b60ac8006801b0a3c036886d001a17f400380c1096217c443a848106fe07843a483f3083e104c09783b108062edc21d885c81830034036886d0bfa001c14780c10f7e13142f8887509020dfc0f0874907e6107c201885d082604bc18384a2851f01b443688590bfa0d5c003413b8a1a183a069c5790275030600680c100da21b42fe80070be221d4094837f08f21bc40698413025f004c0088686818301b443680c1025e01b42f8886c82ab0c1c047412f80da21b443a812f0b6a216414783d107861e0c0aa885c851f2194097885910ea16d4036886d001a0d6c029837f097e0d643c183630e2e19741f5852f051d0d66097885910ea16d41ad835902aa034c42e83f315750ece03685f710d90d76029859680db0d74137880f07661e0c036800d06b60d6402984cf10b2125c42e83c50c822b5a24bc2fd0b36157c2b0847c876709ec1aec00d0c890a362b984a483831a3c31f854480db09e40bd800d801a1efc0e0806d12d221b2006c1c1001a01b4436835d051a275c407895d10ca070e46b8a2f11a1070600681c103850a36036886d06ba0d64269828d10c9070e2fd800683830034036886d038615d443281c106ba0d64146c4fb1659070e3c1800d00da21b40298543101e087c2f68543101e0d741ac88750b36167c25882790f7e062452784a1054a1c0434d8255014e02cc4ec885c838325cc3df41af89b227a2006c06d10da21c42b9859b096201b4436857300a625744328469001a150c38082970d2501b603680c18bfa001a036c1c10aae) (ReplayFast.packedGroup 6 0x12c42c9855d168a2c4427d85ed06ee20242d48833056e23cc2f145a988d2163c2d682270ab61a5c37d8a9a87df164c2cf855d168a17b440485fb07b90bfe1378963100e085454385430aba0bfc1f785ed10110fbe15e85fb0d250bfe10a84d904de258c26985430aee15742b1802b0a82202415e85ff14ee179413081ff027201c40d28265001e0cac19980d505fe10e427c83ee8a8317b4403452b900a1ebc44084cb96ee223209ac3e3095e0a5c09a816912710a7614e80f089030a7c59280f088c30a7c078441791b2132a1f6c5dd11450e76149829f10690e4e25f848c850b018c40e412b87ea1832078c41702561f5407887d3043e0e4c3ef85850fda14ac3f083c306ee0fb43f5848108c21e6446b8b770caa22fc1f987190b2e0e743f285790e6a12e4142837f01d60dac366876c8a571fb41c987df07da1fac24080f10bfa0f761ad869308be1cea1c9c3930fa50f6e17d82750c210e4e09587d501e2087c20b87ed07b61f941ee82a10b6a17f406086b909de2f3423b837f057e2e7434987b50056240c28d8137143a07841c28393063111de3668423083e0fac3c543db81e20f6c07885b50bfa1ae433a8284846b11dc11a8570891f16a42d5852a85d3161425e8927056b161425e891a82570ad409587d305d21c844e4891711b21f5c14b82950fd6102c3cc42b5856a1f4c029826d0eee09ac3da80f1025613141b1443f895e04d2219c549075b13e44d942b588660ad455489fb0d450ad607885f1056a10cc174843f08c20a8c07887e10b0604ac36b83770fda0434554842d075a029c5cb8a7688670af421942e9825603c41e883cd05d1118607882a107b510fe078829707b503ce0ce830901e504ae09584338fda105e2f880f087e308c4583412b8fbe04ac1f885b507b90fc607883ed0fd604342ff85fd0d720dac14284e10a350fb62fb80f087bb03c41edc5f70fd504ae09587de87b3182c138412b857a03c42fe85f706b21fac2da857b12861ae41a5839f083e0b540af812a873b12fc078431586121502174c3c30eee19e43f041358af204d216bc18915be23bc58942b5917e29b2124c1890eb506f646b86890d1e23b430c88e1094a23443368537145905be1248a8a81e31fa407887eb0ae612943f480f10fd615cc2a187d50b36167c0de816e850b143442a41bd8fd209e43da81bd0fa503c63f480f10b46136426982fd0f6a1f9427d89b50fa503c63f4826f0faa1f4c10f82790f6a03c426982fd17761f92078c7e912ba03c212dc0b30ea903c63f4827904de1f4c12d87d50f6a03c439e81eb0fc9096e02987d501e203643f484cf094a125c3ef855f0fc207161bb83c50166235c3aa868902fe19744cf808e837b03c439e81ea81e31ddc3f486c301e105be26987e481e31ddc3f4827b0c8a07143f284690fd61ddc07887b509821fa40de825b0faa19e430d8adf0dde23b40b785430aba09ec15e85210d0d096e27d89230fa507163bb86810fd106f62fd87ea832b105c1ee416f8bda1fb2078c9690fd1039e0258049014b089c19340638f9a039c05280f1032a018c513826b02dd06563e68285032a066413581bc81e309ac15e80f082df2d3c53b40a58f9a039c0b781c5050a0844455829f014904ae2b78385070204ac13140a5814a08444558881100a1fa4378857b033209ac0608271052e096c4198b29113e12bc2e98af50706123c2b840a5814a1efc05288ab03320ad2169c33304c90ad615e826b05b217ec36640a5871e0a84052427184e2118416c428582de1f345a78285056a20cc16982d7113e135c07942d7900a2ca450642d3857a1eb2142c26b04c109c60b082d8842317b445641c58f9a182c15d826b121e086410881bd819a1b9a0b7c16f0f9906e619882e882df09ac0ce8309169203ce13582bb0e7e182c4d240e987da0fc2073c16f0f9903462098436813329441ec83730865024e07b80f30b99002e00580e90fb5002e049827104ba182c0b7800b073a164c073809880170e74061800b071e028c0af87d90e7e045c3c0409985b20af43784093838a096c15a82bd04e206e40de819500160e3c0b782d3050a024c04c85eb01a1024e0b785930146024c15184af0af215c4378848f08ea174c147841300210b4e0b7829f0f5107160cc854905a5002e00581c485a706e413882d884bb0aec49641c592821524138839d15f6182c03881cb04ba196a005c16f0b2607140de800b05a6026c16b83db062a1bc21edc3db001600ac18c815f06e21f8a1cec2710f790c5613882bd04ce243c063832f0fcd0b5e138809b05c60c5416b839d057a243a1cec16f0b261bc216bc15f073a107a169c2710016135c3fb815f138a0b5c0638759062a0b4c17f843f06520d344af844b086d1fde2fe816e85af09c41ed816f001600ac0af89c501860c6416b837102d2257c3fac5f111091f9e15e8271136e0b6421c815e82df1f9c0b747bd92a61ef23f3c3db04e2010c00584d915c624f4015819082df1fd404f87f50fce2014581889f07b611a4005888d11020ddc4c0816f0fd22ce437787f7057a0ad445682c710651fde3fa898104e2243a3fac7e70fea20cc05187e7100a0884581889f07b60e3c3e5816f164a1fa23fac7e70dce08bc138816716560a5c3d647e784e2030c4a9854913891f8e39f87d88fbb17b445047db84e2))))) (q (q (q (ReplayFast.packedGroup 6 0x187c48484a1117600840a341b3831212f42c280b307960dfc4c3890882bb17dc08681b507a207b40ae84af036621e41ee87f4836712bc2bc80c1036617c433a8739112215bc507862283670304570415d821a06d41e881ed031212f42c2888f110619d4570857d07020d6442d821d03661c0425087a9060205720d9c69b0cca06ca10ec21d0c6a1ea20dac4bd021a09a42c285970e2e12f40c481b50b0a23ac47684a1121200940d88303015e08141ba42e984fe0b62134c4bd0b0a1692114c35910b507b608685f70451051e05781b103da0c0c35a81470b1108a62fe8189097a1614134846911a22a7c174870106fe03c41e8869b0cca08a44c981b5053e214c441888f0f520e041ee835b159e0ee4053836084d3228413482b50e02245c534437f91da1c5c2c283cb0b2d09a60c484bd0b0a155c13485f10942293c45181290e020a9434d869304aa02cc4444269897a16142c9830104d223ac38b83630b2e21f43d183cb02ba2222134c3010aae062425e85850b260954059888904d206c430c871f06c621f40ae87a284d3082423041b384aa036c0d9410d821a191a105c3070a1504362fe80ea81e7082c0f340eb8bba1e443bc80f30ef617fc2ee879101d615e43c684bf0af61e1c2ae8053121a165c1ee89f681e71de4075855d0ac619243ca82bd01e609ac59083ee81e703ac2bd87870bba1e4432487950c4227dc3c4810d085a0af42bc878d097e158c02987750b2e1c5c390865d0cca0164053826902fe1e14230406f81e601ba075c61b0bba1e44075834d8936174a075c61b052e172c3be82210c921e541a6878d0c3a03aa1a6c48106fe11da075c61b0c921e542e585dd0f22014c289850d0afe0dac075859708460b44349834d13ee1e1a075c36b09720dfc366876d01d519262ee85f10f21186e147885101821e1c1f985dd052e186c3be462186b6043230dc2210f2208fc34888fd13821e243c883dd0bff17c43ca45dd92c60a7c07887790ae6150c3bd82790eea12940c484bb16c906562bd81948b57245c12282fe83170a9c0c5871488e322243fe888d13be2052194c58112a1052e2b68663029509664468307025a032c30480270c421a9c3a340e1898a0382108c41508e1038619480e1038f130444f413588260a3c42440e181c2084412c80e1115a22ac257847f1422213c0c48023048e04d414b829f09de20cc07888050542089c15588d90f5e1a2434e80e7038d096623f80e1115a12c40c4817f0b5622042b58377100a17b44558a11095e2bd426d85d305d60fcc12282590d2116ae07081890afa0f6c1ffcaf50f7d0116022832081430244050434d87061ce2194c18908a616aa0b9c17301e103862d580e10312114a0d6c01300220b92070c189096205fc2d5802d023e0ec423f856b074203843c881ad069a0ca445583ff0a570e0c4c8873887ff201410f82a10a5504d609a85d28653171c194837707820ffc4ed880486530ca4440857d07b614740b987ca869b0624258817f0b5600b408f80e10f2206b41d8884901a627f20d6c3c70a920ec423b81ad109207841a6800707d613e20d6c5bf06d61772070c17f0b5611fc0c4856b0b2212c4016811f078e0ec40478301035a02cc070861b0bfe220230dc57d07b619d423b8353109103860bf85ab08fe06242b580b3035a0f240708b810c9916ae26085aa8c2b26043d745ff878a26a22d5c89f031206b4258817f048e06a4267887d04fa1e3424b888917460f1405984a50abe023c18089a88b53150c40f458f96e22d822a0c29f16c603c226fc39d01e105d60ba80f0834f25e40d3434d869a0e9418d831888e311c41478b1688e3216c09786b088df11bc26f43ef84e20fbc2f2412d8196158c1368b7b025a00fc39f43a3844e0aac018430b85fe20141e983cb0ffa0f443fd83a3061617c4404430b8af60304568835b122a0c2c21043a385fe20141e887fb07961ff41e9854110120f742de85bf0db20d641d140bf866a05e205ec0bf017a192423881830d2a299a24ec471030612722adc50b09c201a2169c2d3087107360e680f08aa729e43f8452585aa108a241c42d07e6108a1f7c3eb0c150a4e14980f0808b011420f429989fe0a6407842ff85fe2b321bac67709450bfe1f782790f6e16a417f87ef06ea201c14f8a9f01e10dd61f782790f6e16a417f87ef153e03c427d84690976163c13d87790b2616ac58887fb0a4a190c24182eb039a1c9c2d682270ab60dd45ea452588d212ec0c4858f0fe61d042c986970df619cc11484ad0a4a06d44c988090aa60d845bc85fe8b570fbc13c87b70b520bfc3f78a9f08d212ec0c4858f04f61de43f9874114f617b42d588090d2e1bec33982290a4a06d44c985ff0aa617041b087f08b571c9c27d85ed101216ac2d385c88b5716ac1e783c507ba1ff22ffc469097606242c786970df619cc4688525036a264c28f855314b916ae25d84fb08d2190c24182ed14e6185439388d30fe61d0445b8607091e17222d4c3ef04f21edc13d877905fe1fbc3f98593150e16a42d588090b36125c229855d16221ff4400837f078a164405984c10bf611dc1f985dd085a0fac38680710db61b5c039869b11a6185458488b70f360d8419645dd88be1e822d5ca870bda16a641c859a87df0bfc3f785a3150e0fbc3fe859f0b46134c40084d90f6e) (q (ReplayFast.packedGroup 6 0x3143e881b5043e08f43478619048e237c1e1889109320c660c48784817f0c5c4428809018a1f440da821f047a1a3c470861908fe130c33089dd078622440af83190846107c1ce8419083a07841b884ff0f0a1bfc1838071118e05fc23380be86330c5c4428809018a1f44261868f0c7e238430c869111fa1a2447585f7115e03640da876f07e6104c1478761118e01e4183806109fe0e4c104878505d626740bf802f02f20c6428f891c862f031418b817d0a410c5e06287d1101206d44c788d70d1e18642fb88af0af60bec0ca83170a1a144c4634317836a0f6c0c484bd0f0903161b7837f110a031445184bf0bfa06d4404805302be09dc5ae8689117e23ac38c85970786271444880a7062e03221bfc0c5114617f40da8809043e030409480430d72057c13b84610902077c21180ef004e18e2062c5fd018a143428988c70cea17f42a3815f04ee010c5b840c5818a12bc35940c58bfa06d440483f30182235c44285fd0d2223f44e0889102e21a94062815f04ee27120dac1b50a390a5614a80fe836b06d414dc5c707c9027e04f80fe836b1bc40da406f84d601ba139c29b01fd05660ac80fe836b06d43e8882106fe22bc2fb827300c50dfe2948837036a1f4441088090252002c230879506fe22b446c868f117e238438c8519110a03042bd86b909de154c4518447097e03741e5843c8aa714342898675118d146641081b50fa2002c3ca880904d6014c1e88363088e12e403788a286ff20840da87d110121184294883704422ba41bf85188a530a5c28ec1b50fa2208413589650f7d06d6410851d115a06d4290c46106dd14760da851d115e0a7413780ff11f2221420588090a86168c2ba84b10e1e228a28ec1b508c10c462fd8bb4836b06d407f831104de0a843df4311836a03fc15088090f7e091434788e10a3906e615080fe836b14843ca826d0a5206d44b186f0836b09b44b188ad036a13140dc8311110906e6404805303722c12188c1290d72026c289850d0d4a19d400941b5901209b44b188ad02be04a410488a3098213fc22381b9110a030435c841f052e077c1a588370e9a231c110868f09c22c9430c88e1036a129a0dcc3c30cf222420dac809114613041368963115a057c09481a9005219e414b8891106e0f0c11088850a8206d4060809b02fe147c20f81b9062205e2294c26d101222bc3df850111f6168c4428543096215d428b88a28a432024122868f11c2146c3df826f0a3b25742d1839d05f9146e4048245117e1c6434788e100a6171c09483ed115a1bc4262859706c60f2c4428891018215ec35c8ae1070213bc06e88a28a2f102c3284515841229c2287c06d01fd126e38487f0891709dc3db4205840a064a23bc5b10e51097e0f0841e81ff1e6c12f80ff0f5d0b5e0868bd11415097e12f87b105ae258a235c1890a81119617e859c84bf0bfc4b9879708d61eac2328477091613040298adf08d21bbc37b88ed122e148412f447788ee122e16b864488d715d449b82d784f609bc23582d7099e1e9216bc9730f2e122c3d584c108d61e7416b85d50ee61e7c17f88d70d121a44347849711d6197432788fd11c21e9c5c5870d09e20ddc1e28ab902360262245c45308d711ac17f44778f3a087c4b9879712ba2eec3d5446b8f3a087c24589730f2e12045ce84fb0f610b5e3d9826f0f3a11ac17f89730f2e11dc3d882d7091511de23b848b92ba1eaa23bc21f090111ae232828d0f6111962f687b28887087c4dc880a87df16ac37b43ed915e0f962b9875c87a71414176840715e6122a07ec50701f9072e40981c310f903b6076841e834f069c0e541eb923200940f5414784f6051a1dcc00f0466110a1cfc58511ed0d3e1a78353073d077e0ef8bcc873b077c1f6437f83be1f1a1bac1df08c90d260ef8bb082ef077c0bb432383be2e920edc1df03b503c628780f083bb077c0ee430b8dea03c2107c20f01e1015e0ef80568607077c28e42b583be146a109c21301e101560ef80548437077c10d417d83be05f2151c1df05450a7e28a80f083d307a40784217842e03c2103c037040d09a6053852884cb029c4e242018402099200cc377044e2ad44bf88f102860504153801908c5087602988d911820d8a092c6c11625048e092812283db135c19141c1860e1aa2013c02700860c2418a874283630c2c3bc410d838217f40d88189097a161408686990c76128418085f110120d6c0f6410d838204342fe815f0362087440485eb10e61da210ec35b0846001c1a4821d054a0adc2a9421d8d260f9459e41ed876e159c1ee41c1838206240f688d115ca1bec29f8b9283db17dc2f88189097a07043c280f1043e06c42fe810d02be150445788a106b6274421180070a2e0d243a5885a8383087c2fe81b1031212f42c9867111d623b4235835b0a821efa0dac15f01821ae420f84ef047a0d9c0e041b1836a062425e81ed043a06c20f6c2690bee062425e878503d909a6338867311da22fc15a8557047a1ff210ec189097a1614338826911d623b425083a7121106d610480f10bee0a7c1ce888f100e089c11e8189097a161434488bf036a23220f6c0f1053e223a0dac8eb11da1d6c1d384a083670f0c55b415d911e2b8444141478a920b62086c4bd0b0a04340d9815d17a604340d9815d07a609a40c484bd0b0a1c5c39088eb11da) (ReplayFast.packedGroup 6 0x10ee2ea843a888b1754299400d8bd20032220c5e1001910ce2f2800c87ff178c00643eb8bce00321eec3eb00190ec61d8800c87b714b400642c18582003215fc2bf00190b26164800c85970b2c00643c7888200321cfc44500190e2e1e3800c856f0adc00642bd857a00321c4c5df00190b16162800c86df16fc006436b8b7a00321adc5c1001900661e28018815b1634056433b8aaa152a04cca4d01310526519814884b309b412c4191807e064205dc4e501750ce61e5839e819309dc06440458802011216dc2db0c610cd62bb8a36861f161c24e42b984da10ca151c5790df10a2e2e288f4816f164405b413b88ea04ea105c5b704150976136825c845b03041b7422b80a6019c20b83cb1209082e28686ce83cb12ec40e8b67065905b64bf888c82d30dac006410f821e044402580f482cf04241514045828a0442007c00f0afa12ec0168045070616fc2b880a182d20e3c3e580a0808b12ec2be83db001e00b417d84b103522bd454a816d02ce047c1d8830306460d2c022857d09760f6c57a89fc82db15f425d83db152a06a40b640218042008c3ad874483af04e407741c786720cec24641ab86b600320d0c78f0b6a131443e88010b0a235c45f87190b2e0f0c1ee888882cb15442ac8111050e01240e981d108f9044e23681d3045629cc0b281ab03c502fe25185cd0c0e0754116828a80d718b4028400f801e01ac26281c680d7003c05f8069098a0cb40d485310962130425285a30abe15841378819089212b4444406989821e32007c519098a003c40e80e1065a207400687ad09322652007c00f0af2146426287ac80230dc4190400f8976131428c83ff0962003c034820b0c222d3c171807f09520044299833309d20232034c519098a003c25884bb09a612c425d802d0ab61464262800f0416138429986e700230ae4035806509aa075a007c2330a3212ec016800f071615c408987be801f1464262800f097606a400884ab02da2a52008c519098a01a425884bb041622341ff802d001a00440d083350b86139441986110bea0bac18786cd03ca09b45b841e5865a22043c881e5129d0cd625d802d04661b7a0d0c1a1066a047a034c233096212ec01680690a1613a436f420b805a0c1c288807f0dce2d3c1c4857109d2082a28cc4bb08a512b6070825a89031e441e7896e87ff12ec24084c5095a130444f857d07b619d41ff44d9969e121a26acacb090d12b60068481098a12b43e044d389521b9a25ac245065902860b48877014112b624084c5096215ec260889f005a0f6c09d852b15e9126646b8751101912062bb84b10b3511460b584ec88970754049431d852a0c72108c21101fd10f61178a14862709b406586a7062510762be83590c09106621081e1067e1c4a0d1c4c5097e1f3c0d188a087df131446f43ed9106223c3c98aa1103d01f613c807c87cb1dd422987870f1a130428b41d7801e035426a41cb850e0a240eb80f703950ef620385050b910ea61e88684873b1fbc409881510160f0c46f4093850e0a240e8809287270f2c461436f87e6104c3a4836f080621221bfc4b50b022b9a1b7c413051e1142002c3c506ee001432a432d85fe2012108c10904210c5e0db87ce85370a6c40f43118f9e2c543e442a180a6297a14ec5fb0f9d0a6e36887ce85330d2c15a412596e20ef205fc0bf024a0a320e5c3250cf9049617f829b017e164c092883316521182092c0bf05360a641f788ce817f00342fa800d03960a6c17f8593024a02fc13d85a3052620cc4b482fd0f9e08842d7805308d2148c0e1881f0cf2223c1bb8598824b00342f6827b0b460bf4006859304f60a6c27f85a30962148c2cf8b3912761c2c37788ed024a05fc0af84d90f9e08242568545168e0d9c33c8b9504ba001c20f82a3082a112a06ec2971066088406e429b8b26003413d85a312ca12c417e84d30f9217b450888a10a8620640c4829705fe202c2a0403d807a163a0fec32d01fd072e4c5829b017e07f400688830ff60ea417e84d30a86148c0e5429b84f6258c05f89690f9d07f62b98577110502fe2f6800d83fa003425880bf12e222b20fec00d017e22b43e884c1114612c40fe400d817e22b400688850aee166c14e895d0536228a14ec0bf07da22b20dac21f035f2e74267406d853a03fa006c0bf115a2cec0368795017e22b40da88090ede0a844578573035e129400687d0854301b43ca829b017e2bc4456429b817e22b427d8809036a087c5e18b9d05f903761508b7701fd01b606e80ff0622037407f8bb5017e22b44b981b51012235c34788e10c32037407f806d017e22b406c82470fa20a6c45184fb15be19441f9849711222ac4211429b8fa202fc45681b508a606243c2829c81bb02fc4568b3b101202fc456829b115e031627d8516817f20240da821f00a602fc3ca80c5097e0db429087a9017e1e5406284ff1012221425f85fd036a087c2bd80c1088e09041e5868f112223841c080dc818b17f42c988a30f7e04a406288850aa61ae2062c0bf0f2a164c3df88a3101215e409485fd036a0f4406282970ba620dc150850d0a26235c07f88c70d12146c10e88eb096212e40168019112210741be40c5817e1e541e888090b261efc45185fd07e6104c14788c70a1a11d43b840bf8a42031418b80bf1145031606284c50fa10c5e18b88851012))) (q (q (ReplayFast.packedGroup 6 0x20040d0878d003a21f4033881904d6134c1f482bd03560f74444860b04560e2c1384067905e077c400806711120e0428584e1026d019e02984170d1223ac532865d04420f2c11580b30e5a2ad415282a702860d44219401d83421e3414b882f0002172c02a803110020874033801d103209ac26983e9057a0f741c583d8803b01540dc81a10f1a200414b882f043a019c25884170d1223ac000846103be00c40d48019003a222451d84e302c9068600085d10062002c13b815f034221f404d842303560f745b0860b09aa0b620d0c03102be09dc0dc838f02f3010c5b880a282cb06ac1be40c9856e0ffa018c80100a61f24064878d006213140b289ad17a5059601887c9100203243c6800102ca206414b85cb105e08841f785f10796134c0d5888882cb1f2401884c5100203243c6821f03422af41e58541111206242f8830709c900c644f85c7142200c43e48461113e08242e38a111002087c3e484a50a622752064c0c90bfa059440c846101921f244008297105e2364347863f098a00042e585d109de057c20f8367041217c42a2851f07d1059606485fd08c203243e48801052e20bc46c868f0c7e131411080010ba213bc0af841f0846077c1b3834b041215042f88545147605fc0c481ab0a3e138c09ccb8f02f103262e3889f142225da049c4d50865000604980010b6e042435c40939002024c064810902be059414b800b04ee173c417881911ae1a244758043138a108c5b880a70272035c00181aa82cb042406480930ac601543e484c510fa200414b81a1105e2064110826d07de15041e1817f0d7a2222084c5fd00a9032602a887d0f1a0f4440080930abe00042db8461052e20bc110821d07de12c403385f10f920ec437681ba812721f402a80010b6e0ccc1958801052e174c41781b907e6042411080930f1a08741e880670caa17c41bb83b10a162222049c87d1002057c11f869111fa27044448679103206843e480c9054a1ccc13b826480ab200444f8297105e08842e38a11100212942a188190b3628f4258846b0f9100061008a3b000221f42bd84250ba6159c02a8335113d0156000887d0af6080451d8425069900061008a3b0b8e00042b1855d142217c42fe81b910020a5c4178221003a206415e84d3035622241e183ef0f92002c135878d04561b2200ec28f071e068440081e1089a1e3400c888903561082000c001003a00c42f8889e8063150c40c401d800220641008a3b0252174c14785fd0a86227a000c201147606e414b882f000204a42e9846107e60a3c00e85fd113d00764008221108e1d7c46b86890d221a3c4bb869d0c9e0b0c47e878d079e05144b7804514462bbc02580490aaa059412583b7050618da000c461052e20bc15585af100206e41108337108e1d7c18d828f11ae1ccc34486910d3a00c414480e714de075407a809300e6000402a801d05d607841aa42018b8e06e42958533103208042308297105e1c1c43e85f314220c6e40085f3113e0aac423875f11ae1a2434889770d3a0b0c3c680e7008908060dc880115da21f42998819043e14ac2dc85c70a6e227c50885d307c60f84100843308820a94166873312aa2ddc053831b077e222229bc5fd0a5514ce29585b90372200429984d315da0f1c43e8889052e1a3441745338bea14ae2dc85c70826174c2958a108a5b05a4269452b8be205a421982d10eda1352276c1dd04c111ce1b5843287d30af41ff43b7854e0fa212dc3dd0c1508a60d58432837f104411441bb87fe076c27641b3857a09b40ce815b042e0b620d1c3ff05b20e2c10d419d9636121a0cbc2bd05b102ee3e788a109ae024401680bb02aa223c2c1819703da06fc441881f0366201a0cbc02d0f9e135c0aa888f01221e4c1e588070a56237a05dc8a10f9e05fc0ce881f032e223c05d879304b6201a05dc19d103e16140bf809103da010c44188070786165c38b88eb0eb6029c05d88830b2a054c13b80ee832f2284048819d103e009c3c9819708ba0c1c2c2817f037611cc44180a706c61c5c475875b100d024625c84c50f9e17f40d18793012205fc0cb819d103e201c12d888f060e11741db85f1035506ee0dd893e834712fc45084c50f9e17f405dc04304ee057c5b88b4a812312e425f88a1005a12c40aa888f098a1f3c3c9880700de207c296888308ae15f40b881a302ea1bf41918091017514b61e58583005a14b4180808e8a5b02cc32089aa813b027437e452b8442087c41a8763103d14a623f817c8653147c194452193862c2a052c2ab014a0bbc049451b918a146a28ec72f0e56245c28dc93b13f1146616483fe8a1706ac22044e5835624520e6c8ff03990ce61138338821b1f3c086881e89ab0b0415f807089a70af42194331866227aa251c881111a20cc346832c893b06ac490447d8356108a019c8bf11a600ca23ac2c507fd00361ad82c500190c3e10f84c10312070c5ce853713a50bde187833a85c310b421941ef878a130402986890d221a3c32e88fd11c207bc51686ff0b760bdc170446d86b610ca08dc47d0e46046c0a4442986e2021a100c441040210ca097c55d059610ca084c1090851028e08480a280af042402b405582120152082c1090209040e0848102820f042408340ff825e03fa1abc35701fd105620a80fe822f045c07f415382a603fa04ec09d01fd) (ReplayFast.packedGroup 6 0x5c0008069024a046c3e187b901fa08041e287c4824b005c196802100d2000428381250a2e0314298827d0ee904963c3881304da255c2d182bd0ac6157413083ff04c614b40b3840903f20aca034c0010a0e091c03480d911ae1a3c30c865711c204943e1831108160014097c4970f89049600081250982116c28a8b87137613dc1fe82da824b031400040698002141c03487c30eea145c13d84b10b4501a610f80010a0e2e741f2815f04f6168c2cf84b10aba26ec0b383f3056e107c0d1808505b1008619680170042220c034881f057a09bc2a185a30ac61574097853d04c20fa4185879303fe051a034c76b0f9e000412388d700d203640f582931066125c4478377078a0eba034c0010f9e235c34788e10c321a2447581370ed61e4c13e8469091201e2010c32d00020084034832d0237091434788e1018a2b7c409826f0c89031626080c480430cb401080698f861c9420581cc80430cb40008069048e235c34488eb00421a3c4708053098213ec32889e109e20d0414983fd10660dcc46a8a650a5e184c01b8aaa80d30cb400088d70d1e238427d8b1504fa0f9200bc017071e01b4000832d00d21f3442787671156027c3c8850709820824328851b15561a0c01b803503ce0d0c028862f0d561cdc179876480d30004036801716fa046c3dc881f088601a208dc017124a01b409c800080d3141c0d7401780d201b4000832d002e1f3442787671156220440e850702361e4412286910d1e231415388fd11c21cac44683d3129e0bc40f7411b857a143c1368197054e2d3c5bd8261018e030c0f9864b00e200a40158190802f0cb4034806d0002005c09287b8802f0cb4034806d0002005c0928812802f0cb400b806900da000408d881f024b09bc14a85a310662ca417e411b81b2000428382450d1e2314470872b133619ac1e982fd0b4609bc3a2849704ae0b1200bc32d00d201b400081250286046c260801682371dd408d87b882871e1c08d8812824b063c40f811b84da255c2ae8142802f0824283851d1556146c36983bd0d06079c03a801700a2093c31740ff81321c32034c06d00020cb403487cd1156220446b86890d221a3c47588fd11c20a9c446837701fe12b409240ff909e235c347863f11c2087c2838b9d0982082412b86d509ee2aac1fc85bb00b501a6196821f000201b428780690f9e04dc10488d713a61a3c0bf88e10c7e03fa034c32d00d2087c000806d0a0e08f4347861911c218fc08d87c3173a1304104845b05fa123410384a7071a2ea208dc00100da141c10f823d0d1e23844cd80d9048e046c1888497029207f2092c3c5154213dc09180988237087c11e868f11c21864348864f0d1223ac28384c10d7e116c328848d14e6081c0c28391023501a6036800100d21f3c0c78a9f04f901a6196821f0002141c09287750efe1e1c46b80690daa082454f87650a361a3c1fc8aab05e21c2c47085bb09ee016a092c0010a0e0cb413e829508d214c45d088328103020409242c583de2052153c1ab0a1e117c003842309aa078420a843305230dac424414989f6087c02988d9050623fc34486910d1e1f1441f875707f2101c475864f11c213043b288d514ca095c53984f107220524055860c8507014c1ca844e829f04a421983ff07ba053a132cad9138904be1ee812e84970b2c4fa42338cba02cc213422b8af615dc455414f87160ec40a78071026a1e02108c41f051e08b42908029076106863378629007104b61ad812d058a13b4148405b8c4a1c1401c805b00f6149a0ccc07107b614620c7c0eb0f2505462c184c306fe29cc056413997320bf209bc4c1000103fe27f84c1090a28b423380ff083e108c1b381ab0a8a147c09c40ff81fe084445583b10a7504b61ad847480cf09bc15e827d12ee158c2ae812d16f609841f484d3018e07fc169400180ce04dc00040d5857a09ac00581510d9a06644a9826113de08cc26981ab01a904261628b50800300040d040ed8716053a000c97300022284084817d031e2df443e820111120ddc076880100022284205826f057a0a4c41789ed078a150c3c685630cfe2dec0cb80c70615080613781ab0b3e1574269418f8002228408488190f920004450880101da211c100887d0816235c0c786910d1e2314280820911fa195c395894903ce14542a8804b091e295c1cb420190321f24400898b0f1a235c34488eb0401063e40c87c90002228440080ed0816235c344868f11d61864115878d02de22240d5849708be092426a80a7031e10ca115c8010002228433f827b052609f441784bb0312092447f80a70a7e2b4a100c4cf0492029c059849d1111050e0a9819707d20dd40fa8071010a045c20f40ed826e019c076814303f7143c15e826b03770b6430583dd08660fac2b4836b03f61b220a1c0011142042407682bd00da20043e4826f052a082441788d90d1e18642a185a30ac612c454040ed81da04de00087dc81db2064076806700da04dc0a18bc70343227c00085f71141050e00088a1021220043e48925041212c455684ce826f0004450806d0a021e34400887d0a1e1d7c14a882f11fe113c1f9847d111103b600088a101da04262fb889e81db01b44b4817c80cf00042fd88a080ab0d2c1904031869603b200ec4e309c21442000c10900aa17c400085cb052e06e423080550062)) (q (ReplayFast.packedGroup 6 0xfcc08881190295005e00b807d057a09ac06a81ba80fb000400b807d103e04540c88147024a1e4c40380e1043e0542092c19d02be0b6430583dd0249067628782d90c1604361ee810c828f064408a8001002e01f4070881f0b0a084c036829305b212fc403883502be1e4c20b821d0d1222fc44188ed0e32165c1e581468323005c03e811509aa0b04152880701fa058440f888f12fe09940c7411580fa207c000801701c209dc4038793043e04540a8c44707a20f2c441888f09ca2c9418341158002005c03e881f04ee1e4c1668115100e03842c28293082e1a2445f88ed0e3212fc2cb83630796220c0a3c88f09ca06ac180830706520faa08ac0e10a1e04541e58191111e0dac1144115900e0384223806c81c325cc455407d8bee005c000807d01c2051c08a83eb035225cc142832d11ae11b4347816711c2084c16c86cd162a0e2a0a3c07d01c2005c4b9832d08da20cc5c888ff07e6149208ac017035201f44b98285065a04543b3850f028e223414a8833089e22040ac8422828f005c4b982a6822b038400b807d12e61e4413b815f05b2084c08a812588da059a08ac15f021b045c21140e1802e06a40008973050a0a9415b883301c2043444686b7065904360d48973050a0a9c41982270b5a213c196816700a61ccc46b81470d12231444088eb0d3a1cac128828712920ef40b181f109ea072a070c4d5002e01f44b987830f2101f6000801700fa03844b9842d035604940a8810d0502059a086c001002e10b40d583dd00fa05440d48285044e16b4283888d0b2202cc196828311b22204344868f118a23ac470872b04aa05fc0868071119e04520a8c88d03520a14419835b065a2a8410f888104821a3c4708b39028504960d58001002e01f40708973111a06a4142859101660f74216832d1542087c46b88810d121a3c46288eb11c21cac12a817f052620cc2d6810d00e204545c888ce822b0c240a1838b0aca047a086c16106e2107c1f9811481c30adc419807d002e06a40708973021903860d580e0821b0a140858697128a0cb2070c973111901f61ee801701c2005c0d583dd00fa13544ba816104ee099201ec277007901f615e80d500f9038603e815f12e901f6305807d05b209dc3c84017800214a400b40b78b06130c1e585970e32190c39086650e2e197427f845b0dfe15540a84017824a005c07087cf0002130c05b880700a60434269855d06b60dbc1b5883510b608841b6888306b21062086c0e1100e014c09280170f9e000426181ab111e0f2c2cb8721122e236426f40b7824a005c07087cf0002130c05b80e307d6147c0868149071610cc366836f0e62216a0c8c3d10322220a071c45f09a902de40f85850f9e214c06c8593085a0f740d5830b111e0f2c05985970e2e1c84475865d0c3e22e405b82a500da0ba414980e3027e20d45228360824b0004294812501c2063c40f815f057a09b416c82170616083c0ce80c704ba06941188b7a82fb121c1ee856909a504960be8124827313fc28d86d30d3e1a0c14385150895049600b800101c21f3c0c7815f100e01b409281391106235c347861911c2064416b8148832306440df8422832305a442d835904bd05261b583b107fd04e64ee83c3111e06ac003843303c20dbc1b5885a824b063c403815f0ed6161415282b70582135415f88350e9a0c2c03986890d22277447582c311aa1c8c05381251106127444780b98172052c1b884f9089a2efc04341258786223c07ec1ab08bd03862fb801680430dc4226401781fa005c01088ab0272049407080010a0e1f341c784b50d1e23840a440e180020e3c0a380e082870ffc219838b07620f740b486cd00e22124096c37107cd042e15282b7137e1cb2070c7cd0a0e0cb425a8053043e1a2434788eb0c32238412a80e1091a042c36a4125827203f44558021002e1e44092881d020b057c13682bd05b2059c1ba835b045e18f4096852d01860412092c38f065a00042838124827303f44558021071e005c09c814317221f3419682450d1e23840008149945a1f3400084c1109e0cb4328824507fa1034347861911c2123453984f106e619a416d8993040a294a0a1c1430659051e05380b3093a223209ec3dd0279046e08d8359082221241b583b10a15050e07e81391156008400b8b910f9a000446b868f11c2186434488eb00a61d9c427838f09822e1c27886d507fa103416d8a530c260a4c5328832827303f43c8815f0272207415e826d032e0c2c1ee80c7076a134a09cc01701fa22ac010838f17220cb4092c7cd0002235c34788e1145a1a2432e80530f22057c42784c10dfe13c436a855507e60ff4206842306e610b40d586af0dba223418283d5075503f600080fd0f9e00841968b7d103e235c3478619024a133c5e881c2824b0cb45be81b5103d03f6010832d16fa03f43dc88d70d1e2384492831105f9046e0d5849d0392108a085c4f7067a0ff422d82da81fb0cb400082450d1e238456f84ce8043005c01088ab11021f340008069818a0cb2010c01700020cb401080690f9e220c27f820901fa063c29e82450d221a3c32788fd0cae23842cd85a303ce28b42af856104de112440f810b111d03f63e78209000213fc13d859f0ac6157407e881f057a2dec29683e904c2030c0ee813102cd03f63e780010da209f2034c021065a) (ReplayFast.packedGroup 6 0x8245358689043e146c34181e700961454480869f0da604e407a82a5055210cc05f842d07ee0f7a00fc1fd0002005c041832d007a06e402485fb0982082427f81a900a61e4c46c851b0d121a3c34188eb0c32238408981e703c6083418b86bf08b6081c0e8801f00a229945234049837200f4000832d0106005c02d898b052a20cc2fd822101b20124441405b80b607f2006c43903ba003202dc32d037222ac000801717060932024c4c1041213fc46c851b0eca1a3c385868305da0bc430c88e103ce06dc27b807500d6016a01ec03d002e0a7404180b302f600f402440b3807a09e4024c8ab0bf6005a01ec32d010600f40dc80490ae611940418573099a1dd400b826f0f7218cc0974099819220ca024c995065a0a1410f81b9000200f43c882430d1223ac00b8063109e1d9c02488810af618cc5ad888d010604a41408099029210cc4c883c70ba60d3c5314099843e014c04182a504d2094a024c2450d221bac47e82c30c9e1a244758633043e051420083cf008a2bbc11d837b122611641fa80490076118c37086030316040201ec0870b8e020404181290086009c01e84d500e610cc2a481d700e1021e13b827b0f99021620088b70255020e018800116d20cb2040c7cd0d861f3a01ec00b02b600f203dc1290432182c26a808080771894371803b086a01ec22a4081873e10ca03ec653034d01661c383c7060e0efa023cb990f7100c62fe801680570f3420089cc805318244b6824b05920eb200bc001002e04a401481b90056118414b849b006204fc36680d505a208a4039800109662cfc06c8b29065a1fbc0d887fd0d96165a018c0290062005c0948059002e011c060878109a9011e00b8129006200a403e802b008e000203ec4d304b6065a023c12900b2118414b82a509aa011c2c980fd02a1011e15281b9052e126c2308129065a2ca402381510356142c09a8422808f0c344aa402b805200c400b80eb0016057c02380c10056108a023c029002e03ac018815f0252011c02cc2d90c160f742194047802e03ac0dc8047035627440514047802e00c401482c101d6057c0058264805727141ee81ab15b100a601880170252011c114805909a60fa41ee807d0b2600ac57581ff00521b343c080708057005c094805909a60f741f4803102be065c0fa8071010a02040af8017006201640cb812909a60f741f481f500e2021403e80870b26011c114841f02320524015821080fb005c094805909a60f741f480470452000414b81b909361184018832d044201f4575817f03fe09c410188110f9a04dc4e9407d8252134c1ee83e902be065c0fa8071010a01f2040c0c1083d01f6361812907d2126c09a844c80b3005c094804700020a5c0dc849b08c201f435c80c10af6077c02c80810d9a2ca4039c38b07fd016600b812900e60164023822908c200043db87f30ffa0b8405b4081825202ca03ec073002e016400085930252011c11482970372126c23082e1024901ce00b8129008e08a4230803101d6057c16c8375010201c40fa83fe80b3011c0008017052e06e424d8461006204a402c89630131016600b805901d60004094804704520a5c0dc849b08c200c44b180b880b30454023c001002e0a5c0dc849b00620a9415e82c109aa0afc16882cf00b2021c02380fd010e164c08880c10f01011e075804703561e0a023c0eb008e030404d841f01ae020c0774047852e06e40758021073a03ac150849b07e601f4201804680b3135403982bd054a005c14b81b908c201640188963002d04461d4839d067211c202cc00109361f344278767065a04dc40581388063005c0948001006209dc13c826b01d604440dc8297059a0b5424d822900b21ae4060857b03be026404382a101661fbc0d887fd0b2e1c5c38c8643028610b41f5843709c20a620a1c4ff046502ce5948149028e298a04cc32d1652050a02cc01702520b341148297000200c40d481b90936044413b80eb04d609e40a8819d010e0a841d48597088e1c5c38c87ef0ffa1fec32e88d3044e0aa4059837700b211dc04c419d911a0cb440e80191101054659a84ff097e0a841d485970e42245c0ce81510fe1067646c839310550646419888d065a20741418880826b04d41968b29076105463f783390ff9052e446832d103a05bc4404031802e04a40008031057a09bc13684d307d208a4075842d022206e414b82d5093600a409286b909c20ad40a3c34b083d049600080b9010e14241d485970e42245c46c87b70fe602dc3fe40b98f9a213c3b3888d065a220425a820909fe0f1434486910bae23f42d94029802e030400b8129057a08a40148149026a021c08c4029802e04a4269841b057a08a4014802b0a4100c6088801702520b34114803104fe005c17f8297000206e424d8b29051900c600b82cd025210cc1668115002e021c088812907fe00c405c8297073900c635c80c10062138415a40b98002005c166812907fe0a5c1ee8115010e1b0c08880b902920e2c08c802100e10466147822c822b005c361811100021f3440e820909fe1b440a7411188c2005a05cc0b9153e2ca424540b9953e1eea043c4bf000101f611380d900e61f0c3fd88790ea61d34344869111d60b0c12988d50171011e24d82a101b201cc3e287570ffa1d3434486910e6623ac16188d509f20dc4043841f008e)))) (q (q (q (ReplayFast.packedGroup 6 0x2095c20b0001003e0078000825313cc0004127853e0002092ca950001048e0ae8000824308d40004119887e000208ac4570001044e2578000822319d4000410f8c2e0002080c453000103f609d800081f307b400040d381a60002078c62b000100b6016800081d3136c00040e18546000206cc2750001035e268800081ab12ac00040c981e20002062cae1000102fe003856a817b05cc00040b995ea000205bc60f000102d60038a748167001c30040ab94560002054c95d0001029e3a78000814b1ce4000408b8a1a0002042c1710001020e248800080f3001c17a40778a260002037c493000101ae2bc800080d30be4000406785f60002030c4d70001017e2be800080bb0dbc296405b800215f41c1843c809b01bc00040098012201a01ec0010afa0dbc0b48411070603a200bc175000100262fb832c800f11fc000c0170bea0002001ca89017900060038009000200f402d40018006013413d859f0ae600f400089730f9d00060268003002e017413d859f0ae600f4429876b000e0cb4149883304422bc4258800100be1d3417e86890d1e11a45ce88ed11c20b1c24484fd05ed017e003806c809b001c149800700da01740038833009a0cb40008461018a22aa026c05d109e001c196828508c222ac036800111ae102c34488ff0d3a13d4282804c8007001c03680070526000402e883300be01a402e883300be005c2d78001000e063c19680530e9a0884344868f122e23ac34e8a4b11c2118402e832d04420004455876b098214f40018215103d017e000805d00be102c054832c80bf0174030805e809b088400b85af000e0aac24c83a303e20132030c00708c1017e07087ce809b058c0e54009807a01740038b1905fe001c02e8b190456150c5dc805f037a0002001c00109e2005c2d78053000e0aac001880d0746235405581810012072c27e82ef0682071c026834480bf017c00b800708c217b43e7405f800e005c4b98461047201762f8801680b711844414007802e17c4003404786ea0b6201cc27700862dc42a34031855616bc2c586890d1e1a74495865701ce176429c81e6800f00f40188007008e016c17e84a5051a168c17f876b10a609bc01c8b4680b7019c00b8001008e1304104800709fe148c2348587145a1bbc37b893b11da245c32f870b11c60b742a2832d0412145448081e704860da402587370d8d011e018800112e61f3c1468573065a150c0234031802e17b419680311156016c4ca8007109e1d9c01c800109fe082402e868303ce012c0f189010d3e005c11088d903a2074c193868f055a18641af8ae48073000427f820900ba1a0c0f3804b03c6240428a869f0982005c46b821f13a61b4c3b286890d1e06140c088eb0c3223844ce84f700c2076433d867d081e189c303805f064a0ac401c80b501f20504091812680b7000427f832d00b6265202ec8c5179d00c602e8063050a1f34455801700020cb40338297018220cc1558b29006225fc3998269111900c60c7803102be009c4e286f304c90176440828511560004196821f04861a2434788eb11c22ce40358067002e1f34184828500ee01743c8407782be0a5c4e288b3106501ae3e68001065a0a1410f888104861a3c4708b3906121a24475801700620176035888d132a126402e800280d7087c00b800106ee2a844bf88f1157e0f14388842f055e01da003c007007b17b400b400780ce143c01e822b037222ac4b984a5000e0cb201ec0670a1e1a840dc832d110625cc000800705fa09f425285a30abe1584137844907da120c01e400780a600043e784c10412005c27f8523145a0a6c377893b04de150c476892b0e16158c589854502fe0d9c5ca8261000e20cc152842d0b5e176200ec511003a05540ff8444809309f402440678bea005a030c017014a000202dcb9f0001012601f84d8803f0dbc1484017802e17ec00f4031810e1dd413c8790803f005c2fe801e804b01841d8811e803f009400f8807115608ac01884cf00020c3c2d4403191562f1c3e74025802e0004024801f100e220c01280311106005c3c983cf08020004455853d00b61a2c326896f014e00f415e8a96807b1f3c3c9881f03d605bc01e405b8f2622ac29e8970804b201c2fe80d9080222ac4b487cf04fa019c012881e803f007c2304025896e235c48c86890d221a3c01288eb11fa1864470876100f1012600f806c807b125c44740238e42245c18e401f8062020c00b8001065a00f400f805b004601ac260820909fe146c2fd86830ed6214c3c9851503ce091402586910d1e133c47e88e1110629cc27b83cf0109008e094832d003e00f400080530106005c27f82090982146c36986830a2a24040f381e300960a5c24d874d0442074c0ea81d10d121a3c525861911c21afc37f80230aaa012409c80f506be064c090866900eb022c301406b810609f202dc32d007a007c02d88ab002e101400085070982194202dc767109e0cb400f803d0002005c27f84c100b61e440a284b50a361a4434786590d0623f430c88e10a2a116c53986ff091a13dc2aa82971446126c16d83f7021d016e06c803d0002020c260820909fe04a43b3884f065a007c00b851b0d0624040f381e300960a5c24d874d03a60744024868f0c321afc4ce81a10325012627f88d70d1e238437f85550c321afc0c284c109ee) (ReplayFast.packedGroup 6 0x46003800d009209b40af80ef018e2dc406c802f005615a4243806500220b8c05d84a8805f001c006804904da057c07780c701b2158c243806501060042015c007001a01240af826d16e200240518007001a03640048615169e1364254807f011a0194199844480530af40644027801a0964003401189f200440384025818e04f200ec00d000e03242f782bc80370034455832d0012220400e85a7004a0914462872b003614044a4401b801a0cb40128791001222040038063048a2314395868f0cae1a4447e86890cba169c2fd8053109e143c28082090bda17240f181e7052a007c15383f310660784446801b086d00962ae85fb001a001c2f6805d003e049406a401d801a22ac19680070f220024440801d048a1a4447e80251612223405f84c7033e1b9a012c00d065a1e440048881000e018c122868f0cae1a4447e86890cba17ec029884f0a0208242f681e303ce0af414a82a7086620cc446801b885a074c1bb83c5129e006c056401d8bf6003419680070f220024440806d0bda0af41498229106622341108377078a2a1200bc177014500360068007009a034c23085f1057a05242fe805d069100360068009000e002c00b85f1004e00744418091036600ac082401d8016007413685f902be065c10b817d061500762fc8104802f00340a9800704da002c00485f1057a00a428485f7111e220c40387cf078606cc048859704121c8457f891702fe23645a88834801b17dc40387930012220c1e8809109d5001e017800d00620074020800701b2053c02b884907620094042812b03b6005a018c007115600c4006802f02be0074004802d01b2016401e842b00d20d4c1d2873100de00fc1ee855d09aa01ca02cc36f02d21e0c0494031801a00bc0af8007065a007440e803100da140446b88c50e5600f41f983570b92007c42485ad0762026201ec01d001a001c010844d09aa07840a48848806305a420a8422805f001c196801d103a003401680d9005e2dbc0b2402f81b2001c19680090f2220740298881005a0714446401d801a001c02d801d02be06e419680091102207410f884f0ece036401e823d006200bc34883f30826223447e80b906ee273c074403183721184089806b052e174c211883309de10b4018403d82be09dc02c401d800e0cb43c8805b022601ac004802d003a0fcc0a5802f062a0c1c22e803d0ae1007606c800700b6044c035881d005a0a5c2e98833003a0aac0b6405b800e08e202bc113082605a421180ed088100961d8802502d604aa020c11300d601dc38e4007801a001c2f8804101b2034c14b805b09aa0afc0b083711436016c089806b005a040c08f8a6307120342020c1b908c2044c184808b01c21b3414b805b058213543058057008210a202dc11300d610cc0a4816914c501660048178800f0034004802d004e17c400385f71106207c3e7821f11ae0fbc34483c311d6223c06c8164804f17dc403401380862dc40428742800f06a42fb8006801b17f42fa80bd022601ac004802d01b2034c02d80b7004e128c28880d7001a0ec400940278bfa0cb402d80b700122204200881d043e17d405e8027012e02e42518059011e0c5404a86e6804f002444083c1079e22340138790801b03641838387001902de0dc80bc80b717f4196881d00b6002444080b7005e139c446405b801217f444080b708020cb405e881d00b622341bb83c113b502de13980bc812f0c2407482eb1221023e1c3811880b70c5422e805b0dcd022e1c580b680b708dc08c403d8776025424a400981520022006c02d0019002601e8008801b023c198809680130034004806701b2034c07e8195069100be01680d903810036004812702290026045803d026e00bc004809f020a04d2004c137011600bc18980090216003407888ab012220d407d888e801b0af4017831304da00b4117805b06b6042431e80c3018e0034098410b811604dc01781b301e3022c09b82bd005e17e4064c26d169e11e205bc19b01e1022e05b80c90115040e06c802480e701cc03840c9805e059c04f40b7817a022c09b803d005a00bc05b835b02be0adc0a4843300e60f741a4812d00e102f62fe89fc816f017c1c1828b02420cba045c0170115025e01684c8811700bc01680d90d5202f42ed403d81f200be267803d005e1184089812902ee281a01ec0b7005e091c04588ab050a06a415e80970bf6017401e4097805e02dc02f802d022a04941c1836f10dd022e09a85fd005e013405b805d057a00f60a4811502ee0d24191834b140a143c20f402f805e00f4455811501720e0c0508118807b02dc02f802d0192044c2fe86b900ee022c14b81b914c605a401e84330e0604cc04b40c9801200bc3c9881f043e00b406c800703521aa4183888f07960fba05bc1370bea030402f81150222034c02ac08b067d00be2e385fb0192002409b85f7103a1e4446b86890d1e046c4758619111a042c0a480b70f9a003c10481b7005e019c08a80d900aa0c0a05bc02d010a0c2417380b706460292064c5fb026e036408880c8812f025c08140c9817a005c016805f0d520b94064806f143a0dac1d88451004904fe04d80bd0df904ee05e85a0826f17b409b409d810a027209cc08510d504de2f888aa82431714090413583d2045205dc4e90889001e00380ba80031074000412f87e2)) (q (ReplayFast.packedGroup 5 0x1e144cb8187016100160898381018a00844c840018152001c09b8001002622ac0088005100e007440f801f1106008c44783c306c9007e003821f01f21f3c25e818916c604fa00dc37701fd000600380130f2622ac2c088070972000426e88828003001c00988ab097204dc3c988070b020044000801b111d004e0098011000a17b400f801d82be002c13682bd020a01740cb8293041e085c18580cd0039007e00380130bda17dc00f8881004622341bb8005065a014c40e8025043e235c3e68a850d12231425d818911d623b43958249074e128424f854f0a6a252200fc005002617b42fb832d002203e4088801f103a087c46d800701f21f340c484bb0ce61e1409d40258022057c002827702f1008e008815f000a06ac211873100b210aa00fc15f04da0af404d8105032e0a4c0124013800a1fe400881110bda004c1ac85f7003e21241cd80218142029a00dc3cb1609004e00280a5070a2812000c3810002044427281ab08be06b426a8472802302a405e400d86f201141cc804b009e00ec33380788013017c4fd80cf05760af41d9843a800b02a400380bd000a143c00488ab065a17b4036800d035212ec1048aad103a09b415e8197169e09840f9821b022e0082006c2a70a1e1f340438063021a0992004c0bd000a027c2fb8807110601b400487cf001a19e414a888f106a0f0c11083ee801b001c3e7820909722ab440f4009817a0014287806104ee004a002c007017a143c00488ab0f220cb4036800d0a0208242f684bb054e2ab4446881d00ba00444408245000a1a44347840711fa186432b894f14a6081c0f380b514720142008c05f02b20294211841f0ade159c1ee81e106e20664362400d8f9a018c09c85ed052a0a9c0c84009800e02f42c085f70ed6214c3c9880700221f3c25e806d001a0f441b1836d0e421c642ac8223044a1994469803308b62944004400d800e1e4c00887cf097a220c0ac812307960032008c793013a220c008881f0be207ea008c0070b0212e423d400d80460d72004c6ad00f1001e080802b0052001c00680630036009c104832d001222044278767052e20cc01684ef01720f5c02e85d700221e42016c007001a018c0d48029003605dc06c8027022601ac004802d0ba601bc20982e3169e023403f4027801a0cb400d8009110200bc14b8833044200ac5bb8026805f00a4003800d00c6006c104832d00122204123802d0f220f3c01582450802051418f80d90d221a3c0878037006a193c16188fd0cae13bc2408aef1446271c0f1811d05be073c044402b8372006a014c46100350096185801d820e009200dc01b001a22ac00e80070052) (ReplayFast.packedGroup 4 0x195c237845b040e06dc28a833b01ea006454483f307f6174c27785d6803302cc29780db00e9004e0038011065a00040018297106608840dc846100a60014440884f0ece03ac40e81e502ae0064344868f118a2234475869d1256195c237800d101a299429185af055606342ec80e7051203dc21886e30dca0dcc2b6850301e500460038001000603ac0028013097217c4008800d0036001c089852d0b0201ac1b18721122e0a5c52d821d01562ebc3fe401b800e16043fd8597052e0d1a009c0070b02000400180eb000a17c425c80110b2e1c5c39087190e36197448b861f11a61aec00680130fde08fc14b880a8027001c0dc846111ae116414b87f10ffa11bc00d400d8002044c0064011800a000408983a9001b06ac0718228800b0004020811300d6044406080550d71000e00081b9000a17f43c8832d110210040018ac51119000e00380010bea06e400285fd110210043c883cf08c20cb40298145109e0e84006824700c612ec122837b0d16039434882970df6193401a82c31066000c4b7400d800e22042008791079e0cb40a2881d02ae0794345821f158e1a443748655047602bc16188fd001900160038001037211842fe884f0f220cb40a28005111a0f243198285001e091407286890d221a3c14b8035006e193c30c883301be))) (q (q (ReplayFast.packedGroup 3 0x140dc848b02f21eda004c0030002044c2fe832d001e002c13685f508c20af41f484d300220024009888101ba2232007c0070bfa000c00085c708c2003c0f28080801f17f419685f5001e2204000881d043e000c0dc84cb000e010c13b80610002044c03d81f700fa069c0ff83fe801f001c0008461103a000c2e380f90102003c5b3401384da032c15c81ff04cd0026000806b00ce0ecc004843880230534023400984da044c0358381001204bc2a64003800e000c002800103721184075811300d600443b3884f065a220414b88330442004c03184bb041209142a086890d221a3c4628187030623b416188fd0c32) (ReplayFast.packedGroup 2 0x65c0fa83b90145003600385810012001400084610be2003425c800f00220a5c009839d11ae1a3c45f86190e32165c1e183190f89004e00384b91026087c00a87c28023000c004815f000a00e4000400f800e00040048461000a17c400684b90b021fec3f787fd0786165c390866506320024000800302be)) (q (ReplayFast.packedGroup 1 0xc0048005000206e423080070016005a003c00700020034230801103ca1f32006c00d0be2001c001800904da002c0af8005000206e408982bd07d2) (ReplayFast.packedGroup 0 0x152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401443 : (runProg 6 (evenMask 217) (s2401443,get4 s2401443 0) p2401443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h64 h74 h82 h94 h96 h100 h108 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2401443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1175 71),Z2342,Z3318⟩,⟨⟨(R u71 Z366 71),Z4137,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1447,Z2544,Z3528⟩,⟨(R Z625 u5 5),Z1765,(R u56 Z2768 56),Z3792⟩,⟨Z919,(R u121 Z2093 121),(R u57 Z3001 57),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1242 57),Z2370,Z3341⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4156,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u96 (R u94 Z1542 94) 96),Z2619,Z3610⟩,⟨(R u7 Z722 7),(R (R u100 Z1870 100) u108 108),(R u56 Z2807 56),Z3864⟩,⟨Z961,Z2170,(R (R Z3102 u108 108) u123 123),Z3967⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4088,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2420,Z3408⟩,⟨Z520,(R u96 Z1589 96),(R u56 Z2660 56),Z3670⟩,⟨Z759,(R u37 Z1913 37),(R u64 (R u56 Z2877 56) 64),(R Z3903 u90 90)⟩,⟨Z1004,Z2224,(R u121 Z3144 121),Z3989⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1389 u123 123),(R Z2485 u128 128),Z3469⟩,⟨(R (R Z570 u10 10) u28 28),(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3742⟩,⟨(R u96 Z804 96),(R u101 (R u71 Z1997 71) 101),(R u121 Z2933 121),Z3928⟩,⟨(R (R Z1097 u18 18) u30 30),(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1195 56),Z2347,Z3322⟩,⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1470 u30 30),(R (R Z2565 u18 18) u58 58),Z3563⟩,⟨Z652,Z1817,Z2772,Z3827⟩,⟨Z926,(R u121 Z2106 121),(R u57 Z3011 57),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1251 57),Z2377,Z3357⟩,⟨⟨Z494,Z4161,Z494,Z494⟩,Z1565,(R Z2642 u123 123),Z3633⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),Z2843,Z3875⟩,⟨Z970,Z2183,(R u57 Z3110 57),Z3973⟩⟩,⟨⟨⟨Z261,Z4092,Z261,Z261⟩,Z1355,Z2432,Z3427⟩,⟨Z526,Z1597,(R u100 Z2676 100),Z3699⟩,⟨(R Z782 u32 32),(R u101 Z1933 101),(R u57 Z2920 57),Z3907⟩,⟨Z1016,Z2230,(R (R Z3183 u30 30) u58 58),Z3993⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4122,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1393 u123 123),(R u57 Z2490 57),Z3500⟩,⟨(R u74 Z574 74),(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),Z3759⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z2033 u36 36),(R u121 Z2941 121),Z3934⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u101 Z2316 101),(R Z3263 u123 123),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1213 96),Z2356,Z3327⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4146,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1499,(R u82 Z2587 82),Z3569⟩,⟨(R (R Z678 u10 10) u30 30),(R u100 Z1850 100),Z2788,Z3833⟩,⟨Z940,Z2128,(R u57 Z3015 57),Z3957⟩⟩,⟨⟨⟨Z152,Z4060,Z152,Z152⟩,(R u121 Z1276 121),Z2404,Z3380⟩,⟨Z500,Z1572,Z2647,Z3645⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),(R Z2855 u120 120),Z3880⟩,⟨(R (R Z992 u18 18) u28 28),Z2195,(R u57 Z3123 57),Z3978⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4098,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1363 u28 28),(R u64 Z2451 64),Z3439⟩,⟨Z538,(R u96 (R u94 Z1635 94) 96),(R u100 Z2683 100),Z3713⟩,⟨(R u96 Z794 96),(R u101 Z1938 101),(R u57 Z2924 57),Z3920⟩,⟨Z1025,Z2239,(R u94 Z3204 94),Z3998⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4128,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1428,(R u57 Z2503 57),Z3508⟩,⟨Z599,Z1732,(R u56 Z2754 56),Z3776⟩,⟨(R u82 Z894 82),(R u100 Z2055 100),(R (R u121 Z2945 121) u123 123),Z3938⟩,⟨(R u7 Z1141 7),Z2325,(R u64 (R u56 Z3269 56) 64),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1225 96),Z2366,Z3335⟩,⟨⟨(R u74 Z467 74),Z4151,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u94 Z1535 94),Z2607,Z3577⟩,⟨(R u7 Z710 7),(R (R u100 Z1866 100) u108 108),Z2799,Z3859⟩,⟨Z948,(R (R Z2143 u10 10) u58 58),Z3093,Z3961⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4083,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1282 u90 90),Z2411,Z3386⟩,⟨Z512,(R u96 Z1584 96),(R u56 Z2652 56),Z3663⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),(R u64 (R u56 Z2868 56) 64),Z3898⟩,⟨(R u82 Z997 82),(R (R Z2219 u108 108) u123 123),(R u121 Z3137 121),Z3982⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1375,Z2470,Z3454⟩,⟨Z546,(R (R u96 Z1657 96) u128 128),(R u100 Z2693 100),Z3722⟩,⟨(R u96 Z800 96),(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z3924⟩,⟨(R Z1049 u5 5),(R u37 Z2278 37),Z3237,Z4004⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u96 Z1438 96),(R u121 Z2525 121),Z3519⟩,⟨Z612,(R u100 Z1750 100),Z2762,Z3784⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u57 Z2070 57),(R u121 Z2977 121),(R Z3942 u90 90)⟩,⟨(R u71 Z1169 71),Z2335,(R u64 Z3276 64),(R Z4024 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4029 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1182,Z2344,Z3319⟩,⟨⟨(R u71 Z367 71),Z4138,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1461,(R Z2562 u58 58),Z3530⟩,⟨(R Z646 u69 69),(R Z1787 u36 36),(R u56 Z2769 56),Z3805⟩,⟨Z921,(R u121 Z2096 121),(R u57 Z3002 57),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1244 57),Z2371,Z3351⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4157,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u94 (R Z1551 u90 90) 94),Z2626,Z3613⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),(R u56 Z2811 56),Z3866⟩,⟨Z964,Z2174,(R (R (R Z3103 u108 108) u123 123) u128 128),Z3970⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4089,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2424,Z3422⟩,⟨Z522,Z1590,Z2662,Z3679⟩,⟨Z769,(R u37 Z1914 37),(R u64 (R u56 Z2879 56) 64),(R Z3904 u90 90)⟩,⟨(R u82 Z1008 82),Z2226,(R u121 Z3149 121),Z3990⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1390 u123 123),(R (R Z2486 u108 108) u128 128),Z3472⟩,⟨(R Z571 u28 28),(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101),Z3752⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z2934 121),Z3929⟩,⟨(R (R Z1098 u18 18) u30 30),(R u101 Z2307 101),(R (R Z3259 u123 123) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1198 56),Z2348,Z3324⟩,⟨⟨(R Z410 u10 10),Z4142,(R Z410 u10 10),(R Z410 u10 10)⟩,(R Z1472 u30 30),(R (R Z2566 u18 18) u58 58),Z3564⟩,⟨Z667,(R u100 Z1845 100),Z2773,Z3828⟩,⟨Z928,(R u121 Z2109 121),(R u57 Z3012 57),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1253 57),Z2380,Z3372⟩,⟨⟨Z496,Z4165,Z496,Z496⟩,Z1566,(R Z2644 u123 123),Z3635⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z2845,Z3876⟩,⟨Z977,Z2191,(R u57 Z3111 57),Z3974⟩⟩,⟨⟨⟨Z264,Z4093,Z264,Z264⟩,Z1358,Z2434,Z3432⟩,⟨Z529,Z1598,Z2677,Z3707⟩,⟨(R Z783 u32 32),(R u101 Z1934 101),(R u57 Z2921 57),Z3908⟩,⟨Z1021,Z2233,(R u94 Z3193 94),Z3994⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1425 96),(R u57 Z2493 57),Z3501⟩,⟨(R u74 Z583 74),Z1712,(R u101 Z2742 101),Z3762⟩,⟨(R u65 Z849 65),(R u100 Z2048 100),(R u121 Z2942 121),Z3935⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),(R u64 Z3265 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1219 96),Z2358,Z3328⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4147,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u96 (R u94 Z1528 94) 96),Z2588,Z3570⟩,⟨(R u74 Z679 74),(R u100 Z1854 100),Z2796,Z3835⟩,⟨Z943,(R (R Z2140 u10 10) u58 58),Z3052,Z3958⟩⟩,⟨⟨⟨Z153,Z4062,Z153,Z153⟩,(R u121 Z1277 121),Z2406,Z3382⟩,⟨Z503,(R Z1577 u32 32),(R u56 Z2648 56),Z3647⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),(R Z2856 u120 120),Z3881⟩,⟨(R (R Z994 u18 18) u28 28),Z2196,(R u57 Z3124 57),Z3979⟩⟩,⟨⟨⟨Z288,Z4099,Z288,Z288⟩,(R Z1364 u28 28),(R u64 Z2454 64),Z3443⟩,⟨Z540,(R u96 Z1638 96),(R u100 Z2687 100),Z3715⟩,⟨(R u96 Z796 96),(R u101 Z1939 101),(R u57 Z2925 57),Z3921⟩,⟨Z1028,Z2242,(R Z3205 u128 128),(R Z3999 u90 90)⟩⟩,⟨⟨⟨Z334,Z4129,Z334,Z334⟩,Z1429,(R u121 Z2516 121),Z3509⟩,⟨Z602,(R Z1734 u36 36),(R u56 Z2757 56),Z3778⟩,⟨(R u82 Z897 82),(R Z2061 u120 120),(R u121 Z2973 121),Z3939⟩,⟨(R u71 Z1161 71),Z2329,(R u64 Z3270 64),(R Z4020 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1231 u120 120),Z2367,Z3336⟩,⟨⟨(R u74 Z470 74),Z4152,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u94 Z1536 94),Z2615,Z3579⟩,⟨(R u7 Z713 7),(R u100 Z1867 100),(R Z2802 u120 120),Z3860⟩,⟨Z950,(R u74 Z2150 74),(R (R (R Z3099 u108 108) u123 123) u128 128),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4084,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2414,Z3388⟩,⟨Z514,(R u96 Z1585 96),(R u56 Z2654 56),Z3665⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R u64 (R u56 Z2870 56) 64),Z3900⟩,⟨(R u82 Z999 82),(R (R Z2220 u108 108) u123 123),(R u121 Z3138 121),Z3983⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4115,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1378,Z2476,Z3455⟩,⟨Z555,(R u37 (R u1 Z1666 1) 37),(R Z2695 u120 120),Z3724⟩,⟨(R u96 Z801 96),(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58),Z3925⟩,⟨(R Z1070 u69 69),(R u37 Z2285 37),Z3251,Z4006⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1439 96),(R u121 Z2529 121),Z3521⟩,⟨Z618,(R u100 Z1752 100),(R u56 Z2764 56),Z3786⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u57 Z2074 57),(R u121 Z2978 121),Z3943⟩,⟨(R u71 Z1171 71),Z2336,(R u64 (R u56 Z3278 56) 64),(R Z4025 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4031 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u56 Z1189 56),Z2345,Z3320⟩,⟨⟨(R u71 Z370 71),Z4139,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1467,(R (R Z2563 u18 18) u58 58),Z3531⟩,⟨(R Z647 u69 69),(R Z1788 u36 36),Z2770,Z3820⟩,⟨Z922,(R u121 Z2100 121),(R u57 Z3003 57),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1245 57),Z2372,Z3352⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4159,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1553,Z2627,Z3620⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),(R u56 Z2813 56),Z3868⟩,⟨Z966,Z2177,(R (R Z3104 u108 108) u128 128),Z3971⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4090,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2427,Z3424⟩,⟨Z523,Z1592,(R u56 Z2665 56),Z3689⟩,⟨Z771,Z1931,(R u56 Z2882 56),Z3905⟩,⟨(R u82 Z1009 82),Z2227,(R u121 Z3150 121),Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4120,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1391 u123 123),(R (R Z2487 u108 108) u128 128),Z3477⟩,⟨(R (R Z572 u10 10) u28 28),(R u101 (R u65 Z1698 65) 101),(R u101 Z2734 101),Z3754⟩,⟨(R Z833 u18 18),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z3930⟩,⟨(R Z1099 u18 18),(R u101 Z2310 101),(R (R Z3260 u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1201 56),Z2349,Z3325⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4144,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u94 Z1475 94),(R (R Z2567 u18 18) u58 58),Z3566⟩,⟨(R (R Z673 u10 10) u30 30),(R u100 Z1847 100),Z2784,Z3829⟩,⟨Z935,Z2112,(R u57 Z3013 57),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1254 57),Z2382,Z3373⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,Z1569,(R Z2645 u123 123),Z3641⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),Z2847,Z3877⟩,⟨Z980,Z2193,(R u57 Z3112 57),Z3975⟩⟩,⟨⟨⟨Z265,Z4094,Z265,Z265⟩,Z1361,Z2435,Z3433⟩,⟨Z531,(R u96 (R u94 Z1633 94) 96),(R u100 Z2681 100),Z3708⟩,⟨(R u96 Z790 96),(R u101 Z1936 101),(R u57 Z2922 57),Z3914⟩,⟨Z1023,Z2235,(R u94 Z3194 94),Z3996⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4126,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1426 96),(R u57 Z2497 57),Z3503⟩,⟨(R u74 Z584 74),Z1729,Z2748,Z3763⟩,⟨(R u65 Z851 65),(R u100 Z2050 100),(R u121 Z2943 121),Z3936⟩,⟨(R u7 Z1137 7),(R u101 Z2320 101),(R u64 (R u56 Z3266 56) 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4042,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1220,Z2359,Z3331⟩,⟨⟨(R u65 Z427 65),Z4148,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 (R u94 Z1529 94) 96),Z2594,Z3572⟩,⟨(R u94 (R u74 Z690 74) 94),(R u100 Z1856 100),Z2797,Z3854⟩,⟨Z945,(R (R Z2141 u10 10) u58 58),(R u64 Z3057 64),Z3959⟩⟩,⟨⟨⟨Z155,Z4063,Z155,Z155⟩,(R u121 Z1279 121),Z2408,Z3384⟩,⟨Z505,(R u96 Z1580 96),Z2649,Z3651⟩,⟨(R u71 Z746 71),(R u101 (R Z1904 u69 69) 101),(R u64 (R u56 Z2861 56) 64),Z3887⟩,⟨(R Z995 u28 28),Z2214,(R u121 Z3132 121),Z3980⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4100,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R Z1365 u28 28),Z2457,Z3445⟩,⟨Z541,(R u96 (R u94 Z1644 94) 96),Z2688,Z3716⟩,⟨Z797,Z1957,(R u57 Z2926 57),Z3922⟩,⟨Z1032,(R Z2249 u36 36),Z3211,Z4000⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4130,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1430,(R u121 Z2519 121),Z3512⟩,⟨Z605,(R Z1735 u36 36),Z2758,Z3780⟩,⟨(R u82 Z903 82),Z2064,(R u121 Z2974 121),Z3940⟩,⟨(R u71 Z1165 71),Z2330,(R u64 (R u56 Z3272 56) 64),(R Z4021 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4047,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1235,Z2368,Z3337⟩,⟨⟨(R u74 Z473 74),Z4153,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u96 (R u94 Z1540 94) 96),Z2616,Z3589⟩,⟨(R u7 Z716 7),(R (R u100 Z1868 100) u108 108),(R Z2803 u120 120),Z3861⟩,⟨Z952,(R u74 Z2161 74),(R (R Z3100 u123 123) u128 128),Z3963⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2415,Z3390⟩,⟨Z515,(R u96 Z1586 96),Z2656,Z3666⟩,⟨Z754,(R u37 Z1910 37),(R u64 (R u56 Z2873 56) 64),Z3901⟩,⟨(R u82 Z1000 82),(R (R Z2221 u108 108) u123 123),(R u121 Z3142 121),Z3986⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1384,(R (R Z2482 u108 108) u128 128),Z3456⟩,⟨(R (R Z567 u10 10) u28 28),(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3726⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),(R u121 Z2931 121),Z3926⟩,⟨(R Z1072 u69 69),(R u37 Z2294 37),Z3253,Z4007⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4134,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1440,(R u121 Z2532 121),Z3524⟩,⟨(R Z620 u5 5),Z1755,(R u56 Z2765 56),Z3789⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u57 Z2080 57),(R u121 Z2980 121),Z3944⟩,⟨(R u71 Z1172 71),Z2339,(R u64 (R u56 Z3281 56) 64),(R Z4026 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4032 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1194,Z2346,Z3321⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R Z1469 u30 30),(R Z2564 u18 18),Z3534⟩,⟨(R Z650 u69 69),(R u100 Z1799 100),Z2771,Z3823⟩,⟨Z924,(R u121 Z2102 121),(R u57 Z3010 57),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1248 57),Z2374,Z3353⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,Z1564,(R Z2641 u123 123),Z3632⟩,⟨Z728,(R u101 Z1890 101),Z2832,Z3874⟩,⟨Z969,Z2179,Z3105,Z3972⟩⟩,⟨⟨⟨Z247,Z4091,Z247,Z247⟩,Z1341,Z2430,Z3425⟩,⟨Z525,Z1594,Z2675,Z3691⟩,⟨Z776,(R u101 Z1932 101),(R u57 Z2919 57),Z3906⟩,⟨Z1015,Z2229,Z3158,Z3992⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4121,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1392 u123 123),Z2488,Z3483⟩,⟨(R u74 Z573 74),(R u101 (R u65 Z1703 65) 101),(R u101 Z2738 101),Z3756⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,(R u121 Z2940 121),Z3933⟩,⟨(R (R Z1102 u18 18) u30 30),(R u101 Z2313 101),(R (R Z3262 u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1210 96),Z2350,Z3326⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4145,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u94 Z1476 94),(R u82 Z2574 82),Z3568⟩,⟨(R (R Z675 u10 10) u30 30),(R u100 Z1848 100),Z2786,Z3830⟩,⟨Z938,Z2117,(R u57 Z3014 57),Z3955⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u121 Z1274 121),Z2401,Z3375⟩,⟨⟨Z499,Z4167,Z499,Z499⟩,Z1571,(R Z2646 u123 123),Z3644⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),Z2850,Z3879⟩,⟨(R (R Z991 u18 18) u28 28),Z2194,(R u57 Z3118 57),Z3977⟩⟩,⟨⟨⟨Z267,Z4097,Z267,Z267⟩,(R Z1362 u28 28),Z2439,Z3437⟩,⟨Z535,(R u96 (R u94 Z1634 94) 96),Z2682,Z3710⟩,⟨Z791,(R u101 Z1937 101),(R u57 Z2923 57),Z3919⟩,⟨Z1024,Z2236,(R u94 Z3203 94),Z3997⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4127,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1427 96),(R u57 Z2499 57),Z3505⟩,⟨(R Z597 u108 108),Z1731,Z2753,Z3775⟩,⟨(R u82 Z891 82),Z2052,(R u121 Z2944 121),Z3937⟩,⟨(R u7 Z1139 7),(R u101 Z2322 101),(R u64 Z3267 64),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1222 96),Z2361,Z3333⟩,⟨⟨(R u65 Z430 65),Z4150,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 (R u94 Z1530 94) 96),Z2598,Z3574⟩,⟨(R u94 (R u74 Z697 74) 94),(R (R u100 Z1865 100) u108 108),Z2798,Z3858⟩,⟨Z947,(R (R Z2142 u10 10) u58 58),(R (R Z3076 u28 28) u58 58),Z3960⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,(R u121 Z1280 121),Z2409,Z3385⟩,⟨Z509,(R u96 Z1583 96),Z2651,Z3661⟩,⟨(R u71 Z748 71),Z1905,(R u56 Z2863 56),Z3896⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z2217 u108 108) u123 123),(R u121 Z3136 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4102,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1366 u28 28),Z2463,Z3446⟩,⟨Z545,(R u96 (R u94 Z1646 94) 96),(R u100 Z2689 100),Z3718⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),Z3923⟩,⟨(R Z1046 u5 5),Z2276,(R u64 Z3220 64),Z4001⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1437 96),(R u121 Z2523 121),Z3515⟩,⟨Z609,(R u100 Z1749 100),Z2760,Z3783⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u57 Z2067 57),(R u121 Z2975 121),Z3941⟩,⟨(R u71 Z1167 71),Z2333,(R u64 (R u56 Z3275 56) 64),(R Z4023 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1239 57),Z2369,Z3339⟩,⟨⟨(R u74 Z479 74),Z4155,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u96 (R u94 Z1541 94) 96),Z2618,Z3593⟩,⟨(R u7 Z719 7),(R (R u100 Z1869 100) u108 108),Z2806,Z3862⟩,⟨Z958,(R Z2164 u108 108),(R (R (R Z3101 u108 108) u123 123) u128 128),Z3966⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4087,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2418,Z3401⟩,⟨Z519,(R u96 Z1588 96),(R u56 Z2658 56),Z3668⟩,⟨Z758,(R u37 Z1912 37),(R u64 (R u56 Z2874 56) 64),Z3902⟩,⟨Z1002,(R Z2222 u123 123),(R u121 Z3143 121),Z3988⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4117,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1388,(R (R Z2484 u108 108) u128 128),Z3463⟩,⟨(R (R Z569 u10 10) u28 28),(R u37 (R u1 Z1677 1) 37),Z2722,Z3733⟩,⟨(R u96 Z803 96),(R u101 (R u71 Z1988 71) 101),(R u121 Z2932 121),Z3927⟩,⟨Z1076,Z2299,Z3257,Z4008⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4135,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1444 u90 90),Z2541,Z3527⟩,⟨(R Z621 u5 5),(R Z1763 u66 66),(R u56 Z2766 56),Z3791⟩,⟨Z917,Z2086,(R u57 Z3000 57),Z3946⟩,⟨(R u71 Z1174 71),Z2341,(R u64 (R Z3287 u32 32) 64),(R Z4027 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2401443 ok2401443)
