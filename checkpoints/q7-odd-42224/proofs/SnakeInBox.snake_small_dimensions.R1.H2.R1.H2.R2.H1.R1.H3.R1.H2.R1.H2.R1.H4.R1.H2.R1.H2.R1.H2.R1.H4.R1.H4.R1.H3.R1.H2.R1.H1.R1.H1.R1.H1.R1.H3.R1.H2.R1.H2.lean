import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2380850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172052) (lf 57349) (lf 57349)) (lf 12819243183) (lf 105181121531399715726983244) (lf 3473693)) (node (lf 1187857) (lf 101717107875993) (lf 62129454243941) (lf 3375473)) (node (lf 10537361557) (lf 106115691372703) (lf 62129722695729) (lf 126454038577176)) (node (lf 125905692565637) (lf 15906611405) (lf 2072701) (lf 17046683700))) (node (node (node (lf 872488965) (lf 139653010145376) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 123710025162911) (lf 3440941)) (node (lf 14161240211) (lf 9224218816401005428890) (lf 8255283307) (lf 3539325)) (node (lf 12819095703) (lf 1441187619047702576) (lf 2007251) (lf 126454307012636)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 2089087) (lf 13087752250))) (node (node (lf 1368199) (lf 12550856883) (lf 15504023779) (lf 3440961)) (node (lf 1237015) (lf 68723839311917) (lf 62129722466349) (lf 12483354682)) (node (lf 15101075609) (lf 12027664488512300269574) (lf 1040503) (lf 126455112319016)) (node (lf 58827831877675) (lf 1108007568553951382) (lf 141304224555201) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 11437260579116744491030) (lf 9003074083391570215076) (lf 3490133)) (node (lf 828746454143238280) (lf 1564735) (lf 69826572574827) (lf 17046757502)) (node (lf 29139809902627) (lf 1695949) (lf 8523849851) (lf 11543642156)) (node (lf 90673421238059478307651596) (lf 6107586587) (lf 3383707) (lf 16913031292)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449620) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452267) (lf 139103053766813) (lf 3227943)) (node (lf 1187977) (lf 1531963) (lf 62129454243881) (lf 3539313)) (node (lf 14832345229) (lf 105015911309487) (lf 1007735) (lf 92369446043676)) (node (lf 56628540153895) (lf 1695823) (lf 1711436586065559612) (lf 13087719478))) (node (node (node (lf 2483134469) (lf 139653278580836) (lf 2483134469) (lf 2483134469)) (lf 106114751783081) (lf 9371954918371161129118) (lf 3424565)) (node (lf 29139004465171) (lf 35738222026797) (lf 15906726115) (lf 3441023)) (node (lf 15100797085) (lf 12953575613) (lf 2023635) (lf 94569274638376)) (node (lf 26940786663461) (lf 14698569875) (lf 14093884496544365527102) (lf 123157785346106))) (node (node (lf 22541129293829) (lf 12550824083) (lf 15772442787) (lf 3260743)) (node (lf 100615582834835) (lf 68723570810909) (lf 110016824881924623630434348) (lf 1695751)) (node (lf 1335331) (lf 13356277897) (lf 8523800679) (lf 11543150636)) (node (lf 96218878664867) (lf 712789) (lf 3187075) (lf 138551351017536))) (node (node (lf 112711552966797) (lf 11437512784544503480342) (lf 61029942616103) (lf 3490145)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 69826438291503) (lf 10200973336)) (node (lf 55528357437477) (lf 1925339) (lf 8523833451) (lf 12482723892)) (node (lf 103915728511141) (lf 16846119067) (lf 3178773) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 139103053652125) (lf 3408169)) (node (lf 1712273) (lf 94905178124558541550665770) (lf 7047258153) (lf 3187075)) (node (lf 2080595991) (lf 140200551866527) (lf 1007699) (lf 102265050841116)) (node (lf 100616656707747) (lf 1695943) (lf 139105067180221) (lf 117659958689846))) (node (node (node (lf 13221601413) (lf 16912449648) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 1585320401457348688) (lf 3359031)) (node (lf 29139004465157) (lf 33539064504349) (lf 1941613) (lf 10470088732)) (node (lf 10537345169) (lf 1728707) (lf 2056371) (lf 105564391079976)) (node (lf 92919941079177) (lf 12544200348022960848916) (lf 9445881521099734106302) (lf 138550948364346))) (node (node (lf 10268778629) (lf 1387141674136125460) (lf 13134568224772871192612) (lf 3260747)) (node (lf 118209782161559) (lf 139101174472891) (lf 139104127590605) (lf 14362402902)) (node (lf 11208532131) (lf 1044949476048404616) (lf 17114783975) (lf 11543273516)) (node (lf 102816082649251) (lf 794709) (lf 3252619) (lf 688195))) (node (node (lf 647185) (lf 7010591510958326464662) (lf 131407143297191) (lf 3424613)) (node (lf 120409073885339) (lf 69823216705591) (lf 140203773452463) (lf 10201096216)) (node (lf 55528894341157) (lf 6241755205) (lf 16980599019) (lf 1695796)) (node (lf 8707709976289488486564) (lf 68725718605853) (lf 3293463) (lf 15302516836)))) (node (node (node (node (lf 1597587) (lf 125359358771296) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 123710025195735) (lf 3244331)) (node (lf 1812127763) (lf 7010609527555859234970) (lf 128108608659625) (lf 3416479)) (node (lf 1564831) (lf 9371810785588751483038) (lf 13651140118577370775602) (lf 10469670940)) (node (lf 127005875314855) (lf 15101206733) (lf 9445872513900345000124) (lf 12214730806))) (node (node (lf 188423) (lf 3959857203) (lf 1859683) (lf 3359035)) (node (lf 86321931657363) (lf 35738221977645) (lf 68727060930661) (lf 11543830572)) (node (lf 15100780689) (lf 13758931077) (lf 9224480056518695862450) (lf 11274977320)) (node (lf 8560118005452542083208) (lf 5839052823) (lf 9408965512754617893054) (lf 12885549120))) (node (node (lf 11342585993) (lf 1499191) (lf 9003074085041039229124) (lf 3195219)) (node (lf 7895918115861830975622) (lf 139101174472877) (lf 1135037413930598572) (lf 15436144742)) (node (lf 11476983971) (lf 745549) (lf 16577781943) (lf 117659287601196)) (node (lf 1053944579064422562) (lf 1794139) (lf 3449251) (lf 15435874371))) (node (node (lf 1433745) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 3228009)) (node (lf 51129237069837) (lf 106115691405487) (lf 1144045712428351662) (lf 10201235480)) (node (lf 125905692565667) (lf 14027432133) (lf 17114816731) (lf 15301640244)) (node (lf 3154468903) (lf 68725718556749) (lf 3326235) (lf 1695856))))) (node (node (node (node (node (lf 155653) (lf 15301640276) (lf 155653) (lf 155653)) (lf 16040468655) (lf 105180088500219139439820828) (lf 3490077)) (node (lf 3288473609) (lf 106115288604825) (lf 7047274597) (lf 3408241)) (node (lf 12684861595) (lf 140200686117047) (lf 13577312605488510992432) (lf 10201464856)) (node (lf 774711505958748292) (lf 14832738445) (lf 68727732019293) (lf 102266795671606))) (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 140202833862815) (lf 3457325)) (node (lf 7748434236364146507923) (lf 9224227823600260169882) (lf 7315742763) (lf 3359103)) (node (lf 14966841503) (lf 175926223028284) (lf 2007219) (lf 10469900316)) (node (lf 8486322024707362447494) (lf 102157552558725185994768402) (lf 14093884496544902529118) (lf 13893058618))) (node (node (lf 1630343) (lf 12282388643) (lf 15772459235) (lf 3473729)) (node (lf 47832446984211) (lf 68723839311901) (lf 68726792233005) (lf 12885426183)) (node (lf 15101075601) (lf 15503909063) (lf 974951) (lf 11275206696)) (node (lf 10994520702001000833058) (lf 1108003719927611542) (lf 141304291655872) (lf 125357211287616))) (node (node (lf 112711552868493) (lf 11437512784544503578662) (lf 9003074085041038983332) (lf 3178845)) (node (lf 1269787) (lf 35738356244535) (lf 69826572574823) (lf 85772107743256)) (node (lf 29140078338083) (lf 1679555) (lf 8389615723) (lf 138550008840236)) (node (lf 90673421238059478307602444) (lf 14967070931) (lf 3211535) (lf 17047249022)))) (node (node (node (node (lf 1106053) (lf 17046683732) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 139103322218701) (lf 3260711)) (node (lf 11879456905) (lf 33539064422427) (lf 7047274537) (lf 3359091)) (node (lf 14832607389) (lf 105015911309471) (lf 974947) (lf 94568469331996)) (node (lf 88858040197222780681601030) (lf 663631) (lf 14020088513050138345532) (lf 12214460470))) (node (node (node (lf 2483200005) (lf 15435956326) (lf 2483200005) (lf 2483200005)) (lf 106114751766697) (lf 1843297) (lf 3473717)) (node (lf 46732801122323) (lf 35738222026781) (lf 16040943843) (lf 3539327)) (node (lf 12953313433) (lf 565315) (lf 2023603) (lf 11274715176)) (node (lf 57727649128487) (lf 981902380672499858) (lf 14093884494345342271550) (lf 125356808634426))) (node (node (lf 92918464454789) (lf 837769598262853778) (lf 1876069) (lf 3162443)) (node (lf 118207768879251) (lf 68723570745373) (lf 139104127639781) (lf 1695879)) (node (lf 2617548835) (lf 15638077639) (lf 8523800631) (lf 100067101294636)) (node (lf 102816082665643) (lf 5839167513) (lf 3195139) (lf 139650862661696))) (node (node (lf 918820095555379332) (lf 101717107859607) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 10404369013426501148690) (lf 69823350956087) (lf 140203773485287) (lf 100065759117336)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 8523833403) (lf 12885426228)) (node (lf 130304007577765) (lf 9224371956933029675162) (lf 3211543) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 14362214486) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 1826911) (lf 3457321)) (node (lf 14027202705) (lf 94905178124558541550665754) (lf 7584161833) (lf 3219847)) (node (lf 6375596055) (lf 140200551833775) (lf 1007667) (lf 105563585773596)) (node (lf 127004935774371) (lf 1827023) (lf 139104127525053) (lf 123157516910646))) (node (node (node (lf 11074183301) (lf 17046683760) (lf 11074183301) (lf 11074183301)) (lf 864788446912544912) (lf 141302345490653) (lf 3408183)) (node (lf 46732801187861) (lf 68723570860085) (lf 62129722712165) (lf 11274616839)) (node (lf 12953297049) (lf 1859779) (lf 1859795) (lf 11274838056)) (node (lf 6789194545579406164104) (lf 1761367) (lf 9445881521099733975230) (lf 139650460008506))) (node (node (lf 11342520453) (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3293515)) (node (lf 118209782145171) (lf 103916399599773) (lf 139104127590573) (lf 15033491552)) (node (lf 11476967587) (lf 127556637982856) (lf 17114783959) (lf 13087637548)) (node (lf 129205167055019) (lf 6510256153) (lf 3285391) (lf 1597524))) (node (node (lf 9961593105864873607174) (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 3457381)) (node (lf 102815008776339) (lf 69823216705583) (lf 1144045712696983758) (lf 13087473688)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 16980599003) (lf 688180)) (node (lf 8707655931444491223180) (lf 68725987057749) (lf 3195163) (lf 15435874383)))) (node (node (node (node (lf 1597603) (lf 126458870415456) (lf 1597603) (lf 1597603)) (lf 62126769446957) (lf 140202833862875) (lf 3260715)) (node (lf 10403094675) (lf 9224227824150620029098) (lf 15638257833) (lf 3441021)) (node (lf 1826975) (lf 9371810785588483047582) (lf 2023669) (lf 117658213859356)) (node (lf 127005338427555) (lf 14027432081) (lf 9445872513899808129212) (lf 138550679928886))) (node (node (lf 319495) (lf 3557187619) (lf 6913040483) (lf 3350935)) (node (lf 86321931657349) (lf 35738221977629) (lf 62129722662957) (lf 1105972)) (node (lf 15101075613) (lf 15369543813) (lf 16980549861) (lf 117659019165736)) (node (lf 8560118009301034123400) (lf 122609976631495) (lf 141304359002337) (lf 13893107776))) (node (node (lf 11342651529) (lf 30239992635415) (lf 9003074085041039229092) (lf 3391829)) (node (lf 1253401) (lf 139101174472861) (lf 1067481769849749676) (lf 917511)) (node (lf 12013887651) (lf 876621) (lf 16577650871) (lf 123156845821996)) (node (lf 1417261) (lf 6376104027) (lf 3482023) (lf 15436636262))) (node (node (lf 1302663) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 3178861)) (node (lf 51131384569883) (lf 106115691405471) (lf 62129856946281) (lf 117657945423896)) (node (lf 95119098552453) (lf 15906513101) (lf 17114816699) (lf 15435874356)) (node (lf 7449468971) (lf 51132995575837) (lf 3375389) (lf 16913129596))))) (node (node (node (node (node (lf 286725) (lf 15435874388) (lf 286725) (lf 286725)) (lf 11745452199) (lf 139103322218715) (lf 3178789)) (node (lf 5435957257) (lf 105565532897448) (lf 57731273498665) (lf 3457393)) (node (lf 14832345243) (lf 140200686117039) (lf 13577312605488510795824) (lf 138548666662936)) (node (lf 1026915284114751620) (lf 15906480269) (lf 1711436586065690716) (lf 105565330604086))) (node (node (node (lf 2483101701) (lf 15301738596) (lf 2483101701) (lf 2483101701)) (lf 97318524526761) (lf 140202699612375) (lf 3375413)) (node (lf 1220629) (lf 1548349) (lf 7449960491) (lf 3383707)) (node (lf 10671595673) (lf 175926223028272) (lf 2056439) (lf 138548935098396)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 14093884496544902529086) (lf 12482936890))) (node (node (lf 1122313) (lf 12282388627) (lf 15772475619) (lf 3506497)) (node (lf 84022336846697872777953286) (lf 33538661785629) (lf 110016824881924623630630988) (lf 12886007872)) (node (lf 864778000343957648) (lf 8486466157489704943750) (lf 974935) (lf 138549740404776)) (node (lf 10994736874783114616866) (lf 1108007568553853078) (lf 141304157438144) (lf 126456722931776))) (node (node (lf 95118293049477) (lf 11437512784544503578646) (lf 1892455) (lf 3277149)) (node (lf 50031738724379) (lf 35738356244511) (lf 69826572574767) (lf 92369177608216)) (node (lf 55528894275619) (lf 1925325) (lf 8389615707) (lf 139649520484396)) (node (lf 97318390292645) (lf 14967070875) (lf 3244303) (lf 688207)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 123709890863261) (lf 3309863)) (node (lf 14026940553) (lf 34638576050203) (lf 7584161893) (lf 3252619)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 974899) (lf 10469408796)) (node (lf 88859811084653856798556166) (lf 778319) (lf 1711436585126035516) (lf 13893025846))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 97318390276241) (lf 6510338141) (lf 3506485)) (node (lf 29139004497941) (lf 68723839311931) (lf 16040943787) (lf 10200743943)) (node (lf 15100797081) (lf 1614019) (lf 2056419) (lf 100066832859176)) (node (lf 10920940892388331929636) (lf 5704933397) (lf 141304358887647) (lf 126456320278586))) (node (node (lf 9731907717) (lf 11363464594523139899412) (lf 13134568226422340206628) (lf 3195211)) (node (lf 100615985504407) (lf 106115557187757) (lf 130307900350637) (lf 688135)) (node (lf 6644080675) (lf 127557309087940) (lf 7986798647) (lf 102266124582956)) (node (lf 102815948431523) (lf 794711) (lf 3219847) (lf 1695811))) (node (node (lf 253969) (lf 105015642841255) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 102815008792731) (lf 69823350956079) (lf 131407411994799) (lf 102264782405656)) (node (lf 55528894308389) (lf 1679437) (lf 8255135803) (lf 1597492)) (node (lf 130303739076749) (lf 1810525) (lf 3227927) (lf 15034081376)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 69825498701915) (lf 3162411)) (node (lf 1543675923) (lf 105016045559979) (lf 13282160193960349040680) (lf 3375485)) (node (lf 1302683) (lf 140200551833759) (lf 811059) (lf 13087506460)) (node (lf 100617059377319) (lf 1958095) (lf 9445872513900345131228) (lf 125356540198966))) (node (node (node (lf 13221798021) (lf 139654889193596) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 17248821469) (lf 3424567)) (node (lf 46732801122309) (lf 33539064438813) (lf 68727060930667) (lf 11275395112)) (node (lf 15100780697) (lf 1613893) (lf 1859763) (lf 13087604776)) (node (lf 8560118009301034123428) (lf 5839151127) (lf 9445881521099197104318) (lf 12885450816))) (node (node (lf 92919001391241) (lf 11363464594523139899412) (lf 125909316706469) (lf 3342667)) (node (lf 118209782210711) (lf 139100906021037) (lf 130307497500845) (lf 15301640199)) (node (lf 12013838499) (lf 127557309087880) (lf 17114783927) (lf 13892943916)) (node (lf 837765199746654370) (lf 696345) (lf 3318163) (lf 14362894422))) (node (node (lf 1187975) (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 3539301)) (node (lf 981871590655615122) (lf 69823216705567) (lf 1076488969238724782) (lf 10201194520)) (node (lf 95119098552483) (lf 7315628109) (lf 16980598971) (lf 14362001460)) (node (lf 8707709976289488486540) (lf 53332555767837) (lf 3244315) (lf 15436734566)))) (node (node (node (node (lf 873787397950718084) (lf 15033303136) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416572945) (lf 123710025195679) (lf 3375405)) (node (lf 12013707411) (lf 9224227824150620029082) (lf 15638241449) (lf 3473789)) (node (lf 12819095707) (lf 1581121) (lf 2056437) (lf 123155772080156)) (node (lf 127005875298467) (lf 15101206673) (lf 9335178535360133824700) (lf 139650191573046))) (node (node (lf 1122439) (lf 3557187603) (lf 7181475939) (lf 3375425)) (node (lf 83572884127876) (lf 68723839311925) (lf 68727060930637) (lf 12214255623)) (node (lf 12953264273) (lf 1026932878448541828) (lf 16913440996) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 1108007568553951430) (lf 141304359002305) (lf 12885590080))) (node (node (lf 42334217805837) (lf 34638307581975) (lf 8707908163813707907236) (lf 3424597)) (node (lf 1677910037) (lf 139100905906333) (lf 1135037413527748780) (lf 1106032)) (node (lf 8338730055520019054755) (lf 876635) (lf 966760) (lf 125355869110316)) (node (lf 90671650296583557193433100) (lf 6241869851) (lf 3514795) (lf 917571))) (node (node (lf 1433735) (lf 106115288719529) (lf 9076870067985174806694) (lf 3309933)) (node (lf 10478020865789331144716) (lf 140200686117051) (lf 62129856913489) (lf 123155503644696)) (node (lf 125905692598437) (lf 15906480325) (lf 16846250171) (lf 917556)) (node (lf 7449600047) (lf 68725718556701) (lf 3391773) (lf 17047347326))))) (node (node (node (node (node (lf 548869) (lf 917588) (lf 548869) (lf 548869)) (lf 12819226795) (lf 123709890977949) (lf 3211559)) (node (lf 10035389090457605734408) (lf 105565532782744) (lf 7584161895) (lf 3482023)) (node (lf 10537312397) (lf 140200686117023) (lf 13577312604388730732592) (lf 139648178307096)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1711436586065690684) (lf 12214362166))) (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 140202699579551) (lf 3391797)) (node (lf 29138736029715) (lf 35738222026805) (lf 16040960235) (lf 3408255)) (node (lf 12953313437) (lf 175926223011888) (lf 2023651) (lf 139648446742556)) (node (lf 1384489) (lf 14430134419) (lf 14093884496544902398014) (lf 117660227125306))) (node (node (lf 13745036271621) (lf 12550824099) (lf 15504007331) (lf 3522881)) (node (lf 84023517438318590189256710) (lf 68723570810925) (lf 110016382146554406048989228) (lf 1597575)) (node (lf 1008911880251736208) (lf 15637995717) (lf 974903) (lf 139649252048936)) (node (lf 10994736881380318601250) (lf 9076798001593970114710) (lf 3162371) (lf 12885819456))) (node (node (lf 112710479093893) (lf 11437512780695877238806) (lf 57731273482279) (lf 3318163)) (node (lf 10404224882845128286226) (lf 69823350956091) (lf 69826438324327) (lf 94568200896536)) (node (lf 29140078370853) (lf 1794243) (lf 8389615675) (lf 12214255668)) (node (lf 103915460059301) (lf 14698569883) (lf 3490065) (lf 1695828)))) (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 139103322218653) (lf 3375401)) (node (lf 1450129) (lf 67623924883483) (lf 62129454227497) (lf 3449251)) (node (lf 1302559) (lf 140200551866543) (lf 1007715) (lf 100066027552796)) (node (lf 96218610196643) (lf 1712335) (lf 139105067180253) (lf 12214501430))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 6510338129) (lf 3522869)) (node (lf 29138736029701) (lf 33539064504365) (lf 9224444023324234498218) (lf 10201653272)) (node (lf 15101075615) (lf 1630403) (lf 2056403) (lf 102265856147496)) (node (lf 101716168335525) (lf 6241820693) (lf 9445881521099734106334) (lf 12483166266))) (node (node (lf 92919001325701) (lf 1387141674136125476) (lf 13134550210374361710628) (lf 3244363)) (node (lf 118208171548823) (lf 106115557187741) (lf 139104127639725) (lf 1106004)) (node (lf 2886000675) (lf 114362498449544) (lf 7986667575) (lf 105564659515436)) (node (lf 129205167038635) (lf 712729) (lf 3227907) (lf 1695939))) (node (node (lf 385041) (lf 105015642742935) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 102814874558611) (lf 69823350956063) (lf 140203773485231) (lf 105563317338136)) (node (lf 29140078338053) (lf 6241787981) (lf 17114833147) (lf 647220)) (node (lf 6936768500368374268044) (lf 68725718605909) (lf 3277079) (lf 15301640271)))) (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 62126769446959) (lf 69825498701855) (lf 3195179)) (node (lf 1812111379) (lf 138001528610971) (lf 15638257893) (lf 3391869)) (node (lf 1302679) (lf 7084410014100092207262) (lf 679987) (lf 13892812828)) (node (lf 127005338443943) (lf 12396716473473078771788) (lf 9445872513900345131196) (lf 126456051843126))) (node (node (lf 7231862348606289805445) (lf 3691421747) (lf 1153045214564942032) (lf 3522871)) (node (lf 83418980732527781374738436) (lf 68723570860061) (lf 68726792478765) (lf 11543085063)) (node (lf 12953297041) (lf 15369609413) (lf 1728691) (lf 13892911144)) (node (lf 8560081976655523119240) (lf 6376054807) (lf 9445881518900173848766) (lf 13087801408))) (node (node (lf 10268844169) (lf 1387141674136010772) (lf 130307766132901) (lf 3211601)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 139104127393965) (lf 15435874311)) (node (lf 15235063971) (lf 127557309071496) (lf 16577781975) (lf 11543412780)) (node (lf 1053937981860438178) (lf 794649) (lf 3416479) (lf 15033983072))) (node (node (lf 1302673) (lf 9076626847213796245654) (lf 8781695141208057757862) (lf 3359079)) (node (lf 1286173) (lf 106115691405495) (lf 1144045712696787118) (lf 13892780056)) (node (lf 125905424130211) (lf 6241755149) (lf 17114816747) (lf 15033172020)) (node (lf 8707709974640019669132) (lf 68725987057693) (lf 3277083) (lf 917583)))) (node (node (node (node (lf 1089541) (lf 138553498501216) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 140202833862871) (lf 3391789)) (node (lf 14161191059) (lf 9224227824150619963546) (lf 7449976939) (lf 3506557)) (node (lf 14966579355) (lf 1441187619047702576) (lf 2007267) (lf 125354795368476)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 9445872510601273245884) (lf 105565599039546))) (node (node (lf 1237127) (lf 3959873587) (lf 7181492323) (lf 3408193)) (node (lf 85771907383428) (lf 35738221912093) (lf 68727060930605) (lf 12214919222)) (node (lf 15100747921) (lf 1630279) (lf 2023543) (lf 125355600674856)) (node (lf 1400875) (lf 999917328870719638) (lf 141304358772929) (lf 117660629778496))) (node (node (lf 86321394720901) (lf 65424633159703) (lf 9003056068993060733092) (lf 3473749)) (node (lf 12416393367) (lf 864795044787617948) (lf 1957999) (lf 16912539772)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2056315) (lf 126455380754476)) (node (lf 90673421184014633310388236) (lf 6376087579) (lf 3547567) (lf 1597552))) (node (node (lf 927837191354318982) (lf 106115288719513) (lf 1908841) (lf 3285391)) (node (lf 10478164998020038557708) (lf 106115691372719) (lf 62129856913457) (lf 125354526933016)) (node (lf 125905424130181) (lf 13758931085) (lf 16846119099) (lf 16912449588)) (node (lf 11879702695) (lf 68725718491165) (lf 3440925) (lf 14362001492))))))
set_option maxRecDepth 524288 in
private def p2380850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9340ee81c30c51070637481c10efa12ec2468453112e077a0e1c68f0c41070615a87710d761de43b5849d0cc503ee037804903820a2c03680470316096c07d804700de012414780250046009c002800103861ba207dc06f00920704145806d008e062c12d80fb00de012414780250046009c00280010ee6070e129862b0bb619cc0e140fb80de01240e0828b051e01b4023818b04b600940118027000a00041fd8253098a03ec0e1c44f08a2128c0e286170b9a181c241818c81f70704036806f008e01240c5825d0106008c01380050006000433786730bae176c31f865f063e0aac07d81c30762185c1d084a58b9a17ac06343fb80de0124147806d008e062c12d825f004a008c013800500060004312862b0c5a17842ed85dd0d1619cc330844f08a2128c0e286150c2e17242e6867b0bd6181c063818d074221d424083b10b060fec264428f800a000421d843d031a07142528606830b112c07b874f051e061400b80bf01c113163b583d10a310a3e3aa86b90c9606ca145c1c100da01bc02380490316096c12e8083004a008c010828f10da1314394873f0e721cc412986290bb217fc14583ed07fa0fd43a2873d0a76134c16c85c10b3d0a2e07f83d1054a0a2c164873d0e5e1d142e08575114f14ec2698596898b008c012808300da01bc02380490316097412d828f10da07040c38045098a1b9c37f86ef045622960be849d036d13160118025010601b403780470092062c12e825b051e21b40e08187008a1314235486d857621b4126889b909218fa235c46b112b200c0be875688d711ac24e81b905061ef2262c28f038201b403780470092062c12d825d030e020c012802304a6189c31485d70bb218fc2ff84c510db0aec18f44c58102011426285fb093a05f43a786b90eaa0a0c331c1bb0c9708a430dc12b00fd17ee1e8835c898b038c023808100de01b40118021008a0014001800108d612740db81b905061eec362874f044a01fc20e80ff07920a2c06381c30bd612963498616883b1eec3db83ed07fa0fd43e487c10a76134c22d84630a5a14cc221833706d610741f5446b8f861d74141846a851f0a3c3b9446b845606ca147c3c9051d10fe43685fc851f0704036806f008e01240c5825f04ba061c0418071004600840228007000a000c00080c70bd617bc2e685d30c2e182c32481c3038a06341a0828b087e1294147831f0c7a178433b846b0803121c3be428f8e56186c37482b501fe17ec2f0867708d611fc14742b585061daa147c1bb0ed608ac3a441c180da011c0018001051e031c15a82c50769039603780050c2e03940e042b580da01bc02380490316097412d800100060a3c06382b5010601c401280230042001c262831f0c7e175c2fe861f0c4e03fc0f1824d07ba128c1af864b0b92198c20047d38fa60072200c3c9080212fc3be4401879a1002262c06d00de011c024818b04b60004001828f018e0ad412f808300e2009401180270042001c002889b049a2254314862b0c9619342ec85db0b9217342ff86210ce619ec30380ff03c6063425184c5114710ec241844e898b0f2437c84c51143121c2ae489d8d9e1f9c03f44c5898a0fdc44e489f88fe157244ec7bd0282207244dc00100da011c001828f11330ed4063461b87ea186a44bc6210cb31a3c338461d8f421b0400e461b8dd21dac28cc1410eed0ed61e4877286bb1f0c1acc14110310ad6041806f00da00940118021000a000c1ac835b06ba0ad407581c70bee19fc30d435d86ba093431485d90bfe18841da44678bfa187c1dac0ff06ea078a1aec3b503c6188c2ed860101fe0fec3b9428f80da01bc02380490316096c0418071004a008c0108007000a000c00085eb0bde17342e985f30c2e193432c860b031a225407280eb03820a3c15a8083004a008c010835d01fe18042ed862303c60ed6260877c87471cc40a0873c86bb01b403780470092062c12d825f01060094010800700060dd41fd81e30c3a1784345835d076a0e8a1aec51908ce1572072c35d01ca071a0e0c64d0be601c40368007000603ac0e0835e912b0b1412686290bb217fc31080ff03c60dd41ee84a306bd062e0028003000203140c585ef0cfe182a351c6a30b49183e42e860e91270bc42d345e380e60d7c2f186930c9922462b78596911f21ac193486185d6218419046698cd619a2442c6970d051a0644686808c6f221435145df8bbe18da446c6a50d45222e220849908e9222620985a282ab0554443c24500391aa635486358d1e18d2442c6a50c79220e206840706d518be2ef862e910314642c4868b0d4a1a5243fc3fd0b1121f609f807e90f7059c12740f381e6007243cc12f028601fa43bc16d049d21d61d0851890e7213c34d487184720942437c86b064521b634c863e90d718fc34bc6990d2d21a62a1855c90cf150c42548658cda218e352867690c3098c42fc63d10bb1a94318485b801201cc2e586930bc5173e00485d10b9d216631588578d0e19ca42ac23704a1191e2ef864690a71014205836a90a300241af85cf0d1a193a427c5d90c5121362b385869097120c2ae48498d32189a423c139025201fa422c40908220daa421c3cd07ae1bea420c7ff079a200241fc797090e1e6241ec3cd0ffd20ee41d8823090e209241dc48d090620aa41cc795091a1e6241bc21b0641) (ReplayFast.packedGroup 6 0x12743bd87790a8610ec227866d0bc219dc23783b9018e0d042f7867f0c9106be1b0838f07220cf41a740e58d7603ec0408025004e011400f80e5035e07fe140876703fe151c12d41ff85021dc43bc877307a21ddc13c822503fd09e63b385470ee222943be827903fd0fd61e48774867f0d0c2ab83c284f3065c450877a835f09e43bc87710eda1dcc12f83d1067e1ddc096807f044a06ec0ca81970ece06bc3bd42798ee205f40de8773044a0f4403f812d0eed09762eb863f064d09662468894835f151c241843b1146219423740e581d6020c023806d004a008c010800300021d2415f8773064e18fc2eb861f08ce07741e484a501c906962b3858882ab0ec4288858881d703ec0608047004a008c013801f035e1bcc35786ef0dd203ac23f849b093a1c0c38086ff0a8610ec451866d0ce617842ed86770c5611b42fd84e30dd61c1c13e83030aaa09e413a8191110d03ae02381af0dde0974075827d0dd6151c0aa817d08d5055602381af0df2011402381af0dde097411581b701d609f437585470046009404086e90bf618b42ee86610dee1abc1fa86fd0e060554097807e82ab065c450870081d7011c0d786ef04ba08ac00f8045004e008c01280810182038c37486f70d5e1bcc0dd81bd02a205f437f851900fe06943758199060203ac15282b10dda055413a8525053906962a3841c81d7011c357806d004a008c01380210006000438081a5114609643388673018a17642ed85eb0bfe18ac2e680ff04aa17cc1ee823901d5146632e81970dd622ac380425d808e06bc374825d0dcd145e343869c835f03ec0608081004a008c0138045003e172428c809d05020ad43c285fb0c56176c33981af093612743e288a30f8506be28c81af0f790c7e0ba8225031e06da0d7c0810a321b143dd83d10f8206bc0ffc12d00fd06be00f80450042009c0118025010203042e4851901f6027415a80f7044a07fc0d788b3040a1f0c1c282a50a2e0ff43e4853b09a607cc231837f00d507fe2e48519004e008c00f8045004a020406080fb013a0ad414087850bf618b42ee86610c5217642ff854703b6114418f409d8ed607fc23f849b093a1f1c3e287c30876150c451866d0ce617842ed86770c5611b427187cb0bf61e1404e87bc913306441218276813b1b143dd80f707a21f04070812d017e027403f88b3062609c20ffc7bd0ed61b143dd81ff02fa1f0c44c807f044a06ec459c197032a1f144558784915b063c0d941ff8d8a1eec0dc81bd03fe01fc44cc3d1025a1f0244ac5470ab917ee11b82528a3317240608081004a008c01380450a320fec23f849b093a17ec30dc49b093a186c095889c8c370a0c33188ad100517ee0a085fb0cbe0f443f6861a8cbf0f4436945fb8506050433185fb07a21e4c40d8237087622621fdc2830456076c0de81bb00820fec44a865f0cba065c45648b1803a22be196832f06a522b63c78805115708dc454c43b09062266129889790b2113a1fdc22b050606ec02081bd02fa0fec32f48758a8e185611b826287f70a0c0dd81410cba065c1e8881b0f2608dc129862b0d0e0d7421d84830ce6113a1c2c1ef03e20e1403543f5808e01b40128023004e008400180010c2a0fd41fd83b090db0bec03f47cf8c2a145c1fe881e8cc7065433182ff0d1714ac13c467b840219be08c807e86c70cb419783630f9e0e7c1a7466385fe09c2146c4bb091a0a32283c77d09761234283465f825618c403f465d845206540dd464b8bb618aa318c38f07220d5230ac3f50a2f03fc2ff85d90c52197412a8517076117262e485f68c17150c45045f78e9e05043ad85f187a21d5a2eac22900fd172612e828a8a0f141c22985838d06153e34c866e8a330504264c777098b0f443b9425d81f6020c023807100da00940118021000e000c00082c504ae189431485e10bb218c42ff862101fe078c0ee83dd06ea128c1af80e50ca217342e985eb0bee031406380eb0a9e0972146c1e3112e114a12ec23f051a098a07dc0fb04b910062ea85f084bf0d541a9837906790976024873900da01bc02380490316097c002800300021d0c2ae8487031a182c2e985ef030b0f2406340fb830a03ea12dc1e90ef907062a983c0830b008c012808300da01bc02380490316097412d886d04be001400180010aba10040c6860b0ba617bc44c40fb808a00840138023004a020402380490106061c036806f0316097412f825b01f607040c286e70dde08ac452846b8dfe10760f48702851f11fc24d844f08761c020c2c0450042009c01180250102011c02480c101c6061c036806f0316097c00f808304ba096c07d81c1051e107412986290bb217fc0c2828308a31f1c0f4c48d0ab907961a18478830b227c0dc81bb030a1edc3dd86c50e9e05d40f2822503d2007403f87bd01c204b408c809d0f820a641fa879f056203fa0c2c22b030910760228021004e008c0128081008e01240c3806d00de062c041825d04b603ec0e0828f04a618a431685d90bba17fc330831f808a020423580e3008e01b401180270042000c00085fb093a0c7c14187bb0d8a1d3c0be81b7044a01fc20e83b101fe0fee1e483e10562031c07583a18bd61a4c2f9431f893a06e40dd817d0d721d54325874e851f1ba4145c4c50ee507060e181c1057e0c7c0ee863f03bf1a6430f41c3858a)) (q (ReplayFast.packedGroup 6 0x19341af425f847e0b8c14940e58de61bfc12f88a306861c02062c6f70d5e1bcc2f786e304ba0a9415e82a705721c1437686e70bfa15d407280ed018a01fc23f81cb112a1bac145c3090535039637986af0bfa1bdc150829d01ca072c31f807f0bae0c2c31385fb0dd5031607680ef00fe0c7c00e4005800a031414542b5861e0c4403f41018bfa0402145c1350cee04cc13cc3d10f81096e2dd824d883e154c2d941ff8a2215b41d8837506bd072612188868317134c22d852d088621142ce410185ae15d4070810109490316002801f008a008c0128081010603040628135099106162e18598818b0314140825d054a0af415381850d821b7c35f85750bf6189c2eb863f0d96010c3638895064a11fc175835506a61b841bc839f081e16ec2cc853b0679061615c82bd054a03141408185031618c43c6818f88fe22520c5c12500fe063c2158363031617f43cd874b0aea174411281cb0f3a0a6c2a0820b114a1e540f48798835f0734150418f80fe062c09a8792831717ec44a862708fe175c457863f0bfa0c9417082eb01c60a6c14e81d101de00720c2c2a7026a07fa071c5750af620d2062c13504ba0314071410787a21b3a071c2b9057a0a9409a80e1024a02e408380e306c60614318849d035d06162fe80e10202141c3b185750949038e15382a50f421e8c455801d00fe05d40e4822503dd001604280c10106020401280230042011400f80e3000a09e41e88184800b007c022802100460094040808301820214071800505020a0c15a8785046e01bc0c7879f054a0b2416287c90aea0a0c14087850e9e1edc36285fd0a8e1eec32d807f044a072c1c2817d08a21f0a002c01f008a008401180250102020c060808501c60a2c00f80450042008c01280810106030404280e3000a1b140a080c58cbe1b3a037c2390562063a002c01f008a008401180250102020c060808501c6001415282b105920b142e4806f0f76050404ec7ed07a21f9a04dc2f910d901be2fb80e1065203842fe85f5013615d43e4812b00fe072c17c8298800b007c0228021004e008c01280810106030404280e30092011c037806d000a000c00080fd0bfe18042ec85db0c52188c2fd8255018a062c11a82390bd6173430b85c904b60384126809d0653006405f424d8f7618c40a0861b07a21fb204ec24d0a4a15d404e874b0cfe1d3a04ec09d02820fec3e7861a849b187c126874b022a0f82126c4a50652093403f812b06161c2c3a743298f0a1d2c194870b83ba06fc151461f8bea0b3404e45c98f3e05040ffc7a907a21e92071c5c90502038c38a86b10e2e1c3438785fb0c4e175c31f825d054a0af415382b90e4a1c4438585750bfa187c03f81ff05360a740e680f28cb70454252461f83960a6c0ffc2e10649038e2e485ef01c60afc3a486bb03fd17262e4870d0e2e1ac438a825d054a0af415382b90e4a1c4438585750beb17f407084a50137045404d807f003a08940ba88ac894b0a741508119094917262f786bb01c61db415587690bfa03842e487728be7089403f45c985561da4161877f0aea0a943b883d1017e1ddc04d812d0b9117be15d80fb81fa03ec12b45ed861a09d22e8c1cb061e0a7c14d80ef0bdd141e0708125020e02e403f801d03a208940ba81ee87c301fc126c195061209c20c7c0fd049a03ee42785fe81c703ec07e4085809202143958049010a038c31685dd0cc2063c39c425b83ba078c25181c6810b021402386e901c618b42ee8661031e1be2072c6af0de6097419282a5057a0a9c17087050dda15d430f408581ca021412d876b02661c3213cc71302821c7212dc0e501c618b42ee8661031e061633b871881cf15143ff40e381ca011c03680250046000c00085fb04a6031411c85ed01ce17442fa4085810a0a0407187670ee60394041804700da063c32d85d70c7e000c000832505c60612071c2790c5a1774330818f0c4e175c31f80e501c6020c023806d004a008c001800104ba0c9415282bd054e0b8407385f30b9a17ac06280c705d60ecc38c88090f4a202c4208575053a16ec207825a831f0394023806d0046009c00180010792031c2f585cd0be603a41f083dd07610216042847f0936063c434877a831f22cc2ae854310090216060804501c20394042808301020094013801f115e18c445a86bb0e1a02e4092801d00fe0c7c0c787490372141c0bb8778916b011406080e5010602040128023003e22cc45780e10d9e1c6405c812504ba007444e82b9063e1d5a459c0e50106011c03680250046000c000825d054e061607385f30b9a17ac0c248ab85720a9c3a64865911a1a5234cc305060e01fa33fc2f704e919de09987bc8ce3065403f465d857a1c1213cc0e5008e01b401280230006000412b8253054e08dc13c80e68c930ae415e87628c3f0a742fec2490bdf091c00e45c985420a74252c20700fd11be0bb81b888d7107c1e24361912a1cb2072c0e50092011c372836108cf1ce41e883a2887f0f2439d441d89a6116a1b0c04901ca0d8439540eb8d3217f2072c04701ca03ac37443b9833206e2075c36101d5039607580e506c30aec04180250046097612b825d0c4d0d3e2b78594868320c4419856f09a614ec2ca42798742031212dc5230b3103ee21f832681cb03ec023807100da0094013800700060004072847f0936) (ReplayFast.packedGroup 6 0x16dc29285b48a3f142c226446388c6147c22e4673832e13c423a466f903a1996249855c8cc70f24406415580a60552330c19907c1196e32d82508cbf1b0403f465b8c5202142c441d7895a075a32ac53b02fe116a328c175039a07ba327c1cd02b9193602c81ba837f146c28f81be8c9715842d34635833218b602d81ba8c4f154422385388c4709f4331462187860f141d284288c3f159c1fb85888c3719541af461790be0c8a2e9c43b090a094c2e9844c8c2708e4153825084cf08dc133461184ee09d4105866e834b0acc0d24603855a2132300c52504e5162e28985150b1617fe28b844c8bfb016c1a945fb846e07421c2c2ad070917de0b685fa8beb0acc43845ef8c96184a17dc2fb01da0a6228bc5170ce517a62b7859b101517863208635076117760cc82728bb7034c13b45d98a8e1e722ebc64f06bd174e2a786108ba303441e145cd81a209d22e4c2e104e5166e2b7859b07a20f5441081350e0d16f62a1882e8b57034414082748b53126422d459f912e03f22cdc56f0f021c9c2ba856f0f660ac405982390792205c12886270bae18fc298852f0a4a166c1e883d510421c1c0a0855d0f960c8c17082e30f3a034413a833f050220bc24587468b3715bc29783c9102e0f54383856d8a86151c417879d0a33034419f4511832209ca283c66506be174c32841d9840a05640ec44c98a7614b422188530b29119e19d845e889f0b540e781f68393110424c81c887f704b443e43e581a209da1f0c4410aae0d0c24b8478876315340c482628747086c25f83858ace0b8c2c3886b06410d8e2ac855b051f2014146c3c910210a2e226850f0b0d094e2428189035907fe11b82b910c10746163824e82ab05fc0dc411b8236023c03f40b7801202dc2e386910bd104060aa81010e3a07440ff871b04a61c8a142c41904ab0e941de42538aae0d0c23f87170e2a1ac424684930e3e1c2422084790326065c38c83d50dc6016c1aa8353073a0cec03f801d08420e9c1de41ff87921c620f1c15f049d0776175832083a31c842438722839305dc22d41c388d216920dfc19908f105560aa81010e3905562ae811f0e4e14fc2a185450a8e1c8438d870f083e055437180d103170d0c1e2415587aa1c6208fc5410ab904061e8871881fb08e4153824e81f710ec22640f38d26172a072c49b068903162b08586810b1a3c34d4083894e13dc1078209053501c61a1833f0a6611e2037c11f07ca10a2024c5ab0a1216a2023c56b0521011628685130b4d009e2878513089e009642c824e804718a431685d90bba1a6c33081548043152c1788264800f166c28e859e8003012402380010dca0214012802300421cac0038745004e1c2409a80050e79009e2f782c9074603f41fb85ff0c0617642ee86290d3e095400fc5130b11001e00080490e56011c37280850182020c040802500460084022801f004e001c38481330e561ad439b87350e620a140e4825d054e0ae439787290aea0a94036c06d00fe03b4185829c800f1ad439b87350bde01bc398872f04fe17f404d857505a21cb414d829d046e06fc0e180070e51009e013870900e204cc39840718d6a1cdc39a825d054e0404397406d83960a2a013c5ef08cd00161e887388003011c00280210046009404280c50dde000438286f9004e1b8c1e8813b0df9009e37482c901f5000602380050042008c01280c50dde0214374800105a20b6c376806f0dc500060238005003e01140138023004a020406286e90dde1bdc35786f3000201b437180e50dda08e4038849b093a1c0445486fe80e31bcc35786f700da1b8c07286ed00e21be2072c5fd03a101c603686e30dee1bcc11c82af0dce094c31585db0ce60f2437d836303160392036c6f70d5e1bcc15882c50dda1b9c2fe809b0aea0a6c14e8007839607340794001808e001400f8021004e008c0128081018a1ba437786f70d5e1bcc04280fb0dc6000424e86ff051e19cc2ed862b04aa08d411c81d10dd900060028047003e00840118025010a1ba407d86e30d5e1bcc00382350bfa072412a86ed0dd61894314862b0c5a17842ec85db0bba18e431086730cc20002003c005008e007c0108023004a020404280c50dde1ba407d86e30dee1abc37981d10dda08e412a86250c5218ac31685e10bb2176c2ee86390c4219cc330828d04fa1bac000c0010df1000e0f486fe8003011c002801f008a00840138023004a020c06286ef0dee1bcc042807100da001c00180010792031c37d85eb0b9a19341b183b103161b9c0f181dd0962128c1c281ff0e0e0bc4149418b82fa062a1d8c047004e0f2437d8025008a007c07243638a760392146c047000a1ba437c80450042009c01180250102011c0418005018a1bbc00f808501f61b8c14686f30d5e1bdc0e886ed06c60ec437341d1813615d414d829d01de03b400e81d100fd0ec602380050042009c01180250106030406286ef010a01c403680070006000411c82550c4a18a431685e10bb2177431c86210cc2078c0ee83c90962128c06386fb0bd6173432681ff05260b841c2870705e21bac2ad8274870b16f44484363845606f40be83630dfd0a3629d86ff06c608ac373828d0e050d8e37b86af03761464093c12700fd0ca61a183c681e703cc03f40c5808e00140428083010200940118021008a007c06286e8863f))) (q (q (ReplayFast.packedGroup 6 0xbac2f081dc924b110423c492385d20c8a45dc2471175248612480ef0539247e2a580b305760bac3b6491d846e0bac132467f848219fa48dc243048a0cb2447c88f0b1913be27785b08d3b215c34e8586923312e40b68587122f21cc127461b841a06822fcc293013203a61488293094603a42fc861a922b034c1d3833e9227087c19349118a421162406c3431019243e1f087aa85cb0b94191490d90260f84415490b8ab2111c0ce84748cfb0ab4159876a898f0bc42d2435f898e0d7c33e450789c21692201c507080524260888292920f0fe425e8584920b110424b845a92070e9429c49018e7223fe1ea86e48653155c19448fd80ca00da47dc70507aa202247cc7fb0036004400c869291ef124c40346c58fce1b1247ac3d710011f8e2b985710dee00443f148f3904a1344478c7f90036004400c801c91df124441248ed8a8e1d9a475c619038d1f8e37b85710ae61f8a474c8330b762072473c4d310490cce19883330a7123162ab849711890bd6269853b0b39044e2b5811305e923962b5841705e9238e2b582f309ca169246fc73711bd238626f847491af0a9c46b48df8022006c00c86528c6f18dc19144b38bca18aa21ec4b3087a113217ac2f50b4d237619b849708b11a06340850291b715c4265859c91b3226c12746c580221b1245ec7bb1179235e30982e711a5235644d83208cd7004433548d391360c8a468c2ed05de01ca467c43b090a1132466c4d1099622fe3b888be82d305a422648cb8f1a006c00880190d0d232622685838b06140a463c47308f2083427b48c5868611041f08473041a13dc0d084a702a2116a461c0ab016a2142460c54909c6169230ec0110c39105620a84170bc518ee008863a917f006c00c80110cf122f600d801900221a12354c6a90b491f863d187e0917318fc424887a908714cc1e047e18fc2166400385710ae6135c008463b8032006c31d43a181d20e8401c4841868611cc3f6c53307791f8e00d80190d191f862cc80070ae215cc26b861d8036006430e466b8036006433546c580361b123efc54b04c51f6e2a884eb08e51f5e169806103dd1f5610b84b50bc51f4e2758445095d1ede0e688b9003518a6124862900311e863f683d70ded1d4e3a987ec8f3b1a341e786728f13210c40683cf0df91db611b847b04a221243194753879a1faa39ac249048e0d9a11dc23b047a173a38ac0ed06160a62166c241061a08be2bd829a844f0b34113822f0d9d1bce39f84b90e851b3e04d807f01da0a62365c247054111ee11b826488ef11dc293847a8d8f1f9c0e681cf00221b1600c86b080d700c4035406d85a601b200ec6dd00391ae636986f28d271b7c349468d8d5e1a32343c6bf0d0d1a1636286848cf31aec33c46b18d9e1f4a339c6d10ce519c636c86708cd71ac433546678dc2199a329c6b50ca518ee35c863a81cb0e44072436b8d960daa197c043065d0d161c8834486d71b1c1b5401b80360daa008c01106d5006600c836a803b1f7c00e46f38fae0072349c7e100391a36379801c8d0f1e2400e46858f6e007233cc76d003919ce3ea801c8ce31f6c00e466b8e2a0072333c7e30039194e39a801c8c771d4c00e436786ce0072197c32f00390cc6198801c865b0cb400e4333866600722fcc63b0bf10d7e333835e8c131a3433c45e78d1a182218fc693063d172e34985ca810f19ac04345e58d0e1a121afc65306bd021e2f3808680e7179403945b9892e1e722b6c2810ce107fe2a581fe80db09040364083872a020a264c5410ad90e8e16083a288bb0ccc26440718aae01c2227c5510ce50e5e24c845c87171e8c3d0418d899e113a072c32f01c9008611f8020807700ec0c640c787160e5a01cc039018d0e7e18685b882370e4c08d438f871e0e7a06cc03f01b1035e01f80d6834701040d144f5872a13d20d0c04103411a96331884088530e4c21443ab86620eaa279c39509e513de1ca84f689f30e5427c4345865e0d120ebc20903ad01be1c9806e8bfb155c1a1847281e70d0c2fe4009801203cc2f5465b87fa196a2dcc5550af616e22e5c5cb00111a8e2ae84fb8d4a13ec351404b809606ca348c4910926209233dc4910ab918e63d781e90f55181635286388b8f023c33d4287850e09ca0b9c00902e6171c34886049177073414d48b98afa0a6a45bc8590e611a3e3478730916b0f241ea86fa9167156c06a827487070e041c181f4915f00fc02086e10aaa09ea456c3d50e0522a606883be8cbf1e8c32f48a58926047a451c2d30c51225e12086298afa073c14d4085810a18a2448c6e502da1bfa444c3d11039221e0b6882491070f54373487d87aa1baa438c3d50ded21b627585b08cb70b24059865a90d3033c21083be878b199439643bf877e14a41e248618ac216220c5c557031521662a386648cdf0f443c9429f8cde1cf214cc29f0a620a622ecc5410bb1214e1e883d50df9213611b83b08cc70f443314085810a0692422c5450a8e1e4219ec32d06791e863d088830e211f3e06583c088bb05f4220845c8ce309d413980cd0ce10bee16782fa8f6706641f086fe8b7b15042de479d8aae0d0c2208473078a1c9e26f888885ff0c0417f807e8e3f0f24409470b82e2059c39f46c1846e21ea34fc52f0b5d11ae2a9846a8d1f151c33bc6650f8d175611885d48b6f0c4c18a807e8b6b) (ReplayFast.packedGroup 6 0x20d42ef8830906b0c440e6801503da0b4c0fb8175001e06bc4c287430d222634166811f10650c461698015001e06bc0e681ed130a091c41a857b059a0a6c18885f31332216439f4999802a20d412381cd05a615ec14d81ed059a003c0d789990bbe171c0fa4999891a266241ac2d3002a003c0d781cd03da26144d1883503e9268e1698015039a091c4d180e30b8e0a6a4d1c8a505a6005400781af039a07b44c289a302ea1cfc4d0874693470b4c00a800f035e07340f6898503ee20d62ef8827106a2686246811e933f1a4441982cd1319267644a8766933720a44c187ca933322543cd485990b21e524cbc491023d23be33288ef0ab9265615e878483db005400781af05a601a40f687b69327064c32743618e7e0b4c3a1848d023e1d1c16683608be70054328822d0be526460fa81ef0962057c226498f931e24ec3bd498f82da263a443c743110e1df24c5c9851315263e49d882293172624186848106c2120449d898a931b22543cc498b912a1e5a4c4c4810d4d260e4a4897b0c8117862f087cb13061e02353c5bd0ab917862b088c10bc21a9c10f854f12ba1f0a244c72b0e7e1d143a187470e821224398498781f61f12273c7f710661df43ee84e70f8d03ee3b587c30f0a0ec407d44e79056139c3cc48778e7e1d0c3a388770e8126160bc851703ed260e4a4863d0c7e22342a780fb10521584460458b857a1634350862f049e08dc2c5879493031df44bfc21f0e55145e266851683db073400a800f035e0b4c123806900c2006c04d82b508921b2c2be811d00da0c6c105820f03da12ba2efc4d7099e006a28bc4d50035122615e8516890b08044bf448189021214411848910491216242848f1055120639f874309021d021d8c2370bbe0ec24bfc22706351f5e365801a859f05440ac819b0fae0b3a12ec0ad04b90e062cb83810b3125f628485868aff0bc43ef401f90921a5c00f8250871b02c411d422185ba134c2b9859c835f0b4c078857f0e6a06ba10ac221042a0e324bdc49312d71964226850b0cc908be17e822e8b07138c2c146cb8afa1b2a4a5c1cb03dd1f3e1d387ce923b20a4175879482d7087c403416182d605842e7491184fe09d2327c247088e05d432745df8bbe19d2470c54b12391f560c388e08d9f14cc48844dd87220e5423b44d989b20d9426e44e984461f5220ac55709d1009e15e8026871b0e3420a423182fe08c202cc27d00b103ee24480fa859f0b3c36747b7848e1eda308c96d0c21251e24c894a8c3f0adc30f492d8a7624b24a0c4971281012e116804a91cf12744b545d18ab6174246ec44111b9176e2ad85da91b714ec46d47db91ce1d823e9c5770fa51d5622287da8c771d5431d437f8afa251a035c37f00d5039602180e4868b010c1a241ad8912087c0d64979835a17be2f7824e92bf073c150476d854e0b8c3b648b3899e165a30ac6170c29149e439858c804f12e401343e385ba133c003412382460f8c214438f8a4e146c22d4231893a0cec4af838f08c508a60cc85591249079617b824104e5012e0bd804a80b3126c2ac81990686016423c8231045222ca02cc199093601640f24155893a055202cc5350a4e066424d805892ef127422c4925893224924bac4cb0b2d22ce29a82ff116601fa4b9c241032a0c24139497182e212ec4ad496f888e064c23a412184ee0484139496d807e010413b469d89721a744ae41b5836a00b40dd451184861442256c4ad0545257e029833b06a1221625f80c480b3257c13981bb00b20bfa393c4b907e6140c442858489d30d0c2fe872707790bb62a482ed09d216924b5c05302fe06f21c7c37b071d21de2b084b910ed25a63df821b0eb1259e3de821b0ead25963e2821b0ebd145e25c851712b9258e1a1835292c30844093495f807a01040dd495d8972256e21d8481089925661ca83930b5d255e02d81bc92ab106c2bc85b292a70fcc2c4495184860cba045c1b5011606e24a7c0b3015a1be24a6c2c905761f222edc2450bb5252e220817f02ee0cbc23c466b8e2e19aa4a4c2bd0d17087c19042718d1609c24a3c5750afe23e2105c20704160572481c5790aa6240a34fc39107260e542a9869f078d092e00d824a88a71d2c0b3872c84970064008836b04960cca1f8c3f108a50ee614083b8822f045c07040a9815209424a2c4410a761162093c137024d243e249890f03321cba30ec7a3081218720d8c1b106a1250e1f087a6921f1234487494188820f8430d85fc927f14ec2cc461d8822187249ec34308d70344235493b8a8624e6245855c926f08dc12744b78ac612dc2c348778902178228bc5170189035e20f83bd077e14bc1d380d7024216ca340c6810b49178646084e30d01139e0c482eb0a96158411b82bd0c2a17840d486330d421aac42485870b121694325887710f60dd427383db06bd06a611b86470c5e177c0d483208d53152c23c8473030e137c3548614926b223446044538aca16220d4c2630352093a07dc4b902da03ea013c16d08a6009c34e42ef85da0bbc2f144b5896a24d23eac2170faa178c49ac5630b0d24ce29985270ba124c606282eb10dd24be1218559033a09ea496c59d0a5a116a495c89b03b918861df83c30c4214dc09188b2919f05b44674325864a217c23d492991360942493c4bb0a0521de11b887689eb083c27a45e1843e)) (q (ReplayFast.packedGroup 6 0x37c4c982d3002a003c0d781cd03da261405e809a81f71a443a140bd8ef21244395409b804e037c05e899c804f0b4c0f681cd004e1c542f982cd002a003c0d789851311009e07d836505a600540e68247004e08bc279809b039a0b4c0f68015044e07bc0a88960804f0c441698015001e06bc0e681ed130a009c09385c7026d052644d8854826f073432881ef0e62055c0ae8742824f009c188858105a6005400781af039a07b44c288bb053215ec07685f30e621cb43a382eb024e07bc0af8488824f084c43b402786220b4c0938027026e22ec2bd84e6804f049c18882d3002a003c0d781cd03da2614123814903de057c3e380270ef904de09381a705a6005400781af039a07b44c28213026e07dc258882510561e6444385d2826f005410982e1024e0b4c00781af039a07b44c2815f0415049e1698015001e06bc0e681ed130a263c1698015001e06bc0e681ed130a0c4409381f5096204dc10f81a30a9e0af43ca8823031208dc2f781ac826f069c24087c30f8a1e144c3895b087606242a682e10cda22ec431857b08da138c3e5412785a6005400781af039a07b44c283110426068c2e388bb0af6049c3e187c50f9612e42c1412786220b4c00a81ed001e06bc0e689850426068c1238149004d03ee18882d3002a003c0d781cd03da261400d87b708921b2c2be82e101da17cc07d81f703ea12bc0af8213044e080426f8127026e120427c82cd041607ac4c3420b90561e6441282530ef907ae0d182bd129218fc32188490bca093c281823709721e520d1c7790ef61d9c25c85d2826f03ec0e682d3002a003c0d7801b0d9603b405e8484824f07341698015001e06bc00d86cb01da07b407d81f5044e17cc22487b70622261439881a30e8503ee16981ed039a005400781af00361b2c07685f30f6e0b841888985048e07ac10580fb0e7e1cc4113822f024e07bc3a3874102be085207dc2d303da073400a800f035e006c36580ed0be607ac1058269130a04dc07d426985a6005400781af039a07b44c28481091e049c3e1413785a6057c0f782270f8605b43b540fb841607ac25882d3002a003c0d787b705c20c440e681ed130a04dc3b580df0f8a178416680fa826f005400781af05a61edc04dc137013508564ae8561126a19b2105c1eb002a003c0d7801b09620b4c0f681cd0d9603b42f987b705c2261441287c70e86089c09382f703de1204415879902be10ec3be83b1089907ae00a800f035e006c16981ed039a1b2c07685f303d61d0c1698015001e06bc0e681ed130a1a443be899f01be168435341eb802a003c0d7801b05a607b40e686cb01da17cc3db8449130a0c440f581a382ba037c395415d8e7e1d040ae815f12ba1cac33a82bd0c5e1a74289824e82bb0b840e6824703de0574105821303460b3443b41eb83d6005400781af00360b4c0f681cd0d9603b42f9898b0f6d07ae0f58215050d0986134850d04c10a1e06f80bd0ecd07ae06f82d3002a003c0d781cd03da26143bc40df817a049c223831105a6005400781af039a07b44c2824701be0a1c0af816d03ee1f0c3ca84b1057a08dc0f582e1123a15ec45d42878292091c16981cd002a003c0d781ed130a0c4409380bd01be009c143428b8c56213c42b869b0515009e34888950f321e5415e80270972162c4bd83710d36158c2c3428785a6005400781af039a07b44c281270f86037c3e380bd0f0a0856247889481bf049c4c980bd05a6005400781af039a07b44c283110e621cb411b82bd1326111c0e682470de6037c3a3857b05360b840f5815f11a6093a0f5c1ef02ba084c0c383210c7a18fc42e869712fa098a06fc2bd126102f64c982d3002a003c0d781cd03da26141b082d3039a005400781af03da261416680bd104a229441440bd85a6073400a800f035e07b44c282cd017a20cc2a088ee817b0c442c082d3002a003c0d781cd03da26141238447033a05742ac80bd03d614f406f821302be0b3409380170a3e12e4247801b0406242c23e834706860d2c1c383ab07da14e42af858512d61a6a06fc2d3039a005400781af03da261416689930ef21df4307872a817b0b4c00a800f035e07341238447033a264c0f681f50ab20b3409383110b02261429e80bd068611f404185df0a5e083c28c8286817b085412381cd088e1564169871503da005400781af002e0eac29c80df06120a5c03f810d026202f206fc559033a005c497827301be036210ac1cd002a003c0d782d3070604143eb42118e721244401412785a6005400781af039a089c4c981ed130a0b3c12382fb045e0c4409d8133024e10a417c821111761edc26f852f0a4a157c1b685f70f120ecc10a880d0779085610a873907a61b9210ac1ef02be07d425886810d5a1bfc38386f90de2123c1f987270b0a1a5434d888d0cb210f44c882150a16168a307c60f0f011a061e9880b1006183e247811e8bef2224403454f891e073415e898305c222ec2af858712321a6c28a86591321147e166848f097215f444b84af05c2137c4cd85030ac21a0c340854f0a3d12160e681ed05a607d400a800f035e006c3db87d30909158e24784b90abe143c2b28563053611341708675130618bc3de86c30f721ed43c288c30bed160e2478583119d177e2be857b09ed080e10184f684a7094c307884c8623005400781af0622) (q (ReplayFast.packedGroup 6 0x2b42ecc8530df113262a080ad0e0e151440b85d901a21b8429f86510736067c26483430a6614dc23e820f04f518c631888208ca3150432888208cb30a040cc82708ca31504318c3d1101518a62bb886c8bff17fc2c3412b827a04ac03f462181a219fa308c0bb11f9107629d817d0839183e00c868c8bef0cec1d383308be704c403f45ef85aa165a2f6c50912a51786286816d043e123c4bc45d583320a041e9807f0a6a174e27880e48447087c11145178af601b21e9c96d07fe0f4a237c19108dd017e0bf805f006d01e603c814680af015c03f446d815a1b9438285170e0611b437f454d8576088a1c0c281033209c413b8429036900ce02780e1085200cc0d9409b854a0aec15c82a70dc61b9c376800f0aea09042cc83810b2e1024267809a8a2f1974377406d826201b2056c0ad0a86145a056c0ad0a8e0f543c744f38ade16ec2d744dd916a1ffa072c47d01ca11d2056c0ad033213cc29f84dd0a9a173620f85c789360d0c3f684788b6f13ac222847c8b5716ac33e82bd0f3d16ae2d587c88b17162c15d82a70e21038e296851d0a5e15bc2bd80e30f9219f43cf45ab854e1ec22d1c7bd054e1e922c5c79f05621c4a2c2c4cb08c1160e2a18545102106d629a819908f206d428f457f861a090413d456d8332147c4924563832a01fa2a7c2d70539147e12289508a2f0f5440240ad89e602b426e85470a3e02b427984dd0a9a145c29885470a8615041ea85bf083e16d4402878f072b13c445783948a9b15141ea87fe8a2f02b427984dd07aa145a29ec3e1073a067c03f451f86060c1435f839483c714ec20581e28a2f16fc2a380e7049a0c0c3c745038022006400d867286a30064008801b0d7100b61f080410686125c22083a5074e0cc4362833b11ba0dec22f802d06a113e600c801b002219c20f1c4d1069d035e0f18460815b02b41ea8738815b0f543de84dd09e602b41ea85470a86039c403853f042a201420f834303160ef4142803f0f1e200c29b85210a5e0e9c06a849707c21d540cf819d0d8a22741c18332815b0f542a2854301b6201c05688090ffe035c4024391848217b2145c28b049d0c4e2a2881281af16ec2b7824d083e0d0c0c580d7007e0c4c1c8871889e70f5c1ea8800859b1e3c38c87570f4a104420486c70599139e48c881c81c70af415383890f62038c120853889c70b7417a44dd8a8212961ea880a891300fc02183c2890b00fc020827089031024362446d8a12143448c409b80320dac0088332812f025c04d400f812e003a02cc09700b1117604b85d48893025c28b4311812e0c42125c097049510f604b86208023025c0084019812e006200dc09700350bfe04b82fe8853025c2e343ff812e16da15ac09705690fee04b869887a7025c2b643b1812e18421cfc09708b90e6e04b83fa872b025c43c4393812e1292036c09700d901fe04b807e8723025c423438d905a0af43e2405380a60ce44b14389932a1e6a1c2c6490f920b1c3a74383809a0ce41cd835686e3253439282bd0e250d8604b88970c52004419941bf89360d0c0df40938882236c463408d811a024c0dd41698a1612ec247816884d70f84135818a815b143405682bb1252244a172c7db1061088e286821791b20c9a10ac5090a1a0af448c420b808622c20fac75705ea200a0f5c80f09a61d620d7c2e703d5055e1208276812f06bc04b87fb02ae15042a387fd0f1a16ec0fa41eb854e0c8a0d6c0b30c25068e2ad82410b55059615c8836813b0b1442a409782ca1ff404b87bb072202742df814103d6068c10a41658ee205940d187ea82cb1f9c10580970f7605943fc8217046a08e411b87a30f1a0bdc2ad8273033206b210bc7e70ac2196c38b8871012e04cc3dd420b812e1eec0b2828310e106b61c387f483470ecc04b820b0f75049e2808320812f049c04b4165835a1cda04bc1ad0e6e0dc43fa80970f1a066424d84dc812f1dc43fc83610f46159c0d187f10972161c350862f0c8e1a5430282390f9a1b241c482e3070a215449b82e50526088c10b802b02ca025c42d41a386e21fd43b881ad0e6e0e441ca8499088213740d18473030e06642a8878d0ffa0bac30a43718c161fe21b0c3610ffa0e0c175878d0ffa0dc43fa87f9070f121c08f43838ee20d843fe85610ff206b439b863711821fd41b8878d0a9624c430a84b9030e0e0c3f84371835a0dc439b4383893213721b8c19909ba0db623f811e86c30e4c1ca839f0f1a151c0d7c1ad0e6e157423f81ae869712f42c6434780ca043217dc4bd07fe163217cc38d04ad06b617c878d035a1bdc17d87eb07921f9a17dc391072622a217cc5470cca1fe2167c1610bad06860ac81a0852f032413b41a38a86068c26e87f4850f156c2e6426f881e0b5c003426985760c8a0fac1f50f41094e3f6847c845f08fc2bf41f587220e4c0fa415787220e4c1ca853f0a82150c2a385450ffa1fd43c687eb0b6a055c34f852d04de11f2113c541109508563f580d78aa6035a0f5c393072a07aa105c3cf0ea6050437b41f591521d4a0f6c2bd018907ae18185b48347150c2a381a2835f18c402d86f7035b0f543f341a38fea06643c64189846e0bac3ef415d88821aa20abc55512b10096012844c826f077443580c4824f0af43b840df92e205c4012409b824225cc03f402785820fcc447400f804e) (ReplayFast.packedGroup 6 0x12741a9846f067619c202fc05f00f3212c036405f82c20a04155805f00f20d1417680e180b60a0424e846f06aa0d4c19d88b11236032404883b080f30a040398079013f0f44401407985020aac05f809f00f102fe14080d104ea09c429b8371032a0f0408d88e6813f1274140805b01a209042ba81a3076210a404888e7037a0d5c05f8455013e14e202fc16105020aac02d80e100be082c176c3cd101d082e14080d100e60aa444c80bb065d017e140805b01c2127423788b1041602ec1a2805e855700fc020807b00fa12140ab831881c3032405c80e0841701cc15480bb0172082a012c5130a1e0092154c0d1087905860b0829e853b0f443de421d87ce0eaa044c6470c5e02220b0c00507a2048e47b855c81ff048c14e408985760224054c161047a02a2044c323043a0c9a039c55b01a210f4039808901c103ae15582a88113014428f40738ab603440708089076100a615d82e106160c24191807f0c7a18fc040888d01d6212407f825104ae00a4289804504760bb420b807286e314dc28f85d086c314ec22f431386fe0e4a0bac17503660894116807e80f3046403c831884631dd415d871a80bf0cec02f823085f302ec05c86b8824b04942f942cd890a158c138419d8aea17ba0c2c53b0309015e204819c807b00f402b42a98b161da213dc2b904320c82137c2810332156415f82ab0e921da4327824102ae25b404b80c9009619e20ddc2810332156402d849b077206ec0af8213049e0c8411a85c8843b0874468416182c209ba13cc2d505e909be17c824e84ab19243bf82c10e91093639582bd0e89088e455876905521d2210ac5c30b2d080e2ba859683d711e423b84450405070605c80bb0d2504f605c80bb0d61038e323832081ab15640cf830904f502b648485f8809b01342a180d5103616f429f80ad0e02160c2a3879701c620b440285090a1a196c09a872081c7107c06883c10a5e0efc02185bb09e60934107839a81ab01342a1806d87a22012026c547015a14fc264804d01c614fc09e819901aa01b42e684c8827b035402684c90a8a02b4372893d0e75035602684c90a8e02b429f80d501c721140e086ea814703bc05140d581c60664036853f0ca2034414080d480db01342648545015a14fc37d873b050201b41818659090a033409e85d480db1514026873b015a1bec264806d0f7d0706396834300b6126c079875506aa0de4465842504a9035606a827682ab06640aa856c81c7013439e804d000901b6409806d05c20c343d382a703320a0402d849b077206ec0af821311aa03f2036c545009a1cec0cc82810992142c29f8659090a09cc28880c9019a14d433985d501ca055402584df101e25a43ac848d097605c4464404d838201340368547015a038a0e0c04d099202b42a0854500da05042df83030df6107c12685b50a620e52071c1410dd501b62a3806d02d21e4a036c651009a132429f830301c601b20b4c3d10f1d059e16c88a681c7034448880d58a6e146204dc0110036183a036c5450cc61ffa026c4c90a8e1514026806d01361efc49e8784813701b4026854701360354071879b0f2a08543cc40e3899224f407140e781a2062a06ac53f0a82151c264804d013601b407180d5034e039c3cd816908a60d0c4a08167050a11220b4c54709921424286853f049e213c34d85870962059e20f8343092e0a141de87550d9e0cdc46540e78992039c07140d581aa0e22071c545102a1514284850d0ffe196c09a871a813701b402684c90a7e15bc2dd809b083e16bc27880e3007e0e6a071c41f077e010c1cd409b809a01b404d854501c6203c0b682230625038e2a2844b0a76204c111815f02ce07ac482409b899216ec2b785470a7e0aec15c82a70136107c2d784eb09e2038c35f839a81c715bc2dd824d083e0a9c15d82a501a20c340e088ab071614843f0409b8b76151429f88450e361d643d3840f07c60c34137895509ae140a036c06d0f7a09e4036c09b0a8e14340b4806d01c61e543c983890f3605b448b85ec81c701b40b4809b009a13242a385410a12143429f80d507a2207c273881881ab038c15e80d480db05a404d804d0a8e01b4337416b85360a740e580ed00fd01b603683d1103205b4111881c80db13242b7854105720a9c0b583d10eb61ea41868241115e01b20b5c2bb020105a604d81691006202410a880682d31a9404d804d0a8e0b343c780d1099215bc285850d068614640c589330d221484401816d049e18ac42b844d09620d842cb816902d615320b4c50d100605b4127862b10ae040416e875702d2201a1b0c4c90a7e16b4403847d030e1782166c6a50a8e1e3c29f85410a8e132402682bb05720a9c152856f0b02146429b8521074a0b342d187190eae1674186831109ae22bc1b0419d8822004204dc09b0a8e19bc04d8663009a1324073c0d10686146448a849707c2062c3aa83a50082067c0ce8427066201fc1c1801081ab16ac1b883850dbe01b204dc04d0a8e039c3c7809b0a42146204dc5470f1e13241a18519092e0f843aa819d0059013605685450df61324328841f009a069c44885470dd61bbc29f8343077a1c0c2368521044616ec04d404d8ca202b42a386eb0a8a1bec32e80d501a600fc1a1849707c214f40cf819d06aa01fc026868c8cbb02b42a286fb0992194420f818a8ca3))))) (q (q (q (ReplayFast.packedGroup 6 0xf2440a86df0aba096423f88270377016c1f0834306aa065c43481c282d72284416855d0792123440a8661104d049e1e4881480f30f5403c81270ac209d43918073026a1c0a040c0810e3d049e03c877d057a0584350864707aa0f2438188130646020617082e705d61ebc0d1879880f3158403c82bd010215741dc812703d902061ea82eb05ce0b8403c82bd0ac205842d081bb0f061e2c3c386bd0d7e0b0c0f6827505f2241c25a8861114212c425c870f0e960fbc3cb891d05a605f417784990882020422d85230a3a05aa161c2eb02c201e40dd86eb0ac21a54446855d079211fc41c883f0f2203cc1f085b90676064c065868683770b9c17082bd037607b425c88a105861bb43d687ab050215640aa81f085870af417082e7037622840f684b9073d01be380806f0dfd06ee35086470c5e1574243848d073e0e4c0dd87ac80f30f5403c82c30dd1049e1ca812687731a54350888d0c8e169427f8320858701cc16181350e190b0e2b082c304ea1a54350888d0c8e169419083a189fe157203cc16105d60b9c17083c90aba121c24683a10f5a01e448787a687431d9c1cfc3c904820d8c1c98281034609cc0cc881087271c043d988b482c305843a283398cca20c20b0c3d507060e4c3fb87dd0e8605843cc86db06721c8c03987030aba03ec24583c91056204c48683430082067c43485f287270af41c9886f057a15840f68395064214042ae43958d4618f21c9c3d50cca0bac39680730dca1574243848d0e821cfc1c981350e110e4e2b0827507921a54446873b071703442dc43838efa0dfe332872a86f3156c1f2435189a60e7c20e434789a218ea19fc291029e00ea130c2610afa006219cc56101121a8413a431b8aae2102188c21b124d0be6160888484eb0b0c43f421587de16220f8c5590bb9070e1ce807e835f2174446822f0faa16920c6c0f111bd01ce2d0831d00e5034e1d380d30781061620884d10b39057626781cf03e10546221845a827b104426b859c80e7001403988f50df101ce002885280df15640cc888a80530f5c2ec40058c6201bc00287c100521e4c40f88010d4a1ddc2b082eb057a04f4446864b0826057440d8073112904f6312869510aa0ebc430407385d6217444681c303110016037877700de20043e080290f260bac11b80730f5215ac153818f112a1a94002871d0166247c12880c10c4a217444681890b4a061c2348150800b01bc0148793000a04f440c8259103904f63e087930a761274352813d0eb60b7420e84d30a5a085209ec895103a086c24381ff1036061c1f0407380de00a43c9823710021f040028073103204f438e80b3123e0aec12880c10d4a189442e8189112a061c23f848302a301c440d413d80de1f04014879305d6001409e875b057205c44698936827b0b5c02d8151001e0be435c817b00ca063401b833906a203c4204810c80e71e4c40087c105d61274352807304221c72039c53b0aea0b5c0398185081210441a884cb088604f422d81770d71051e2218584827b110c265865480df00a403783d10f1e1ef4404813d057a1dca09ec56105d621bc2c4842d0c6e192a087c647064502e611b865a80df00141e8805b079a1ef405c87d10d9a036c3b9810f0e3201bc16b813c821f0bac06d80f7057609a430a863d0c7e061c42e884911c224dc42a8895012a057c015814b08fe172c0db85eb011e00e4087814680df0f443b983cd0f7a02e406d871900de04f63d282750c7a06ba037c3d10ee61a943de80b905d60014039806f018211ec42e863d027a1d5c15c8322827b016c2c083110d6204f40bd8065006e063419c86c5061703c4204805e80df15d40378805053f182c4034275854e15ac11b82eb10ba181444688e1052623942d3809907be0e820d4c22512950016002829e82c3158417581a9046e0af413a86a10d5605842c480c507b6157433285a507f2127c248835e823b0a6c08e82a085db0b0c1914045867e0d0c022429d8676118a08ec11d01e909ee06783be84eb0bac0d486ab0c9505462ba82d7049203bc49082a103960542130c24901de257c00c42538aea0b5c17a8409082201940c0818d00210016002829c84230aec059814906450576446885d0686062c022c0c100890016352800504a602e40ae83d10421057649d82eb07a21dcc40488050ac2155c1a1849702b9094e002802907a224ec40280ff042308442ae40ff8a762312022c55704c209940c38513008a169420984df04a501be0c5833f00de14dc07f405f81760d1a028c05100bd02e6014816880e702e4039420b816621520d4c2bd035101ce12480cb00e5058615c88b904f5054608c831a817f11e423981510c35028e269819c80f30bac173878280e70e9c05140298052202c01483d11041017e19d81810c2100a601487770f820584352807300be1c72039c2bb0da60a0440086a50166016c46b87a903460b8421483230c7e212412b855d02be11fc0de402980520a7202fc55b041500a60b0828104ea017c35281610502156c039820b0556029403683d10ee61b343e887e50e32202403c83f711ae027c3d28029017d0aa60cc85590932251c1dc405f82c2017c14082758ab20aac35281990ab20a0406882a90bb6196444c8033065d017e02f853b00f2027a105c28100e602e4105405f80be156c352411b9046) (ReplayFast.packedGroup 6 0x3740a440a787aa202447a83d5014e1e3c0e883d5100e107c3b9804d03c1029e1ea875705821f4436687e5063a036c1eb880712ce0e8c3b981fd0c7e212442a894f01ba029c19241fd85820c9a0f0c55d090e20140cc839483a30f3c3ff4151899a05420a3c17d028d0696171861f10d60bb2057c1a510e617d2053c4bf05820f544478327055618fc0fe81df10921a5c2c384b50a26159412881d1080602bc053816306ee173c47581e08557223c193863f0c861a5c2f28587096a14142b2836f0805052e0a5817284f30c8c42f82f484eb01340f44269874a10941e0411982320c5a12bc30d04e508ee4378586842b103c16f408386d6006404141c38e4a103440f40ff8ade15ec3d840eb897e223a06ac4bf004d02261fc84c30b1902061fc834a80f3159410a40698afa257a030c10d00d201841894073808a1df40d78081008a01cc3d7856b05ce1fdc36d87dd04d2150449d808910561aac24b83c90b4a169c075881280e701142d08073035e071c03c80810a82069c2ae893b08fe0f24415890d102603fc1a18041033e21a40e180d4810309a402280810f5e1df405988d68103071c022874301021df40228269038e01cc2d0831d0792204c11d82110f3108ee14081a30ab60aac184839a8103011404041eb83d602d40b7825683d7173c11d816303a106be0d78045104a07ac134c1c7008a01cc09a872283d701140f582bb0ef9089e3bd83430ee907ae4cb80450e8607ac113882b09361df4059891f10aa030431283c910ba204c0c4818700e109560ed825483d7039c0228825038e150402285a10aba120c1e4836308fe03ec41d881305de06641a181ea843b004c005868c835f200c2a081ae81cf01143cc40d581aa039a0e3c0450e0501ce2a0807281ab0344210834301aa00f41aa41af8aba123440340798a8201e20d6c21b0e8505862a581ae822715d413c4035806a0cb2022c3d500890286050821c8107004400d833280df15040b040458a8201bc45281c7035a18f442e8605111a0f242ae808304b2121c0228189030e09a4153811284d31eb44a187aa835b06b40398101026a058403788a5038e09a437286e7023e121c2468701031a1bfa135c2a5064509a60ed821b04460c820e3c1c700e604d40d68100838f020c2d0807302c206b4371840f05ae157412c88b508fe121c37f870111b60d0c2208557118d044e11f856b0042238c0dd81130c1a10041498099007106ee11f856b067e08ba0d6c06f035a18f431f885d111a21241e4855d0926121c2468083008a034e05981ba808b1ba435d87790eea1cac3bd83e1008a03cc0c985f68107157424980d3010506ee15d885480bb0d6c260805d038e07820d6c06f04d206b2041c0830dd506b60dd82bf02c222940d6811e837701bc0dd8320835b1cac0d687488377058410d897f0e9206b408f418d893206320d6c47f090e12340dd40d384ea034c0398135020103ae20984df0635034e13a806f01a603ac31e863f111a212408f83c904d6121c2b585a7082606b411ec77501ce1dea075c27507160a0406980eb00de0c741908213023e11fc24382ef047a05f44ab438b84ea034c075806f07420c8431e888d0aba0f241358493090e123439d856b0e820e2c39f43a1843e0ee439786250ad622341d085a48773087c39781ad13010e062ac8380812f090404b439f8aaa0e7a079c49b01e503ae18e80ea85f3156c17c42218a760882016c521005900ce0058032870312641c0409792da025a12ec2bb04b90c96026832486170b4c1854175802a05d21cfc28107a506d629581b4872b155c2e340538936014a1c9c04d0ed904f616e813c82bb0b540ae40eb81ee03aa130c2d304c10e462ba854e82ab14ac0aa42f984fe1882110c40904410bd6026847a85cb013433240a38a76028a014c42b0051051e29d814681ab090406a41e38b76078a161c5550afd09be2aa8390840b154431441a18aa216da0b5c44b05c9046e10281a081a7157406982bb05861ba4243826f0ef5034e2ae806f02c2034c0b58487091a046a177c28108fe18d441d423d84260a0431a896483771de43bd818d8882107208dc281048201cc1cf8363061225b41cd40d388fe15d403980f50926121c24687410e7e156429d84410e5602cc08d872905aa0bd426988a7128a116c219833b02f20f2432980d30e75046e0b2863d0c7e0f2444688490e76094406885130b7103d624986e480df0bac03786eb0cca020e0dd872c80df01bc173826a80df063407a82e102c201cc2d085750482157423f8487091a01bc14081a303e20d14390805b05ae248408d406f848215d4371870100de1bfc20782d7124206642ac8083128e24b20c6c2e704d603d4170816100e609040c6855c830b14ec0c2418d8aea124c24687090e7e103c2a782d70a76061446d818c815702ac11e82508587124c39540f585d603d437582c303771afc039855d079211fc41c883f03761e42161c2eb078903d617380f504d715741e484870f4e243c3d640f584ea0b8412080f50502068c0f8855d0792121c40840f581ee0b8412081610aea01cc2d0855d079211fc2498487091a1cec3a083630e7e0a1c28c844104d60d0c48a85fd074a108446380f5095909d633286e50aba05ae243848d072505861ea807980f220c40b0870500e62284416816b0f36)) (q (ReplayFast.packedGroup 6 0x4ee09d831e888b170418f444384b60a62214c53b085101d60ab825b00e90b3e1e887e484df013445087f682db259c403416185e20582012c4b9091e05b40124081857a212434b80ab126e01e404084b5059d0896116822500fd08ee064826e83e7159c11d41d983b207ca14bc245052d11060e784cd03ed07961b181e480fb137c03e443d893a119a219c2830c5910b6020853887b70b241ed431f863e1dda065c25b019510a62688318884f078c1b182430a71105624181fc863f105439e831f103201340f4881c863f20041ea86fd063e100440e441585ca2072208c53b12e903360668270863f20041e486a5063e055c079827f01960cec0c986b8881b0a040f84403819a01fa200c04d1141047600b81cd001e04721cdc1db09b1002e005839a824b002c0924035801600d2030c00b00c1038600580e087ff002c28b412b801604aa1c0c00b07010166005805887f7002c22e43f98016246a1fbc00b0e690cb6005832c86cf002c1b343e5801622c2198c00b06610bfe00582fe87c7002c21443e180160ffa15ac00b05690f7e00583fa80ff002c03f43db87fa16320d6c2c910a901b60d6806c86b70d6c036436b86d601b20a9c15300d905860b0806c87a725bc03641f183e201b2114c22900d906360c6806c85530aa403640bf817e01b21e1c88b00d905560aa806c836b06d403643b98cb201b2016c02d00d90816102806c8343068403640f381e601b21c0c38100d90396072806c80a7014c03641bf837e01b20c5c18b00d9024e049806c80b301640364329865201b21d0c99300d90e5e20a806c872b2494036438d928e01b21a8c6a900d90d3e2fe806c8697231c0364345928a01b21a1c94100d90c7e406806c8633237403642f7920a01b2161c7d300d90a663aa806c852b113c036428f872e01b2146c62700d907260e4806c80e301c4036427f87c201b20cdc19b00d9067e0cf806c832f065c036427788e201b20c9c19300d9096e1a1806c843b13c4036421589d601b2108c4ed00d9078e223806c8333066403641a58aa201b20abc55700d9041e24c806c820b126c03640f9892e01b203ec47d00d901ee23a806c80eb11e4036407388ca20ea021c44500d90106220806c807f11941a2401585fa15ec0d24013820a0a62005c0430a8e005400580130d62157423f8041007e0f24368807100da121c36e40438d7e01f403a82890086155403d80f9063201ca07cc6bf0086156c36881570d7e010c2ad80f88087010c35f8041002a002c01f80130d62041c13b853709120f243684107802a09fc1ea821c8087005400580130d0a06ac00a800b0026199c35f8043020e1b4c35883d50d5e0f2423586d082af0f340a086d281f30054009800b0f3901d635f807d00f601d432f80f902ad06ae1b786b082af005403e807b00ea055c10e83d51139055e01f804105861b840ab82810d6a229436e40f98d7e00fc020807b00ea01f432f82c301f20bdc37080150026002c34280150016004c35880450db903e635f80738ab61b441e784850ab201b429f86af050224e435a406d80da206c1d0807302821f12039c0f9105a1dec03987ad0ace08e40d587210cb62012039c06d10360e8409a81e300e61c820f1c82b0ef60e540f187970742068c14741e38e421dec0f182111009078e07c877b063a0e3410a863f1092078a10ac2e901f220b43bd831d071a1fcc3ec86d7067e1a8431781e384162012039c0f9105a1dec18e838d0742036c3f987d90dae201403983fd016620bc00f830d0c7e20ac3cb834b10e6082a0d5c3a100da04d440d40f9900a0e8406d8073105e03e4036881b0aea0e8436c83c91022096c09f82b481f30e8406d81ab01f22014039882f0aa60a320d5c3a101b601b440d85bb069d03e60d5831f0742036c29d81e301f217a20f1c35103b60c741d080db00da206c10a834e835701b440d83b9052a0c7c0f181aa852b0da414a43b98742036c1a7c0f9105d08561a782150b2d0d461dc882f00da206c2dd875f0ef607f4415806d103611fc41d849306a21d021dcc3a101b603e21d0c3a110090c7e415831f0ef50e861ea870087370344311812a872b0b943a0438b8302118216cc2d91165087e10f80c6837b016c14181bc863f09d4411424f84720acc12741f98ad6224a0d5c4cb09f106962a985b081f301cc40240c785760c9a043c2ad05c6185c000403b8c7a0c8a000c567055a151c2ae810f0d42161c2c4837505c608fc132826306ee18f4322860505260a44088809907ba07e40a784a301d2214418f85e3034a03e43038657000200ec33281ab018e021a1bbc2e3055a0c8a087c2e3021d0dbe1ea807286d7016c24d81b886b711042d44285896e022403c85d6800b01341d283bd050a1094002429d893a0a72065c3a701960f0a1a5c923067f0fc417d84e9064d0cce2bb84ee864b1574145c04d0a8a1dd2012c28b004a14542ff43218ad6131a18dc4bf059616320e3c1c70df1095e2aa8256852b0a5427a895484070b4410142af847205c4157824e862f013437442bf857e0c9a14ac41b09e5054e3e9820502a6075614a820703a90c4e398876b05e7013433b42c188fe07f2155c7c30ed6013422841fb85e60a440fd85a48433013433d41fd809a15720f0c5750b3105d60c88174835b065c2e94149843206b206ec2790646) (q (ReplayFast.packedGroup 6 0x9141218673007e0e7c29a800b0502066414a836b036a05ec119408d80b60a040968199011a0d5a096c05b007f00fc1a94119821e1554070c05b019200fc070410f80161efc40b836f0ffd03ee02780550ce6090c1cf400b80160f440a0400b80161ffc1e6814081570134477402b827e04b403f401f900e01341ea8703005620c403782bd10660f442ae847f0792204c2a9841f0f9e043c39183fd0166007c05786330f5e02ac3cc80d3081a03ec42780230e861a6c19a83db0962118c0bb817f0039043e1ea870307a204d2055c0d1061a062c0d1893b0e8501c634b810f050900ae038802b06de0f44474407187aa166c04981ae80570dbc1e888330056107c38f402b805620cc18e871f0aa611342d78091029900ae055883307aa1c0c18e840f0792204c2268071027e1e6415a802b03b60b7a055c833023202ac1e488130aa6107c2d784a7042a07f42cb853b00e5046641983d50e060c742cc851b0792204c20f844d0b5e083c2268071027e0ad408c41738b5e16cc0a6c3e1056a083c08c40ab881610144784071827e0f84226402b8fba1b6c3b08071053a112c40380d30e46094c3d782a70c2603f40fe80ab02be11fc0158831012614ec09e822102a223c2015c02b03fa0a9c11b8547010e159c2458173029a0ebc1d6888084a701c440380d30e460f54381829d0ec2003c129806f10660624028801c84a7003c049853b04a604f4110826100390a762a3855d01f60e0440941898af60b4c4908131056903ee23f807301f606240b58533074a0e9c198834f100e014c1ea8011035e0854419418980e6096c0ab83bd100e0f441ea841f035e20ca0b5c1e3032601d2038c07100f30f4440340718a8e15741c088130c4a223442e876100f20bac47081890182061c03882670b4a01242b08413106205ac14e4267830e11fc26f846902ae099a14ec47f102610343a1817d083a0e3c42140798a8e15741c088130c4a21743b088330aa6107c191829d00f220c44748340853b11fc039825b0fda0fa203cc84f0d3619042a3855d0c4a21743ee83770f5e0af41c0840d0e86204c3b0844b100e0f5403c87030f9e0a7400e800f020202e41fe83db01661284197837300450a760be8051053a040425883da87d30fa403a440d9026122c348890d07d3062c0c380c103d50c8e21a83ed0702204c419841f0aa6151c2ae884f0d3619043b083e910620af42c4855f089a0b8419143e9906611fc2f4840b080a16bc4788215095624ec039841d0e8501c623f807300e10e061e4880685cf14ec0d742a982fe10f20f2c27d03320792133c04100f507ae0268266821f02ac0f540dd8f4a1dcc026829f100e043c40580dd02cb199439c40dd900e1dcc02680dd0df2059417082e30f1e0a04206815503d2200a0b2c807063a013436687d10aba11fc246880300b6010406482950f1e021c404841d0eae059431e863f10ba212443a80fd030e057c0db808f046503763b982a705521e3c17180dc8553201c1c08772821f201c3d2877307d20b9c08782a90f1e0e061c0827510050e06114825b03a10aa615380dc821f06bc08380410df211842b582e7054e013436687d100b611943ff80c90f1e021c08788090d5610742d38757076e059442f88e081930e0406482a888cb01040ab835504b60d443c74461809a15741e683d708fe00a43ff81af02ae010403a80cb01e6064c22ec33b0d61116e0e886f8827304e403f41538126132c2cb815305ed1166202840b0d890ade10187a485230b8c2a3823f0ace18f431f86050d2e0a4415b858911422254251837509060cba15bc2b707e1115e20f83bc88ab04bc0a1807e88a70bac06e444d8aa6107c2d943bf86c611321b6c405081606aa1a6c5a106990d56068827f04b60efc0cf8354869b0f541a6880a819f20cc17287808103033c0404087819e021a000c0cf00010a160678284867f033c19f435f819e2142056c0cf015903a606780e8865f033c1af42c1819e175a049c5e90126152449c832e8127024c29d831901260b042b985710a5a14ec00c801b006a03e422c432f812617a4296853b065e0cdc1b6845888a3003400b8182889f0cdc4bb444d83320f0a197c093058215cc2b8852d0a76006400d88df006a25da049c573119a164416084570ade163c29285730ae2134400c801100360cbc049844b080223ca160c2c10ae615c445f853b0a5a233419b8460858317a42b985710a5a14ec160801900360044196836d08bd0b06296853b09a20b0422d43e986de0f9e39c834d914a201a0d5c8bd0032006c00881aa84df0f9c1f48538819f09bc067844c859f096c1a640cf8fca033c1ea86f4819f033c3f483c90fc9033e07c825b04fe01041a7820d019e0b3c1aac42100fe00f41ce8354819f096c3f2818b019e01fc01e835507a20e72226c7ef0fee12340fe876e8123024418f426f84de1dba0ddc2f1037507ee2b581fa8643152c19041f98a9607e2215c42b0b8510de21585c4863f10dc18f413f827e0c7a0a1c143063d04a6094831e825b04b418f412f825e0c7a20cc419063d101e203831e880b101418f4435886a0c7a0a0c141063d0e761ce831e8843108418f442388460c7a20dc41b063d107e20f831e8817102c18f439987320c7a09ac135063d04e609c831e881f103c18f44498b760c7a223c5bf063d) (ReplayFast.packedGroup 6 0x6ce16a800082f705ec0004181830200020d1c1e7000106861168000833b0b4c0004191900e0f440b9818f900e0f540a0870282e704443e3415b82b600020b3c09302cd05860e58000829f07bc0004145801a1cec17c872e822b15a42834103829a1ba207ac6650ef902a634b80a881a3096c1a5407d90ba223411785a5030e01f204dc4910321024618b81e88007000c22484450e0e005e0e386ee80071ba4001853b0dfe09d4381401581a2053a001c0030e06005c2ca80930029005e02687030aba228424686ff09a2132c04d86f9116a10641d2815704b60ef200ac6ff134217a2001c0030e06102c207818f0fc61b8c37c82d9129e000416280910996129c37f848d002e047c37688b5002a1c1a048c40f0dc6102c3f18003031e0b6400082c5129e1be438182030dda005e11c82510c4a0f2437d804d002e1c1c08f856b114211fc07a804300b2055c0b086ea80071c0c37781c70e0e17a400186f9116a154c20f85af08020852001c6ef038e17a40c785950b32063c37781c70bd21c1c381804d0122106c04d84d10005024637781c70e0e0c7c048837b013605cc29483eb022a040c0a2418f880a063a0c8c3170ab9063e205809a83170fdc29c408d811a1d9a0bec49d02fa06f20aac40702a905e60bc800082ff12fc16385270bf50216042824e82d70f5437f415b8126229a0acc17d000105560aa840b0385055647c840f0cd5053e0aa81f080670ed42a3876b029e1dd4019877d029a1ba42ae847f03d2228433287790e560104154816b019619e2019c5530065053e3b585470b02146c290877d0ee601bc3c0814f079205641de877482b32284113414f8ee60f4420f83f4829b0f543b9413987160002094c3d50dd104860ce800082330c3c14d4111803e1df2083c093081e138a07dc1290271037e40387bd01be0b6c04b880301d309d43b940df8f7a11140998028812f024c08c81850902011e2b88410807f065c2194017889a050c1ef40018eae00043a783d107aa05043734001807e1d2c000875d04b21d82000c017000200fc3a585470eae0f243ac876100de1d9402380970c75011e3ab83c90eb217c43b0803f0e96151c1cc8337113e011a04bc0971142110a04bc03f031e1d2a023c03f0e96151c45082ce802f1d84000803f0e960c742a3874911421d5c441806f07921d943ac81a504b60012000c0170eae1d84022876500021d3401f874b0a8e0964450866507921d7439487590a76010406f82a907ee240a00bc7570ec201143b280010e9a15d401f874b0a8e17c4224825911421d7429d801680030a24111803f0e96025c171823f0a8e18f442e8263111a1814083876100021d9419081fb008e13840a781c50c32179c33281ba8003041c01f874b012e1d8412c875d00821adc3a880010ec614ec171823f0a8e18f442e8263030e099406081a501f6157433280e908fe1ca403d844f042a18ea07dc1a501be03a6134875907921d5a000c54705c608fc31e885d04ca18fc34b86050ace0ab400082930b0e1624088809905220f741ba80e8812f1d2401f874b01f61d8c3a886b7012e021a07dc5f102421014205840f0c761d5c1b7876501f611242b88289063a132c29d82df0b2d04860908760825b0f540d7412182421d940228756824311243b0812102321d7413a8748824300fc3a582e304d50466049893e821f024c07140d18332041406840a985f60b241f880a9096a0b0201fc761007e0b943a440fb81f61d72083c749012f0134087408b85020d8c0838199052e025c1c6808a821f22843b0403f8e521d5c01f888281f71d2413a876081cb04140b540e38a7610b206fc4cb068d005e2cb8595002e1014205863a802f164c2b88369034a081410a82c30b5e07540ad8017051a05640d083bb0755034613e830105fe0fec326401989a2132c00c40cd83320d8c00683b305020e7c1f0853504e201b4201408d8ee600fe1e4800c80671dcc1b78780801b0034140803306f2066403183d1053d00ce01f800d01a20a04136803306e1018e006855b01a20a040318371027e0ec2031c00d007e156c0688281006604fc13683b0807f00342ad80d105020a1c29b803f0782108409f82cc807f003406883b910ce003414082870a4614d41b882a9013d003600587bf001a00fc15c8774807f043c00587bf001a00fc3d3875907fe08c201fc2a70ee9003608c880f007e0a04087800d0322090c12b87a702421d6406f8812807f0034121819102421d6408782810aaa144408c880f00161efc0f1881304361234071400d807e0cd408c880f021e155400587bf05020034046829701f600d40d981b9042611fc4098063025a095c13987a701c610e43ba81710b3d018e01f8281021e1554046829701f600d40d9800d0232203c40983e301ca09ca006c03f066a0464407810f0aaa002c3df82810eb20334122823b052e0e7c3d38199045a10ec006806302be1dd4177859e801b003419e406386ca0df403181d8819b1d6401f810f050203ec01a832d011a06cc025822507c20332046c08d0331039612087a701bf037c3ba403f807e11fc19240e385c2039426f831101c61a22096c1990a6a090407287750f4e137c15784b30621048608782810aaa0a5c07d839f0242012c0ba867281bf08e406f408d8eea046420a880e807f043c02d808d073e)))) (q (q (ReplayFast.packedGroup 6 0x7740c3847f09fa121c31e804110ba223403a82f50236012202ec387011500e601a877305720c740b980791342200c30583cf08a6042201ac05d021a1e9440481b3007201e439c8575063a018c40181f502b200d41b681a1028e01ac1104063863a26840b9405d821a1e9440481b3063a00e40b985750a82103c0f481f48073202401c810d0f4a0b5c18e85a10856025c1eb81ae807304041eb81af00720c742d08809021a1e9403c8739038e017415f863d111a00242a087730aba0f34217800d0ffe1e3c17581ff04ce012202ec42b014500260048039003f007c4014039842601e439c8809021a1e9418e816d006b1684051811302b20574215836c80130c7408f8009100612340b940098ee6168408687a5101215d403c87390a76002426584d10d8a047c18e8173090e010415483f7006a1e3c175847f01a21ffc1ec81b5096215043e886cd03860f3c0ee80390c7a18fc321816f02c6217444681df1092179417a811500de1414061835f016e13942e7861900b900d602083bf06c613dc137820906120a8a004c8090a76047c23f80790e7204343d28575063a1dcc0048173090e0d6c0c681c9068a057c0e18035049200e43c7810900c60efc1b183b30006075c07180e10142040416b82a0807324ac49b40098ee601e439c8809021a1e942ba85a10fa21b3418e842b024216542cb81c307da0b5c1eb8101038e031c31f8645079a2124334800d08621e3c037841705d609e449b8095016200e40b1800882370edc3ff410d863a0a2403340798a8201e42ae401f8ee609d400f410b883e033a084c7390ffe1e3c12d822881ef14c430040eb81561de206fc11b095d01e624980df0f8e124c03c818e81a3055c06840df8926044203cc49300f101f629485330ad601f206bc2bd08a503560cf807a817b0cec09c40bb8aba0f3c246880e80e30f540e8406f8ee61e3c0e1885480db1f0c096880280bf11641e4805e80cf03743de405f880a102c2814057909201c200ec7bf07921ef2009c249048e004c33c86b1003a0f24339832d05ca182c0798652809f03dc0aa4037805e1dca019c60b003d00c63cc82e50e5900be39c82e5100d009e107817b029d004e09280130352064401781330482009c019813500621e143e487c30f7a05c41f9817e806309040998027006600bc0f18135046a086c018821702e203544134031843608d410b8171100500be29a85230552004a013c13501be148c0b4805705ae14c42ce805f0026049429582350a6a00bc0c2802703a500be29180130a6a0aa429182d70a6205a402b859d039a017a013c1910436013c05d81cd00ce0df401b815f00de1de443380f300d9004e0b4801300be009c11a802f00621c2c0a4806f8572085a02fc5310a4607bc09e80108063090405e82110ab900be00982d702d204d405d85310a4614d40c28011081203c4086802f0062117c23f81fd0989009e0998312804b0bcc398401382660c4c0128135026609040b48125004e033c03781110026017c12a80330676035a02fc19d00ca05840c0805f037603c40dc86c480270fb40858109101203ac0b0818102ce004a075c255029203aa013c135026204cc09285310a560ad40138013041210dc2d84027804a04d4099824102d2049411a81db04aa052401983270c7e2124013887b032212fc3a240d782920c9c31f88490a4608d429a80270962035a0edc19d00ca05840c081db037606e4008402582660092019c76700661dfa0e9c0db03a5084602688ec83a706bc067416982d208ac09281d30a6214d410884af0a5608bc0cb83c3073606a60ce80650351009e0a483270c7e212443d8745004e1ce2117c13302d2049409881350a5610dc11780cf04631504189811100de0592117c2b50665009612080250a8e08b4477873e845b09640c840258ece1e643cd83890f2a00943964169824a074c2988535042212bc09a8241099605a406f811104b2027a06fc3d101bd06a60bd81a884230494115821081cf1e14073878e8457182c0c840138216004a112c13502010716320869b067e0ba417640cf819e129438341c385720712067c1c3019e1d1a0e1c781009a06440e181e91051070e0e1880b0792205c111c201067603ca103c2c5041508060ab81b6838b0b1406f8100802b09f400a41c383860642031c36300c5070e200878081c3057c0ac821b04b9018e03183b301c1041e0e2815b0856041a054c2c9109202a209dc13b020105f60e1817c836f041402d80e501960f920bbc177032606da0edc0f103120674007805f06cd05ae0b5880282cf081c100814e8003059c000417d82fa0002083c1070001054e0ed81528313062400040a783b6029a110c4410001047608e800082db076c0b6420f844a0002102c1db08a1080e147800083f7228c00041f7874200020f8c4e3000105d60ba8000835306a40004147828e00020a8c15100010186030800080d301a4000411382260002051c0a3000106360c68000827b04f4000415d82ba00020f7c30b00010146028800080bf017c00041e784c200020f1c1db0709003e00780008097012c00041d783b6075a0e7c1cf00010766267800083ab133400041cd83b6136a032c0650001072e0e68000838b0b7400041c3845600020c1c1db030506f60ed8232837707dc00041b989aa00020dac4d30001) (ReplayFast.packedGroup 6 0x8403e805c800b00142a08010800b001400780e90321010e0358043012e01ea01fc05b020a00fa031c06301b5003e1e8800e807f045c1fd803e80cf253c037406580d60e94043825b078d0046008855c80670f44027401180ca0012007c00f00660044036405980ce0342019c03300b202ac0a64059800a01640a0800e80e70b94381405380d601a404b80a2801f0aac007800500a60166048819080a7014c002807300b20232039c22d000901b60c88005042207a2032c48d0321016613a819080a7014c019c0330009014e02783d500a6026c0024053800a124410c855d0013150c0048210809b019405480a7027e0214045807e8097000c382403380660642024c08500fd00ce13a872a80131514145810b0479001604f88250ef2001406b800900161bfc02681fd00e6016405d400980da035c00280090f86004603b809904fa002c032812f08aa0654311827301ee091405b810b01b1002600280d7001e002437f40058f2a00141ae816a800b0014401400d810a00aa002c779000a209c00686d500922092006c80307a2003400782250dfd003609d87c2800f0b8c15985670472001c02581f3006612f405a8613072602bc31283ef0c0a02b2003c0070d16020431f4009801a0f24401400581c21f0c0168803104a03843e18009006a17a43bc800f0dfe03ac39f81fd090e0f24035880f012a080412d809700a6001400840e38952129c1a7401f848e007a070c80307a20d640b540dd82160fa206dc0790145035e075873e81a7028413d40d18216029a067c745019e20541e48808819f209c11188fa8197032c47d40cd8a420e9c15483308197123441384930e8a20242438223024d00fe01f812a812b042c03380a8811f0254047807e816f019403b80a680bb104c0608328803f007c0e5805d016e0a82063c40f0201030e16d8100816f03c408040b18b4213da054c5af019d029e2d980ce814716c406740a18846033a04cc447019d025e10a80ce812b0c1c067408f860a033a045c315019d021e21280ce810b0874067407985fa033a03bc303019d01ae0d280ce80d315dc06740678aa6033a032c555019d018e2bd80ce80af0b1c02b406181f20d5202ec247023901560ab80ca801304b4004405186de0022027c0090f7900ee2ca81210816092a019c00705c600ec2b382e3046e001c026885d0c0a00cc132809904bd012e0038937109e1a6c312860510ba08dc02682e30ace021412f860304ca0f7425e80ac806700cc1d1814a80930ff4059800701a6213c011832b038900e607d8100804f106c067400f87aa0022003c00f000e004e00483d5005a000a003c2bb020204c406d800f0576040415c831d004e003c15382bb0202004c15282b9000e187415e804d01fe07c431c400783b20024016840f06de001c01ac449019d004e06d800f0576040415c831d002600e401a81fa80730aec0808013001e15d406d82b9054a0c7402480f101da01fc01c80cf05ce04f40d5404985760404009800f0572036c18e8391006b0ad4013c0cf020e06ba007c2bb02020af415c82a5063a16ac00780350382004c024804f0262009c0258060804f003c07780ed0d2601fc0328161004d013e12682bd05ca20c2025c02d009d012618e85ab0576040401a8013057a0ae400782a5009a0d941b481cf00d2079c076869300ca009c19c824c806b0af447d403385c6098a016c3d100131dcc0198008803f06740804009863a05cc02481010096007c01687730a76202400480cf0fa21b341728739006a1e3c04387a5001e01540c480510d61015629086f9005201540384035806a06fc22d404980920c740b9801f01f200b43b985210082002406782e50e720a5402a807100cd01560d2825b08ad012618e8173003e00b43b9853b1012002406781a50fa21b3402483d70e721be41e687ff01e60cec0db404b803e00b429d8009019e06940258739014e1be402a80f30196039422e4055803e00b402587390a76002406780a70df203e40208295107a00aa025c773063a0b940b9402d8ee60c740b9804d02ca007c07c804b0082002406781a50552017401686c500aa0f4c35883a903160372016c01f01f200b40ac8150805b007c00480cf005a1ffc035806302a501ae00f804101f200240678295005a029c41e806780561be202ec01f01f20024067842906320cdc0dc837b014e1be402d835680ab002406781a5003e01541ca8041055203e414a804b063a03741fb853907520e34358845f03ee0d240bb808f0379015600480cf042a007c02082a90096069418e827703261ac402e86c507520152031c3cd0891017607c804106320cdc1bd81b108bd00b600f80f90096010400480cf034a0c7412d880705320b9439c82a901ca1ac401680558a720924033404b8012033c2bd801f012620242bb85790d8a1e9428e804101f20c6419b84b108be180c0af86a10c5e03f43b94049843e02a431f403982c2046201ac1a505020664066829700ee015402581750d61002600f8111001200d43b9834d0a82228406b83cf021100d60e3831d02e615042ae80090ee60af406e85610a82124c243873901161e3c175803509fe14042d2886503d900d617585610a82077409b84fb0c79002618e810d0f4a01e439c800902e600d40b68773057200e40e381af00ba1e3c17581ff03fa)) (q (ReplayFast.packedGroup 5 0x14011803110121e6c3a2801b058a1b0431283c910ba00e440a401b80621e6c404803f0416189442e83c90036205201fc06b129a0ac404c87b108aa02140314031806200bc164805704160f24312885d007d015e164802f0416189442e83c9008219940fe873b08fe037201fc041102600e604d80dc8047001400f8007034e017406c803f0592069c01c820b00ae0b24105884f0d360ff405981fd004612dc1f8831b011201ec19586090581015e427869b07fa02cc164802307b60cd425880c4807302ac22a804e800b007c0038005019a158401780b90061001606d801f00a2001c2b08005009e02e43c24005803e001c1088191000a01b4350862f0072027401fc78f07920f543c880cf0dd500e6052803f129d00162b0806f000a02e443e4005929e158408280410f1e01d437c81ad03ee01c43128005111a019200fc211070602043b9400781b200e407180d300fa001c0b9801f05ca015a003c173000e007e065879a800f05cc108866502e6013c39887330d661cb4003872f0792007c39d4057805e026c02087330d661cb402b83c90c6601a606e873a8087010404b80690116010a069c0390e56084407a404381be010a024c09b00821dd4113834f01a604fc02440e3807201f411840e180a20092060c8ad05ca23fa04ac8a5087d024603580410216096c00283bc81030f5437480cf07e900e606c8081015600e2040c07d00a2005c067801c802f005c027407d81b204ea03ac04110121e9437c856105e20f3c3ff815704b60d42032c041072d00fe141803e803f010404d8095069e024400f819b0bbd006e04d8041012a0d3c04880bb012e061c0f580c100ca020400d807500f903661e880d90422048c39c40d987a2036206dc1a700b902ae03580850155036641e83d7019e1be205fc0bf0082026c00840bf82ae010404d825b017e027a055c1970155010e04d80428103020404588f88197032c44a40cd9062032c08f4005819a0012067c2230009017602e80ce800f017400340bd817a001206bc1b5000903460c680048193056c002400180020012062c203000902ee0bc80048033006400240b7821e0012023c0470009024e049800480c3018400240b581920012058c2a9000902b6214800481570f0c002404180820012051c3450009027e17b8004813703e4002409586860012048c27f000902361b0800481170754002408786760012040c1b9000901f6231800480f7017424a40778a76001203ac3370009005600a800480df05f4002406d897e0b2c062405d88960012010c14503ca1b9200bc3d5002d00461a780e300ea0834058400f84b6223442e82f103f2) (q (ReplayFast.packedGroup 4 0x3a005c001001a002c00a8061003600bc1e4881305ca1cea00dc00f0ee5005e262800b07a200ba00ac015001a0f44000800b005d005600680010ee61314007c06107e900360078007809e04a4006802902e6001c1728900800f013c00388b4801f003c47d401386c6010404280d4801f00040078103002a00bc1fe894f015e0f241ea86ed00e60082007c0290275003600b80058002001400a80c10205001600a8036800700d40358093004e0034054400181b20014000800f0006008c0b9801f003600941128012804700d4035809300ee035c0218595080a00ea00fc04f02520f24024401b809e084400d83c50136010410381fd0c4a124c1e4885d00d1006e108837e8007001c055802b009e000c1e584dc80230fd4027400f81b2001400080ad0022003c0a1808e802300d4049807705a201e40f0804700b2017a007c03500d6024c03b80a700a6009c125400781ca0242000c0d9000a000402780e702e6011445b804f02e6011403b8581008202c41ea804b079208043df4001800a000403b80bf07ce025438f400181b2050406c8005000e000c222800107aa0414108807700821e3c3b980670c4a01c4008800f056d001e222809300ee031c061859880030344000804f01ce05cc022868e80031114000400581b201041088007003e) (ReplayFast.packedGroup 3 0x322182c00880070002001400a8009012601dc020809b001a003c012802d00a2018401a8013000601341d580a1084e00f403f800b073a021c1ab4011800e0004002800901ae0054049807706c6010404d80ad013e02f405180bb07f20cb405b80550752020c0088017003a014401a80970192068c2574017805a0092003c001000a005c0a04005800a001a006c07706c6091410280b7013e0ea400c400b83060cb404640098036000400680150016013c004801f02e6005403082e5087d007e016831280131dac0b980150e5600b4004866480370004006801500160384007401580b602d2007c04f0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2380850 : (runProg 6 (evenMask 217) (s2380850,get4 s2380850 0) p2380850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h80 h90 h100 h106 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2380850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4133 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1163 71),Z2350,Z3455⟩,⟨Z334,Z1428,Z2648,Z3826⟩,⟨(R u80 Z679 80),Z1585,Z2872,Z3955⟩,⟨Z909,(R u101 Z1939 101),Z3158,(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,Z2415,Z3530⟩,⟨(R u65 Z431 65),Z1498,(R u37 Z2708 37),Z3879⟩,⟨(R u71 Z748 71),(R (R Z1628 u28 28) u64 64),(R u121 Z2933 121),Z3975⟩,⟨Z964,(R u57 Z2067 57),Z3211,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1274 121),(R u121 Z2516 121),Z3616⟩,⟨Z493,Z1515,Z2769,Z3908⟩,⟨(R u80 Z803 80),(R Z1787 u36 36),(R u60 (R u57 Z3000 57) 60),Z3994⟩,⟨Z1032,(R Z2219 u108 108),Z3306,Z4072⟩⟩,⟨⟨Z287,(R Z1362 u28 28),Z2592,Z3713⟩,⟨(R Z596 u108 108),Z1553,Z2808,Z3938⟩,⟨Z866,(R u101 Z1889 101),(R u57 Z3106 57),(R Z4013 u120 120)⟩,⟨Z1100,(R u37 Z2294 37),Z3341,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4138 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1171 71),Z2365,Z3501⟩,⟨(R u80 (R u71 Z365 71) 80),Z1447,Z2654,Z3832⟩,⟨(R u80 Z693 80),Z1590,(R u57 Z2919 57),Z3960⟩,⟨Z926,Z1958,(R (R Z3181 u58 58) u64 64),Z4037⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4157,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1213,Z2432,Z3566⟩,⟨Z446,Z1502,(R u101 Z2732 101),Z3883⟩,⟨(R u80 Z788 80),(R u80 Z1635 80),(R u121 Z2937 121),Z3980⟩,⟨Z971,(R u121 Z2109 121),(R Z3235 u64 64),Z4058⟩⟩,⟨⟨Z153,(R u121 Z1280 121),(R u121 Z2532 121),Z3647⟩,⟨Z522,Z1519,Z2777,Z3918⟩,⟨Z811,(R u100 Z1848 100),(R u57 Z3010 57),(R Z3999 u90 90)⟩,⟨Z1050,(R u60 (R u44 Z2226 44) 60),Z3318,Z4077⟩⟩,⟨⟨Z293,(R Z1366 u28 28),Z2601,Z3762⟩,⟨(R Z621 u5 5),Z1559,Z2824,(R Z3942 u90 90)⟩,⟨Z877,(R u101 Z1901 101),(R u57 Z3116 57),(R Z4018 u90 90)⟩,⟨Z1113,(R u101 Z2322 101),Z3412,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,Z2375,Z3509⟩,⟨(R u80 (R u71 Z369 71) 80),Z1469,(R u60 Z2662 60),Z3866⟩,⟨(R u7 Z716 7),Z1595,(R u57 Z2924 57),Z3964⟩,⟨Z945,(R u101 (R u71 Z1997 71) 101),Z3193,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4163 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,(R (R Z2459 u16 16) u64 64),Z3572⟩,⟨Z457,Z1506,Z2753,Z3898⟩,⟨(R u80 Z795 80),(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z3984⟩,⟨Z999,(R Z2142 u58 58),Z3259,Z4063⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1311 u28 28) u58 58),(R Z2566 u58 58),Z3666⟩,⟨Z529,Z1530,Z2796,Z3924⟩,⟨(R u65 Z840 65),(R u100 Z1867 100),(R u121 Z3036 121),Z4003⟩,⟨Z1060,(R u60 (R u44 Z2235 44) 60),Z3322,(R Z4085 u106 106)⟩⟩,⟨⟨(R u7 Z306 7),Z1388,Z2639,Z3778⟩,⟨Z635,Z1566,Z2850,Z3946⟩,⟨Z882,(R u37 Z1910 37),(R u121 Z3136 121),(R Z4024 u90 90)⟩,⟨Z1124,Z2339,Z3428,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2409,Z3521⟩,⟨(R u1 Z398 1),Z1494,Z2677,Z3875⟩,⟨(R u80 (R u71 Z739 71) 80),Z1603,(R (R u57 Z2929 57) u58 58),(R Z3971 u106 106)⟩,⟨Z952,(R u100 Z2048 100),Z3207,(R Z4046 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1242 57),Z2488,Z3589⟩,⟨Z467,Z1511,Z2764,Z3902⟩,⟨(R u80 Z799 80),(R u100 Z1751 100),(R u121 Z2945 121),(R Z3990 u106 106)⟩,⟨Z1020,(R u44 Z2179 44),Z3263,Z4068⟩⟩,⟨⟨(R u100 Z186 100),Z1341,Z2588,Z3699⟩,⟨Z541,Z1541,(R Z2801 u120 120),Z3930⟩,⟨(R u65 Z849 65),(R u37 Z1875 37),(R u121 Z3040 121),Z4009⟩,⟨(R Z1075 u69 69),Z2276,Z3333,Z4093⟩⟩,⟨⟨(R u71 Z321 71),Z1392,Z2644,Z3795⟩,⟨Z661,Z1581,(R Z2857 u120 120),(R Z3951 u106 106)⟩,⟨Z897,(R u101 Z1932 101),(R u121 Z3143 121),(R Z4028 u90 90)⟩,⟨(R u7 Z1141 7),Z2346,Z3449,(R Z4125 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4134 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1165 71),Z2351,Z3456⟩,⟨(R u7 Z340 7),Z1437,(R u60 Z2649 60),Z3827⟩,⟨(R u80 Z681 80),Z1586,(R Z2881 u64 64),(R Z3956 u120 120)⟩,⟨(R Z911 u90 90),(R u101 Z1940 101),Z3166,Z4034⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,Z2418,Z3531⟩,⟨Z436,Z1499,(R u37 Z2710 37),Z3880⟩,⟨(R u71 Z751 71),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z2934 121),(R Z3976 u120 120)⟩,⟨Z968,Z2086,(R Z3232 u64 64),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1276 121),(R u121 Z2519 121),Z3617⟩,⟨Z509,Z1516,Z2773,Z3909⟩,⟨(R u80 Z804 80),(R u100 Z1799 100),(R u60 (R u57 Z3001 57) 60),(R Z3995 u120 120)⟩,⟨(R Z1044 u5 5),(R Z2220 u108 108),(R (R Z3315 u120 120) u124 124),Z4073⟩⟩,⟨⟨Z289,(R Z1363 u28 28),Z2593,Z3742⟩,⟨Z599,Z1554,Z2811,Z3939⟩,⟨Z869,(R u101 Z1890 101),(R u57 Z3110 57),Z4015⟩,⟨Z1102,(R u101 Z2313 101),Z3384,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4139 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1172 71),Z2369,Z3503⟩,⟨(R u71 Z366 71),Z1455,(R u60 Z2656 60),Z3833⟩,⟨(R u80 Z694 80),Z1591,(R u57 Z2920 57),Z3961⟩,⟨Z938,(R u37 (R u7 Z1962 7) 37),(R Z3183 u58 58),Z4039⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4158 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1219,Z2435,Z3568⟩,⟨Z450,Z1503,(R u101 Z2738 101),Z3886⟩,⟨(R u80 Z790 80),(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),(R Z3981 u90 90)⟩,⟨Z977,(R Z2112 u106 106),(R Z3236 u64 64),Z4059⟩⟩,⟨⟨Z179,(R Z1282 u90 90),Z2541,Z3661⟩,⟨Z523,Z1520,Z2784,Z3920⟩,⟨(R u1 Z814 1),(R u100 Z1850 100),(R u57 Z3012 57),Z4000⟩,⟨Z1051,(R u44 Z2227 44),Z3319,Z4078⟩⟩,⟨⟨(R Z295 u69 69),Z1375,Z2615,Z3763⟩,⟨(R Z625 u5 5),Z1560,Z2843,Z3943⟩,⟨Z878,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),(R Z4019 u90 90)⟩,⟨Z1115,Z2325,Z3424,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4143 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2382,Z3512⟩,⟨(R u71 Z370 71),Z1470,(R u60 Z2665 60),Z3868⟩,⟨(R u7 Z723 7),Z1597,(R u57 Z2925 57),Z3965⟩,⟨Z947,(R u101 (R u71 Z1999 71) 101),Z3204,Z4043⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1232 u120 120),Z2464,Z3574⟩,⟨Z459,Z1507,Z2754,Z3899⟩,⟨(R u80 Z796 80),(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z3985⟩,⟨Z1017,Z2170,Z3260,Z4064⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1312 u28 28) u58 58),(R Z2567 u58 58),Z3668⟩,⟨Z535,Z1534,Z2797,Z3926⟩,⟨(R u65 Z843 65),(R (R u100 Z1868 100) u108 108),(R u121 Z3037 121),Z4004⟩,⟨Z1064,(R u44 Z2236 44),Z3324,(R Z4086 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1389,Z2641,Z3780⟩,⟨Z637,Z1568,(R Z2853 u120 120),Z3947⟩,⟨Z887,(R u37 Z1911 37),(R u121 Z3137 121),(R (R Z4025 u90 90) u106 106)⟩,⟨Z1125,Z2341,Z3443,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4148,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1197,Z2411,Z3522⟩,⟨(R u65 Z418 65),Z1495,(R u100 Z2683 100),Z3876⟩,⟨(R u80 (R u71 Z740 71) 80),Z1604,(R u121 Z2930 121),Z3972⟩,⟨Z956,(R u100 Z2050 100),Z3208,Z4048⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1244 57),(R u57 Z2490 57),Z3613⟩,⟨Z477,Z1512,Z2766,(R Z3904 u90 90)⟩,⟨(R u80 Z800 80),(R u100 Z1754 100),(R u121 Z2977 121),Z3991⟩,⟨Z1021,Z2207,Z3293,Z4069⟩⟩,⟨⟨(R u100 Z187 100),Z1355,Z2589,Z3708⟩,⟨Z546,Z1542,(R Z2802 u120 120),(R Z3931 u120 120)⟩,⟨(R u65 Z854 65),(R u37 Z1876 37),(R u121 Z3041 121),Z4010⟩,⟨Z1076,(R u37 Z2278 37),Z3335,Z4094⟩⟩,⟨⟨(R u71 Z327 71),Z1393,Z2645,Z3810⟩,⟨Z662,Z1582,Z2860,Z3952⟩,⟨Z902,(R u101 Z1934 101),(R u121 Z3144 121),(R Z4029 u90 90)⟩,⟨(R u7 Z1145 7),Z2347,Z3451,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4135 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),Z2358,Z3488⟩,⟨(R u7 Z341 7),(R (R Z1442 u90 90) u124 124),Z2651,Z3829⟩,⟨(R u80 Z682 80),Z1588,(R Z2883 u64 64),Z3958⟩,⟨(R Z915 u90 90),(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),Z4035⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1209,Z2420,Z3563⟩,⟨Z440,Z1500,(R u37 Z2716 37),Z3881⟩,⟨(R u80 Z785 80),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z2935 121),Z3978⟩,⟨Z969,(R u121 Z2102 121),(R Z3233 u64 64),(R Z4056 u106 106)⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R u121 Z2525 121),Z3618⟩,⟨Z514,Z1517,Z2774,Z3910⟩,⟨(R u80 Z805 80),Z1817,(R u60 (R u57 Z3002 57) 60),Z3997⟩,⟨(R Z1046 u5 5),(R Z2221 u108 108),(R (R Z3316 u120 120) u124 124),Z4074⟩⟩,⟨⟨Z290,(R Z1364 u28 28),Z2594,Z3746⟩,⟨Z609,Z1556,Z2815,Z3940⟩,⟨Z873,(R u101 Z1892 101),(R u57 Z3111 57),Z4016⟩,⟨Z1103,(R u101 Z2317 101),Z3385,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1174 71),Z2370,Z3505⟩,⟨(R u71 Z367 71),Z1461,(R u60 Z2658 60),Z3854⟩,⟨Z703,Z1592,(R u57 Z2922 57),(R Z3962 u90 90)⟩,⟨Z940,(R u37 (R u7 Z1973 7) 37),(R (R Z3184 u58 58) u64 64),Z4040⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4160,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1220,(R u44 Z2436 44),Z3569⟩,⟨Z452,Z1504,(R u101 Z2742 101),Z3895⟩,⟨(R u80 Z791 80),(R u101 (R u65 Z1692 65) 101),(R u121 Z2939 121),Z3982⟩,⟨(R Z992 u28 28),(R u44 Z2121 44),Z3245,Z4060⟩⟩,⟨⟨(R u100 Z180 100),(R Z1309 u28 28),(R Z2563 u58 58),Z3663⟩,⟨Z525,Z1528,Z2786,(R Z3921 u106 106)⟩,⟨(R u1 Z821 1),(R (R u100 Z1865 100) u108 108),(R u57 Z3014 57),Z4001⟩,⟨Z1054,(R u60 (R u44 Z2229 44) 60),Z3320,Z4082⟩⟩,⟨⟨(R u7 Z304 7),Z1378,Z2616,Z3775⟩,⟨Z628,Z1562,Z2845,Z3944⟩,⟨Z879,Z1905,(R u57 Z3124 57),(R Z4021 u90 90)⟩,⟨Z1121,Z2329,Z3425,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,Z2385,Z3517⟩,⟨(R u1 Z389 1),Z1475,(R Z2670 u36 36),Z3873⟩,⟨(R u80 (R u71 Z733 71) 80),Z1598,(R u57 Z2927 57),Z3967⟩,⟨Z948,(R u101 (R u71 Z2000 71) 101),Z3205,Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4167,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u80 Z2477 80),Z3575⟩,⟨Z460,Z1508,Z2755,Z3900⟩,⟨(R u80 Z797 80),Z1712,(R u121 Z2943 121),Z3986⟩,⟨Z1018,(R u44 Z2174 44),Z3261,Z4065⟩⟩,⟨⟨Z184,(R Z1313 u58 58),Z2577,Z3670⟩,⟨Z538,Z1535,Z2798,Z3927⟩,⟨(R u65 Z845 65),(R (R u100 Z1869 100) u108 108),(R u121 Z3038 121),Z4007⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2239 44) 60),Z3326,Z4088⟩⟩,⟨⟨(R u71 Z319 71),Z1390,Z2642,Z3783⟩,⟨(R Z647 u69 69),Z1569,(R Z2855 u120 120),Z3949⟩,⟨Z891,(R u37 Z1913 37),(R u121 Z3138 121),(R Z4026 u90 90)⟩,⟨Z1126,Z2342,Z3445,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4149 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1199,Z2412,Z3527⟩,⟨(R u65 Z421 65),Z1496,(R u100 Z2689 100),Z3877⟩,⟨(R u71 Z745 71),Z1606,(R u121 Z2931 121),Z3973⟩,⟨Z958,(R u100 Z2055 100),Z3209,Z4049⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1245 57),(R u57 Z2493 57),Z3614⟩,⟨(R (R Z490 u90 90) u106 106),Z1513,Z2767,Z3905⟩,⟨(R u80 Z801 80),(R Z1763 u106 106),(R (R (R Z2998 u90 90) u106 106) u124 124),Z3992⟩,⟨Z1022,(R Z2217 u108 108),Z3294,(R Z4070 u106 106)⟩⟩,⟨⟨Z267,Z1358,Z2590,Z3710⟩,⟨(R u44 Z550 44),Z1546,(R Z2805 u120 120),(R Z3932 u120 120)⟩,⟨Z859,(R u37 Z1885 37),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4011⟩,⟨Z1097,(R u37 Z2285 37),Z3337,(R Z4095 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z1425,Z2646,Z3816⟩,⟨(R Z673 u16 16),Z1583,Z2865,Z3953⟩,⟨Z903,(R u101 Z1937 101),(R u121 Z3149 121),(R (R Z4030 u90 90) u120 120)⟩,⟨(R u7 Z1149 7),Z2348,Z3452,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4136 u106 106) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),Z2359,Z3500⟩,⟨(R Z360 u16 16),(R (R Z1446 u90 90) u124 124),(R u60 Z2652 60),Z3830⟩,⟨(R u80 Z689 80),Z1589,(R Z2885 u64 64),Z3959⟩,⟨Z917,Z1957,(R (R Z3180 u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2427,Z3564⟩,⟨Z443,Z1501,(R u101 Z2729 101),Z3882⟩,⟨(R u80 Z787 80),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z2936 121),Z3979⟩,⟨Z970,(R u121 Z2106 121),(R Z3234 u64 64),Z4057⟩⟩,⟨⟨Z152,(R u121 Z1279 121),(R u121 Z2529 121),Z3619⟩,⟨Z515,Z1518,Z2776,Z3914⟩,⟨(R u80 Z808 80),(R u100 Z1847 100),(R u60 (R u57 Z3003 57) 60),Z3998⟩,⟨(R Z1049 u5 5),Z2222,Z3317,(R Z4075 u120 120)⟩⟩,⟨⟨Z291,(R Z1365 u28 28),Z2598,Z3756⟩,⟨(R Z620 u5 5),Z1557,Z2817,Z3941⟩,⟨Z875,(R u101 Z1898 101),(R u57 Z3112 57),(R Z4017 u90 90)⟩,⟨Z1107,(R u101 Z2320 101),Z3397,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),Z2371,Z3508⟩,⟨(R u80 (R u71 Z368 71) 80),Z1467,Z2660,Z3861⟩,⟨Z705,Z1594,(R u57 Z2923 57),Z3963⟩,⟨Z944,(R u101 (R u71 Z1988 71) 101),Z3192,(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1222,(R u44 Z2440 44),Z3570⟩,⟨Z454,Z1505,Z2748,Z3896⟩,⟨(R u80 Z794 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z2940 121),Z3983⟩,⟨Z998,(R u44 Z2130 44),Z3258,(R Z4061 u120 120)⟩⟩,⟨⟨Z181,(R (R Z1310 u28 28) u58 58),(R Z2565 u58 58),Z3665⟩,⟨Z526,Z1529,Z2788,(R Z3922 u106 106)⟩,⟨(R u1 Z823 1),(R (R u100 Z1866 100) u108 108),(R u57 Z3015 57),Z4002⟩,⟨Z1058,(R u60 (R u44 Z2233 44) 60),Z3321,Z4084⟩⟩,⟨⟨(R u7 Z305 7),Z1384,Z2618,Z3776⟩,⟨Z631,Z1563,Z2847,Z3945⟩,⟨Z881,(R u37 Z1907 37),(R u121 Z3132 121),(R Z4023 u90 90)⟩,⟨Z1123,Z2335,Z3427,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1191,Z2392,Z3519⟩,⟨(R u1 Z392 1),Z1489,(R u100 Z2676 100),Z3874⟩,⟨(R u80 (R u71 Z736 71) 80),Z1600,(R u57 Z2928 57),Z3970⟩,⟨Z950,(R Z2032 u36 36),Z3206,Z4045⟩⟩,⟨⟨Z87,(R u57 Z1239 57),(R Z2482 u108 108),Z3579⟩,⟨Z462,Z1510,Z2762,Z3901⟩,⟨(R u80 Z798 80),(R u100 Z1750 100),(R u121 Z2944 121),Z3989⟩,⟨Z1019,(R u44 Z2177 44),Z3262,Z4066⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1314 u28 28) u58 58),Z2580,Z3690⟩,⟨Z540,Z1536,Z2799,Z3929⟩,⟨(R u65 Z847 65),(R (R u100 Z1870 100) u108 108),(R u121 Z3039 121),(R Z4008 u106 106)⟩,⟨(R Z1072 u69 69),(R u60 (R u44 Z2242 44) 60),Z3331,Z4090⟩⟩,⟨⟨(R u71 Z320 71),Z1391,Z2643,Z3784⟩,⟨Z652,Z1580,(R Z2856 u120 120),Z3950⟩,⟨Z894,(R u37 Z1914 37),(R u121 Z3142 121),(R Z4027 u90 90)⟩,⟨Z1127,Z2345,Z3446,(R Z4124 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,Z1200,Z2414,Z3528⟩,⟨(R u65 Z422 65),Z1497,(R u37 Z2703 37),Z3878⟩,⟨(R u71 Z746 71),(R (R Z1627 u16 16) u28 28),(R u121 Z2932 121),Z3974⟩,⟨Z961,(R Z2061 u120 120),Z3210,Z4050⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1248 57),(R u57 Z2499 57),Z3615⟩,⟨(R (R Z491 u90 90) u106 106),Z1514,Z2768,Z3906⟩,⟨(R u80 Z802 80),Z1765,Z2999,Z3993⟩,⟨Z1023,(R Z2218 u108 108),Z3300,Z4071⟩⟩,⟨⟨Z284,Z1361,Z2591,Z3712⟩,⟨(R u80 Z578 80),(R Z1547 u90 90),Z2806,Z3936⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z3105,Z4012⟩,⟨Z1099,(R u37 Z2291 37),Z3339,(R Z4096 u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1426,Z2647,Z3823⟩,⟨(R Z678 u16 16),Z1584,Z2866,Z3954⟩,⟨Z906,(R u101 Z1938 101),(R u121 Z3150 121),(R Z4032 u90 90)⟩,⟨(R u71 Z1161 71),Z2349,Z3454,(R Z4132 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2380850 ok2380850)
