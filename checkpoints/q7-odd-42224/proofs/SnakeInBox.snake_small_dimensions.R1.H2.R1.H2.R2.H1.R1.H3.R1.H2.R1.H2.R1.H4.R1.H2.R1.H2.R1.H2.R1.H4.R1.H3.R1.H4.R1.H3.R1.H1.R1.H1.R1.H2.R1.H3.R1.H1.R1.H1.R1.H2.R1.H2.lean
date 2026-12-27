import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2271731 : Store4 := (node (node (node (node (node (lf 155653) (lf 303109) (lf 1794243) (lf 139654084690112)) (node (lf 112710479093893) (lf 97318390292621) (lf 123709622395033) (lf 3178833)) (node (lf 118209782145171) (lf 34638307581975) (lf 4353927054535982596166) (lf 10469531676)) (node (lf 2080595991) (lf 35738289045536) (lf 140203773485287) (lf 139650460008506))) (node (node (lf 872488965) (lf 10846928735012546469922) (lf 778319) (lf 3162383)) (node (lf 1433759) (lf 7449600047) (lf 6510321693) (lf 3211631)) (node (lf 119307817394327) (lf 105565532897448) (lf 66528037642343) (lf 13087604776)) (node (lf 35736342749209) (lf 630853) (lf 16175145137) (lf 1695939))) (node (node (lf 1122313) (lf 22542605918217) (lf 123709085556881) (lf 3326241)) (node (lf 11879587985) (lf 97318524526761) (lf 140202699612375) (lf 1597575)) (node (lf 10404368998033204142098) (lf 12550750362) (lf 132506789404873) (lf 1409103)) (node (lf 88521357631641) (lf 40136939708425) (lf 8121147447) (lf 123158724870216))) (node (node (lf 110510650499205) (lf 8560118005452542083208) (lf 753732) (lf 3326269)) (node (lf 30238247673875) (lf 417827) (lf 1013431976446263456) (lf 10201096216)) (node (lf 414348759850500108) (lf 34638576148527) (lf 7584194637) (lf 123157516910646)) (node (lf 3422855203) (lf 8560226109437932765320) (lf 69826438225983) (lf 17047347326)))) (node (node (node (lf 1161964990027153412) (lf 92370051022980) (lf 5436448837) (lf 3227907)) (node (lf 385041) (lf 96768634470540) (lf 1794139) (lf 3178845)) (node (lf 7896026205551422750854) (lf 531454995955236886) (lf 128108608413863) (lf 13892812828)) (node (lf 6375858207) (lf 1597507) (lf 1974385) (lf 12885549120))) (node (node (lf 9463472261) (lf 100616656707747) (lf 1827023) (lf 3293455)) (node (lf 1187857) (lf 1071953480082866342) (lf 1826911) (lf 3342703)) (node (lf 119309428007061) (lf 1531963) (lf 66527500754985) (lf 117659019165736)) (node (lf 35736342732825) (lf 112163408068740) (lf 974931) (lf 15033983072))) (node (node (lf 22541666164741) (lf 468396903785332744) (lf 132506252353681) (lf 3309863)) (node (lf 3422740499) (lf 132503030849705) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 120407194837147) (lf 4094124061) (lf 131957033582792) (lf 15436447846)) (node (lf 123705863954585) (lf 468418346611163204) (lf 7986798679) (lf 139651399532616))) (node (node (lf 92919001391241) (lf 1342104577880973346) (lf 531476438915366934) (lf 3326271)) (node (lf 47832447000599) (lf 3691405331) (lf 7181492323) (lf 13892780056)) (node (lf 86322065875085) (lf 69823216705567) (lf 69826572574827) (lf 139650191573046)) (node (lf 3615787041520735256611) (lf 647245) (lf 572024230268092478) (lf 14362280022)))) (node (node (node (lf 1597573) (lf 30239321546787) (lf 7315497029) (lf 3293443)) (node (lf 647215) (lf 3288719399) (lf 6376087579) (lf 3211615)) (node (lf 1677901832) (lf 12349530262) (lf 127558852591782) (lf 131951865233436)) (node (lf 10671579287) (lf 811075) (lf 62129856716849) (lf 126456722931776))) (node (node (lf 11074117765) (lf 127005875314855) (lf 53331750395921) (lf 3277079)) (node (lf 3288473609) (lf 62126769446959) (lf 53332690001951) (lf 10201653272)) (node (lf 6789122479188201341064) (lf 67624059232283) (lf 7584161833) (lf 11275272232)) (node (lf 53330676293661) (lf 12027736546106405347394) (lf 1007667) (lf 16107724912))) (node (node (lf 40134926016521) (lf 101716168335525) (lf 679955) (lf 3309867)) (node (lf 84672462880915) (lf 106114751766673) (lf 53332689952801) (lf 1106040)) (node (lf 102815008776339) (lf 35738356244527) (lf 7449976939) (lf 102266795671606)) (node (lf 106113677893777) (lf 468418346611146760) (lf 8523833435) (lf 15034081376))) (node (node (lf 1155085) (lf 102816082665643) (lf 999917878962077846) (lf 3260743)) (node (lf 10256632915856673923090) (lf 4026941476) (lf 7315431461) (lf 131951596797976)) (node (lf 87971467575436) (lf 96114251522628260181950494) (lf 69826438324327) (lf 109963645616186)) (node (lf 93469629776035) (lf 876635) (lf 2089185) (lf 15033368672)))) (node (node (node (lf 1597587) (lf 56628540153895) (lf 114362968211596) (lf 3211529)) (node (lf 1433745) (lf 4228243499) (lf 6510321755) (lf 3318163)) (node (lf 101715094462613) (lf 106115288719529) (lf 7584161895) (lf 100066832859176)) (node (lf 1318945) (lf 5167980613) (lf 508967238280806448) (lf 13422362691))) (node (node (lf 1122439) (lf 8486285992611741450374) (lf 62128917192721) (lf 3178785)) (node (lf 5436219409) (lf 62126769446929) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 7969822190145161576584) (lf 4501284809600976371738) (lf 66528037642313) (lf 12886310976)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 549504032302579762) (lf 17047249022))) (node (node (lf 9740205152083120300036) (lf 128105521225897) (lf 6174687300) (lf 3326257)) (node (lf 85771907383428) (lf 132503030800529) (lf 53332622835744) (lf 11543969816)) (node (lf 1286173) (lf 35738356211743) (lf 4501501009324950700074) (lf 109963377180726)) (node (lf 123708011454617) (lf 128107668906181) (lf 2089087) (lf 16107823216))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 122060220711062) (lf 3195211)) (node (lf 118207768879251) (lf 491556) (lf 59380607778852) (lf 11544002588)) (node (lf 2214846491) (lf 35738356162593) (lf 110621361574202983892762670) (lf 123157785346106)) (node (lf 303139) (lf 1794253) (lf 17114603713) (lf 139653412798566))))) (node (node (node (node (lf 286725) (lf 95119098552483) (lf 1925315) (lf 3162371)) (node (lf 112711552966797) (lf 95119232770189) (lf 123159866687688) (lf 3211601)) (node (lf 118209782210711) (lf 279253416822489110) (lf 4353927054535982596134) (lf 13087506460)) (node (lf 6375596059) (lf 35738154827808) (lf 9372026984762366017742) (lf 12885450816))) (node (node (lf 2483101701) (lf 10847144907794660253730) (lf 909391) (lf 3211535)) (node (lf 1695903) (lf 11879702695) (lf 53332555702301) (lf 3244399)) (node (lf 101715094462601) (lf 105565532897432) (lf 62129454243913) (lf 109962437656616)) (node (lf 53328528793625) (lf 565253) (lf 1085498367650955440) (lf 14362001475))) (node (node (lf 13745036271621) (lf 26940786663433) (lf 132505178579089) (lf 3211559)) (node (lf 14027071633) (lf 106114751783085) (lf 122610245099679) (lf 13422878792)) (node (lf 10404369013426501156891) (lf 12550750362) (lf 132506789404841) (lf 1695916)) (node (lf 106113677910173) (lf 44535120453641) (lf 8523800679) (lf 126457259802696))) (node (node (lf 92919001325701) (lf 8560118009301034123400) (lf 1761367) (lf 3244351)) (node (lf 47830433718291) (lf 417811) (lf 843875) (lf 13087473688)) (node (lf 414364153214640140) (lf 34638576148511) (lf 1639371844329750604) (lf 126456051843126)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 572024230805094494) (lf 123159664394326)))) (node (node (node (lf 1106053) (lf 94569275629700) (lf 6241787981) (lf 3252619)) (node (lf 647185) (lf 95119165653132) (lf 6376104027) (lf 3195229)) (node (lf 1253401) (lf 531458844581478422) (lf 130857454854342) (lf 117658213859356)) (node (lf 3468267126628559306774) (lf 565315) (lf 62129856946257) (lf 13893107776))) (node (node (lf 10000343173) (lf 127004935774371) (lf 1958095) (lf 3326223)) (node (lf 3288473613) (lf 1450033) (lf 53332690034775) (lf 3252619)) (node (lf 119307817394313) (lf 34638710399019) (lf 57731273269289) (lf 123156577386536)) (node (lf 53328528777241) (lf 1630279) (lf 974899) (lf 15435874371))) (node (node (lf 40134925950981) (lf 468400752277372936) (lf 8855446076609906966672) (lf 3326247)) (node (lf 369322658980085779) (lf 106114751766697) (lf 1843297) (lf 15033491552)) (node (lf 102814874558611) (lf 4362575901) (lf 131957033582760) (lf 16107536496)) (node (lf 88521223381137) (lf 3837283095438648967176) (lf 7986798647) (lf 14362001487))) (node (node (lf 110511187435657) (lf 1342130966160039970) (lf 531472590289027094) (lf 3350935)) (node (lf 30238650327059) (lf 3959840803) (lf 6913024035) (lf 117657945423896)) (node (lf 88521223348365) (lf 69823216672815) (lf 69826572574823) (lf 105565599039546)) (node (lf 11208532131) (lf 876621) (lf 572022031244836926) (lf 139652339056726)))) (node (node (node (lf 1204359) (lf 56627600613411) (lf 7315628109) (lf 3326211)) (node (lf 1216014783430770704) (lf 4228259887) (lf 4501428942933745877018) (lf 3244383)) (node (lf 17593863946248) (lf 101167352037526) (lf 1071984270166769830) (lf 10469965852)) (node (lf 14966579355) (lf 1614019) (lf 62129722499121) (lf 131954281152576))) (node (node (lf 11074183301) (lf 100617059360931) (lf 62128917192777) (lf 3326231)) (node (lf 5435957257) (lf 35737416572945) (lf 69825498701855) (lf 10470088732)) (node (lf 7969714099905612644488) (lf 4501284810151336230954) (lf 8121032777) (lf 139649252048936)) (node (lf 35736342700049) (lf 12027736550504854511682) (lf 811091) (lf 983107))) (node (node (lf 40134926082057) (lf 101716705222823) (lf 6107619411) (lf 3178801)) (node (lf 86321931657363) (lf 132503030833297) (lf 53332555735073) (lf 17046757502)) (node (lf 120409073868947) (lf 35738356244511) (lf 7449960547) (lf 105565330604086)) (node (lf 123705863938193) (lf 128106595147973) (lf 8523833403) (lf 15435874383))) (node (node (lf 1207006483456303108) (lf 102815948431523) (lf 122060287959190) (lf 3293511)) (node (lf 10256777031044749778962) (lf 491570) (lf 59380608024644) (lf 10201530392)) (node (lf 86321998758028) (lf 1581121) (lf 69826438291503) (lf 12482895930)) (node (lf 1351717) (lf 12175328519692063703106) (lf 2089153) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 30239724199971) (lf 1695823) (lf 3227913)) (node (lf 1695889) (lf 7449468971) (lf 53332555816989) (lf 3342687)) (node (lf 119307280507029) (lf 106115288719513) (lf 8121032807) (lf 102265856147496)) (node (lf 18144022470681) (lf 598085) (lf 508967238012370992) (lf 13423370312))) (node (node (lf 1237127) (lf 8486322024707295297670) (lf 101553310987325458780586000) (lf 3211553)) (node (lf 2951695242168969035784) (lf 11215908654132681310224) (lf 105785658223678075989245982) (lf 12483354682)) (node (lf 7969822190145161560200) (lf 12550750362) (lf 66528037642281) (lf 1409091)) (node (lf 87045020344130017658339344) (lf 8486466157489704943750) (lf 8523817079) (lf 13422420040))) (node (node (lf 9740205152083657170948) (lf 6789194545579406164104) (lf 753746) (lf 3244349)) (node (lf 85772108734596) (lf 8855301943827497287824) (lf 53332488618016) (lf 100065759117336)) (node (lf 51131384569883) (lf 69823350956087) (lf 16040943787) (lf 12214460470)) (node (lf 8265006124671624773776) (lf 128107668971721) (lf 69827243663455) (lf 983119))) (node (node (lf 112710479126669) (lf 1053937981860438178) (lf 123709622509769) (lf 3244363)) (node (lf 100615985504407) (lf 1499191) (lf 1892455) (lf 100066027552796)) (node (lf 2214846487) (lf 35738221944865) (lf 132507192090855) (lf 126456320278586)) (node (lf 2751766533) (lf 1925325) (lf 1974497) (lf 16107110512))))) (node (node (node (node (lf 286739) (lf 95119098552453) (lf 1925339) (lf 3187075)) (node (lf 918820095555379332) (lf 792728653582860428) (lf 123159866687640) (lf 3244369)) (node (lf 6715326495144419672198) (lf 531458844581576742) (lf 4353900032388126785574) (lf 109961632350236)) (node (lf 4228112407) (lf 12953526449) (lf 8855513644349823500462) (lf 13087801408))) (node (node (lf 4630585349) (lf 10847144912193109418018) (lf 1712335) (lf 3244303)) (node (lf 1695919) (lf 11745452199) (lf 6241755165) (lf 3285391)) (node (lf 119307280507017) (lf 101717040758936) (lf 62129454243881) (lf 11274936360)) (node (lf 53330676293663) (lf 112713432342661) (lf 1007735) (lf 14362894422))) (node (node (lf 22541129293829) (lf 26940786647049) (lf 123709085524113) (lf 3227943)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 140202699579551) (lf 1105999)) (node (lf 10404369013426501148690) (lf 4362575931) (lf 128108608430249) (lf 14362706006)) (node (lf 123705863954589) (lf 57729796874309) (lf 8523800663) (lf 131954818023496))) (node (node (lf 110511187370117) (lf 8560118009301034107016) (lf 52232641372183) (lf 3277119)) (node (lf 30238650343447) (lf 3959873587) (lf 876643) (lf 109961363914776)) (node (lf 88521223397525) (lf 69823216705591) (lf 1957999) (lf 131953610063926)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 572024230805094462) (lf 126458199326806)))) (node (node (node (lf 1204357) (lf 1368103) (lf 7315529805) (lf 3260675)) (node (lf 385055) (lf 96768634421388) (lf 8255152219) (lf 3244381)) (node (lf 18143619768329) (lf 101167352037526) (lf 130857454854310) (lf 123155772080156)) (node (lf 10805829787) (lf 581699) (lf 62129856946225) (lf 117660629778496))) (node (node (lf 11074084997) (lf 100617059377319) (lf 1712209) (lf 3211543)) (node (lf 5435957261) (lf 35737416622121) (lf 69825498701915) (lf 3187075)) (node (lf 119309428072601) (lf 67624193466427) (lf 8121098345) (lf 126455112319016)) (node (lf 35736342732817) (lf 56630687899719) (lf 1007715) (lf 15436636262))) (node (node (lf 22541666230281) (lf 468400752277356552) (lf 712787) (lf 3195179)) (node (lf 10403094675) (lf 97318390276241) (lf 53332690051153) (lf 15436144742)) (node (lf 120407060603027) (lf 1423172670715281436) (lf 131957033337000) (lf 1409144)) (node (lf 106113677893785) (lf 468414498119122952) (lf 7986667575) (lf 14362992726))) (node (node (lf 110512261177481) (lf 1342130966965370923) (lf 531476438915268630) (lf 3211591)) (node (lf 47832446984211) (lf 3959840787) (lf 6644342821) (lf 123155503644696)) (node (lf 720662262378037388) (lf 69823216672799) (lf 62129856897071) (lf 12482797626)) (node (lf 11476967587) (lf 745551) (lf 17114710238) (lf 126458870415456)))) (node (node (node (lf 1335431) (lf 30239724216359) (lf 14027432133) (lf 3350935)) (node (lf 1187975) (lf 7449485359) (lf 14967070875) (lf 3277151)) (node (lf 2147688456) (lf 101167352037526) (lf 130857387475110) (lf 139648446742556)) (node (lf 14966579351) (lf 1630403) (lf 508967238281003088) (lf 12885884992))) (node (node (lf 13221798021) (lf 127005875298467) (lf 53331750363153) (lf 3195163)) (node (lf 3288604689) (lf 62126769446953) (lf 69825364451415) (lf 11275395112)) (node (lf 7969822190145161576596) (lf 4501284810151336230938) (lf 8121032745) (lf 12215222326)) (node (lf 53328528744465) (lf 127008023060679) (lf 811059) (lf 1597560))) (node (node (lf 9740061028098951421956) (lf 101716168335497) (lf 5839151123) (lf 3244337)) (node (lf 86321931657349) (lf 106114751733905) (lf 53332622934096) (lf 85772107743256)) (node (lf 981871590655615122) (lf 69823350956091) (lf 8255299691) (lf 12214362166)) (node (lf 106113677861009) (lf 128107668906183) (lf 8255266875) (lf 15436734566))) (node (node (lf 86321394720901) (lf 129205167038635) (lf 118761685827734) (lf 3342663)) (node (lf 10256777044239291965458) (lf 409636) (lf 59380608024612) (lf 139648178307096)) (node (lf 87971467526284) (lf 35738356260913) (lf 110620845065368920025317422) (lf 13893058618)) (node (lf 2751766563) (lf 1695949) (lf 17114734817) (lf 131956831289446)))) (node (node (node (lf 873787397950718084) (lf 56628540137507) (lf 663631) (lf 3326217)) (node (lf 1302663) (lf 4228243495) (lf 6241869853) (lf 3178861)) (node (lf 88520954929289) (lf 101717107875993) (lf 7047274569) (lf 105564391079976)) (node (lf 35736342749213) (lf 4899512325) (lf 508966138500743216) (lf 1695811))) (node (node (lf 1368199) (lf 1384489) (lf 101553901283135817486237712) (lf 3244321)) (node (lf 9731940489) (lf 11216124826914795094032) (lf 123710025195735) (lf 12886007872)) (node (lf 1269787) (lf 1532074) (lf 62129453998121) (lf 1597612)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 8121147495) (lf 13893173320))) (node (node (lf 84122371432581) (lf 8560118009301034123428) (lf 671812) (lf 3277117)) (node (lf 1237015) (lf 450611) (lf 15101321433) (lf 102264782405656)) (node (lf 51131384602653) (lf 69823350956079) (lf 15973834922) (lf 13893025846)) (node (lf 1335331) (lf 128107668906121) (lf 69827243663423) (lf 1695864))) (node (node (lf 112711552868493) (lf 1053944578930204834) (lf 123709622509721) (lf 3260747)) (node (lf 118208171548823) (lf 34638307680279) (lf 61029808365639) (lf 102265050841116)) (node (lf 4228128799) (lf 35738289143856) (lf 140203907735783) (lf 131953878499386)) (node (lf 335909) (lf 1794255) (lf 1974465) (lf 139654083887216))))) (node (node (node (node (lf 548899) (lf 94569275629730) (lf 1053962173398220994) (lf 3195139)) (node (lf 253969) (lf 96768634470564) (lf 123159866572952) (lf 3342673)) (node (lf 7895918115861830975622) (lf 531458844581576726) (lf 4353927054535982366758) (lf 10469629980)) (node (lf 6375596055) (lf 106115221553312) (lf 9372026984762365821102) (lf 109964048269376))) (node (node (lf 4630814725) (lf 96218610196643) (lf 1695943) (lf 3260687)) (node (lf 927837191354318982) (lf 16040452267) (lf 12839366271999406604316) (lf 3309935)) (node (lf 119309428007063) (lf 105565532782744) (lf 66527500755017) (lf 13892911144)) (node (lf 18143888220177) (lf 112163609419970) (lf 974947) (lf 15033172035))) (node (node (lf 40133315338245) (lf 468400752277372964) (lf 132505178546321) (lf 3260711)) (node (lf 1204243) (lf 106114751783081) (lf 8265145767599913156766) (lf 1695879)) (node (lf 102815008792731) (lf 35738222026781) (lf 132506789159081) (lf 15033794656)) (node (lf 106113677910169) (lf 44535120437257) (lf 8523800631) (lf 13422755912))) (node (node (lf 110512261111941) (lf 1400875) (lf 531476438915366982) (lf 3309887)) (node (lf 47830836387863) (lf 3691405347) (lf 811043) (lf 10201194520)) (node (lf 88521223397517) (lf 69823216705583) (lf 62129856929895) (lf 12214796342)) (node (lf 6644097059) (lf 8560262142083443753096) (lf 572024230804963390) (lf 131955757547606)))) (node (node (node (lf 1335429) (lf 25841275035683) (lf 6241755205) (lf 3285391)) (node (lf 647199) (lf 1433647) (lf 8255168603) (lf 3277149)) (node (lf 2147688470) (lf 12349530278) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 10805829783) (lf 680003) (lf 62129856913457) (lf 123158187999296))) (node (node (lf 10000375941) (lf 127005338443943) (lf 62128917192781) (lf 3227927)) (node (lf 2214731785) (lf 62125695688745) (lf 69825498701911) (lf 3219847)) (node (lf 119309428007049) (lf 67624059232299) (lf 7584161865) (lf 131952670539816)) (node (lf 53328528777233) (lf 12027664488512367419458) (lf 1007699) (lf 16107044931))) (node (node (lf 40133852274697) (lf 97318121824421) (lf 745555) (lf 3244331)) (node (lf 10403111059) (lf 132503030833321) (lf 53332690051105) (lf 16107233392)) (node (lf 120409073885339) (lf 35738356244535) (lf 1925227) (lf 17047060606)) (node (lf 123705863938201) (lf 468418346611163144) (lf 8523833451) (lf 15033172047))) (node (node (lf 110512261243017) (lf 96218878664867) (lf 122060287959238) (lf 3227975)) (node (lf 47832447049751) (lf 4094058533) (lf 7046996005) (lf 126454038577176)) (node (lf 87971467575444) (lf 96111964126363120197550110) (lf 69826572574767) (lf 13087752250)) (node (lf 11476983971) (lf 876623) (lf 2089201) (lf 131956428636256)))) (node (node (node (lf 1335443) (lf 56628003282983) (lf 14027432077) (lf 3178761)) (node (lf 1302673) (lf 3154468903) (lf 14899962010) (lf 3293535)) (node (lf 84122774184073) (lf 12282282134) (lf 1908841) (lf 11544100904)) (node (lf 999887088878043286) (lf 1613893) (lf 508967238281003056) (lf 139650862661696))) (node (node (lf 7231862348606289805445) (lf 127005875364007) (lf 62127843385361) (lf 3244315)) (node (lf 5436088337) (lf 62125695639569) (lf 69825364418591) (lf 1409159)) (node (lf 7969822186296669536392) (lf 4501275802401721630746) (lf 7047028777) (lf 12483657786)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 679987) (lf 17046683715))) (node (node (lf 9740205143287027277828) (lf 128105521160359) (lf 6241804357) (lf 3309873)) (node (lf 85772108734610) (lf 132504104607913) (lf 53332622934048) (lf 92369177608216)) (node (lf 981886983952621714) (lf 35738356211759) (lf 7449960491) (lf 13087719478)) (node (lf 123705863905425) (lf 128106595147913) (lf 8255135803) (lf 16107044943))) (node (node (lf 95117487743109) (lf 102816082649251) (lf 999917878962077846) (lf 3162443)) (node (lf 100615582834835) (lf 4026941476) (lf 57181181870116) (lf 92369446043676)) (node (lf 1302559) (lf 35738356260897) (lf 110621361578709332567638062) (lf 117660227125306)) (node (lf 2751766563) (lf 1679555) (lf 17114734785) (lf 15436021862)))) (node (node (node (lf 1089541) (lf 56628540203047) (lf 647239) (lf 3326221)) (node (lf 1433735) (lf 7449468967) (lf 6510321741) (lf 3244397)) (node (lf 101715631349911) (lf 106115288604825) (lf 7047274537) (lf 11274838056)) (node (lf 53328528793629) (lf 4899512325) (lf 16175194289) (lf 1597519))) (node (node (lf 1630343) (lf 26940786663461) (lf 114912724066449) (lf 3277089)) (node (lf 10805715085) (lf 11216124835161333678096) (lf 140202833862871) (lf 1105987)) (node (lf 10404224882845128286226) (lf 1532058) (lf 66527500509225) (lf 13423181896)) (node (lf 87046201075363972919820304) (lf 44535120453701) (lf 8121147479) (lf 117661166649416))) (node (node (lf 92918464454789) (lf 8560081976655523119240) (lf 6174687300) (lf 3309885)) (node (lf 17044108140563) (lf 483379) (lf 15101321425) (lf 105563317338136)) (node (lf 270233571774644236) (lf 69823350956063) (lf 7584194667) (lf 117659958689846)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 69827243532351) (lf 17046683727))) (node (node (lf 95118293049477) (lf 1053944579064422562) (lf 119311441666201) (lf 3342667)) (node (lf 118209782161559) (lf 30239992635415) (lf 61029808136231) (lf 105563585773596)) (node (lf 6375612447) (lf 35738289143840) (lf 132507192058031) (lf 12483231802)) (node (lf 2751766533) (lf 1925327) (lf 1843393) (lf 17046683768))))))
set_option maxRecDepth 524288 in
private def p2271731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89e2e9833282d316ac2d885e6827f01e430540478b8e0d9418340458582096a010c169008a010c36b80470e4604fc06e80af0152008c01280210082007c41282270dee21ec35a87270e3a0be41a2871b0e2e182e445860a844f1ad4393872110ba1c6c19e833f044e1c5a412c8250dee209c38e81cd027211fc4268728904f0be41a2871b110a2182412c88310a221123b7c56b0b2905a60218169003e008c05488250dc61ac437488270daa1dbc42bc6dd108f0b7c17a48278dd21ac437183490dba1b6419e833f044f09c41398226904b05a4021801f0042008c05480af027e057c36a86e90d621b8c3b7885b0db91dbe19e833f0296051c00e8277014d09be1da8478844f209c05341978cf20fca0b5c5450f2105a609f80dd015e011c05480230042010400f816b0f361b0c0b48787063e065c38281cd0262034c00e873f0596080c12d822910ed065e3c3831f0d861ef442e87710e7e0b2c19e833f070e09c4412416991061c140b4831d10ed05a60ec87710f361b0c3de873f032e05a409841d9868a0be20b5c1d902d603740128041044e1af418f81cd111204e2113c02310ae007c0208025044e11fc06e88470262034c3b7826f003a21343d2426f80460094020884d0e8a0b2c101825b045209ba423c1cd0edf21343c6422781ba02a40118041003e215c3b78139039a1e2c1138738832f070405382710582065c1a1416981a60074101827302d20d0a3b7c785108e1dba42dc2df05ed05ae0ec80dd0152008c0128041003e05aa0cbc14b02ce065a0b4c14702d2216c0534227827204dc0e080d3044d21d6101825a82d705ac18e887505f2221c43386b8910f05ac18e8887111e219c3ae488f911e029c433888b0e69223e0a381c10266034c43387570e6a00741398342832f065c00e4887868a05ac18e88670ea105ae17c816b110e222623f884d0d91221e01f884d08ea1b220b5c16b110b0c4443ac47f04df2134433875e82d704e409b81c101a605ac1378861827204dc0b2833e8edf21bc2a3886084df0d143b7877511020074053820304de216e160828483b304fc06e80af0152008c01280210082007c44481d901ba02a401180250082221c37f831f0e121acc09c81c710ce029c43286fa8c2b185433f41d9803e01040108025004602a405780dd027e22240ec8857863a0c7c42b41d9803e01040108025004602a405780dd027e222442d86bd03b221d242ec34902bd216e00f80410042009401180a9015e037409f888911220d24449885b0f16076442887d090b7217409c848110b604e4240888505960e1a442c8510f1d2176442885d0e7122164428481111e071c44580a6911f06340ed4885826e223c44248938ed60764428877891230084057813f02bd223e00c80d8911b12bc2f3488991120c7444188670df506360c6833e911709c419e488991061c24359870305f20d1437e86f9110a221e23f884d0e15221609c8137067e06340668227814e00741608203044d220e1a5815e8c1720bc053419784060a1209fc1970086021c011800110ce0bd407882df0c5e04fc305863691030d1439b487f84c607ac132487d845a029a436c481039e04e20cbc197008a0104012802301ba011c39180430dae21b438e8851108a21ee18d88670e3121e61a582f8832f065c436c34b00460be2434c48108fe21b242fc6310ce31a9433844dd876a11d20cbc043032e1b7c26e83190db6008c43344dd8086065c01180dd10ce0c4436d419781ba011c0548023004a010442f81970f0e137418e885689bb1e5426e854510e61e4226ec6bd0f16137405382c110d2098a26ec85109b921a6116885790ce1d4a113c22704b513763c7848110ad065e09e80dd008e02a40118025008221a436187bd063e219c3ac886510a2029c3e081c7027213740cb487790ce1d62434c85f01ba02a4011802500820c7c0ec82cb10d221d442887d1014e071c1c3487590a21b2a434c31f03b22194434487389c6146c27b4871803a21be1c9839507c521b642687e290d70b74182486990a21d84433c2dd05e92196116830c90c708a4186486187260e541fb87a108960f7a42fc0470e7e037401280410e720c7c42ec1d910b721443a342c7858e029a42cc3e507c610541d44857839204e242ac3b50a2118d6357863490a7214c16582cf0f25214e39c82d70e95214625084608c9b1abc326484f863e0b2c12d484d889a1172425c76f0d760072424c5f10f1d211e18f81d8908b1cac42284810271076624081d90271211638e81d90e55210e23f87e88c8f1a9432348418326055241fc3650bcd20f62b685671077024c1f9862310731abc33c4837894206c426b48358322033c082483383ae029a418c09300b218843568616905f051c19f482d8b96140c2da8308905719d4315c0930c2a18aa414c0790189209e0a8801c847707bc11d4825831a029a411c39708b920860fe82f084ff0b7c17941ed851a0a240f6827e903f0b7c1a282f2903b01e41464815902a11e240dc0090126181c357862290330024304c60b0c11205e16e82f2902b037418348138742204600483f30c121aac33d480f8c421ab432941c583a60714053480d8a8608c4131440388060072405c21f0ada140a404c0ef09620d64403c4690b6e0c1a402c42f0946136a401c52d0a361fd2400c52d0ec9) (q (ReplayFast.packedGroup 6 0x6c00c80110d8125a62b4881092cf024c353857492cb10bc41d4963895225861d584708aaf155c135c0090ca209aa4afc01900361a624aec01b0032212a4adc01b00321ab24abc21512ad256600d80190e41255e10888dc92ab107c41583b292a7171c18249518b02142a4a7c1f9129b1e9c3e7881a84ab083418480dd0266095409a494b8c561a6a4a2c5810ab924a616682c1125107c61398203045207c244dc31b070e233407d831090df0b2c18f83868f73249400c47b580d6111c06247b1829e0cfa3d6c2e105c620623d4c153067d0cee02f80c485870b0c168833a8f4b13942dc47a189ce16e219dc33b014d1e7e0fe86f68f370b74183415382a610023c2c27104e61a2c053475788fe21ba39ec5cd12890076367801c8dc71b2c3c246b18d621b8a390c6d10ead1c0e35c873c8d831af439046b38d921c0a357c6cd0d5d1ab635986ac8d571b4c35546a58d6a1a9234cc6b70d311a5e3618696876f109c1db44078d8e101a335c6c50cd50e5601f839487131afc1c4423b807a08ea1ddc42707750ee621383b88d171b1c34543b3883e0eca1d8c41f07610ebe20f83ae87670e341d943b1871a0ec21d7c38d075d101e36084068037006c20340118022101a00cc019080d00763d8801c8f0b1ea400e46e38dc600723abc7b500391cf63ab801c8e431e1400e47038f4a0072357c7ad00391ab6381801c8d571ee400e46a58e42007234cc73d00391a5e3cd801c8d171e8400e466b8f3e0072200c40100390e561ca801c87130e2400e43f787ee00721c9c3930039184e33586128cd319ac33446618cd6198232cc66b0cb1192e335864a8c8319ac32046338cd618ca30fc66b0c3d1876335861c81271a6404940098d320022339c6990d2d19be34c86728c1b1a9430646458d561912317c6ab0c5d18a6355866e832f1abc0cb46078d5e181a312c6af0d1518863568620812718a404946218c42024a308c6250125002630880088c1b183400446138c26002243dc5c910f521f618e887c901317344044679884619e2437c5bb1135216643788589017172c40548838a36220a1dbc395076d011e17280468aef108c2bb443d883a10f22bac4230ae915e621185788977108425d44b9884212e221dc41d087515fe2a1857e8897109422541078076041a084c03b0211041601d810484770a9411d4239807a08e22c2c42b0b09132621484c8874f0e4c1d345838856160a2c3c42b0b0d131e21484c687770e541dd43b9872a0ee2413c429104d20d601d8834929315ac4a3c4e30a05251622680e908d123861da88e0928718c4313c627012521de00488770c591996332836e90730f843de43f389720fcc41c86908c0f181c004494180be096a49fc4a90bd924f6129832692770404188493989ea24de2da82f4858b0b4c16280a6926b09cc19e482980d620a2304c1410012182431b4933888a138233cc3f30aea19e435786a09263040c188492f807624b601e83169257081412d4929814e249e01d803d061924263ba8908924b09d419e492383fa1b5a490c155067d18561f986150c8118e631c8092877f13541df84668377024c0dd86398c421ab431c4477876a11da332c6650125189e3528626917716ec45d491f83e6097a48ec2dd0415246e2df85c10ebd24663bc8781095e1dda414c4471051245e03c816c87530e4c1d4491585ba2082489c44d08b10a2e03f8205051521f6188830f01f621f2452c5bb11492446488853f0a4e1cb2488c7230a521f0a163c2d5058d243e07f8138921b1134235490b8b560bca484c6bb014d241e06e8905895211ca481c203045609cc0f8457f845e15fc286490188a612ac23348ff80f223fa09fc60b027e23fe0e581748c071ab4301800891fb0a442cb48fb846223e6037826291ef0384088461b8d56186a47ac3ab08cd23ce2be850a91e30c6443248ef91aa0bca33fc67f07e523b60fe8531049923ae106831691d30b7418448e7886a0f3a472c2a5062d238e1cd845c91c301bc1f148df8b5e116a46ec0e501c2206a46dc1fd10cd22e61cd88b891b310cc1e848d785ea23562db845a91a712a423c48d181d21734183433b828e0cea467c3ad0a09233616882c3014d232e15d880f901e024a311c623012523261d688c789c61402462c0930d021ab431048c384620c3a460c44d08b522fe21984da917b040418948bb8b821da233dc67b07e522e627184f2916f03fc23a48b5899e043a297c39b0a5e13e2459c1b7021d055e06781569163128445548af89ee16cc22e48ad87362132455c39b08c122a607f8310914f0b2c14648a58b7a1fe2451c0ff11430c74188489f83e60bd244ec3a5005e106244dc5bd0b821fe444387688cfb08a4187460f87e6183c33e489981060a320abc19102ad225e2cd83c90aca0eac28a489584ea0a2a419c1c91065224e07f83128417172c10c8304840f081c007820a9123024c1b886658c4e1a9433244bd897a11ba447c0fb014d0b2616480a691130ed4285467781fe11ca302c6050cee0fca443c0ff09b922162b584af0b49220e27184f490f70c1c18280ed043e087440d48778d5e181a430c2b9087216721dbc3bb0a8a0eda42ec33f092a17b242dc0b1015e0e02422c5510aa613ca413c193092a1322412c44d08d117ae1e680b3079117a617985b708b916962f585a50bd1) (ReplayFast.packedGroup 6 0x2b161cd877095870e6c49b4ac18a622afe0fe8246957b12d42e2856b0bc52aee1ae835f10752ae6292856d0b352ade2b7856910752ad6102807f05192ace29183ad079d2ac628c85c30ad6231a4a4c519129123262e2856b11912abe1c1859d036610ea556c235062d2aae2be8514955310cc26c4aa786960dfa552c4d10b352a8e4bd85ad0a012a862c889650b9e1792549c5cf15252a7e2268466953b083411887510b8e0d6c54dc16906092a661ae82b1070126be2af89ae952f03240784a958ad625ec2d285cf12e12a4e2e8883a95231eb417a4a8f81ba11c2546c2ab04b52a2e2d98500951317442f1496588722592543c0e911a216dc234499383fa264a29ec4330a7a166a06dc5af14cd035e06b800d01b5197e32f834c950b06ac0874a83834a0dfa540c5a9089a1144282860714ff19b41d74a77854a29da53ec20105e929ee0a5833e94f3171c5384a7783de09ea164c2d9059129c616e835b060d24de0fe893714e129d61d78a738c5219ea538c1fd09ed20ae2818501042e20aa537c56114db157c408482b90560eba535c049022929a61a482f2911f0c6c1878311046e223a073c0e701c6206a173c2e705d2181a533c5c5095e178a532c4f314c716cc22c4a618aa616e241ec59d0b2e10e4217883c94bf1f041da87e294bb0b4440e435382f6061c26b417986a605e41bf42ed85da296e22885b8866b0a7c14a824682f305e419a4a5989da16e252bc5710a01295617280e51451294e2d9850494a3091c527c20d061d293633d84e71031292e380883a94930ab41ae837c948f0e8c0ff88ae948b0d942f24a4386ca0ce2520c44f08b128fe1598a3d83660e0a51dc2ab0b2d28e62b485e4946f107421084d493d30e3c1c584588d031a0421d41f7883a108c2ca416389ce07da010c9d3107500060b183250e36000440f871d0bfa14b43974001800217f440f871c80031b5c397881f0e3a17cc2ff87330e5616ec4da89b30e3e1c944ce82df05ea00040da8115021e0084058897d03f2288a000c99d0b7626d44d985d30c46188432982bb13d2065c2b4859b0bc610cc26885bb136618443228115021e20c4000800305ca0d941828983044528d62b3850080031844418862f0002009442680f494670c144ab8306946306cc3084a2f8b5e17542eb89e30cfd28b603f8036945709340ef824a94530d8c18349a9934226a4513c561032d289606f810e944715842af84f10cfe184c510c45108b923162cb859d053e231421d4a1f83fa076250ec1b706fd286e0fe82f894331f6400d80110032007250bc5bf1049285615a8738864b058c4d2832494130db41b58622864b1b74504876b0be61e042fe877d0a7617fc3bc87730eda25bc1928a15055e07f446b82f51342127c4b881688ccf07f449c43258dba1dac4b787731422285415582af070e024c192866705f60dba50ac7730eda267429d81fd11da266446b82f50092127c3d6867a83ef07dc27a4a118346283e0c2810e94131b743b9876d1412282c507877d0bf61de40db8115009228444ca8a138f5a25ca508c1150092282c1c082ad048a0bd43d68169138a1842507c5d906e61dcc3b685890c02132c29d8a0b03fa268445783a311ae0be417a845706961eb4500899502d1283640c8994941701340d9811494130dcc36e87810be21de40db8327021e037418888db0ea1281e0d784da92fb16744be84390c4528160d8837e94070d5415a834506f928064e1845b13c3278c4f049ff848e008c12549fd8932135a4fdc5f30bfe1fca424c8490f2d27de4fb87fd13f317ec3f949f78be217bc3f749f5883a108c2cd49f38816102423049f1856a0e024f7c2af053a0a8412389ed89e2165a32fc0090cbd0bae17587a093d7107421084d893d310bc24f859d082211824f3c7df0be61e224f2c42f093e13524f1c45b081e11724f0c60f0d1e129a344c9c30c42189c344869509721134426845b081e129a4efc02713bb181c32149db8bfe17f43f749d982ba116a4ebc9c30971275622785b893a70e3c1c5845c93a30d4c1bf49cf855a0d441be49cd93961e5c2f78792939717cc2fe87fc93931a4425c49978ba626f44cb810e938f0acc0d98380938b06840c3810e9387113c245845a938312bc07a4493889e12642568492937f1134228887790ee03d24cbc5d3030e265a4dec17d02fe179a4ddc639037d26e621184210bc526de1c783910b7126d62e984b3132d25f62ce8597085e25f24d9c5d306ce15bc2f249a9934213e41d0819682c726a4398407182c611840388397006d26b639389ac9363159428649af8ac219ea4d6c0110036006435249ab86aa260a4d4c9a50efd269e2b585c30bc5269616f8972934713642c885a49343157c27284f4933f0374087499d889e126422d499b8b3613442d249998ad2157c2cb499786d2179a4b5c78b12d5256e008895a932b0d741af86109327138c28f84f4932310f43028680931f15842ce498d8ba60d54446498b836e06a438649898eba006c00880190e05261e250845a930b174c44649838ba625ea4c0c39b09ed25fe24c849f0cfd25f62b48196911b1714446497b8b8615ac2f249798c2218a41d8497789c614124bac39b115d2576008895c92b300444ac497383fa0bd24b8c4ad096620ea4b7c04d036a04524afc01112bd25b6228845a92d7))) (q (ReplayFast.packedGroup 6 0xb3c393850b0faa14d40fe8873049a0e5c1cd80411071281610b824a902b0c7433e4085810a17ec3ec42838696256a042c7d917421f743a180850eba28141418814940b0d6c5cb48158dd20b743ee87d9173a1e6c46880dd162a1f322d0c34b14090a0e1fa83fd07fe1f445d087dd0fb22e7457c895b0e8602143ae82dd06e616842f787e106b629e440f80dd12ba29ec49a868b00fe03541468205005a1c9c190820b102a04dc3ea85410905021604287d1162a037407f88b30dd1021604283ff07fa0fd43e8881f12ba1f343ec85ef0fc212bc0f98b9d0a2e1b1c1fe80a50146026c1ff83f515f2113450b895b08ce037419e8a7b126a0c5c18882830f0a083412b823900661c9c2a0817504921ef40cc83c309b12eae257816905e92ea61bb82f8810b0ffc1fe83f50fb2207c4ae85a107fa028c04d83f5051a2ea4042800d12412ea61438273051a01fc53d868a974f1eb440d8818974b06e43154ba384320c0a017c205005e0a325c0c2e517012056213842910292c8e591831697431e2c2fe87d8973f0a441244b9d8b762e5a5cdc0dd08f12e660fe8248972f17bc3f0495385ba0d6c4a94b958a2a1f525c9c597164a16525c8c9350e850c2e00a80a7028e05ba181c30b0b560c0a5c7c5e7137a122c4e98ab6971b08d45568119061d2e2e2da85a70609241e48385e69713180c30b499b93360e02340c9f5134216ec2cb8b510bca266c2b085ad0ba213dc1c5839b0c0a1a025c3c1fd0e5d2e1639582b50fdd2e0e16e88d097030d944a94b7f8016005434b4b0f94fa2c3c17a4b7d8b1615bc26d84d5036a25c25bdc53316f30e6c5884b778bce0a842f146a781261a9a5bac27105092dce0e8807580ea05d25b8c89908862d625b7c1fb03ea20625b6c4af08ce2b741d8805716d7187433a4b6986360c4231cc63903792d9e2f28569140126c610689b096a314b42cd4aa1883a2a82500c9d314012a061c78a8095730e3455c49bf871e26fa3d4c0130f512cfe213842b0a1d2c9620e8b24918b27d4462468988421a2241ec9f5107928062108a00950316cc5404af193d62bc24f7c53113dd2b6e2e28b3e956f108c55b4965883a2592567c421159d201e2e68806950f17345434abd8b962b6a4b8c42112e12ae62108b5083230c640c84a698ba22af2525c70714950c9611e8324910f11fc44349fb855e2ae2464c5191191250616f8a6891730b344a0451d8a3a22e2249c5d1092521264fd884892bf1d0c4af495d8eea25724acc7dd12b10ede01f83b6877700fc1dd43b9807e0ee25b2c17502de01fc0a586aa86a30df41c18351037218425adc7e100222d6a51ac44f08a2184c51a4b6383de08e251ac6750cfe0ebc51a4b618a4a0ad41234b5f89c614744c0434384ea0d0a5aec4330a460f221cfc39f040213da5adc7e1003600643554b258b262c925acc077006a10623d4c017001a1ea2545c523075a2a2c2354941840a25025abc47907aa11ca5aac06712552d4e11888558a8a21525a8c4af095a29d25a7c5450a192c3e0fc8b0e969b24c40534b4b895e2aa25a4c2d500be09925a3c22b0a1925de28e8976968b040423c4b43886a06e426d4b41886a1362467c51d09c6233a59fc4af111a16bc2334b3d81ba2432546c1f315192cee116830e96730974016826296670b3402f820504c9294e529846a9647033c591419186220c3c1168b3305aa029c0c8833e966f170c1ae85730bc92cd62b2850e9663293c5984b338a7e0e1a598c56b0b8a2ca2597c36513052cb62e38a090c462cae25985e69293170c4a44b2989c614642814b2780da0992592c9650b221562591c191020d2c8628683d50a292b0e11a8312805704d401581388a6f14dc5614b1f868a0dfa58ec00d002e082258dc8b10f91256e384895a96330ad41be4b178b760d6c2f345138a8a0ed42894b15884e10a423c4ad795ae0c22589c1fd05c60bd2588c45d0b6613ca587c4f11446113c22e4b0d869a0bc224dc49b095a135a585c23106252c26106825a960f03dc1894b0588661352526c4e514992c0e2b58502862b03ec18a4b018bf61df257fc49b095a135257ec4a103fa235a57dc99f062d2be61a58af7894223ba57ac0b111212bce18e80fb0271063e09d818f026d2bc614984db09ae02e40c4861095db19143084aeb852a0a442814ae784622a7618e830e91eb0e6c2f448898b6a208235dc34b05e515f61008ac88af707e440c453f83a22b9a261c57b0a1907b63bf81ed0b7a16fc2e085bb0ef61ddc3a8878115ca1df42be85170efe22242868771046214fc38d41ed8a2e1dfc575852d0a66146c29a877d0ee21dec38d857f0696220437e81ed0af6222428585fb0bde1ddc48c83ab153d07b616787750d7607b4041807912ba029c2f781490f02125c57684a909862a743bb88f50a212bbe167889895db16bc2268777076a22242888565046217941ad875095d71dac5728ae98bfa1df2573c1c3014d2b96296877e95c703a40874ae1816202cc2ce4adf8942235a56ec0b3015e136256dc20b043216d42814ad985ba0bc240dc1f905e1084610a821110352b5e1208110820b065408244bf897e11ba56ac3ad121908fe16e823f06f92b4e2e38511041a21aa11fc305047e0bc2568c2b303720e0a567c4b1095620ea566c0dd06252b2e3088ac98f5a0bca563c18f0621) (q (ReplayFast.packedGroup 6 0x14e029830a858f014c163419180a606423aec053169914fe029853e8e87014c44742c980a60b22008c0530021006602980188e4f014c3dc470980a62332374c05312510b0e02982c28037014c00d468f80a6226a345c05310f90b1602982c4827f014c09f468180a620ca305c0530c15029e02980a6838b014c0e2449b904e11ca215c5bb07ea1cc42e387670b861fdc2e287e916a61f1c214c5a911c5040e02982c702060c32213c55f1075106e1d583cc87eb07f41fa440b89ae102c26c43f58b560bd20f0c721040a2072051c355163d014e3ee868100a61f72042c3ad16b9014e051878b0e4e109c21480530f9a07845d787e106b60d741af875d11461ba404283771736043a042c0850f3a106c181c2f305f216dc22e802715960ae451e41e186060214296842b085217b43f080a30f160df417981e10b6216d42f2858d09e50c0e042879d083614b4181845d0b6e16cc227845105ea29f427981f914dd0c0e02980850a5a1f343ce841b085210ac1cd83a107461ef41fa82ef09da07e418185b909361f542f687e10b9e174453a8ab08c7f18a41d7449b8e4e10ac289820d046221ac3ae43038f7a1f3439380850f3a106c214842b146a1f54289826f041a08c406e83030eb90fd61d183a1010a14b43ce841b085210ac17a89a10b621eb42f6867b0fc2270c2f3405380a60fd2212c2b907010fd622680a30f1610a4215845d03c20d2c1cd863f089a278c22d808507ea179c4468b6687eb02143ce841b0b9e17440cb860f0cda1a3c253888507622b6a0f0c0a30f1602143ce841b085210ac17982f906fa0dfc2d881e105c6009c15c82b10bda206430889bd0fc1014e226846307ea1dd4051878b010a1e7420d84290856116c4f1845d09361d0c49a805307461a2c53d833d0e12099c1a5849d05e60be42d885b50f5a13c42f6867b0fc215a42ac4053889a11741cd87bd010a14b43e8839713c61c9c029842708361094214842b003e019c1f083df0a8a12043ea86e9105a0ddc1ba8115021e06142f687e106ba15ac41880b30b3520b63e887bd084a109c1cb872700ce0f7c24086e9003e02143ce841b085210ac17982f90f5a13c42f686850fc22abc15c89948937132c57c87090e8629ec1cb8727084e109449a868b00fe08141cd87bd00ce0f7c01b80d509090ffe0dc83fd85720e0a1fac0a3103e1e2a13dc439140d0896330834c814b083456640a394561d7456483f50eea17cc3f0882d01460cf40428727014a0ffc58a87cd07fa2cfc2a282250f7a09ec43785ff03322d2c3e843fd814a0ffc3ea8835010a15ac393879d10de17fc0cc81cd0fa21c2444284af14ce126c1b6836b09b2173c4b240a38e4e0ff405280a307fe0cfc0678155039a21bc19e8835972209ea416c3f50eea28ac4168835067d20b6564842708562e5451585f30fc22e3c3ae86e9010a14842b5882d043e2c543e68a8b14561d742f987e100a6106c3cd836d10ce044408780af004620c25c7c6e90eba109c21480e908f21f32468c6130ce90fd6515875d084e10a417283f5171e1ba4468830717361f325c7ca2b0eba205c39383490e121d0c576c1cd10dd2b26515875d041a2b245768774959328ac564872707fe0cf453b886f039a1c242ff87d10eba0b741068427085221ac18480dd171e11c423f88b10f792e3e3e685f30fc21d741b5836d010a0dcc39380530f3a106c1ff8a7710de17fc0cc81cd0fa214b438484af0936136421c896511962662564c20d0eba1ba4576877515921f3407488e895932b2419f4aed85ca0fd41824ac9884e10a441a8478945702145d787e10e4e0c6451587d50ad62b241068b2895931c9c51fc319061d28ae461872780a61c9a3c2c3ad08cd1b1e03f81728d0310a421585bb0c7f17b43f043f586ca17cc3f043f38c6625fa029c053134a1dd2141c31b039a0e1a029c0850fba014c29d83290f3a106c0fe89a1126e235c17c8a4707420bd43d6865b0cf612741a6409b895e2092029c8db0eba014c04d828306ee042c1b9823d17590a0e042809b175e1f8415a879d083628fc5648382844b109c21581ef0a29026e5d787e107fe0ff41fa835512ba2ecc3748225067a0ff41ff83f50e860a0c36380a30136073c53d8b9d0f0908961ff83fd07ea2ebc3f0835512ba0cfc5d984cb0fba021415a853b084e10ac1c18225015e02dc125859b041a15ac5ca422587fa0d7c1ae879d0836028c4ca86270c7e06f40ac8155018e058e5b782f880a7236c5d984cb0fba021415a853b0f3a106c2128429085617b43f085bb17521ba44f88199034206cc27081630f9a11ec3de8053049628ac11285e50b2e166c2d285cf0ba210341f94225810a106c2b5856f15da08920b1c44d0fba2ea4374808513e206a429d81b3034210ac21485ed0fc216ec15a879d0836058c2b081fd08b62c3c34085b1171d058e3ee80850a76291c2dd8bb309960ad43ce841b0b2e058c2b780e70d1220925d4c42b085217b43f08bb3010a08f42c4842713e22ea423e84810f9a1ef42a688c90a161f525d4c199084a10a42704ac9932a2ea40fd8ac897672ebc1b98085176316243004baf885210ac2f64bad864e2e864cf8310973b01fc06a8174972f16bc4d348398c36015a3ecc4af106d168e27381e8859f037423640858fba02143ec84250856168c15584270e86) (ReplayFast.packedGroup 6 0x28c159835f0eee25e45e84bd5834a06e44bc8bd117a7207c3bb4b95873e292423f83bd09f62f4c1c1837f05660d7c4bc8b9517a21d125e9ca49077a06940dc897917a22f3c3a24bd1895e2a7a4bcc41f12f12f26200834517921b4c3c0874f0c1620a43004bc9868a0e7c23f83bd09f60bec0858bd10eee1db43b9891917912f4608582fb09f60e7c1de847f17962e5623f8bcf095e285c06e8317062200f45ca4bcf976224d43f38829179b182c009800b0d6529ce1c68adb0f451026257888d15b6244c26a85cf0ba20ec42048a7297971d1439d8741095e2f262268a1708ce2f1e1d8866d0cea18a43198bc3178b135c2058499032e173c533888d0aa60d7c54b85b8978711341bb888d133a278c2e7867a97772be440f86fc880310045dd4bc18c2226541568380977f2be438a4bbd83fa21e25ddcaf90e0a14dc37b4bb98e8a263439b415782ae05ba5dbc733176b14dc3e44401873e10045d9cac310421f72561c7cd068a14dc3b84401890603fc4178bb30252034c06a8ac3124e0e5420084c908f12ece07f8aad01fe2ebe53d8baf0d2e14dc3524baf801601d419d4981909621f413f48218a6a20842da82df0ee207f44c04081810205d25b3c1a509ad0e7e573839e93871ca43ec86f692a32ddc33c85e28bf3034c06a86b2873f1fc43ff839f0fd212bc3ca85f9123720dc38945f9923604a408d85f892371e543ff87f1073e1fa41fa8757931a1dfa1fac6d1027e1d321cfc0ff08fe1fc43e3839f02520fd42fcc0d301aa2b0c390439f8f2a11fc3e387f1073e0fd64588712873f1cc40fe80ff07ea0e7c55684290e410fd6368807506760e7e0ec877e80eb072c03a433b925208de11b8316820304b418840d18202126c068402d805a00d41f041e183c216f41cf88f306761bbc2e0876311460fd22d5c1f90c0d0fd60f085bd073e0fd4396439f96ce0e7a214c14b01a10e7e1cf81e10b821d5c48d83f50e320cec36d85ab08521d622d5c47f076a01bc2a288e112a20f9420a8989098211ba1cfc7570be60e7a2d3cb5d0e510e7e2d589c301fe0fd43ab81e10b7e16f419d85a70bf217bc556871d0e5e1cac29688870e4610cc1cf8baf07fe0e6c5b54baf86960d1437b87170e3629ec49786a5175b182c06a88fe9387270c2d54ba983e607624e1c1e10b7e0fd457387288b571d5c19d85ab0be61b7a2d5c33b07ea1b5c2d589c305e52e86372839b11b12dae1e483d107662dac02a49c386960d1436a86d90dba240c4928a7b125e0cfc4e186b0973701ec0ba4b3f8022006c59f4b95825204fa5b3c5f10ead22ee06a88ba9217035402e88bb839604ca3abc1e10b7e16ec19d88bb0dea1fac07f8b6703c216ec19d86f50b7e1fac29a81fd12160e6c3ab4b918e9e2d9649a8b64971f20a43054b678bf21cca3abc7570f9107860f085f316cd2da626085ec846b1c8411a830e96cf078419d86f30ffe171c3b385c50fd22d7607f8b68969b07540e380a696970e944ac4b3f80321ac259ac135027603f403480a696470d5c158837c963f072c0534ac984ea25120f0c79503c22b2258ac1cb02622c2e06a80d30e412bee40f877e901b0b244064a8b863a2a2a43ac8b9059a21d43904acd8aca0eda414c2d3039620a2564c7950e6207f419d86f30b560bc41a58713068a2abc3a6877f01aa034c49a8720955f1b441a2874d027e1dfa30ac61503792a2e493868a94eb0ee445b490b8b4e13da452c0d500ba04ea41ac06b1069215603580a6906b072c09d453d856a14f22fcc31d161510ae10683ab16690cee42a833b0bf220d21dbc515076e143219dc90b08560cec3de85f110a91ef645287fe867721543de842b0be20cea537ca6f06960d1437e433b8da61e5c1a583450e2a1d3c3c089030c16074c166807902e2053c0a586ab040a0cec44a844116b528ae009800b0d5d215641a85f3145617042de87bd0b5621543f682f30ec21e3c1a583450e1a1d1c3bc8a7b12060cfc492892f13861b8a42ac90b145617042de87bd10aa1e443b1834b068a1c3c3a4877b126a249451eca7b125e0cfc35789c38c16053c10282cd1132004243ec3451095215651585c10f7a042c2d4885506461d4c35c834b068a1bec39a8751120629ec38189c311c61d6242ac10b0f7a28ac43e823110aa28f2537c76b06921bfa51ec5a9147a238c3c34a3d8f7a08c40db8afa90fb16fc43e878c945720d451585f30f2928ae3de81e18b5607841794a07890e11d20f0c6d106960d14389874d0efe24d43058a7b059a07824b1c0dd12c5270e102854500ce2ccc1328261054624a641780a683230c64493819091e723cc2de85bf0fc923ce3f485c90fed23360d586fe90fb16fc2de891b0fca08c443e489b8a5a14cc3e2487d868a21f43bb488f845a029a43ecb23067d20d621585a9106a238c3e4483588561ffc45287bd0b7e1fac5a988ba8f7b0fd421587330be61ef2419c0110032006c359482d8032004400d86e28fa3006400d80110d5d1ef63e885f10f791f8629b8786897f11ec1da84be8fa31f441fa872a8fa31f441fa871c8fa31f442e0810b064e06dc1fa8ba10e311f7640f871a8fab0ad41c147d18b5625cc39847cd868a1c6a2a0c54111e51ef621583f50e651ee601d803f08e91e760c281128f170834186477583fa1c5a082c10508dd0c2e26d848b0975)))) (q (q (ReplayFast.packedGroup 6 0x40443280dd01fe03dc09081250fc6120c50b84b5096e0f6c386834b170a207c17982f910d216c41708027166e20644a68637179205141c180ab02bd0f6e3c787cf021605641ed87790ba60d541a280a3166e2c82603c78f063a0bec0858c070cfa1b8a603c1590f4e08f400f8c0706ba17842ef84e30b72140c17082e317fd301e3e7837f06fa02d431c84e315d50f6e365831d0e8e07c43058079059a1b8c06283db166521963f887a70f9e1fb411e82fb11461f8c432848310d2113422d89e318062ff4386834b170a127417982f90b6216d41708027166e301640c86070cf6190c2b882210a36140a5fec0d517f9300e18e886290cb1f8c36587a70f9e0c74241806f026211340cc886518021c341a588ef070621a417982f913c6127415580270b6a1eb40f9830d04ca19ec10685170ae2140a600c127163d2ffe303864304412ff606986e2806303240188bfd095212bc3c680ff08fe0ee423c4bfd80622ff406e80ff0f1a285c3ca478b88ce16cc3c5850497f7018c06a812702622c7e0e080a6957715c4533412780d2072c098409b83822c7a018c12717fa0374018809b108500c6080812717fa00ec07b80fb019211fc06e87b5024200c243fc33f067a053c13b82791066020435947b590521f92018c7b5095e2f4c257842100de0ef418e8b3b014e02a401887e70ad6148443f8995061e18a410683af0a0d21fe2b584af063a25ec4cd8bfb05561d14106825b03e2081435947b5863a1ed459d80a68f6b02a41c78a170f9600c43f3856b134e27942d285cf0ba22aea018c06f0a8e0b243da887f04ca00c43594bfd91420402447c927111e0c32093c1270201234e2d788d297f716b42ed850297f32be438741279146120a080c1010f2a04043f881010ffe2fe4080848310861d5c064859f024e0cf41878b63854a2d8a5fcc10101922fe43bf83550ba611fc1dc80ff11a7234c2f34bf981fe167a5fbcb7709ae13544de8bf5816e06ea5f9c37709ad2fc63178bd497df2b74126438f871a0e3c3d184af08cd2efe54985b8820304040648bbf0f1a2f9e3c78797095e1e442268a1717a2037439c884b0ed6174c16f8a6709fa16e25ebc67b07462a425dfc71d08fe1f825dcc1c102d90406080803b02362efc3f987cf0f4e1cac5dc872b0f9e042c0ac81790ef204fc3a34bbf97ae2efc08080ff17ae037441483f297af0404090811b17ae1ccc3a78b6517b7287c3c04bd7820203fc06e8bd710521ca25ebc101023603fc01d80dd139e032424183bd027e2fc41aa87771232285a4e7c8290e89040606481010fe61f3c3d3872b139e2ee6386816386962e140b18a4917b5273e3f9872b0f9e042c0ac8179139e1de25a0c0af0c71273e425874682f3174c16f83450146273c0bc863906aa02d41be410182022efc080874f17b21b4c5eb860a8b3f2f8c5a04101820203242cf4bb38e1e25761d68704910b2ef4385459f8b3e2eec425c9351681053620f838d089a12bc442888d0b4a173c2e8857317de05322cfcaf90df10fce57c870a829b107c1c0840b17d20ab41d6867882032ecc5f3810102931c6c4c687288203120c1de80c905f62ee45f8835506be24643bb8a171182040418b8311025205340ba88ff02de08cc0f581ef010624240a4895d0b3e0a1a0a6c76d0ee6042c094812d02ea05bc03f80831096031c0a6801901e2153c1f94bf194e62f4c257898d111a16943bd87730b5e173c2e8856b0ae62fa45f7c1a503722fb25f3cbe317cd2fb64f18a9297d70c34152833c97d30e0420584d90566264242ac03910a9245e009814b122e029a5f3c0c916812f9634c808112bd2f7657c86f697670c4423f8bdd17c62eca5eecbdd01922d043ee4b9587722e522cfc6010b3e15725f1c31703de0cf25eec47f17ba2ef45f0c5370e092f7e1a586f897bb04a4064847f077204b45cac479104e05ba5a0c317067a0a9411c4829895e285a200c4a111810e7e06e8a1681932b9c064436f835e2d02064c39f08021e3c3cb871d0f061e2427d82fb0216032441483bd08fe1e342578bd1142e0ec43368675172a18cc33485cf14ce22345bb8553030a0dbc17680f0905310043f0871c81930e7c3c7879709f60bec08587e1077a11fc3c684af17a2285c1d8817b0cea18cc07880c912e510061cf840110512f6e5e4838306fe0acc4ca4bc9833a06b43084b8585c60bca590c37d016a18e2414c72b1052286a337c66f0c9120e60b482f290531cac085834b068a1c343bc8747126a222c5e48bdb0c160ef4054882900f21fbc5c2853b11da2b041068b210aca161c2cb859b112a1584104843b003e20e43424bdb86961c341a287790e8e24d45e4848301fe0cec5ebc311025223fa5e4c01300161b8a5cac4d7081612640cb4401880211fc1de839f09f60bec0858b9517862efc42fca8315f2217c3854bc386961c5437b87010e0e1c2c2578bd1076219b43148bc309ae102c24c81970b9e1e7c533853509ca154427a4b95873e10045e48b950da61ccc5eb87d50ffa1d3c414860b17b12f5e0d281b90e9e2f5c5ecc81f0f012f5e36987df05f60ca430588290a6a1ff40fe888909ee2c644f78890972b0e7c541847f077a13ec17d810b172a1ca442fc4af17a2285c1d8885f17a92a0e1af8a8297ab03c406482f2972b11fc1de84fb14922e545ea838306fe) (q (ReplayFast.packedGroup 6 0x1ac38e83e700d61e5435e800f0f2200c403a878d095e285c06e833b121602f40698b8d0d8102f60e58a1701ba04cc05e817480eb1c7444387e080d701ac00787f702921c4c03a80d501a62e3439041498292221c3ec414991621f1a03ac06b15f60fd4035c075001e1cb40358af90dee03540698b8d0d4901d60a480751041052603a806b001e042c0a4885f07e5052606a80d302921ed4085885f889a07f429a8537148e2eac17c8b6d06ea09323dacb8d0bf105263da86af01ba2f8a03ac0ff00d6003c03a8bbb01aa034c4c08aad10bd01d6007807517f22be4434407581fe01ac01880d501a611d45f1839480d701ac03a8729029212bc38f8725001e1cb401882fb0216270c5e8844d104a03744178237115a1c8c1d888550cda19d4099863303322f120b6c44d077e244a03ac06b103e1c6c018816d17b901ae03580751043003c08582fb10422a0c5248ad1103e1dcc48c87770c4e20943188bd490430e3c1a2877312321ddc4128bd1089a2b0c1de8bc680eb01ac01880ff001e01d442f84dd1041217e40f877a80eb0d143bd84dd158501ae57c800f021601d4035846305f62f8444183bd10bd220e5f083bd178501ae0358074910302a4305406b801e220c0078463110212bc018839f125a24d430581cb026601ac5d74883895e0bec0858bd1104a107c4418a8314922f543188ad10c4d220e23185371795220641780310f6a03743a48935111628ac30581cb1216245c3574075801e01d4387870b10d3221c5f04075801e00c403a484b828e2ee203ac16d0fca1d1449a884b007603dc30580750d65212e4458935105e212c3598013122e072c19d484b801a002c19d884b117505b641780ff0b3e11d411b803f014e072c09980bd093605b2007c10b001e1f3c3d3872b0f1e2204007878f10d21cac3d387cf02c61c345fe89350e8d21a639587a70f9e042c43488818ef2058c0bc48698e561e9c3e781630e1a1d1c0f7c6cb027d003e007879503de22a43c684af11521e3441bca1703d70374188400f906e003c57d81eb05f6042c43441eb806203fc23a80ff1776035406981eb072920de00781ef115222043f484af106e0f5c389488183de22a400782fb1102270c06a80d30d4a24d438b48818216076c44285f9126a1d12434c14903b62f4a3ecc7d90fd1212e305893500ba1aca151c76b14de09fa119c0b909b107be11981ef0e3a0a8c4d2876a85471c7415183e795fa1bfa151c0d501a61b0449a873883df07bc1518afa87af03540698721126a1d320f7c23302320a8c5dd80d501a626040f5c81f0e3614a418b820d03d607bc39b828705562afa1e9c5b112e50a8e1198119014508e62d8877505e908ce00787950466037407f88290f1908ce00780a30ed6174c11986ff14de2bda119c7950e3a13ec018810b17ce1e3448281590f061e244d385e317ee15c424f84990c0a1a742b18992814713ec2cf400f801e12bc22680a301ba11a2051c00f09f6028c4c6859f0efd076e5e8841f095e285c231838f089a05341af835d1182076c24f849904662b745f68abb107508ce294820783fa0932051c00f131a13ec051859f0e35028e08582fb17a2107c2578a1708c613ec1dd8031029a14a405181db040e04cc0cc84d9085a0f7c1cb884c840f0104475824a83b70d7c159837517e22652051c3ad131a13ec3b8884b0e7d003e00787290fd214a405180dd040e0fcc5e98bcf139d028e1f981db0332072c05187450eee24d45e641db8e5200c40ed8132840f14dc3df41db8082046e18b820d173104064828836818312b44fe400f81fe13ec0808bbb001e028418b8be30471003e00780ff0062034457c811b0266076c06080bf051a1be208dc4fb01fe00c423a82070771003e27d80ff006211d41dc80d1040e04cc0ed809907ce13ec0078239062d040601880ff02360f4c080804107ae0a8c3988317041a07f411943d7806213ec53a810100ca034407f82a317c61c82151c0ff062e0834093c4e30a361412080c3d7006213ec53a80d101fe04cc0e081cb08ea00fc0538101024e21c2080c475007e029c080831705460a94434874c820311d401f80a7062e0a8c152819910d2007c3ba851b15620402434c07f05090f5e01884fb14ea034407f83d700ca22dc1f3c39503d60c5a103c06501fe00c423a820710a90f5e27d8a7501a203fc09981990382072c23a803f014e081c01a83e7085a241426c43d3875622da119c1d90466147c38d411b806213ec53a811b07ae22da119c1d904921c6a08dc03109f629d406880ff026607040e58475007e029c08d8207872a049e1198316823711d401f80a707a60eac0cc851709f6007c2a58589023600dc0b3807f0eea028c080877f11ca0d0208dc589003e07cc10381010146182c3bf410189c6220c280887313d615c41c583a10ac61a7c34e87ad0c0a17444ea403180621e5c3f9810111460c7457c84830e2a049c08d80d501a6218c35548658406096c1edc2c1059a029a093c06f024e03dc18e83db0cfa1aaa1edc0fb00de1b4c18e83db0e9e2ccc10280a7045a0982016c0fb00de0c741648265005a111c34543db87b21d3c1028a2c824f0c7409381310382223a0afc0d501a61aba092c34b0e15032618e887d1102002c0318bfb05820814055c22d04b500c6018878f0fe21e9c3e780c90fda) (ReplayFast.packedGroup 6 0x15ac01643e78b4a179c2e88ab6868716942f3856f13ca2a4a11fc9a307010866226845101e505b64358bd1085616920b0c14b068600620a2c3ab151d02b625087e108b618dc3088451035e051426d80ad02c100c601883e70e39052610c894680cb02e40498aa10cae0af2018caf902da1bdc032803106b6247453c870f01ba08fc1de84dd02921c2a159c859006a0f8a0ffc1ff056507be12589ff00ad05b6032835b001e139421487250e3e1cc439484af03de0e7c58b85cf0ba221ac0b685a5053e127c4bf86790fb22aa2272c06506b610a440f86330e3510a646d8064831f03543634065801e1bec0c78463131a1d442148a7b00c910a6085800f0e3213e429584e4831f003c3af86fb0a16046c10a8065801e046c38c86b900620c842148735126a1c0c03280d5031e20d444580a68a17003c3af800f0d7200c4190881f0ea21cd449a84e5042a1c0c03280d500fe063c41a813b014e0664138838105560a2210ac0d3042913962728718806300c43c7872b0a161c343d387cf02c500c628580310fb91f8646b845b08a22dba3eec6ff09421f7423f88c10f191f763c388b10dfd00c6285803117b91f660d28ba4847f0d6c11f834b17c1142e28587b58e56003c46d87608f1721cc1fa450b801e142c38e87b50e320d6c3c587dc8f6b1c641ad83bd08fe1ca40f7839e8f17120c319c717126a18cc06a80d30d4918ce49a871d042a1a94005807f11fe05d40cc81c10702029c1558271051115ce0f988948a1700c41f3c00f11b61d4a0edc4d717ea1352018c031001e0d6c3b3875b0eaa0d741af810b08520ef423f875f095e11340ed8bd107ce285a214c35b09c9085607c84288063003c01887890f061d4c48e87e1077a11fc3c68bd1076219b431486a3042900c6018850b08fe14aa2a9c8d1076114ae1de84fb001e0e7c46d875e8a17003c46d84e48247173c5f44031801e00c41de847f024605260a4839e8247048c3f244f98ece1d7c0ed87628063003c085848308c6139401889110fee14ac3e34031806214dc3e144e58a6e1d6224dc3a11226104c27c446b829e05ba204c0b70c7108ce05a8232842b12bc44681690b4a173c2e88305032e08544f2857487eb0e6c27c88ab09ee104c24c85ad09ca139c5c5867b0bca0a7c322822287cf0ec44bc866d0cea06e43198bc4873f118c5398bd1111a107c1d885cf0ba21024336849f032d0cee03f817486272c5c2d285cf0846259a159c3a309ed0a8e1cd873e846f16e42ee850283df12bc38c873106b62c5c2d8830517a2053627f85a48293053456d41238216048c23f88430ebe1ca4294835b0061048e3ac87230f8e0d6c488803082370d6c1aa875082030e6c43940318432082c5d18abd171614141748169084615cc1c684b301e618b431882e70c4e0acc4ff400f82022b9c00787f30ffe04043fc88a30fd61134018804100de1f2429383ad08ce0f3c266845a8063003c01881010f2e1fcc57c8715063a052408d80d5103e1aac3c081f10e9d046e18e86d30276063c0e580a70e9e08b4369860b05821e045d4825a8203003c3cb87f30ffe1ccc018810102361fac0918bb50082003c3ff87970fe62be438a874f0a6a07f40ec82490f0208340f7831682471fac5da8af90e2a1b4c3a7853503fa07643c0893503de048c35580d3085107be1de844d09f61b4c3ef87b701ba285c23584ab076219b44d48b8f0ff9048e06a8133046e22ec58f411b910e2eda080c00f0ffe1ccc3f987f90a5200c408088a903de01040fe8a4f0491040600787ff0f2e1ccc3f987f90a5200c408081ef0082048c08d41ef8ffe1ccc3fc85370f920eec3cb874f15f21c5436981fd03b221cc3c0839707c62e3c2a54127834a2742080c73301fe167c5ed402d8a0616b44d3400f801e2b9c01681010e1a1fb43f8878f0f4e1f3c007823d05f6049a09bcb9708d1049e1a58b8511de0bcc17c84a5093a16c42da85b705c22cdc22e802718090406018800f114600b43f187ed0fe21e3c18e844d024e12dc08081370a3601bc18e8149180d04de36583450ef21d1c49a860b17fa20d2080c031001e00b43f8844d0f82149c1d6846b01ba0404020839b0799040618e8100824f0c7409388250f8203740378101826e300c5fe402d801e0c7401687951186003c018879111461e3408084010dfd040618e84af024e1e1c037839f0201049e29383ad0179040618e814910c604dc06a86c0805b003c573800f063a00c4093802d0e260a8c07f8100805b1fdc18e892711460eec3f48b310ff607bc0378547062200b442c41ef863a2cc43fd89270f8e1d5c5af8b3b03dd049e007831d00620cec15180ff116e0c4c1d5820d024d0cee007803111460cec257831d106d0cee18e892717a62cec41780a70e8a01a40e589350bf204ea167c039026d0a8e1f984af123612bc41b4127824e2fe20f7c1f3105e0b243a68179903a029a0a4c0f701a604da05ec2cf0f15003e007878f0e561e9c3e7810b02c61c340bc87790e8e01d649a8bfd03dd01ae0c28468801f01ac38e800f00ea0a8c3b58739136a0b7c2e987910f061e240858159017a1e34257844d08ce299c5fb8b770b720eac2b2849f0932154c28a850b12a220ec1068517056e034656e824a817b03fc05e80d501a62ab436040bd8062034407f8aad0d8201fc24d817280eb))) (q (q (ReplayFast.packedGroup 6 0x7f417a87ad0a862cac5e04123801e274c11e8327047207f429a85430766048a11cc7410471048e29a81fd093e126429b84c30a5618041af84b3034a162409185e68473003c11e86d90e761dd424f849904720bd429a8b1312de130c1708a470c261eb433f89950aa2179207ac345001e0e9c24b86f30fb61b443bf860b015206dc1a184d7178212bc3178b1301ea22ca24bc345001e15fc24b8a3713d215f224bc343092e1b722bfc5d1095a2fcc2f3457d801e0e9c0fe85350afa0e8453184f68afb14d40fe8343001e08f419384c30a57249c30580a90a56173c2a885e50a870dd4528452b8c0a20ec34e82ad06ba0cd44cd8562898714d4333449791ae22cc22d81fb03ea26fa1d3c6d911ae07ec0fa88b308b60d0c4df403180a20842007c3a700621e5c3f9800f0ed20b7457c871505e61e5c1a2874f0f0224d453d86ab040a01fc44a814d08562d6a1d3c00f00621ccc46d876882e706740c7412f8ad62a8a022c2030456097a018c0450f1e003c3b0803102e61de41a283a700de04bc2a285470fda26ac3f74173808a0e9c007876105ba1e3c0b986bb0e1905ce02280310e8e01bc53d893517fa1b8c102807f112a00dc1d2882d029e05ca1d3c00f008a1d8416e878f00620bcc1a583450e1a1d1c3bc8a7b126a2ff43718063040a0e9a0c7c6110afa0be20a6c14f031d0116022852b029a0d943b5849708020fd61fa8738892f0114295814d06ca1dac1b582dd0f061e24018823d02161ce41fa84a112da219c428899d08b6009c2d785b303f20e84278816d0c26206430383090cfe193c3218269044611ce2b8855887eb24d435e86ff14f62eb436041db829e125a0b5c51b118d05363c18789006208f4085886b0f3611cc257840117a2223407785a502d6053427f85cf053e1e1c28b81db12fe192c1fa81df044511ce3cd886b0f061e24085843108e612844b6886710a2009c0b6447385ba1e0c3c48a7d02da11444b68a2110ce0bcc27685b90ba6173c1a6866112fd10c616e839f83be0bd216cc79109ba1e1a11fc4990b4a0a7c11f40658702019426d405386b612bc0298a9a808b14ac1ad80450b421c4c1cf87e90e9a00c4295835b130a1dfc16c893514f61c84031820501aa0e9e03f8037074e10ae5778600868712cc5b3406585220192189c16d01e6086c4a140458a560d6c022803114f2254c06e839f14e6014c5e9874507e624d453d85f90d66018c102807f026622540b98199029e0e0400882ab1131014e1ad83b3095e10ac029880917a216940dc83ad053e0d0c189439f8a5629e406e895306b62be40228031047a042c231843108e611d42e985cf0ba212a441385a5053e150c1cf84c3047e1c043b6818f126a29ec1ca423f8b4a0ecc4bf823f0cb21f642b5838104660af211fc49f0b4a0ecc4bf86790fb208fa2a1c33f0e6d130e1ad83b312a629e44f4896d06a603cc0b686310436189c20dc1b9070202e426d439f8402219a029c35b095e0e7c5e885a502d213fc182404580a614ac01880450836120c3c6806f08022f4437f816b06ca1dac49a8a7b0d82081406a807f031e00dc44a814f074a25aa20dc7950f061e2416e8031047a042c231847f0f0e0bd40f98533073622c40fc82010dfe2884004860702da19243cd804706120dac504876b044610d42f5893514f60f4427f86c1016201fc2cd8853051905b6309860d0c0e18c4079808d010e0d4c59685cf12fd0116029852b00620d6c022848302da210c2d087130eae0b66037893514f61c84102807f112a063c0a780d5169600da0b6c031008a120c1de852b06b60b740298a7312a60ecc106886704020b641f98bd302da24d42fc42d988560e7c40481b910f505b603783f317a624d453d86b3040a01fc01b889507b20e941308833025a11aa022c52b00a600c40b68a7112a6037410688170da20d2c1a287130efe24d453d872100c6081406a804482db11fc231852b00a600c457c8a7912a603741068867040205b4382881f0ee20b6449a8a7b01aa1a5a0b6c95314f208f408589d302da1144471416d86b60ecc299816c8767108c21085a485b31c143b8893514f62dfc34b8063040a011619d812d008a300210ac38b072213da0b6c35b02da023404384b3034a0d4c58b8aa90702173c15e865912fd05b6079862d0c6218bc3038671043608741d9861110b6239a0b5c4af10d616940a684ff02d50536257886b0b4a05b427f8790825f0d6c4a9837d15b20834155891e80a714ac018823d02161ce43a6873b0e820d6c4a9820d025e118c23f80530e7e0a8c299865703e608040a68749042a150c3a58433112e0ae45b5421584c21444020841a829b29e406e835b09f60ee4469845c825f120c3a283bd095e2f440a6839e80a71ce43a68af90df214ac3a0873b103e1cdc094812d025e254c1068a7906b600c411e810b08c611fc10a873f054614cc32b81f304021aa43a480530e9610cc5b5885b07a1014e235857f0a86097c26182d900a62f92354c0dd09f62e5232bc5330f1518ce10282030e0514ae00787530d7200c457c86fb0e6a207c3a8893514f61c0c10280d500fe05d447f81c10a17029c27cc2c116e900c601887b489cb12bc5824431920e1e6a215c4af06b62c5c2d885af0b9e1744182880908ce169426c829f09fe10a64b285750cf21aa4218862a805b) (ReplayFast.packedGroup 6 0xd741ad87568f171b8457387aa8eeb1b6445187448eaf113417982f90b6a0b8417185030442277c22e44258366109219dc9350da20cf453d82710e42071419d458f8bca163c1be46c78b9e17441b346bb8bca179c2b78688841f2d040de820f103218f21b3c5af06cd1aa65058377132a29ac509416f926a05bc06a80d3003905be49a816e8d3b05d403f8720828b04bc0a2830687fb1eb4565867907f905ce1be837f05720ac40b9436986d2088a343c17f0c7119e60d08a3088bf13b422f416f82de05d40a5807f003907960f282228ce70e2c1c884f28ce3009c3d6465f856a292458c838306be18e2164c54705922c9c053465788fa22da323c0690275182627183ad089a0bec2dc865712ee2cdc17086310c8e088205ec5ad0c1202f232bc44d05f602f42dc890d096e2a5a317c4810d0204d409d80fb10a918262ed85008b430e341c885008aff11343c24523875a15ac2918a690b36165c280840d086e13a441d44c394ee1014490442b970226c42f243d38bb20dcc19143a7804e11821d2c3a508310da6339864886cf278446f433985220912191c3390646003c029878f0dbe1e0c3c483d30ed6174c1b2836706d207e4100862f0c0e18b431181b5022a0e9c08743d380a61e3c0078bb1067207cc36f842b0e3a0f4c25086ff14f61ce442989350b420a321e9c78f11de11844b68027078e0f4c466442b83fa0ce21f9c29d0a050f4e194857e8673014c3c788d709420be417a85b709861172191c0531762003c3c7842b0dbe1e0c191833905e6205c0b484cf03fa0f4a19cc0530f1e003c2158bb10646128436f899d0f2607cc3c182ef03fa1c741f9876b0ba626d42f3873910a6133c143811504ce008c0fc862f0c120ce21f9c78f09421bfc0f986bd07e61ce2191c00f0dbe1e3c0f9878311de116c230896d05de16bc01385e7096607f438e83c703561bfc32b876b0e72214c143826703f20ce440c863706450f1e23084db022a02cc4f983c7087a016430e86868caf0ca4013857f8f0605642bf462f85da13b451045a180fe1b022bfc1f90cbd15f632d834c8a5707e440943d3821e0f4c08a442b80a6003c36f842b0f1d130e16f8783069a196c24bc3a30f5910ae3c188d705ea219c2d885b705c20b8c0b4888d08ba12cc2678115021e009443b411395ba044a1f9c60b05a620721a1c04104bd0c8e227845102810c4e49a86cb105a058444a807f08050b1613a8286848b203c15e423f8742118211cc49f085e136a032c99d1021014e02987f1103e1dfc03284a10e261d34368860b105e24d453d8925067e1c840a780110c0205b61628b7081eb16dc17082e311c60306303861900b10196477805306961c4c3a688d703fa08040fc800f0de61fc40db881f0efe1ecc4b688ab0c0e1864368860b0152016408a4053801e014c37687cf0f4e207c3bc806505e60be447785b713c6117401387ad0182262c1bf8383022a02c44ca40c18d1a1b2c3e78159094e122c0b4899511021d1a032c81f0ef20d2c386874700ca03040fe872b03e61b2c30582cd10390306386881f0ef21b2c3d387cf05ea16c42db860b13c6117405483a30f5a1a344ca84a70916179a032c81f0ef225b446b845b118211842d7844f004e1d1c1a5870d0d961e9c3e7800f0dda182c05481f910321a4c4ca85e7138a12e2029c9d300a6003c57c80c100ca1b52060c1b7022a287417982f911660e0c1ad824507a50196007881f0dba0be449182390db1014e00789d3069603d402986d50e0e06dc08a88b30182019424f842b06b60b744a988670702216c53e81df05222372032c8b301ba06dc08a87070686235c22d84db09ae230423080230b5e02cc1e384a907e61c14418826f166e2fe2029c0f513a601941a2800f093e126402986dd0e3606dc08a804108560bec1ad895310ce0c8c1c0820d1519014e189835b12a629e41d98053036e04541c0885b10ce0a44063c02303be2372029ca7901ba254c106835b0766003c17d832300a60b7436c86d70dd624d453e886703e607e40b680c708a2288435884ed073616e437285cf00ce08fc13084a916ad0c4e24c849f062610ae0db89eb116604541e98a7d05ea07e424b835f137e117421584ed15ba177c2dc449785ea07e453e81b713d622cc08a885b085616bc59589be8857238c22e805909da18642dc841b8b9e065a1e9c5b705c20b8c471845d0746181c30c862d00b2021c1d3c9c115b90c4e00786d90dae08e649a8925067e29ec0a786b1167e0814215406581ea274c1a1857f04720d6c4a98a79083601940db896d00a60c4a032c343146e0192189c2dd146e29f41894239801e0d0c1d382390db50e9e07a89d3068608e4007896d0afe28dc36b88d7040207e4455845b08c2184c40c86e50b66113427783a10cea1bac33d83af16a6295c377428b84ea0a2a11cc1b7022a22cc46b845b0046048e0fc89be81eb0d2c00789d3047a0c9c07a86d50e0e06dc08a80c1009a0124091849f0f3e14d446d893905ea08e42d887ad0a8617942a8867a824706dc1a1896d024503d600789d301ea236c11cc6db0eb606dc08a804d009207f411c82f48247235c5b78bc081eb0bec007823d064e03d409181eb0de508e63d68bc1132a12cc0b441eb83d622ca091c00f047a0c9c1a289d302461b740f68773036e04541e9896f0092)) (q (ReplayFast.packedGroup 6 0x60e585869c8303060c0c08169060d05fe02883b30696032402888170eaa05ca0afc3a10ac2299209bc56b026e25ea064c15f04ee08541b383d3099601441b9838d14de0d14572817f05720ac420d877b01921ddc2e585da88371db43b9865e82ff01441c0815f071a0d143b6877307a60dcc5378277042a0d9c26585f90ef603243bb85db096e12d40bf80890ade06f42cd85970bca18ec206841a82ff05fc2d045db84622b342d240c984620c7407f88bd10c603220bfc17f0bb610242cd45a184620c742f2856511260eda0afc3d300a209dc1b382150c8a0c7429685a10c2a07c44458687105e057a343cae70e1d185618e88c30e9116861d984cb0ad6168432f415f91861b34053815f11fd17e61d9856b12f6166c2cb85a10b4a173c2e8840d016e05fc30a438d86ce01441e984cb06fa0ac41d98347107108561c6821506ce0f4c26580510bf21f34107c53b041d17e61be8b1905621c9438d83470ba6179a1c6c2150efe280c39842158b1217e410a43678b120e3213bc3d3099601441b382770dba174c339c6e709c326cc2f38345068f0dfc1be80b50d0d09de1b386dd068e014413b43678de614b42c4838d07a61b8437384cb00a2138433982b90562197c3778231104a173c2e886e10dce0d9a412c4cb0bca179c2b2858d16f21b9428986eb0b9712dc34445a9889a16a20b9c34b02e505262e581488f3715143cd45a98b5228d20a2c5c3028920862b48b7c84f30e2c13c4429884610a2204c41d081100b62e1802c825f170c097438587222932081c3850205147e0058bfa8293147c0a447dd8b8a2f423dac01510c91e6e23f88e08f170784474457f8b9215fa3bac5c9119d1d5e0f0879a8d17078443546738daa1b641e986e70dc2132c1c086730dde08c436385e5137a15942b785150c7200fc44046738996197e363897a842b0e3402884e10cbe083c3c586f6841f07f410a820e8cbf01441c687170e76083e15a838107660f4c26581fd158223b442d82f50b6216d417189bd03fe083a322c7130e9a1b4449a860b161623fa270c3d309961b9c36b82b50702248c47682f510b616c42f289bd0ade18e21c6c34b09c201442fc8645071a0df4155831d0a2e200c47d889a8c8b14b437945f98a5a14c439845438de614ec36b44e1869601441d9837d05e616c42f2858d09c1148e034825a89c319cc0b9438d8f661f6c0b9427786fa0dfc15c82b1033a1ed2028c3d306aa0d6c1c680510db61d4437d80a5839e1cd453d8935173a1c0a028c38d04ee01442a1852d06aa1b7437e83d3039e0d7c1ae85f906ea0c743b68773118622a43bd87770ad6166c0528523085a269c3b884a9090213822fcc3550dba0c743b6823d118622a43bd87570eed150e028838d04ee14b41e984cb0c8a0dd42a1831d1146249c461865f14f620bc34586e90bf11a2e2a1831d11861dd43a48999089a029450089a68cbf0c74461892711461be4387870b15622ecc240862e8c8b08f41af835d07a6150c18e88a3124e230c32282ab0cbe29ec34585f9839e07c4305806911fe01e406280d50bf2111435788c90d2d1a2e3a287490e761d5a32fc7010e1e1d5c38546458996150c18e892713ea0e0c31c85e181521a2a2a1c6d514f61ec441786d9111624d449286b1167e002c10280a702af0b3444c4051871a09dc1af835d06aa0f4c26586450dba1bf438d81cf0cbe0d5438d853b056a23b4560820d02ae014405987710b3615ac2f0877b062e221c06e8a170eed055e1aa82b5158208340fe876d0ee60d7c1ae8623135212242a183170232055a32fc53b0cbd19161c682770c8a20843ee86d68f1729ec3c548218a5a0dd41b98821104a02a41ba81fd11da2b04059820d0b3617842a1831701ba00ec07f80fb01ee047c08c8a17014e21fc092482586ea27d41af835d0c460dd44fa81fd1582083441288330a860c5c01d8119027d20ce10689f50e7626a418b80dd01fe1d1425a8a16904b0cfc38089a909120c5c07d80f702a920861938813861e203e1068ac08c8b09dc1e9838d0a5a0d7c1ae84cb0c8a132c32f87dd8dee1f6619f814b0e2e1e2e49a86a500162eb232fc2b513ea0e0c5a088ec8c8b0dcc37386d50dae0c9c19f8927061e051c19e82a5014e02a432f438d871a0d2c340834b06b61d543ad835f06ba063a1c6c2770fb20d2c3ee88a30d021f6418e88c306960bcc2d889b905c208f41ae835b132a1914110838d0a421e2c3f2827910990e3617985b5071a09e44268b030fc90e361c685050f151f761a582f30b6226e434087dc8fc314ec12547dd86960be41af835d03fa1c7c0c747d986961a041a5835f06ba1ed637386e1031d0f5e2cb859b081a10ea13bc35b06aa0f4c379877f0ece09dc39883d70e261d3419d81f116150f5e398835b0ece0d2c45187e907ae1a0615c81ad070518be037831d11160cfc340862f15e603340aa80a7092a24ca1ebc7db132a0d2c22687b308ba09e617c867105e509de37983550efe1f6c36883d309961ed4389833f039e052c0a3814f067a09dc05380a90cbe0f5c557427784ee09e45858721010225623dac7db0f66058a35dc5e7138a1aea2efc1a9154d0ff6087811106ee0ff225cc1a9069604541fec2f305f2008c1fe41378b4a04bc2d885d1060e119425c40a58ad616b42ef8503014a04da3abc5210ad6) (ReplayFast.packedGroup 6 0x24d40a3814b003a06b600583db1569067611e817f0b760f4c265802b13a617ec29a8b87148e24dc46b82f512720e843d6868d0d3e129c1f8856282df24d439a4163926a1aba08dc2790bd1012e01582a30676046c02585fb0e221d2c0e7834502de1df209bc5fb0e5d046e1a5804b902e012c01583550545012e15185fb068e0a8c015833b0766058c397811b00962b9c3fa404b854600ac388872f063a1ebc0bf83b3099616ec025806f10da037407f87e7089a285c363820f1401012e0bf851b09f600ac397831d054604dc1dc804b0cae1f9a08dc02b0e5e0ecc1a5837d06fe0bcc0d6819d15ce16c408d87f482c71ebc50f816306be1df21b3c01300161ac21a3c35b054600ac1a383558bf61d921a3c02b06aa0a8c58082a306760d1c1b385fb00560d7a1b3c02b0bf6056424087af0fae058c397831d0e96249c317434780560a8c1a385fb06bf1c443a581cf02dd0d1e1a5835d06be23d417c87bb0f321b0c0fe818f0bc21c8a19dc2a3005617ec37842a382fe16ec1e9427783fa222427b4245860a0c1c10f821d11b908d626c840b087908562578a86841f15c42f241e78e9224d40b086ae837b20bc083417f83c217641b98323005617ec3fd413780561f1208dc97b166e0912086c4e90a0103262e3842a817b078419140b3841a2522052c0350725014e06e847480a301540fc8b8880970eb40f080bd0c1100c60258030805700ac02980a50bbe0142052c0a515f5014e052802b0bb20dcc1af835d06aa046c3bf876d0ee6078402980c909720ff4265837506ee07b406e81150d8e02cc3bd810d028a1f32086c0a506aa1dfc1af835d01920ddc01587730eda282c0fe8a6b15222f02052c0a5021a014408685bb00560f4c052835b06be0d744e9813701920dd41bb810f022a03740bf87350df629ec49a870300fe1ae419e833f04e2051c0e280a702ea0b34017417f899616240a2817f126a249440189f50d8e02cc51e870e82ff1d043a486c70a4202ca0a2c231062d02ce2b589a70b3602cc34440c9805616ec4e980c8826f00ac086810b13a60d741af835b06e60c9c09b875b0e321aa4181413793a614b418880dd07fa043c1bc89f4821b078405283d30e26051409b8731056a0e0439882b5005604dc476810d02fe1d5c3b3417f80561cc415a8ac1041a0dcc0858327061d04de0f080a50056042c1e98713105e29ec19e8137028b1d3453d86d10c1624d419d82cd005e1c8209bc35b0ece1f6c3d986d106e61cc419381fd061e2d8c15282f5046a029c17082e3003e02a450640a58056177c01580a50b76274c0d48a9906be0d2c064c30305e616c44dc40a5869600ac0d4837f06be00ac0d48a990f661f6c1a583830572063a046c38b072214b427b405193a600ac2dd842507660f4c26586c70d7500ae0f0802b00a2023457285d3068a163a046c05107a6132c0bf802b07660294044808d056226cc54c856f037a1db42f285970c7626641c640a587a6014401580a50192132c0bf820f05ba1d5c0a281e712a608341d98215068a1db43bd8277057204dc0c380ef0bce16943bb85ad0aca16342898ac509e509de1e980510056029406484cb02fe0b743ab8145042a0d143bd81e712a608341d9838104ee10245a0859b0aca0edc28a851307560f3c3b8421587660df41bf82b904ee18e20a2c56b130604bc2d2846509521ddc23e8144819301441e984cb019205fc015875b0ea2174c27041e780a20f4c265817f041e00ac38d85d30e4a26cc2f387cd068d029601586dd0ba601441e984cb02fe19ca015c17f042a14b41b383d303ce073c0528051041e132c1d9802b05720ac416e875712a608341ca82a314f624d41ea8389026e061c07785e70b4a1acc2d685650ad6163427986af0736144c34b42a3841a1d5c1e5818701de179c2d287450b5a15942b5858d0e92144c15184f287971cec3ab82dd076604da1cac71714f624d45ce86a4805701441e984cb02fe02941b383b3070209dc01580890ade06f42f285970b3618ec32085cf0ba21034312867f094e27a2015c58900a20f4c265817f0192083c2fc80a504ee0ecc0f381cf06e610245a0859b0aca1d5c4a980dd041a00ac1e58a7b126a0f541ca85150d5d0f560e78b9c87971d241db85150a260eac39f82a3079500ae38b872d064229ec49a850d0a2a1a942a683d500550d9e0bf82150a5a02941e9805102fe083c4a9875705ba132c1b382b90562083437b87010e0e04dc0c380ef0bce169438585ad0aca15ac2c6870f09e6144c1cd870486cf02941e9805102fe083c37b8953041a1c0438384cb070209dc4cc841b099617e438782770e0e10245a0859b0aca14541db83ab076a1c141cd83ca83cf05fc10786d7014a0f4c0288215099614b416e875712a608341b382b90562079c0c380ef0bce169437585ad0aca15ac2c686ef09e6144c1cd86e483cf14b437086e7026f024c31586270c921a6c31881370432088c00281df03ce03cc24d8bbe86cf02941e9805102fe083c10a86d712a6083429686e10dce132c1c0899904ee17e43778367083702242b781bd0bca165c31d838d8ba2289a1b3c6e708122d042cd85650a1a14542a283ab079e1b92052c3d3019205fc37d80a50db5083e0bf8051041e0d9c501877e86cf05fc028820f042909de0bd89bd0b620c1a10ac6450de5))))) (q (q (q (ReplayFast.packedGroup 6 0x16244f884250562031c3aa875b1002045408785f10ec2037e1b880df030e2aa426c8593162224e401280c183f203021b8c99d0c42188c1e28617135222b419cc02300b1031e2f8804307721d5c08a868b10ce274c063430380860e042f787650f5e1f5c3ab81150d160a8c072885b06710b9e2f7874a85a7236c38b42738b3a17045bd8b1113e609ca151c2dd03c20a8c153c1fb10cd0a8e02189c714650a2e01f84790d9109ce46283a308760c14173868282db0cf415385ec829f053c39880430be21fc40b685ef0ff505b60db89f0829f01ec1b9810b06960d14389874d0efe05b43f4814f00862e0a129c93504a5053e3b38107905e29ec083814e82db24d436881db02da094e3058a7b059a2ad41fb416d926a1b444ac81610516100a092cb0f1621017e02f8205006d01ee08d816d0f6e1f7c021812500f61ff2092c11b02da04944fc41c5903e1df20dec29106f905b62f781250be21fbc02187a70f9e01ea09bc7c10a6e1caa092c1b700860dfa03dc37d05620dfc0d0830280db01b41f040438236010c3db86d30fbe0dcc085881f0f020cfc19e812506ee0d2c08a810f0e2a1d3c02080dd0f6229ec0a3893504ea09c45ad83f7014e01ec00f816d081a18043b481c508820c4418b893d0189049609282f909e217a2092c11b00861edc3ef82f311de205c2f48137024a09cc20786850cf227dc1bc826c824b046c02187df036e09ca021c11b03c20dcc085804308c611341c58125035206dc1bb81bd05f6094c17985b505be23bc4e985e913c604dc331868d06e2129c150829d0916285c06e8311062e0c9c11882a30ef22c043bd85210a050a8e1b9810b0be2053c4c54253824a06dc2f887f0837b04941bb81b705e60b742f88760824b010c0f0844d0716046c1b982d306ea0d2c1a28125022a043c4e9884d008203740748397004a0a8c12981ed0ee617bc3be85f1037a1de2129c46302160e3418b8253077608342f7814f0e221c3c4568b290e0a15941f083e30bda137c24242a383c2213401289d3068a0dd4226838b02361d6c2f78765100217c43b081bd87b6022415089ef01ea2c3c2cb412588c6042c389877f14f60a8c0de812485472b8c3b3428f903e1de212bc41f08420d72129c311062e095c193412586e6042c1888327062e08b41c6833f0bde1d3449285850bda21740c98124829f0cf41888327062e08b441787b102f20a8c2f681258be2131a021c5f10236010c1bc8377036e06cc0d087a70f9e0bcc2db82dd05be11744f1889105f204dc34285ef0fde13c4136404386e6042c021814f068a04943a28777126a29ec359810f01ba094c20d875e84a729ec49a86b3003e002c3d187cb0819053e02187cb102e09ca021c11b03c20dcc085814f05a60dd41a5834507aa0e2408a810f133a27ac06e85ef00861d440f6877d07fa10e444882a1053a0c4418b832704622ca43bd40438bde043c06e842b0216010c37d86f9071a0c4418b859f125e2494445858504a2094c2f68b69098a256c053815780fa0a32021c5ef03b6042c08780dd04f229ec0f0833d067e051c021828f05420a74107827502f22b040ab4179867e051c1c68311062e167c497825104a605e20abc9890d721c64053863302ad083e39a838d16521d22021c33f13d60e24448896f0086083a13cc7650e960e3413c859e8857042c3b387130e9a1dfc49a8a7b0e42267c20dc38d06220c5c2cf825315690f560a782d3068a0d2c1ba811b0be20d5c1ac83b90836219c08a899d03fa008c2f7842b087a07b43be83fd07aa10e4418443d86b20d5c107833e885710ac388420f841e10ae1ea8831087214b41fe420f8e96083c397441b821e1d341a2877f06961c4c53d89350e42007c3d986d1081b0b741ab833f067a051c13880a7015223740fc82f485a7053c40b89eb04e5053e08d85f103c20dcc08587cf0d96053c17d840d06960d1438687470ef2182c49280a90f620e24087882d1122037416982a1053a0e343f78b290fd9103617d85f10f9e09ce08d82f308560e0a0a7c5f10ec210341ab83590836038440b834b0e1a1d1c43386cb067a0cfc13a827104e6053c0a3814b105a029c1fb80a9003e253a1eacaa9009e0f520b6c33f028e0cf4138816d014d10ae16f829307122bd408a441b902e0ddc087440d8ef20d3c3b044098872136a1fec59b09b2159449f43db86ee22441b8843910c219a426d855f12fd0f564a584ba879f156c15385848797113c22d41db8982076a1e2c0930ca2189c34a86110c3604544ce83c5097609a4554800300b10f163138695133a04544e984bb09b22aa4418802508ba16bc2d98b2487731f3c1dbc1b713d508fe24f823e872b1ec45ad43938326125426342d3888624d41698a7b11322d64371439188420d7a1c6c145064e0c421c5c18900d50e260be8a0e857b1f2c15e435f883e2a7c3e5435d8b7e2a7a1aac49510810d1e2b285ec867717b442e8840857b1e8c41d42a38ab629da136c089054216642cb83c50875067613685a282ff1c5438685f50e2104de33882f8823705fc2dd83d300560cec0ce8137047a0a8c01581a906fe0e0c08a835d01620af408d86548677207c5804137854605fc2dd83d30056286c09b42a3869605fc2dd83d3005606741a28b00833b06740bf85bb07a600ac09b85fb0e961c4413cc33f041f) (q (ReplayFast.packedGroup 6 0x1961ea87f51006019424f815e80cb0f5440187f501ae041c0fc8201133a1f4c3d5806516222884536406583c2132c2ec832303e61d240fe872d059607e410084f109da019438781e10996176419183d510061fd43e987ab0d9a2974143860b04ce1dec2e989b3136a0bb44b48b92820f0f543fa899d115e0e8421e40d787ce1bbc3fc83d50fea019438780d70fa61eac366899d035e26bc3a481070e5a23fc2f98a8b06fa1d8c3d881e704a6219c2b987d0835f1fe42f983e70dde0f5440180650e1e035c3668791103e24e43bd874903e607f40f388ff08361cb2032c3d510062be43c880650715067e308843b1075019625081e107aa1fd442883a311621f0c46087e502be267446f896d0fa61eac03286ef08fe0dbc0cf81af08562adc268859b0bca1654149842686df07841ea87f50fa61eac26d84d7087212a42598ab70bca104433b876280cb12840f0845b0b6e237c4b681ab11ae019406f89990ad22bc42f2417988662bfc27284af094613641b7819f156e05e42cd4121969a0484478441b9096142a1a0c5e9064b009c17c40d787aa1fd43fb834101ad058e037831f04c9035e06b87f902c61c3c57c832482c7035c3fc874908361bbc0b185f306f9106e012832487cf00943c8838b8be61fe2192c5f30f21035e0f083d50fea26743a484cb0fa61eac2ec832308360f9c25787e5064a08e406b84db09421c3c21e81fd0e5a0e2c3b182dd08822bb43774441822a2c3c2ce859501622ada1c5c72d03c2132c1e9899d07aa1fd43e987ab063206443bd82df13660e2c3778115161e25f405888ca871703fc06980d5071510f63e987ab13422f5c45740d783c2132c2ec832307aa1fd420d832504720f9c25787e507a626743e987ab0872133455b88df08c225b422d85e50b6e035c3bd89b312ca184421dc0df1341035e3e987ab06520e8c208876316ba035c179441190ce16ac50440d78f56035c46b815907ad0c960f083e7099e116c2db843b05e6235c0d5896d09960f4c3d5832506520f5a192c43b036a042c0f083d50fea0f9c267846109a2066420d84cb07a626743e987ab0ef60c944d988cb12fa166c208882088771bbc0f083e7099e116c2db819909961764191874912e610ea1f3c41b03c2132c2ec83230fee0f543fa899d0e921f4c3d589e507ce06642158089036a10e411986ef12fa166c2a8867b020e10ee437872c88572adc2f1817911be1096269859a87cf0f543fa87f703c2279420d84cb0bb20c8c4ce87d30f56135c26c84a108721c3c1f38ab70bc6174c2e78a930ef619ec1b58763020e0644396441b83c20f543fa899d0e921f4c3d589b509661dec4f2838d0e1e058c37781a3142228942f381690b9e0bd406f867a871b12841c6440d956e05e42cb440388fe243a0d9c1650365058e06980d502c50f561ea85fd0f210f6e1a482f087af037c2be42898a7e06cc138816705110cde16f833687ab0dcc26581e107aa176419143d58bde1fe20f3c74900fe020c3d881e6878b174c41f43b981ca066c087438d833e135a1c5c8630d5d0df63bd881f0f210de62918a8a86e30c6433e4363836605c21a0c58910050cd61be8247049a05f414e8b40862711a423380e30aa503f607e8132860701bc2a2826080cb14b446b820103f204941d0896d00c90b3e0f0846f097a130400742a381a6035446d86a484f3078416f85d30b7103e607c847481e70c24182818501e509ce2b682170a0d09462e98a44817b02f43cb420f819a0cfa0f6c853156907ae257846c821b159c08641db84ea0b0c14441b38a7e09c41a041a9804a1bd20d0c44d142e119c076855282ff11a423380ef12f105e62f185a505262a4a0abc2290f69053e1cd8533115d04de01d82ce82370ddc0dd41078a6a07f45238a9081eb0d8c063c1870ead01ee0be879c8087108c3538576804b046c06387b70fbe0dcc0858025047a0c9c151876903d6010c08d80c70ffe00944e387b70fbe1fcc2fd87fd03fa14dc2968a4713e20ad417a87ad0d0a19e419a83d6804b046c063807b068a1e043a7834b0e2a1b4c399860b020e06dc08d807b018e0d2c3a783450f021ccc38a86d30c160b340548115103a1edc0f982f50b6e03d4012845c820f0b3438a8079126a1fcc0e9817102962ad435540df840215ea063c0c700f604dc063807b020e17c41a280de828b08b418b40df808627c403d811b0eda1dcc0f68779021e0e0421281150562037a09bc1b70be20d143bc410780f60d1406385ef0ef9031e08380c70be2262a063c107036e0664063892f14f61ec42f88747126a249430586e3105a01e41298175026e10fc44e4107818e01ec19f892f0086041c5ef888b124a17bc18189f10be20d2c38686f7070222cc15580dd06220c5c0a282510b0a17b419d8193014e21740ab8726820f031c1b9810b020e222c4cf8178820f010c063814f02160dcc08d810708c617c44f882fb06521d1c3a081e10702109445982b101ba0f1418b8187041a13642c8820e829f031c17d8373021617bc4cf8278818f046c0a7807b0086076c06381a9034206cc0db837b0e021c1c37d82dd04e605fa181c34b0e21076e0a7807b0086031c0d081b3036e0dec2f887610f4e1f3c5c182dd0546219c3a387e30e5607cc0ed831315de1fbc139cb0f0a5a09ca063c14f0652010c08d83810606) (ReplayFast.packedGroup 6 0x1d43c789db10921e9c3e78167024a2c3c122412590ce07cc16e89db0bfa1e9c3e787c1045614b453e812508220e5c3a380a907c2112c20b88a6848b2dec3f841678182059c503411d8fe2219c0f982dd0e561e3c4ed88490f4e1f3c181825f023a03043e08b0f16f5047637682dd0f4e1f3c587856b0a2e0b740f087a70f9e165c2ca80b909c629f4405824506da232a04ec0750f1e276c2f9884903c202742b5811d0ec209443bc83030f1e0c7c1c3833d088209c43a3430385961d1a08ec0750f1e21244ed85f3013a04743f1844d09c609e43a381af0ef104ae18f8315058d047618f88a881eb0784128409d8fe21e3c04e81b7088221bc3a3409d8a5a1e3c18f809d0ec2041c18187c1073603d43bc87470596096c095811d10dd04ae1cd831f04b601041e683ab070e0cfc095882708e222b43f140f583c226cc1e280470e8e03d4165825b00820f341e88465086e25521e9c387051f0cfc0a382c6813b0c7c1874075813a009437683d30e1a1d1c03a828e88d704a454e43d3804a1bb41a58879102e23d40f981fd0ec21f043958393863a04a4181409d83c20f4c3f985ef004a1bb43a3828f00ea1c341a58879102e07f43b0872b11160c74492833f115202741c985ec888f147c0f3c0fb014d0636053818d070d002e00581e6835f002c0d74121801604820d9c00b0365110e00589288513002c144436380160d8a0edc00b03b5026e005809a814b002c05242c980160b2209fc00b027d11060058b4c887b002c59a438b80160e2a081c00b02050b1e00582c68857002c3ae4427801614fa117c00b045d054e00581528837002c3844419801621c2161c00b05850fde00583f6880f002c30540a78016029a0b7c16f0ea1100e25989bd09ad01b62a3844700d9041608284748017002c36843cf89f60f3a032cb4f00c90c0e18180648193032403243e7968e01921eac8c300c901160228064877713ec47943b5897e01921d4cac900c90e2e406806486fb13ec3de43678a82019219cc79b00c90b6e23b806485172d4c032426f84de0192130c90300c908ee289806484632b4c032422f8e860192115ca5f00c908264a2806483f7137403241b7845e01920b3c50900c905961158064826f0ed4032412d8b020192094c23100c903062a28064813f13ec11d409d89f6161204ac50f00c900fe2888064807b13ec2c1403b89f6200a01cc4fb0775008e27d854a802713ec2a4400b8026002c1b786d2801717c4005401380261af200ac349102d004e2ff800b802a004c00586e30072008c09b84010d9211fc45886c28073002c00980150d5a008c09b803b012a04a404e8165002a004c00586c10dc60df401185c1001e219c0f98039034a06e416e899d026e00f435f86c50bde1b3c53e838b0d8611fc18186c910f6019201cc03d00720e0401f82ab04b61ad204ec013002a002c360802306fa1704371881710ce07cc4ce81370252003c01e86bf06b20dd42f786cf02ca14b41c586c308fe0c0c3648065109a13c441e40958076005400580130d5a1adc09b8023018204b40cc837d002a002c00986c1007a00e40db809507020aac083825a812b008c0db8137018204b40cc837d0b82005400580130dc61b04007809f013a025401e8039069e17bc48486cf067e0cf43d8816704ea14b420381fb03e62264130899d05560e2c1fe86c3085a0f6420c41fb90ce0df20dbc023018206641be85c1002a002c00986c1001e027c04e80950d6a00fc1a789090bde0b6c00a800b067a1ec410482751132101a01fc37d007e00f448e89f10d9a2aac36740c18d6e027c04e809502ea020c060890908d6249420340c1802a004c005881f0d8100ee1be81070d6e0df4011803b11b61ad2058c2470162092201dc03d0072213a011c37d05ba0ea400a8367026e002c00986e3036e121c1de837d022a219c011810f01c21afc01d84a915ba236c060403b80760a2a0dbc01506ce0ce400580130dc606dc35e81a3036a0df42e08137007a00e443381f3090e0f9c34581fb0d6a100c1ea825e88070df435f86c50a8a019453e824487cf0df400a836701c20df443386bf0d8a17cc369836b01be18421eac2cb0d6d07ee1be86bf0d8a07ec4ab433986fa170409b83070612121c00a800b00261b8c1b381b503460a741de86c50c42185c1be811110ce07f419c43a9826e118c24242a3876219bc1114113836a044a09bc1370f721b2209bc8c1002a04dc1b3800b00261b8c3dc86c906fa1cf407488b484b303940d1810e826f005400580130dc60df42e08039007604dc099813901b226740b2831f04b2003a0b2c37d002a0a8a09bc0150026002c371803f007200ec0cc813709ae136c254842d08e21b24489839707be0e6c361413782ca04dc1be80150026002c37185c105f6128424c86ad039a003c190825986fa0054009800b012a00fc01c886703e61a642f786cf07161b0c42c825911320ea422583de87171afc362839b16f6288406f89ae82cb0df400a80130016036440b8165039a1b0419f887c86fb24bc35c436f804a012a032c36f0f2201942ff87ec86df0dbc08580650fda012c2f887f886df01943f686ef004a17fc3c8432391ae11841e5896d040214aa129c4ed08ae16e20f3c06f01fe100c4788b4c835f1a3c4458b4c820f07cc433406580ca1fda06bc0691515))) (q (ReplayFast.packedGroup 6 0x118c2e080e9071e06cc2348113061211540ed82a70421076e25780e90b82021c0d9830902e20dac1b68113012619242188222836716dc17e846882e3113404384af0b82285c3ee82fd060205c428d823682d30c7c0b441718b5a13f45334169839a0f4a043c215095e118c2e0838f100e22342d2816901de03b42d785d10b9e15941828467041a0a7c1d584ff012a10a428b84d5010e0f6c049817f08fa185c324840f07a200c402a80030445021e25785c1111a1744231838f0b4a173c40380ef02d20c1414f85af08ce13fc21484d5041a15941d580950a2e03b40438add07a2103c1eb839d0862206205bc0b709a9021e04384af08c60e3c44685a502c216bc2e885cf08ce10a41d884d50cda18a40cb86a3082616742ba40d1895e03440b0c4af04650276087809d0221033e208861680fb0e84241400d924a005c006833f1116054c0a880cf014e2d6c20d831100fa0c6458e828c824b24d409283fb080a0584355807f03b50496092828903660e5449a808302e2052c355803305190a26092828916c90f2601287968723003c1c84043875a138c1cd857f121a1dd4280851d0bd60f240c3829f108a162c021426b81aa034c355422787ca10541f1414186ca174c172826b1032290c113863709220d240a0449b868a205a24ac49506c5108e01289cc813b02bc211408b811602720bcc08b02f10cd60458334833f022c0cf4487811626ba08dc08b0235121604589908907022c4084173811605ca018c08b0061120604586c6831f022c0c7447d81162a4a1c2c08b070911ee04586648377022c0dd40ad811602b223cc08b0b5111de0458b0e88e3022c465435181160d42232c08b12fd112e0458a948423022c10840e78116039a224c08b105511160458a2e886f022c5114423811626ea210c08b1329107e0458a08883b022c41d4417811626a2010c08b004110460458604881b022c30741978116065a1f7c08b0cfd0fb6045862a87d3022c31343e18116188a049c08b01250f6e045862087af022c33d43cd811618421e2c08b11b90d9e045889085ff022c43d42bd811620c2157c36f12d5095e2da82ff0a09091616b83de83631b64066c0250e71024604586930d2218a40cb808f875e0432045c24501160abc3dd408b878a1e24012804b078a1e243ed80cd0e4a0fbc0458091011e0fa41f68257057a1f7c09b8423083a0d9c0d887d6878b0dcc2108423083a078406687db0e4a17f44f382490fae28dc250853b0e0e178c2cd85d305561dcc3a08a7b126a101c335881d00662dca0fbc1f7081906862e681a082ff17340bf426d852609b208dc17d023506062e38180876f17243c242738a4a09ca0f5c5c503d50a062a3828083ab0c7c0ea40f988fe03e21dac5c70789002e18d800a801f17f4007437d8b860df21d9c4cb09050e46265860086d3132c2254363899613220ebc4cb098d01260eb804883930724024435f88fa01221aec47b00910c8e24080488607112402442d7888a01220e7c1cf0091074e0e98048858717ec02442518be20122124c5ff0091003e2f785fb001d06c615a8b50819b092402481e1055e1eec0d882c30dce0edc3c48245090a0a2c3ad8741059609440668772858711fc1c841b1855e1eec0f087db049201241618789076e1b9c0378245001e0b5c3a080c1084227ac0d88707156a216409b835e85af108c20e82ab16a217bc3eb42c38fb60abc3dd824508461074161877306061b9c06682ab05ae2d443eb40cd8492012412289eb033206ac38387411116110c55a826100f219ac0ba80cd06c50c0e06085fd0fae14b44fa82ab02ce1d040db844110dd0b0e161875b03c209461b9842304a2279a161c245055e1eec3ed8421083e0a2c1814249848a0abc3dd80c10842107c0f082c30bfe1e2412489b90eb616bc09484670f9600fe09b803e85871f6c210841f05860c0e1ae87ca85870abc3dd87df048a0ed2157c7db083e1074299839b079109163ed84e303c2146c122428185ae059a124c35b0765091620f84230a0103261b280c8817b25e4480400f817a00940f0800f00961bd2120c2cd0582029a115c31d01ee0c420eac1d50c8d06fe261833c834f0c641ea4167863e23e2092c2c308360a040a3836281f304dc07c411d85620d5c1c040b1888204e204fc36b0ade23f4345409d822a04440d388dc80eb2e04023822301c22772026c2df07b5012604e89a500ea02743c7877900921bb40fe88670ec206bc3a34049813a236c3f880750f1e212404e89db0ec207843d3809f041a0c5c06e810f02220134120804911ae0bd417c87ad02ba16c431e89bd037d027e04f81fd0a76078412382f50162092415785b105c20b8c024894d0712061c2f3409f83fa0444026810f0a7607843e788d7048e0bd417c815d055e16c44de89ba813b01d43c789db10921cac04e87610f1e0c6418780b307a90276395809d0dda078403a878f13b6212416e881710ce027c0208111022a039407480e1023a04941b2836b03c2205c08e88670f9e08ac2f189d70d2a189c0d381668457219c40b87a70f9e15a40b3815d0645059e3d383d6824b25ec2f285e7060a15bc4eb81df06d104763d387cf0b5e2764363409f8e56027417d8075109204741068b810ef2049404f833c824b027437682dd0fe20784106830901d21f8c07080dd060a) (q (ReplayFast.packedGroup 6 0x1d2066c597019a165208cc2531621017e1748a5a8003017c00083190e2e1d342fe874b0a76199c02f800106321c5c3a685fd0e9614ec124899d0e76291c24387ad08ed040e2fe874a8133113419180991046076a000c00100be17cc3a7874d12760c443a280dd0391000600086f900be092420084a10e8a23bc1a48737061e24c40df400180021cdc02f8103070e0a3c38b82ab001e204c3a54103867a109c152830e8003017c2f9874f06521d3408c86d9023e0c3406e810f033200041c382490206273a08fc20d0e9a0b7c02f82f50be61d3c00782490e9607f438b822d0252109c29081c5070e1d1449882c68233017c2f9874f00660a0c38b82ab001e09243a58119101e0c3208cc74d01ba03fc4e740cd817211c202fc05f0e721d3417d873b03fa14d450f8139142a081c56080cd04ee1f541788b19064a05f405787ad053a10841b340cd80be1ce43a68139142a2b041068a1f0e6e033436c8bdf105e012c3a7830f062e0cf43d880dd01fe046408f8745142e12a42f6816d0ab6029c5cd895e8273033439c812180960b9c3a7406d841a251c094405f80be06c2031c5010a0a0a7c110405f8e2e11ac085873900be1c5c09a84e30e9a146c18e81e1061e0c4410680dd142e12a41a3850280bf012c3a74049818203a200bc19506c5002e00b800b0092003c2f987fb041a25243ff4049801628fc398400b80161bcc01ec0250f29005e398800b0de600940d3879480171d34398831d002e002c01e872100c608140558169026a005c390820500160c7403180ab013606ca01ec7311516002c07b814501361c4c02484010269002e00b800b0f2a04d418e805f01ee2a2c0348b150e26100401e4017863a035c00b405f863a1c840318205015604e40368713161601fc090813b00be0f6459941398e42018c18e8a8b10ea083409487c7026a0eb423183bb063a002c3ca8a8b1666145c031803d076604e406e8a5280db2a2c09a820507260c74031840100d9005e00b822910ea2a2a0edc0a710aa0124122813907562cf201ec03d00922a2a01eca8b03c204d40ed832303ce07ac28d803d075a07bc10685050b6a16cc27483b705e60d2c50041ef807a0c74166825b03e604020f5c31d012e055c166812907162c1c45c825b11361a5c0f9897483cf0c740f38129160e21d20f3c3230f8e0c7404b8157026a01b439081e7160d076e18e83d5063a01b418e813b03b603dc166813501b201e40f580c505ae00f2036c2cd00d907ae5af877503e62c22036cb3300ee031416b81ea806b01b401a82c883b701a40248138826b228c18e831101f6205411586b315161d1437480770257081414640b1867a0cfc1aa80b082430c74223403d845600f2055c2c1015502c61e785ec807b003c01e80d7063a004c132873f048203ec450403d807a1a5c102873e807b080c39f403381ae0c740ed8893001604ac09080b101ba03dc1248815007a00cc35988290be61aaa01ec1210016092405880dd03b611ac09581f3007a0a042fb81ee807b04840ea831d0276073409a812b016203dc40a80a5049211ac01c81db062a0b1c131801307be0da41fc83fb07ee055410285f3007a0aa419f827c83df07bc08087be83df2d7c41487c883d70c0c00941db863a04ac127822d03b502c618e88f10161002e005812b03d62c2c101874c83d7002c0f587c700de07bc07d82c70505002e005871283df0c7447884410261002e0f587c700161fa4200824883d72d7423588a101ba1fa41dd8ad483cf08343ba41c5895e00b2095c12b045a071418e80fb058e076e2208386839320a412441c5824204ac1168441063a035c09c413588820c740ea81e7026904ae18e812b06f106ce20087128243048416a8a8a8243048418e838682ff05fc4a487e682ff12bc01684010e2105e645887c482d301240e480a682cb0094378836f13ee2be4388874b038a29ec2038935124a072c00e87b11432035404040e982ca00fa06dc0db0daa03a43ab836d06d605a20b8c22507dd05a616e80e90b82113422e890d10ce0444087802715ae0f0405782bc82c3003c38840db80620924085804b0dfd034622a80ed08d1021e05b81bb09ad00c6043835b0062036c068871d0bfa1cba068c5d90722021c1ad836502e2076c2e080db02c20dac06884af02d202dc2268459077e05fa0b4c5fd02d2128438841618dbe17f437840db810e0d6c25785c102f20db41b5817103b6036c05b843902c21674209859b0bba06cc2268a17093229f40f1c5b901da0e120bcc4af02e2219c2e08463071e14cc10081f903410346574876a816f02dc26b40318a6a17040ed8171010e0dac1b6835b095e00c406880db895e118c1c7817912f205fc48080db0ad22adc4b2840b09aa128c0dd4179895e118c1c7817903762aa2018c031095e17040ed8171010e078c068c0d10602285a0f1c4af0366118c1c7836b06da0d6c20f83db0ca607ac0f7846908ce03b418082bf13fe092c30383c303c6135426c85b90376128c23e41ef879a11545b741eb86da0dac1ed86530c2e0d6c4bc81eb06020afc0f74031810e0dac1b6835b042a0f6c3298031057e091a018c08706d60db425785c1042a118c1c78171060211a42368455006225e210ac4af02c22fba018c08706d60db41ad8031049a05841ed8653057d076e043836d095e) (ReplayFast.packedGroup 6 0x248c0d686df011217cc37a40898002215c0d681b30de2150c36b8a47033a150c36b86e10a6e0cfc09e8493082e0ca44d081b7037e022405480ad080e1b520dfc61900ae0f845cf88ec836f12cc4f2838d07ae10343d6865d161906ce0d685fd0dbd06c625785d3134d06b640f86dd03621bc40ce8001126a2be436a882f14f61ac40d6852d06e61b5c1938923056a29420d8c04b0bde1bd2093c3ff024e0d4415883cc833b094412486f50323012c36f418d81da032a0c5c607020905fe1b0821b0d1505ae2ce82950b2905762de816a805b14942b58433087210bc09c815d005a16942f182170b5a16bc2e7847d0a02065c0358a7e82bb14942b58433087210bc25784b3089213a44b88ab904e5054e4e58031049104ee257873c80d712c4035412b89d6084c58140bf817e1c4a06dc4e307360e8423c40bf817e17cc38a40bf817e1bec06d870b06ca0b942e0898301ea1594182820d04761c1438080c8817f00cc36a831900020b2c2f982490e2a174c0d380bf129215ac55889a7041a299c1d584a904ba2ce43858b4504061ab2089c00105962ad205fc5fd00260ef428b82df0492002c2e185d3136e0c641b9823d09c609e400082cb017e1c44095857102761f9c2578453070e06640e181d108161364447848501ba044a09dc2cb06320e1c33e893b084e00741168b548257138c28b85c300da140453385e307561f9c254846f117a19f41ee892b003902fe2e189b50ba615ac4d98ab10272299c06683af0c52121a005c00f017e118c2f987fd03c200ec3c082df0f6e092417d823d001614842718a7d05ea07e44ce80c9047e11e42dc84450baa192c1eb863f00c502fe2f980330dea1fac01d878105be0bcc17a81e10f6e138c53e81f9089a16e422283310c26038c065403b800217f418c833f061e08342f981a7047a002c01d8249017e08b40c8837105960e1c0c68199158e05fc09d40bf86320cfc187822d03220dc4215893105aa24ec1c38155037e02fc0958152827708f4054831900660c3c10681a706fa17f437a89cb0f6e1c5400686ab02aa007c599848900262ca408a8805077a159c0678058827312b4544412f968610d424584d8820b06940dc83e08207126422c40e988b21144227848281cb0a841f9403f95c2015200bc00b0ecd000601f87390206000439a82dd002e1cfc3a6873b019311dc5bd4023933a120a00bc74d002e1d140008735004600c40c54023807e008c39c40538956068200bc01708fe1b641ae803f0e72000439a873b00a61be4011809f8356128416e88d701ca236c53e81f910a226744b683c709b610dc40c84ef0872027c1e64053802e000439a874d08fe1b641ae815d007e1ce439d81590be617f43a7874b133a039416e88db00a603242968477047e0dac1a680cd0cba15a420640c986ca014a052c23f0905014e16e85c1060e29f417a823f133a03840fc80df0906196c2e7834d0bce01d42f24017807e1ce400b80238be61d3a00bc03f0e72040c09c80170e6e014c00b87370ba6008c00080c90e69005e01185d90316162409780a5026e1ea40fd801708dd02960c580a5026e000408240a581d204dc01f8739067203e4037831f0d32029411383e516920da2097c0010e6a1d3409d8521025d04ee3a6818b047a118c1de803f00021cd439d836d06d614842b5813b1561008e3a6818b08c60ef401f80010e6a1cec28b8023047a03042b584e3101604bc558836d02770ebc06686290abe15842438ab90ba2269a097c56b0b8225ec2d8812f060e258c2d2405380022cbc39a402380021cd438b8023123a000439a813700a61d5a011c5d90b12000439a83650e6e008c0c58137067e04ec237418b807e092439c4167836e059a0aec001102e1cd2072c1a306da03920a0c19303ad0486290883c80cb1554530403f824200ac3a7825100021cd416e815d02420dcc0d8874d0b821cec2968a7d007e20240d2835903021d1411c868b0eae126423f80dd01d607ec23a821d07560434241403f82820484015874f0e9a000439a85c115f214b40ca82dd14fa05741de873b007e062c1f083ed0c6a19d4032821d0c0e063c228849908ca050c08680cb01da0eba032c4e30f16141459483af0ace03b40b9403f82820484015874f0e9a000439a852d032a0b7453e815d077a0dcc0d880250e7600fc3c5868b06ae0f6c1e6861700ae2e6438b8065087605ca032c0010e6a2884076839706721d1201fc12100561d3c3a680010e6a14b40ca815d06e606c4106803f1442236c433871703e613c403780650182097c2b28a3a832b0ae40dc843907f900fe01f8499093e000439a82dd0e9a29f4090852d02ba1cec0ca819f0aca04741588424807f0834000873505ba29f40ae81210e7625b40b682110e2e030401f88c10e89065600087350e76083410880650e2d063e4b68607074e219a0c5c80b043e0d5c5c5418186a605f61ac830682e70b743c5868b030a0f841e6864d0c0e037c0ce416d837210220aec73f0e9a2dec09085610abe0e6c00087350e9a00ac3a7873b05ba29f45108251029e07e4309848308ca2902090c0250241039607281810966062a0a2c34b02e61a045918359031d0506000849b0e6904ee0c98494827300041698734823f0574087407597020a7c02380e105ca29f42e08a5511b6219c0ef81410ae2)))) (q (q (ReplayFast.packedGroup 6 0x144382806f018200e4385844d0452159404786ad02a208dc02c408f80de058c12f82ab05ea27b422e40698d161e2c1ab80ed033e0fac0b94059913e097a02bc2b1154a0472028c02d00260dbc38a82410e2200e4456870a8073004c1b78715004a1bdc36a83730e261c0401c870507362884128839b0a5a00940ca8433029e01441e84039818201bc23f8137059e089c4ad40358dfe0b7401a803905e9010e1cb833880731bdc01681f302f2085422081d7040500d637f807b005a0b7438986d505ea0bcc194870114fa03241a6865b0c36037c07088f7021e02bc02c402d8dfa004c38081e105be00b437f8a6f004a1b5450f8a7d03b22e1437b81f303f2002432480350df60d3c18281bd044500d6094831d1516035c04f825a805b1bf44d286f7017e01ea013c5d50f49004e016805714de00b437f802500961c540078013067a0cfc0eb83cf014e064c2f64013804e00b437f80250daa0ca404f8069015200d437d8713001e1c4416e8a7d0e02004c43384e30e26146c01686ff10160b7453e80570b7a1c040fc8039074213c406d85b908b6123402180b10eae033c07780eb0c0e120c336808e819f1c4c2de8701079a292c17f8629011d02c61ba835902422312021c80b0a061a2c2b38359083900e6271851b162211742b084788027138c28d880b077a040428e839b002607cc2af8a2104be08340b940358e26146c01686ff004a012c38a86d5004e16f4451831d026a08140f8822b151600e402186ad012e02c401a8704804f003c01386fb005a1bfc01286d500ae29bc388802b0e2a028c12880ff0225009e37b891d0e26052401686ff0a52015c380835b06ea0d5c1ac83770e2a17bc3888251004e05041fe4027805a1bfc1ad871500ae09442f7871106ee009436a8499010a135c45f870b09521c1423f8026810b12ac4fe4057902e00b437f8701170a04ac1a0806b0c0e015c1ff816080d70b8440d4057805a1bfc01286d50df61c043898b8502560d0404283bd00ae1bdc09a844d0b7a18b403581a501e2285c26788ee80d70e0c1bf829300d60f8202bc0250a522b440d788190c06181c342861700ae033c0c5810507c20dfc0c4823483170ab450240cf856a1f543f082170209021601686ff02560d045c286fb0e021c14007871107fe10cc04281af0faa27ec0c540858e0a10cc3898527005a1bfc01286d50b7a1c0437b813512ba02145598901021a0e640678054835f07d417082f0825700b437f836f04a21c5204ccaf30132029a013c7130292159429485bd004e0d6c2f68714805b00b403dc5fd0e2100b627187130a3616f438085f304921c542b5813900f61bf405f85d30dee0bb4016812b03fe2064243876e80f71c4c12485f30e2a15ac3808243029201ec37d81af0da9090e2f987150e26146c1248949041a16241b987010dee00ec37d803101120ef41cd81010866004c0f983d102f20d0a03dc51b0b7a15ac4a4802d0272085c5a8876f056e090c2af8561089601ec20e4187830e12ea126c0e3021d092e2c4842282fb03bc0be401b803a1cba00cc01b0031091e1728353145109163a980250db502ae1d180da8033006400880250d6100060558000824b0494000400d801a0002120c3a9000108de1208000808b0114000422984c200020d7c1af0001055e0ab8000844313e400041838306000210fc2c5000105360a68000827f04fc000402f805e000210dc9350001085643780008427106c00041f183e20002108c9250001082e47f8000840f2254000420591160002101c287000101e603c800080ef01dc00041ef858200020f6c275000101fe03f800082f30b2c0004083810600020b2c28d0001058e102800082a7080c000409f859a000203ac2d10001009e1058ba301ba258412b401d803a027c378401d8ff605943c980330eca009c00e87110492054c3f38851072e0ce40bc402782ca01d43c98163049200ec3b2801d0e221284433885108b6009c0bc81f302ca214c04f86f10f260c7c1de806f04b608340fc8a8082c71fec0b28793013e1bc4124801d0e22145c29387c50942235c0f9885302c5027e2118075003a1c443d7836f0f2600ec3b2809f0491079e1d1848280eb007438889410ef901060208114803b071c03a801d0ef901d60f386f10ff607bc3fe87af03da01d43b241ed86e6079c378885303da0e1c0cc8427021e037447841ed83da1df40e381e70de21fec18c87650f5e07bc3fe807581ea01d41da41ef8be6071a0f6c1c7003b29ec1b9801d000107ae2038000803b24d40f6801c83cf05943c981db95da00020e3c1650f25028618f80a1038e10f20ebc2710001072612d825d00de004a0e2c29f05421a2a063c189018d070e1428000836f04d42d341b38ea604d438e41ad8b9e28e20a0c56712c904f618584d882270cfc19e83cf015b21740a085ec8113138c2b585c71562202c09c83af0cea18a432c84870b2a165c21c82ba80e31bcc014c1ad0dbe02240d381ad0dbe022400581b30de2067401481ad0dbe022401d86dd063206c4375893b0cfa1ac401d86dd0226013436a4029835a1b7c044803b0dba0c640ce81b30de207cc056813d03621bac49d867d0d6200041658113070e00bc14686d5033200a4250834900e104f600580ad833a14b409481f306320004165825d04b603040208ba08113) (q (ReplayFast.packedGroup 6 0x2a436040d582b20362009c1d30025034e0e0801280f301e4009407f80fe004a068c0d50025031e0e88012816f072c00940ad839a004a054c0d30025020e04180128147051c009409f8296004a04dc5d90b0d002e096800a812f17bc00540938be6002a040c5b308f101ae29c88d880cb113c081405d86360c5202cc29703c9012e14d8556800b0014008c025033a000c3794005821600141a2834b002600440258a7b0396086c02c81828097042c3bf800300960152008c10b000a0d14008877f00b3000c128405584a2002a008c34b001b07ac0094007840a029a002c04b0015000e02e801101ae000c57c837313a6003402a800500d6001a02ac4d7034a25b405b80550d160d5c06f83cc80ab069402a81df031e04141ab81bc80ab00941bb845b0d161d5c10c81df031e18b2006c003002201744e98af901ae078401283730932127c2f781c700d6001416e81f903fa0804296805500b2205c27884ed08ae218401a800d01a20204345875701d60fb4049841d0cea192403283af0a02088a040c37506b2165c032841c80d70d145c280df024d01760088af906e6076443380048023000c00880d713a60dcc2f781c70a5a27944d08057933a0bd4457849707ad004657c80130006009406b807106e6015c2f78011038e0d1406d8b850682049c40c81fd0e3d015e0128071026a285c06e8025114201c2008c1fd0fb21c6a001c37301ae000c003c5ef038d000e40f8003000e235440f80d7000600940388af90026001c008842f09a210b429681e112da05b44e98589095229f402e805705620e04150829d0bda2ca4560812d00d611ac38d406b804a01c410d81eb0f6229ec03c846b135a02a41d286a480bb1624012800300e212a42588189026a0dfc4f880a90e521f3407f847f01460b6a02bc1e1033e0fc402b401192da05b44e984a909b60694008834716a1015e1f0841d0c0e113c24787a080230ac41bd83cd06822e9a003caf90026078406b802500e2274c2548499093e133c266852d000e004438d8135089a12c41fe82b105722b3c0cf855f05c601942ca4011856a0ff2003c589027e0cf410d85ed14f603541fe83cf056a11ac352400381ae207c57c83730006003c0e3800513a6035c2ec82dd018e2be4296805914fa001c008886109e2219a008c2dd079a0f841f488190c6a063c34a8451093212ec0a1818c800f071402b400580261d44122816f14f61c0c10280d500fe110c04d884b00ee017438c83210a6e04c445280ad0eb1000e170839f06e62be4009806b0bde071c17081dd103e000c3a8824514f608140fc84e70e06026c22181e901aa01fc0a68081012e099c0088209013e2d8438c4003903e12a4345837506ae17b42b280050006001c29681f916a2268421c817281b707e40ec4077812e08dc03b816302c9035e1b7800a806f058c01b40cf83da157205fca7b002502f60ba80128163211c3bf40af8f62004a034c36f16f61e1a006c3a30736003403440ad88fe0422054c71f00361c8c02a8730813f08dc0b181c28117058c110402b8ea600ac3b2401f86721d7a005c7ff003e1bd40058025109101ee1dc803501162b8415e400b803e1bd412587fd0a5a002c00f86f504961ff403d87b70133096416e82f514fa032423b81f9006a023c1e282bd0221023e0da8ae10229007e00f873300f7236c005401f803e27dc00f800b0f6e023c24d807b0f02051400981cf04d62e42047c01f109101ee005849b04361e02016c47f0059007e00f839080d307e416e81e101be184c30383cd0cea190c1ac818110121a2c23283af021a088a02cc2dd14fa14b451088af03f2184c588855f0ac2119407440558a5a0e6c0a788d9144207e406f86070c3201540dc812f090e218200fc01f0067076c009401f80160b7411e800f003629f429687b7094210044288b1b10ce116c3f5839703f2036c19c400d89e200d2005c00d0e661da400f831900160f5200fc01f07921bd200fc00d0e661da4019879717b20034399801f0ed200cc3cb8af900b2004a005c00d0e66002c3b4401f801a1ccc3b4801f0dea00cc3cb8bd90ed20814006873300761e5c0f080250dea0c7409a8169115a1f24028c32300de026200fc2490791003602881a900a20034009801f068a1e0402cc21b03d609ac105401f801a014400f810b0f6e07f429882b511120e0c19a82f1170a14dc56881a503fe0b8430381be80a300340098797024a26943c0400d8ffe003400fc00f0ff900363b48a1b06960d243cb8781001a086c355801f0a761edc0fe82f50b6a1eb427a8487133a092201ac1c50b2e0a44149868a805b0304037804901f21062009c0510dfe01ec0168713006a1bec00980510dfe069c37b853b06521c043cf8a4705ea0be4029c7ad0af9014601680350df6004c3898701004a1b541b787150bde1c44235879f0dee14b415a8ac1040a086c106833f062e037407f80fb01ee1c2c05381550d5a0cec50b80a90912007c2b28251082e14f425881be806b236c01a403980a6120a01ac03506de1c542f78713006a00b4194801306de1c5412082dd14fa170438087110a5a00e4385817d00a209440ca8059041a1a2c03483570179016601a802d05ba29f4009836f0e2a0904388803904a20cfc0568713006a009437b802d0daa004c1b7871504821c4429682dd14fa) (ReplayFast.packedGroup 6 0xc1b787950bfa006c00386f3002e1ecc16e813b0fd200740088a7d15be07e411f801f0ad2001200fc0030b8e04e40fc82dd094229f44c3823f12da237c21b85b3000a037c2f285590c9e0dac134401d802e001c379800306de1e5409d87e90092030400e877f003e058c05f8720803f05e4010401d802e001c379800302761fa409b836504610026001801d00360dbc3ca80170f6605e400485190071002600b886703e6020c004801f0efd0086041801f843e02bc4ac401d80060dbc2fe8794800f001c3984009965e000a003c00700060dbc3ca8009116205e400e40078e621f1c003800306de1e540bc80090182036c1c340078f8e000c1b7879502f200240038843080200760568386800f000c1b787950012007c0bc801d0b1210043f4800703e602cc0e4400780060dbc3ca801f009a1dfc01080a103aa001a010c179005e083c06a401f80661e5200ec5fd0035006600f871880230ed4033804680170b7c02940038126000a004c31f0e610016250896d0045000e0028003012e0072001c0030012001411e803d002d000e00480550006002400587b30289002e00480550006002400880090c8a2bea004c9cd00aa001400487950f0608f401b800b001b12842008a8510a2235c4b68353074607e443b400b847a1e0c3ca8037047e26740f0810b0a5a002c2718043001a1dac16f827f05ea03240fc808108b6009c2dc8465032e120c198864b0cda032c03180e3075d003610d80af04220032005c23d0f061e5401b8753047e26740f0810b0a5a002c3b582df05ea29f423b80c903f2023c3c3828b0f1a11344608313004e1334258816b0041002e10d80af00160036006833f004a006201bc52d0131002602a8005047a1b7c00487530366113420088ad0f0e01bc01a83f5006e1daa021c3a3040221ca01bc04b0f2a08f4070852d09c60b7c2dc85d7004e1e0c01b804280970c7405480d710c5010e53e8b8505e207e406f8483090e127c02d403785be29f43ca823d01c2138c2dc8027063a1e0c19783310096010c0ee81f903d221cc1068397160e1b0403f803680970c7406582f501ba07cc0988001008b02dc06980a68087175c0524035863a04a4583808b072500263ca852d0f06002401a80398942116c23080f710cd00d63ca852d047a1b7c070800909c6202c3c182dd14fa00fc01a80a9102e219c4ce823f03ba086c040876b004e16e422e840d0906065c19884f10d2a032c075812101da061c11983e0806b002427186df047a1e0c3ca80e105ba29f401f878700de02f43b58035170a2b640fc86130072113401385b908ca175c03e8912807314b416e8a7d170a2b640fc86130cea037c34984e310160ebc0ae810d009611941238087097612442eb8336806b138c16e8a7d0f0600e401a844d004e16e42eb832d060e03b405240358f2a14b4271880b0f0e1b7c3c1878d08fe00d40cc813301ba0c1c196811b0b7210e405a898f010100e627182dd03f208740f4832b060900d611c84e31016020401385b90bae0cb40488483060e03ac4b2813c801308f43c187950dbe0b7453e803f0f0e0024250840108c2010c3c64009847a1e0c3ca86df01c20b7453e803f0f0e030403783f50ed6002401c80a903ba01241f380450f1a159415581a1118213345a840098a5a0b7453e803f170a2b640fc80df0c26002433a8649076201941118059006a0d8419985d7090d019630686310c260b743c5830501e6061410c8901004e120c243846500b70e8453240398dbe0fd43b5823d0f061e5429680e105ba29f401f8787018201bc02d81990072041c12f82ab046e05dc035878d089a009c03281c502fe166c26881a080cb14b40dd843916a216742b285790ac2025435083ab1202065a01cc199047a1e0c3ca852d0dbe038416e8a7d007e1e1c10682550f160c1423f817b06c20cb43c681bb089a03b421c80b5004e0bac2ce85610071016e11e87830f2a1b7c16e8a7d007e1e1c02d810700c9016e36f823d0f061e5407082dd14fa00fc3c3806f055608dc0bb80d300b60c1c3c58361065a01ac3c6844d121a0bac151406b88fe03f202dc7950dbe038411c878305ba29f401f878701ba04cc23f878d089a0214076802700720fbc0bf861f0c3a0fb44b2807300b602ea032c23d01c208e4060806f05ba29f42c4808304be08343c5830501ba0cb4032878d089a02140f1406588fe04dc1f280c3026500fe296839b029e2884032806b03f2037c30184870c2e00fa012c09f00ee0fda002c025000a1c7401ec00300a900963988005800a108c002802500aa00f43c180708187030c1b440718a6a07f402bc8d71342127c02b403d807a00160678bbd00aa033c002807100aa000c06880af01e10346078821b04220cfc05e8959013e03441fb40f1943e1dfa002c003000a24543b340cf81e22bf402a400b8016033a078c6df134a0fd43b540bd81e202f207bc1f9015503c605b800c80a305a409a831d00a103863ca85bf0b8206ca05ec0e9040a038405e409d813a26f408740ef867e028c05340e981460cfa070c079014d0316126848280c3018421f80c481b7059c2204019803225aa06cc2c30f25035e07d811702ad019e25480dd04dd004e051809f046e086c36080670025022e0a981630d81004e03f808b014e004c16b80c48107020c0b240a981a2))) (q (q (ReplayFast.packedGroup 5 0x86c19f80af013e028c07782110e42084c03c80c700c22562000c00306de0004124879480030924001836f00021e0c00a800b83fa14d4523800b05e90006124800306de036400e801300020672009c24900060dbc00e801501b21c743c1801f0ed600840348013067d008623b85b708ba0e8c278800b80160be200fc00306de092429680150f0612042dd82df1366265c53e82f508ee02740fc8b11137e296200ec00306de092406c80030a5a0dbc12482dd14fa1e0c23b8b11003e0e841e5801c803f005400185bb12720b742408118803b000c4b6852d0b76008c46b401584920074001836f0f0616ec00f80d90a5a000416e886714fa00540af802112da008a010c0030b761744227845f0b710056001836f003a007c06c852d0002005416e8a7d102e219c3c185bb093a12940ad80210046114406580dd01da1e341af802516f60b62012c4f11441008e0fc800301be181c24184870ad206b44cc85950172107a010c2dd0a5a000c1b787830b76138c2b5894910160084228805f0196173c075830101da065c4e485a48043138c0fc800301be120c32784870b9e09a4239400180060dbc38e87830b761d4c0d9831d115a21343c383a300de01440f7822d0002098c0f980c105ea00844a4401f803a000c1b787830a6a07f44ba80d90f0e0c8c433875305ea16d417082e303fe13d440c8613090e19d424e88c10f1a0ebc07f8ab103f50076001836f0f0616ec0c880d90b1214b44a0876b003e1c740128b7b00d224e4588820103f213b41d0807b0ea6081401181290072127422b801d004e00bc17789d906ba16e43c685cf018900e63c1896d11820f2c241878d0a9e026c11d402f80060dbc3c1819101b2007c2968025127208040fc802300d22c441d084ed0b76127422b802705de047c2dc80dd0b9e120c0fd80e30f19009e1d080030a5a0dbc3c185bb05e62e143d684830d0a15a40d6826d0199008e001836f0f06064406c801f0a5a00945bd8939040207e403d8b1100d215ac4a48023015616542cb802106ba116c05c829105e61e34073811e804b15842af84770b6e0b84171845b08ba12740f340238006007c296856b12922ac402183ab00420bcc17a847703f22c442ca80ab072e10b44ec804107bd00862d882e105c625ec14e8bfe803f14b4523866703fa2c4c2b0855f08ee235c170849d090500762dd819b00370e2451281ad0905005e00185cf0ba605c2004c00f0035001e398800306de1e540bc80070f66005c37980090bfa006c00e88b105ba22ac24c849f003e1dfc01081f305ee14bc1a6855f0cc2119200fc5c7136a03d41da8ab7099e013c08a401d8f8e) (ReplayFast.packedGroup 4 0x16241b7800d0f0600dc015400d93a600540088007000200dc00680150022000400380370e3205e400185bb0a5a08fc4ce836f0042023c49c8b1103e613b400b87510ba626cc4da82ed033d005e041821f015e2622008c003000e16ec000852d0022128413d89e912da0dbc4ce8401047e116c46f85b30806004c00b82fb156e067c2f280e5003206cc0c84019836e069c36b4017800e14b400880130002000c2dd84a111be100c230839708b616cc11f84011162267413d89e912da2adc0cf85e501ca0dac36d80190eb1004e57e80008023004417d8003000e00041b78013002e1c740c881b3115a20a43c380dd00de00743b581b10069007618e81f117d602a40228130802f004400380290022000c18d80ad070e01d4109805d041a2524117401383fa211c00940118006001c000852d0b120dbc00a80170f061c740c8802b00620b7453e878d007e1e1c044806f018211fc09b802d05660b3c008822700fe0abc103876a802f005400b8847002a004c00bc0170e3200cc36d40178402000400380030b7614b44ce823f13a60dbc40b8023002e2884276805e802b001c000852d03fa023402b40138002001c001852d011a26744d0836f115e0e841f7822505f1001e000801315fa001a009c00100060dbc3ca800703fa14dc3e380b1040a)) (q (ReplayFast.packedGroup 3 0x2adc0fb8595019a01b42cb84cd15d600e2002c00d05f6004400180070b760004296836f133a005c25081ab130e214413d88df100a16dc1d1840300322adc2f2847b053a0a4c14c89990b2e001427885a28033000c00385bb000214b44da89b3133a00541b784711332107200bc001000e14b4001899d001a005400885bb06de008411f808f12722c440f981f9040213b400b801b156e00644d980cc8037000c00385bb000208fc4ce80110346006a00cc001000e000c2dd852d002a2dec3b8871b133a00341b781f7156e12bc06685970eee2bac14540178076084407480af0426020c4d6400d802a004400180070002) (ReplayFast.packedGroup 2 0x6000400781c68007000400185fd0f5d000e00080090026000c003800100120dbc00540018002004400682fb000a12844c38851150a235c1d183530245001600180070b7600042968011002a00344e9800506de1c7411f899d0b120084047893900d22c4400c81f9040213b43b5801b040a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271731 : (runProg 6 (evenMask 217) (s2271731,get4 s2271731 0) p2271731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h10 h22 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u122 Z3195 122) 126) 128)
  have u110 := (R u128 (R u126 (R u122 Z3196 122) 126) 128)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2271731 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u50 (R u26 Z884 26) 50),(R u101 Z1898 101),(R u128 (R Z3315 u124 124) 128)⟩,⟨Z291,Z1105,Z2267,Z3689⟩,⟨Z535,Z1358,(R Z2615 u179 179),Z3966⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2843,Z4064⟩⟩,⟨⟨(R u1 Z36 1),(R Z938 u3 3),(R u37 (R u7 Z1973 7) 37),Z3382⟩,⟨(R u71 Z330 71),(R u7 Z1149 7),(R u42 Z2342 42),Z3820⟩,⟨Z579,(R (R Z1442 u90 90) u124 124),Z2652,Z3986⟩,⟨Z764,(R u50 (R u42 Z1729 42) 50),(R u128 Z2903 128),Z4084⟩⟩,⟨⟨Z141,Z973,Z2052,Z3475⟩,⟨(R u71 Z368 71),Z1209,Z2420,Z3914⟩,⟨(R Z621 u5 5),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2679,(R Z4006 u22 22)⟩,⟨Z785,Z1822,(R u57 Z3003 57),Z4107⟩⟩,⟨⟨Z180,Z1020,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3604⟩,⟨Z496,(R u57 (R u26 Z1244 26) 57),(R Z2483 u110 110),Z3946⟩,⟨(R (R Z674 u10 10) u142 142),Z1564,(R u50 Z2765 50),Z4043⟩,⟨(R u1 Z819 1),Z1867,Z3231,Z4131⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z914 u90 90) u114 114),(R u37 Z1906 37),Z3321⟩,⟨(R u7 Z305 7),(R (R Z1126 u94 94) u118 118),Z2276,Z3742⟩,⟨Z545,(R (R Z1365 u28 28) u155 155),Z2630,Z3970⟩,⟨(R u7 Z725 7),Z1659,Z2859,Z4068⟩⟩,⟨⟨(R u65 Z62 65),Z945,(R u101 (R u71 Z1999 71) 101),Z3388⟩,⟨Z334,(R Z1177 u95 95),Z2382,Z3825⟩,⟨Z588,Z1447,Z2656,Z3991⟩,⟨Z770,(R (R Z1763 u106 106) u114 114),(R u57 Z2921 57),Z4090⟩⟩,⟨⟨Z155,(R (R Z994 u28 28) u148 148),Z2057,Z3505⟩,⟨(R u1 Z401 1),Z1215,Z2432,Z3924⟩,⟨Z629,(R u26 Z1506 26),(R (R Z2694 u114 114) u124 124),(R Z4012 u22 22)⟩,⟨Z791,(R (R Z1839 u44 44) u164 164),(R u57 Z3013 57),Z4113⟩⟩,⟨⟨Z184,(R (R Z1044 u5 5) u22 22),(R (R Z2193 u44 44) u171 171),Z3612⟩,⟨Z503,(R u57 Z1251 57),(R u57 Z2499 57),Z3950⟩,⟨Z683,Z1569,Z2808,Z4049⟩,⟨(R Z833 u145 145),(R u37 Z1873 37),(R (R Z3235 u64 64) u191 191),(R Z4144 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z919,(R u37 Z1911 37),Z3325⟩,⟨(R u7 Z316 7),(R u7 Z1135 7),(R u37 Z2291 37),Z3752⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2644 u113 113) u123 123),Z3976⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),Z2869,Z4074⟩⟩,⟨⟨(R u65 Z67 65),Z952,Z2026,Z3427⟩,⟨(R u7 Z340 7),Z1191,Z2389,Z3896⟩,⟨Z593,Z1457,(R u50 Z2660 50),(R Z3996 u124 124)⟩,⟨Z774,(R Z1788 u3 3),(R u57 Z2925 57),Z4096⟩⟩,⟨⟨Z160,Z998,(R u57 (R u42 Z2074 42) 57),Z3524⟩,⟨(R (R Z436 u89 89) u105 105),Z1222,Z2444,(R Z3934 u124 124)⟩,⟨Z637,Z1555,(R u37 Z2703 37),Z4034⟩,⟨Z798,(R (R Z1844 u44 44) u164 164),(R u57 Z3117 57),Z4119⟩⟩,⟨⟨Z247,Z1051,(R Z2218 u105 105),Z3647⟩,⟨(R Z514 u3 3),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u50 Z2560 50),Z3956⟩,⟨(R (R Z702 u94 94) u110 110),Z1579,Z2817,Z4053⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1885 37),(R u128 (R u126 Z3293 126) 128),(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z926,(R (R Z1957 u110 110) u118 118),Z3352⟩,⟨(R u71 Z321 71),(R u7 Z1143 7),(R u42 Z2330 42),Z3756⟩,⟨Z575,Z1425,(R u50 Z2648 50),Z3982⟩,⟨Z758,(R u42 Z1723 42),(R (R Z2883 u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z966,Z2031,Z3469⟩,⟨(R u7 Z344 7),Z1202,Z2404,Z3906⟩,⟨Z597,(R Z1473 u157 157),Z2664,(R Z4002 u22 22)⟩,⟨Z778,Z1814,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4102⟩⟩,⟨⟨(R Z164 u3 3),Z1014,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3551⟩,⟨(R (R Z491 u90 90) u106 106),Z1227,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3941 u22 22)⟩,⟨Z652,Z1559,(R Z2722 u181 181),Z4038⟩,⟨Z803,Z1858,Z3211,Z4125⟩⟩,⟨⟨Z287,Z1064,(R (R Z2222 u105 105) u123 123),Z3663⟩,⟨Z523,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R u50 Z2567 50) u58 58) u178 178),(R Z3961 u22 22)⟩,⟨(R u7 Z707 7),Z1614,Z2832,Z4058⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1891 101),(R u128 Z3300 128),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z891,(R u101 Z1899 101),Z3317⟩,⟨Z293,Z1108,(R (R Z2270 u106 106) u124 124),Z3690⟩,⟨Z538,(R (R Z1362 u28 28) u155 155),(R Z2616 u179 179),Z3967⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2853,Z4065⟩⟩,⟨⟨(R u1 Z38 1),(R Z940 u3 3),(R u37 (R u7 Z1974 7) 37),Z3384⟩,⟨(R u71 Z331 71),(R u71 Z1161 71),Z2344,Z3821⟩,⟨Z580,(R (R Z1443 u90 90) u124 124),Z2653,Z3987⟩,⟨Z765,(R u50 (R u42 Z1732 42) 50),(R Z2908 u118 118),Z4087⟩⟩,⟨⟨Z152,Z976,Z2053,Z3500⟩,⟨(R u71 Z369 71),Z1210,Z2421,Z3916⟩,⟨(R Z623 u5 5),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2680,(R Z4007 u22 22)⟩,⟨Z787,Z1825,(R u57 Z3010 57),Z4109⟩⟩,⟨⟨Z181,Z1021,Z2170,Z3609⟩,⟨Z497,(R u57 (R u26 Z1245 26) 57),(R u57 (R u50 Z2490 50) 57),Z3947⟩,⟨(R (R Z678 u10 10) u142 142),Z1565,(R (R Z2777 u22 22) u62 62),Z4045⟩,⟨(R u1 Z821 1),Z1868,(R (R Z3232 u64 64) u191 191),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z916 u90 90) u114 114),(R u37 Z1907 37),Z3322⟩,⟨(R u7 Z306 7),(R (R Z1127 u94 94) u118 118),(R u37 Z2278 37),Z3743⟩,⟨Z546,(R (R Z1366 u28 28) u155 155),(R (R Z2641 u113 113) u123 123),Z3972⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1666 1) 37),Z2862,Z4069⟩⟩,⟨⟨(R u65 Z63 65),Z947,(R u101 (R u71 Z2000 71) 101),Z3390⟩,⟨(R u7 Z337 7),Z1182,Z2383,Z3854⟩,⟨Z590,Z1449,Z2657,Z3992⟩,⟨Z771,Z1765,(R u57 Z2922 57),Z4093⟩⟩,⟨⟨Z157,(R (R Z995 u28 28) u148 148),Z2061,Z3506⟩,⟨(R (R Z410 u10 10) u137 137),Z1219,Z2435,Z3926⟩,⟨Z631,(R u26 Z1512 26),(R (R Z2695 u114 114) u124 124),(R Z4013 u22 22)⟩,⟨Z795,(R Z1841 u164 164),(R u57 Z3014 57),Z4116⟩⟩,⟨⟨Z185,(R (R Z1046 u5 5) u22 22),(R (R Z2194 u44 44) u171 171),Z3613⟩,⟨Z505,(R u57 Z1253 57),(R u57 Z2503 57),Z3952⟩,⟨Z689,Z1571,Z2811,Z4050⟩,⟨(R u65 Z840 65),(R u37 Z1876 37),(R (R Z3236 u64 64) u191 191),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z921,(R u37 Z1913 37),Z3327⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1137 7),(R Z2299 u173 173),Z3753⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1391 u89 89) u123 123),(R Z2645 u123 123),(R Z3977 u124 124)⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),Z2875,Z4075⟩⟩,⟨⟨(R u65 Z69 65),Z954,Z2028,Z3430⟩,⟨(R u7 Z341 7),Z1199,Z2392,Z3898⟩,⟨Z594,(R Z1469 u157 157),(R u50 Z2661 50),Z3998⟩,⟨Z775,(R Z1791 u3 3),(R u57 Z2926 57),(R Z4097 u124 124)⟩⟩,⟨⟨Z161,Z1001,(R u57 Z2076 57),Z3545⟩,⟨Z467,Z1224,Z2450,Z3938⟩,⟨Z644,Z1556,(R u37 Z2712 37),Z4035⟩,⟨Z799,Z1847,(R u57 Z3118 57),Z4122⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1054,(R (R Z2219 u105 105) u123 123),Z3649⟩,⟨(R Z515 u3 3),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R u50 Z2562 50) u58 58) u178 178),(R Z3957 u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),Z1606,Z2824,Z4054⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R u128 (R u126 Z3294 126) 128),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z928,Z1958,Z3353⟩,⟨(R u71 Z322 71),(R u7 Z1145 7),Z2333,Z3757⟩,⟨Z576,Z1426,(R u50 Z2649 50),Z3983⟩,⟨Z759,(R u50 (R u42 Z1726 42) 50),(R (R Z2884 u64 64) u184 184),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z969,Z2033,Z3470⟩,⟨(R Z360 u136 136),(R Z1203 u22 22),Z2408,Z3908⟩,⟨Z598,(R (R (R Z1494 u89 89) u94 94) u95 95),Z2665,(R Z4003 u22 22)⟩,⟨Z779,Z1817,(R u57 Z3000 57),Z4103⟩⟩,⟨⟨(R Z165 u3 3),Z1017,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3601⟩,⟨(R (R Z492 u90 90) u106 106),Z1233,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z662,Z1560,(R u101 Z2742 101),Z4039⟩,⟨Z808,Z1861,Z3225,(R Z4126 u124 124)⟩⟩,⟨⟨Z288,(R Z1072 u69 69),Z2254,Z3665⟩,⟨Z525,Z1341,Z2594,Z3963⟩,⟨(R u7 Z710 7),Z1620,Z2833,Z4060⟩,⟨(R u26 Z878 26),(R u101 Z1892 101),(R u128 (R u126 Z3304 126) 128),(R Z4162 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z902,(R u101 Z1901 101),Z3318⟩,⟨(R Z295 u69 69),(R Z1123 u94 94),(R (R Z2272 u106 106) u124 124),Z3691⟩,⟨Z540,(R (R Z1363 u28 28) u155 155),(R Z2618 u179 179),Z3968⟩,⟨(R u7 Z722 7),(R u128 Z1650 128),Z2855,Z4066⟩⟩,⟨⟨(R u1 Z39 1),(R Z943 u3 3),(R u101 (R u71 Z1988 71) 101),Z3385⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),(R u42 Z2347 42),Z3823⟩,⟨Z581,(R (R Z1444 u90 90) u124 124),Z2654,Z3988⟩,⟨Z768,Z1751,(R u57 Z2919 57),Z4088⟩⟩,⟨⟨Z153,Z982,Z2055,Z3501⟩,⟨Z386,Z1212,Z2427,Z3919⟩,⟨(R Z625 u5 5),(R u26 Z1501 26),Z2683,(R Z4009 u22 22)⟩,⟨Z788,Z1830,(R u57 Z3011 57),Z4110⟩⟩,⟨⟨Z182,Z1022,Z2188,Z3610⟩,⟨Z499,(R u57 Z1248 57),(R u57 (R u50 Z2493 50) 57),Z3948⟩,⟨Z679,Z1566,Z2806,Z4046⟩,⟨(R u1 Z823 1),Z1869,(R (R Z3233 u64 64) u191 191),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z917,(R u37 Z1908 37),Z3323⟩,⟨(R u7 Z314 7),(R (R Z1128 u94 94) u118 118),(R u37 Z2284 37),Z3745⟩,⟨Z551,(R (R Z1388 u89 89) u95 95),(R (R Z2642 u113 113) u123 123),Z3973⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2863,Z4071⟩⟩,⟨⟨(R u65 Z64 65),Z948,Z2011,Z3424⟩,⟨(R u7 Z338 7),Z1187,Z2385,Z3866⟩,⟨Z591,Z1451,(R u50 Z2658 50),Z3994⟩,⟨Z772,Z1773,(R u57 Z2923 57),Z4094⟩⟩,⟨⟨Z158,(R (R Z996 u28 28) u148 148),(R u57 (R u42 Z2067 42) 57),Z3519⟩,⟨(R u65 Z418 65),Z1220,Z2437,Z3930⟩,⟨Z632,(R (R Z1524 u22 22) u62 62),(R (R Z2699 u114 114) u124 124),(R (R Z4014 u22 22) u124 124)⟩,⟨Z796,(R (R Z1842 u44 44) u164 164),(R u57 Z3015 57),Z4117⟩⟩,⟨⟨Z186,(R (R Z1047 u5 5) u22 22),(R (R Z2195 u44 44) u171 171),Z3644⟩,⟨Z509,(R u57 Z1254 57),(R u50 Z2551 50),Z3953⟩,⟨(R Z699 u94 94),Z1572,Z2813,Z4051⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z922,(R u101 Z1932 101),Z3328⟩,⟨(R u71 Z319 71),(R u7 Z1139 7),(R u101 Z2317 101),Z3754⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1392 u95 95) u123 123),(R (R Z2646 u113 113) u123 123),Z3979⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),(R (R Z2880 u64 64) u184 184),(R Z4076 u124 124)⟩⟩,⟨⟨(R u65 Z71 65),Z958,Z2029,Z3443⟩,⟨(R u7 Z342 7),Z1200,Z2394,Z3900⟩,⟨Z595,(R Z1470 u157 157),(R u50 Z2662 50),(R Z4000 u22 22)⟩,⟨Z776,Z1799,(R u57 Z2927 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R Z162 u3 3),Z1004,(R u57 Z2080 57),Z3547⟩,⟨Z477,Z1225,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3939⟩,⟨(R Z647 u69 69),Z1557,(R u37 Z2714 37),Z4036⟩,⟨Z801,Z1852,(R u57 Z3123 57),Z4123⟩⟩,⟨⟨Z284,Z1058,(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨(R Z519 u3 3),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3959⟩,⟨(R (R Z704 u94 94) u110 110),Z1608,Z2829,Z4055⟩,⟨(R u26 Z866 26),(R u101 Z1889 101),(R u128 Z3298 128),Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z932,(R u37 (R u7 Z1962 7) 37),Z3359⟩,⟨(R u71 Z327 71),(R u7 Z1146 7),(R u42 Z2336 42),Z3810⟩,⟨Z577,Z1428,(R u50 Z2650 50),Z3984⟩,⟨Z761,(R u42 Z1727 42),(R (R Z2885 u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z970,Z2034,Z3471⟩,⟨(R u71 Z361 71),(R Z1205 u22 22),Z2409,Z3910⟩,⟨Z599,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2666,(R Z4004 u22 22)⟩,⟨Z780,Z1818,(R u57 Z3001 57),Z4104⟩⟩,⟨⟨Z178,Z1018,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3602⟩,⟨Z493,(R u57 (R u26 Z1239 26) 57),(R u128 Z2467 128),Z3944⟩,⟨Z668,Z1562,(R (R (R Z2748 u113 113) u118 118) u125 125),Z4040⟩,⟨Z811,Z1864,Z3226,(R Z4127 u124 124)⟩⟩,⟨⟨Z289,(R Z1074 u69 69),Z2256,Z3666⟩,⟨Z526,Z1353,Z2606,Z3964⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2837,Z4061⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1895 101),(R u128 (R u126 Z3305 126) 128),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z912 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),Z3319⟩,⟨(R u7 Z304 7),(R (R Z1124 u94 94) u118 118),(R (R Z2275 u106 106) u124 124),Z3696⟩,⟨Z541,(R (R Z1364 u28 28) u155 155),(R Z2619 u179 179),Z3969⟩,⟨(R u7 Z723 7),(R (R Z1653 u94 94) u95 95),Z2856,Z4067⟩⟩,⟨⟨(R u1 Z45 1),Z944,(R u101 (R u71 Z1997 71) 101),Z3386⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1171 71),(R Z2353 u62 62),Z3824⟩,⟨Z582,(R (R Z1446 u90 90) u124 124),Z2655,Z3989⟩,⟨Z769,(R (R Z1759 u106 106) u114 114),(R u57 Z2920 57),Z4089⟩⟩,⟨⟨Z154,(R (R Z992 u28 28) u148 148),Z2056,Z3503⟩,⟨Z387,Z1213,Z2430,Z3920⟩,⟨Z628,Z1503,Z2692,(R Z4010 u22 22)⟩,⟨Z790,Z1831,(R u57 Z3012 57),(R Z4111 u124 124)⟩⟩,⟨⟨Z183,Z1023,(R (R Z2191 u44 44) u171 171),Z3611⟩,⟨Z500,(R u57 Z1250 57),(R u57 (R u50 Z2497 50) 57),Z3949⟩,⟨Z680,Z1568,Z2807,(R Z4047 u124 124)⟩,⟨(R u1 Z827 1),Z1870,(R (R Z3234 u64 64) u191 191),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z918,(R u37 Z1910 37),Z3324⟩,⟨(R u7 Z315 7),Z1129,(R u37 Z2290 37),Z3746⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1389 u89 89) u95 95) u123 123),(R Z2643 u113 113),Z3975⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2866,Z4072⟩⟩,⟨⟨(R u65 Z66 65),Z950,Z2025,Z3425⟩,⟨(R u7 Z339 7),Z1189,Z2388,Z3868⟩,⟨Z592,Z1456,(R u50 Z2659 50),Z3995⟩,⟨Z773,(R Z1787 u3 3),(R u57 Z2924 57),Z4095⟩⟩,⟨⟨Z159,Z997,(R u57 (R u42 Z2070 42) 57),Z3521⟩,⟨(R u65 Z424 65),Z1221,Z2439,Z3932⟩,⟨Z635,Z1554,Z2700,(R Z4016 u22 22)⟩,⟨Z797,(R (R Z1843 u44 44) u164 164),(R u57 Z3116 57),Z4118⟩⟩,⟨⟨Z187,Z1050,(R (R Z2217 u105 105) u123 123),Z3645⟩,⟨Z512,(R u26 Z1293 26),(R u50 Z2557 50),Z3955⟩,⟨(R (R Z701 u94 94) u110 110),Z1574,Z2815,Z4052⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),(R u128 (R u126 Z3292 126) 128),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z924,(R u101 Z1935 101),Z3351⟩,⟨(R u71 Z320 71),(R u7 Z1141 7),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3755⟩,⟨Z574,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2647,(R Z3980 u22 22)⟩,⟨(R Z754 u95 95),Z1712,(R (R Z2881 u64 64) u184 184),Z4078⟩⟩,⟨⟨Z87,Z961,Z2030,Z3445⟩,⟨(R u7 Z343 7),Z1201,Z2401,(R Z3902 u22 22)⟩,⟨Z596,(R Z1472 u157 157),(R u50 Z2663 50),(R Z4001 u22 22)⟩,⟨Z777,Z1813,(R u57 Z2928 57),Z4101⟩⟩,⟨⟨(R Z163 u3 3),Z1005,(R u42 Z2122 42),Z3550⟩,⟨(R (R Z489 u90 90) u106 106),Z1226,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3940⟩,⟨(R Z651 u69 69),Z1558,(R u37 Z2716 37),Z4037⟩,⟨Z802,Z1854,(R u57 Z3124 57),Z4124⟩⟩,⟨⟨Z285,Z1060,(R Z2221 u123 123),Z3661⟩,⟨Z522,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3960⟩,⟨Z705,Z1609,Z2830,Z4057⟩,⟨(R u50 Z868 50),(R u101 Z1890 101),(R u128 Z3299 128),(R Z4159 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z935,(R u37 (R u7 Z1971 7) 37),Z3380⟩,⟨(R u71 Z328 71),(R u7 Z1148 7),(R u42 Z2340 42),Z3813⟩,⟨Z578,Z1437,(R u50 Z2651 50),Z3985⟩,⟨Z762,(R u50 Z1728 50),(R u128 Z2894 128),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z971,Z2050,Z3472⟩,⟨(R u71 Z362 71),(R Z1206 u22 22),Z2414,Z3913⟩,⟨(R Z620 u5 5),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2667,(R Z4005 u22 22)⟩,⟨Z782,Z1819,(R u57 Z3002 57),Z4106⟩⟩,⟨⟨Z179,Z1019,(R (R (R u42 (R Z2142 u10 10) 42) u58 58) u170 170),Z3603⟩,⟨Z494,(R u57 (R u26 Z1242 26) 57),(R u128 Z2469 128),Z3945⟩,⟨(R (R Z673 u10 10) u142 142),Z1563,(R u50 Z2754 50),Z4042⟩,⟨(R u1 Z814 1),Z1866,Z3227,Z4130⟩⟩,⟨⟨Z290,(R Z1075 u69 69),Z2258,Z3670⟩,⟨Z529,Z1355,Z2613,Z3965⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2839,(R Z4062 u124 124)⟩,⟨(R u50 Z880 50),(R u101 Z1896 101),(R u128 (R u126 Z3306 126) 128),(R Z4166 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271731 ok2271731)
