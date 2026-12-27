import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2451689 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13893173320) (lf 286739) (lf 286739)) (lf 1062946280693907596) (lf 6510288921) (lf 7986798647)) (node (lf 5435957257) (lf 106115288719513) (lf 123710025195735) (lf 3244303)) (node (lf 1269787) (lf 125907840344261) (lf 62129454243941) (lf 3309923)) (node (lf 106113677893777) (lf 13758931085) (lf 130307497500845) (lf 100066832859176))) (node (node (node (lf 1237127) (lf 15302516836) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1008925627771322520) (lf 68727664902236)) (node (lf 679955) (lf 8523358271) (lf 436900847076180048) (lf 3178789)) (node (lf 120957017759884) (lf 8486430125394151096454) (lf 7584161833) (lf 11275395112)) (node (lf 6778331171) (lf 62128917192781) (lf 140203907735787) (lf 1597612))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 11216124826914795094032) (lf 68725718491165) (lf 140754602934462)) (node (lf 10256632915856673923090) (lf 140200686117039) (lf 9445746397715736690848) (lf 3309873)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 1925227) (lf 11543969816)) (node (lf 100617059377319) (lf 8855378520966094717072) (lf 508967238012370992) (lf 13893025846))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 132503030800529) (lf 121510330736797) (lf 3162371)) (node (lf 1677910025) (lf 141300197744801) (lf 61029808365607) (lf 3178833)) (node (lf 53330676293661) (lf 1925315) (lf 62129722662989) (lf 11544002588)) (node (lf 128105521160329) (lf 122610110881991) (lf 1007715) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 119311441764505) (lf 8389615707)) (node (lf 9731940489) (lf 105565532897432) (lf 140202833862815) (lf 3178773)) (node (lf 120407060603027) (lf 125907571875973) (lf 7584161895) (lf 3244397)) (node (lf 123705863905425) (lf 1695823) (lf 1957999) (lf 11274936360))) (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 6241869851) (lf 2089087)) (node (lf 10335994003) (lf 69823350956079) (lf 123710025212121) (lf 3211559)) (node (lf 6375612447) (lf 3837319128084159971396) (lf 128108608659657) (lf 13422878792)) (node (lf 1368103) (lf 62128917192721) (lf 140203907735727) (lf 1736876))) (node (node (node (lf 6198790635083801870468) (lf 138552827412566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849709) (lf 139103322218715) (lf 141304359002337)) (node (lf 118207768879251) (lf 864796144030826654) (lf 6778806307) (lf 3195205)) (node (lf 14966841503) (lf 647245) (lf 7449960547) (lf 109961363914776)) (node (lf 127005875298467) (lf 1522266157846519826) (lf 132507192107185) (lf 125356540198966))) (node (node (node (lf 1187975) (lf 139654889193596) (lf 1187975) (lf 1187975)) (lf 64875347238950) (lf 9298154428528259072156) (lf 3252619)) (node (lf 396334361072549896) (lf 1153027620231119024) (lf 4353900032388126785574) (lf 3227987)) (node (lf 53330676293649) (lf 5436448837) (lf 13429788193594314408012) (lf 109961632350236)) (node (lf 1044936279962468488) (lf 122060287959190) (lf 2072805) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 123709622493385) (lf 1040507)) (node (lf 14026940553) (lf 8187789354) (lf 8265145767599913156766) (lf 3227927)) (node (lf 2214830107) (lf 8412670172895966150788) (lf 7047274537) (lf 3285391)) (node (lf 1335331) (lf 909391) (lf 62129856897071) (lf 123156577386536))) (node (node (node (lf 1188972293469110281) (lf 17047347326) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 35737416622121) (lf 122060556427418) (lf 572024230804963390)) (node (lf 151734483877906) (lf 8523341879) (lf 123709890961617) (lf 3162411)) (node (lf 4228112407) (lf 114912455614661) (lf 128108608430249) (lf 15033491552)) (node (lf 56628540153895) (lf 132506252353741) (lf 8855513644349823500462) (lf 15436447846))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 139103053766813) (lf 141304358772929)) (node (lf 100615985488019) (lf 35738356162593) (lf 1876069) (lf 3227975)) (node (lf 35736342749209) (lf 876635) (lf 15906726059) (lf 117657945423896)) (node (lf 8486322024707295297670) (lf 52232641470535) (lf 9445818464107210014928) (lf 139650191573046))) (node (node (lf 1433735) (lf 105015642742935) (lf 69825498701911) (lf 3326211)) (node (lf 119309428072601) (lf 1153027619828400288) (lf 131407143297191) (lf 3244381)) (node (lf 106113677910173) (lf 7315497029) (lf 132507057873069) (lf 117658213859356)) (node (lf 1342130966160039970) (lf 53332287348809) (lf 1040503) (lf 14362894422)))) (node (node (node (node (lf 13221568645) (lf 14362992726) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1008925627905638600) (lf 68727732019293)) (node (lf 7674638256168252833928) (lf 1564735) (lf 53332690051153) (lf 3277083)) (node (lf 121506840682637) (lf 1468229558850879559) (lf 62129454227497) (lf 3187075)) (node (lf 2886000675) (lf 1958095) (lf 110620845065368920025317422) (lf 138549740404776))) (node (node (node (lf 92918464454789) (lf 15436775526) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446953) (lf 68725718605853) (lf 141304358756543)) (node (lf 47830836387863) (lf 69823216672799) (lf 9445746397716005191888) (lf 3326251)) (node (lf 10805829783) (lf 128107132035269) (lf 132506789159081) (lf 16912539772)) (node (lf 10847144907794660253730) (lf 132505178546321) (lf 62129722499121) (lf 105565330604086))) (node (node (node (lf 112711552966797) (lf 131956697071716) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 139103322218701) (lf 141303419248833)) (node (lf 7896026205551489900678) (lf 4362469408) (lf 486445941139456068) (lf 3244363)) (node (lf 35736342732825) (lf 1794253) (lf 62129722712165) (lf 131951596797976)) (node (lf 468400752277372936) (lf 4353854988144777773126) (lf 9445818464106941382832) (lf 13893107776))) (node (node (lf 927837191354318982) (lf 101167352037526) (lf 69825364418591) (lf 3227913)) (node (lf 972878685320454294) (lf 55530505183301) (lf 127558852591782) (lf 3244383)) (node (lf 123708011454623) (lf 15906513101) (lf 132507057823917) (lf 131951865233436)) (node (lf 128654538793122) (lf 48934106505241) (lf 8523800679) (lf 16107724912))))) (node (node (node (node (node (lf 17314365458) (lf 14228717640) (lf 17314365458) (lf 17314365458)) (lf 129753983303820) (lf 5973286937) (lf 7986667575)) (node (lf 3288604689) (lf 101717107875993) (lf 140202833862875) (lf 3260687)) (node (lf 10404368998033204142098) (lf 112713432342661) (lf 7047274597) (lf 3342691)) (node (lf 123705863938193) (lf 15906611405) (lf 139104127393965) (lf 105564391079976))) (node (node (node (lf 1368199) (lf 15435874383) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 1794139) (lf 8389492828)) (node (lf 1812127763) (lf 35738356211759) (lf 436900847076180000) (lf 3195173)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 62129453998121) (lf 1409159)) (node (lf 827427) (lf 62128917192777) (lf 132507192090799) (lf 13423181896))) (node (node (node (lf 110511187435657) (lf 125358687682646) (lf 110511187435657) (lf 110511187435657)) (lf 11216124835161333678096) (lf 12839366271999406604316) (lf 1153061708313116862)) (node (lf 10256777031044749778962) (lf 140200686117023) (lf 9445746396616225063072) (lf 3326257)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 7449976939) (lf 100065759117336)) (node (lf 127005338443943) (lf 8855446076609906966672) (lf 508966138500743216) (lf 14228570166))) (node (node (node (lf 647199) (lf 139653412798566) (lf 647199) (lf 647199)) (lf 132504104607889) (lf 139103053717661) (lf 3187075)) (node (lf 5972893719) (lf 141300197695649) (lf 61029808136231) (lf 3342673)) (node (lf 35736342700049) (lf 1925339) (lf 68727060930637) (lf 100066027552796)) (node (lf 828759099802173576) (lf 122609976533143) (lf 1007699) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 123709622509769) (lf 1024123)) (node (lf 14026940557) (lf 101717040758936) (lf 140202699612375) (lf 3195157)) (node (lf 119857371906203) (lf 125908377182341) (lf 62129454243913) (lf 3309933)) (node (lf 123708011454617) (lf 663631) (lf 62129856929895) (lf 13892911144))) (node (node (node (lf 40133852274697) (lf 16912449615) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 14967087323) (lf 69826438225983)) (node (lf 204819) (lf 69823350956063) (lf 123710025212113) (lf 3227943)) (node (lf 2080595991) (lf 3837319124235667931144) (lf 128108608659625) (lf 1105999)) (node (lf 30239321546787) (lf 101553310987325458780586000) (lf 140203773485287) (lf 14362706006))) (node (node (node (lf 7379382255801213173892) (lf 139652339056726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 123709890977949) (lf 141304359002305)) (node (lf 100615985504407) (lf 1144019871287591070) (lf 7181492323) (lf 3227973)) (node (lf 1318945) (lf 745549) (lf 8255299691) (lf 10201194520)) (node (lf 127005875364007) (lf 14564368581) (lf 141303419363537) (lf 126456051843126))) (node (node (lf 1302673) (lf 64875347238934) (lf 1826911) (lf 3260675)) (node (lf 88520954929289) (lf 1153027620231119008) (lf 4353927054535982366758) (lf 3277139)) (node (lf 87045020344130017658339344) (lf 6241787981) (lf 13429788191944845590604) (lf 10469629980)) (node (lf 8560118009301034123400) (lf 118761685827734) (lf 2072789) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 1736783) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 123709622493337) (lf 1007723)) (node (lf 11879587985) (lf 8187789338) (lf 9371954918371161129118) (lf 3277079)) (node (lf 51129505521691) (lf 1630279) (lf 57731273269289) (lf 3309935)) (node (lf 319523) (lf 1712335) (lf 69826572574767) (lf 125355600674856))) (node (node (node (lf 1188989885655154697) (lf 14363033686) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 62125695688745) (lf 1810525) (lf 572024230268092478)) (node (lf 1237015) (lf 8523341871) (lf 141302345474265) (lf 3195179)) (node (lf 6375596055) (lf 119310502125765) (lf 132506789388489) (lf 15301927012)) (node (lf 56628540137507) (lf 132505178579089) (lf 9372022478413690945710) (lf 16107536496))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 123709890928845) (lf 141304224686305)) (node (lf 118209782145171) (lf 4362584112) (lf 7315693667) (lf 3342663)) (node (lf 53328528793625) (lf 1486246157188972620) (lf 16040943787) (lf 123155503644696)) (node (lf 1384489) (lf 52232641470487) (lf 9445818464107210014896) (lf 13087801408))) (node (node (lf 1433759) (lf 855785096552431766) (lf 53332690001951) (lf 3350935)) (node (lf 119309428007049) (lf 1614019) (lf 130857454854342) (lf 3277149)) (node (lf 123705863954589) (lf 7315628109) (lf 130307900350637) (lf 123155772080156)) (node (lf 96218878664867) (lf 6510288983) (lf 974951) (lf 15033983072)))) (node (node (node (node (lf 13221601413) (lf 15033172047) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 1008925627905638552) (lf 68727664902236)) (node (lf 1204243) (lf 4362592311) (lf 53332690051105) (lf 3326235)) (node (lf 87971467575436) (lf 1468229559387799623) (lf 7047258185) (lf 3219847)) (node (lf 11476983971) (lf 1712209) (lf 110621361578709332567638062) (lf 139649252048936))) (node (node (node (lf 92919001325701) (lf 16107864176) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 68725987057741) (lf 140203773386943)) (node (lf 47832447000599) (lf 106115691372719) (lf 8302034753247350751392) (lf 3178801)) (node (lf 12819112095) (lf 114912455598217) (lf 1080992019110461640) (lf 17046757502)) (node (lf 10847144912193109418018) (lf 132506252353681) (lf 508967238281003088) (lf 13087719478))) (node (node (node (lf 918820095555379332) (lf 138553766936676) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030833297) (lf 123709890863261) (lf 1157564759124345056)) (node (lf 7896026205551422750854) (lf 106115691389105) (lf 129757943210180) (lf 3260747)) (node (lf 53328528777241) (lf 1925325) (lf 68727060930667) (lf 138548666662936)) (node (lf 101716705222823) (lf 4353854988144777773078) (lf 9445818463007429755056) (lf 14228652096))) (node (node (lf 1187857) (lf 855785096552431766) (lf 105784551419033653416149022) (lf 3326217)) (node (lf 972878684850667656) (lf 178125984563269) (lf 1071984270166769830) (lf 3277151)) (node (lf 88521223381137) (lf 14027432077) (lf 139104396091597) (lf 138548935098396)) (node (lf 96768634470540) (lf 5973401625) (lf 8523800663) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 129754184654988) (lf 123709622509781) (lf 8523849851)) (node (lf 5436088337) (lf 106115288604825) (lf 140202833862871) (lf 3293455)) (node (lf 87421711769747) (lf 125908377215173) (lf 57731273498697) (lf 3178861)) (node (lf 123708011454621) (lf 14832738445) (lf 9298240007368016167116) (lf 13087604776))) (node (node (node (lf 1630343) (lf 15436734566) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 6376104027) (lf 16980484317)) (node (lf 5570224147) (lf 35738356211743) (lf 436900846807679008) (lf 3227941)) (node (lf 2214846487) (lf 1646665) (lf 7047028777) (lf 12214919222)) (node (lf 827433) (lf 53331750363153) (lf 140203907735783) (lf 1409103))) (node (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526761) (lf 12839492372788972978204) (lf 140203706269886)) (node (lf 10256777044239291965458) (lf 140200551833775) (lf 6913040483) (lf 3350935)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 7315742819) (lf 105563317338136)) (node (lf 127005875314855) (lf 6107619411) (lf 132507192107241) (lf 117659958689846))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 1499191) (lf 139103053652125) (lf 3195139)) (node (lf 18143619768329) (lf 141300197630113) (lf 4353927054535982596166) (lf 3162451)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 68726792429645) (lf 105563585773596)) (node (lf 1044936280432255142) (lf 122060287959238) (lf 811091) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 123709622509721) (lf 8523833451)) (node (lf 10805715081) (lf 105565532782744) (lf 140202699612319) (lf 3227925)) (node (lf 119857371898002) (lf 7822338331541218279556) (lf 62129454243881) (lf 3211631)) (node (lf 123708011454609) (lf 647239) (lf 69826572574827) (lf 14228455464))) (node (node (node (lf 40134926016521) (lf 16913129596) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 14832853147) (lf 572024230805094494)) (node (lf 237587) (lf 4228309039) (lf 123710025179345) (lf 3309863)) (node (lf 4228112411) (lf 3837319128084159971336) (lf 132506789404873) (lf 1736839)) (node (lf 30239724216359) (lf 101553901283135817486237712) (lf 140203773485231) (lf 15033794656))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849705) (lf 139103053766869) (lf 141304358904033)) (node (lf 118208171548823) (lf 1144019320927797406) (lf 6913024035) (lf 3342661)) (node (lf 35736342749213) (lf 745551) (lf 7449960491) (lf 13892780056)) (node (lf 6715398561535624495238) (lf 120960776315076) (lf 132507191877809) (lf 131953610063926))) (node (node (lf 1433745) (lf 64874877337622) (lf 53332690034775) (lf 3285391)) (node (lf 119307817394327) (lf 1153027620231053472) (lf 4353927053985891008550) (lf 3342675)) (node (lf 87046200935750735069642768) (lf 7315529805) (lf 132507057873125) (lf 13892812828)) (node (lf 1044936280432255112) (lf 122060220711062) (lf 1876181) (lf 1597519)))) (node (node (node (node (lf 1597603) (lf 1736911) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 119311307448473) (lf 1007707)) (node (lf 14027071633) (lf 67074370387994) (lf 9371950412022486253726) (lf 3195163)) (node (lf 6241361947) (lf 56630687899719) (lf 7584161893) (lf 3342703)) (node (lf 352291) (lf 1695943) (lf 69826438324327) (lf 126455112319016))) (node (node (node (lf 1188989886728896521) (lf 15034122336) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 62126769446959) (lf 68725987057755) (lf 572022031244836926)) (node (lf 30238247673875) (lf 8523341855) (lf 123709890896033) (lf 3244331)) (node (lf 6375858207) (lf 110514274869385) (lf 132506789388457) (lf 15436144742)) (node (lf 56628540203047) (lf 132506252353737) (lf 1974385) (lf 16912842876))) (node (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 139103322218709) (lf 141304224686273)) (node (lf 118209782210711) (lf 4362584096) (lf 7315726437) (lf 3162443)) (node (lf 53330676293663) (lf 1695949) (lf 130857723322538) (lf 125354526933016)) (node (lf 3288670247) (lf 47834326425623) (lf 8892402629997261095088) (lf 109964048269376))) (node (node (lf 1695903) (lf 104465954168998) (lf 69825498701855) (lf 3178761)) (node (lf 828750302635278472) (lf 1630403) (lf 130857454854310) (lf 3342685)) (node (lf 106113677910169) (lf 14027432133) (lf 139104127639725) (lf 125354795368476)) (node (lf 129204361732267) (lf 53332287348761) (lf 974935) (lf 15302418532)))) (node (node (node (node (lf 107761535877253) (lf 15034081376) (lf 107761535877253) (lf 107761535877253)) (lf 11879702695) (lf 977398781112287384) (lf 8389607532)) (node (lf 188435) (lf 4362592303) (lf 53332689952801) (lf 3178785)) (node (lf 990879889489084556) (lf 127008023060679) (lf 7047258153) (lf 10201653272)) (node (lf 11409866915) (lf 53331750395977) (lf 110621361574202983892762670) (lf 12215222326))) (node (node (node (lf 110511187370117) (lf 16913170556) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446929) (lf 53332555702301) (lf 140754603065566)) (node (lf 47832446984211) (lf 106115691372703) (lf 9445746397716005191840) (lf 3244337)) (node (lf 14966595743) (lf 128107668906181) (lf 1049465172316979368) (lf 85772107743256)) (node (lf 100616656707747) (lf 8855446076609906966728) (lf 508967238281003056) (lf 109963377180726))) (node (node (node (lf 253969) (lf 139653278580836) (lf 253969) (lf 253969)) (lf 106114751733905) (lf 139103322218653) (lf 1157564759124213952)) (node (lf 1253401) (lf 106115691389089) (lf 1892455) (lf 3293515)) (node (lf 35736342732817) (lf 1794255) (lf 68726792478821) (lf 139648178307096)) (node (lf 97318121824393) (lf 4353827965996922093590) (lf 1007735) (lf 117660629778496))) (node (node (lf 2214731785) (lf 104465886920854) (lf 105785658228184424664121374) (lf 3162383)) (node (lf 7969822190145161576584) (lf 178127595208773) (lf 130857387475110) (lf 3318163)) (node (lf 106113677893785) (lf 14832738501) (lf 139104396091565) (lf 139648446742556)) (node (lf 129754184655018) (lf 6510288969) (lf 8523800631) (lf 17047249022))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 119311441764553) (lf 8389615723)) (node (lf 5436219409) (lf 105565532897448) (lf 123710025162911) (lf 3326223)) (node (lf 120407194837147) (lf 117111478853765) (lf 57731273498665) (lf 3195245)) (node (lf 106113677861009) (lf 15906480269) (lf 9298226494919463764140) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 16107044943) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 6241869907) (lf 140754468831452)) (node (lf 10403111059) (lf 69823350956087) (lf 436899747296051232) (lf 3309861)) (node (lf 4228128799) (lf 44535120453641) (lf 132506789404901) (lf 12886007872)) (node (lf 160535408869410) (lf 62127843385361) (lf 132507192058031) (lf 1695916))) (node (node (node (lf 110512261243017) (lf 131955757547606) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 123709890978005) (lf 141304359002353)) (node (lf 100615582834835) (lf 140200551833759) (lf 7181475939) (lf 3178821)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 7315742763) (lf 13087473688)) (node (lf 100617059360931) (lf 5839151123) (lf 132507192107217) (lf 123157516910646))) (node (node (node (lf 1216014783430770704) (lf 139654083887216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 34638307581975) (lf 8265136760400524181660) (lf 3227907)) (node (lf 2214797321) (lf 869299194036617376) (lf 4353927054535982596134) (lf 3195219)) (node (lf 53330676293657) (lf 1679437) (lf 13429734148749317144652) (lf 13087506460)) (node (lf 1044931881915957384) (lf 999917878962077846) (lf 67078128943186) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 138551887888456) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 119311441666201) (lf 8523833435)) (node (lf 11879456905) (lf 4161093658) (lf 140202699579551) (lf 3211543)) (node (lf 1286173) (lf 8412634141899923931268) (lf 7047274569) (lf 3244399)) (node (lf 8265006124671624773776) (lf 778319) (lf 69826572574823) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 17046683727) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 14967070875) (lf 572024230805094462)) (node (lf 237593) (lf 4228309023) (lf 123710025113761) (lf 3326247)) (node (lf 6375596059) (lf 3837319128084159954952) (lf 132506789404841) (lf 14362402902)) (node (lf 56628003282983) (lf 132505178579145) (lf 140203773452463) (lf 15302230116))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607919) (lf 121510733455517) (lf 141304358904001)) (node (lf 118209782161559) (lf 1581121) (lf 13060772241828668530722) (lf 3211591)) (node (lf 53328528793629) (lf 876623) (lf 16040960235) (lf 14228324376)) (node (lf 8486285992611741450374) (lf 1761367) (lf 141303419314353) (lf 138550679928886))) (node (node (lf 1302663) (lf 105015777091735) (lf 69825498701915) (lf 3293443)) (node (lf 119307280507017) (lf 9445602264933327044768) (lf 131407277777095) (lf 3178845)) (node (lf 88521357631641) (lf 6241755205) (lf 139104396091627) (lf 14228357148)) (node (lf 1400875) (lf 1777753) (lf 16913301716) (lf 1736899)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 123709622395033) (lf 2072701)) (node (lf 14027202705) (lf 8187625498) (lf 1843297) (lf 3244315)) (node (lf 6241394717) (lf 1468220762757857351) (lf 62129454227529) (lf 3252619)) (node (lf 811043) (lf 1827023) (lf 69826438291503) (lf 131952670539816))) (node (node (node (lf 84122371432581) (lf 15302557796) (lf 84122371432581) (lf 84122371432581)) (lf 35737416572945) (lf 53332555816989) (lf 141304358887647)) (node (lf 30238650343447) (lf 69823216672815) (lf 141302345441489) (lf 3309867)) (node (lf 3468267126628559306774) (lf 128107668906183) (lf 128108474212521) (lf 16107233392)) (node (lf 10846928735012546469922) (lf 123709085524113) (lf 62129856946225) (lf 17047060606))) (node (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 123709890928797) (lf 141304224555201)) (node (lf 6715326495144419672198) (lf 35738289045536) (lf 7315693637) (lf 3195211)) (node (lf 18143888220177) (lf 1679555) (lf 1941613) (lf 126454038577176)) (node (lf 3288670217) (lf 52232641372183) (lf 9445818464107209818288) (lf 12885549120))) (node (node (lf 1695919) (lf 104465954168982) (lf 69825364451415) (lf 3211529)) (node (lf 972865490711134344) (lf 1613893) (lf 1071984270166769830) (lf 3211615)) (node (lf 123705863954585) (lf 14832771277) (lf 132507057823949) (lf 126454307012636)) (node (lf 129204227498147) (lf 5973401673) (lf 974903) (lf 15436636262)))) (node (node (node (node (lf 1122439) (lf 15301640271) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 1008925627905540248) (lf 8389607516)) (node (lf 221203) (lf 4362592287) (lf 53332555735073) (lf 3277089)) (node (lf 120957017759898) (lf 7896134315035445444742) (lf 7584161865) (lf 10470088732)) (node (lf 335907) (lf 62127843418185) (lf 132507192090855) (lf 12886310976))) (node (node (node (lf 110512261111941) (lf 17047388286) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681310224) (lf 68725987057693) (lf 140754603065534)) (node (lf 47832447049751) (lf 140200686117047) (lf 9445746397716005126304) (lf 3260721)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 1080992018976014504) (lf 92369177608216)) (node (lf 127004935774371) (lf 8265082710607389065360) (lf 508967238280806448) (lf 12214460470))) (node (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 139103053717709) (lf 1157563658807279808)) (node (lf 2214797335) (lf 141300197744817) (lf 57731273252903) (lf 3342667)) (node (lf 53328528777233) (lf 1925327) (lf 68727060930661) (lf 92369446043676)) (node (lf 101716168335497) (lf 4353854988144777674774) (lf 974947) (lf 123158187999296))) (node (node (lf 3288473609) (lf 106115288719529) (lf 105785658223678075989245982) (lf 3211535)) (node (lf 972878685320454280) (lf 117111747322053) (lf 1908841) (lf 3342687)) (node (lf 123705863938201) (lf 15906480325) (lf 132507057627309) (lf 11544100904)) (node (lf 1062946280693907596) (lf 53332287234073) (lf 7986798679) (lf 13422420040))))))
set_option maxRecDepth 524288 in
private def p2451689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1874495872e1252248c39709210c8e17a8322863f0bd418f45b3873216ca190c2f50641242e1cb890a945f0edc03c4a2d857e193c1774a2b8b1e28a626284e6944f0afc32882ee944b1944511c485097925ee18e897a8d071a0c03349138006244c3474a218b12191250fc0bb04d919963328002943b11ac4cc4a1b8072078a50cc55703f9285e2c7862e942b147429088589427155c4434a1188d61912470c8bb023d024e04988e0941f034c13b46618006069c33087190d412836067840d090a0fa2505c485076a102c25c4a09891212fc2e686428493096c12480788daf07dc0ce46678206000c33386968d7f0d4c2cc86d70e361c3234fc6bf0e221a7a503c62d08d60f92502c0d504ed280e010802304f9280606783e693ff011c07f49fd8c0a186a4fdc281019609da4fcc73f034a1d524fbc1a510b127d613183bb0bad27ce14582f093e324ec07b49ef88f211dc45e49ed8c9e16942e9469d8d3a019a0b5c06702d61a7633e87190d3927ae2bc84da93d316242e941e183c20d024f3c5ab0c7d27961cb83930981278e0d8858f09d51a8e0d386a90e361a8a4f0c6630d8d1a0e388868293bf099c1ee49dd87ae13a24edc28b05cd27662ab82048db317c436c49d7834a1eba4eac5f50bee1f124e4c57f0bad26ce4d989c886230bcc18849d385320bb24e8c52d0b4a1762234c10f08d1273e21988ea939b033c1f448f584ee09d406588f49397070413a49c98bb2176c1c1854f06c9271e14c89c58b1218ba4e1c14500f1270621583e4929b17c44a6437786fa0ddc19f49bf853226f6059827a93770af415d807893730a6443d49b78046009427d49b58ca212ac24489170bad22b645685250a1e1e524d9c2f305ea0cfa456c8ad0f0d26c639085250e51236e12e88da935f09c40f149ad858a0b1c03c49ab819e03f24d4c399072617624d3c3a30b852696302861e9347097c17749a1816611ac1f4499f8386169c27a499d84c2266e02281ea88db0f1423683d893331814318499780a205ec09049958e321984001499385f61b2e38b86ca93230e8c2e046798e2e19e24c7c5a509e5238e13f88e2931b0944174498b8c16262621f861e8dbf1b7c1a9498784ee077c13e49858bd620fa4c1c45708220f324c0c3a50659237e13c82770452237a4bfc29b05a925f62f5886892f7011c1a24979899613344454971804e25c24bbc31d09e525d605b80b5111d25ce23583ec92e306a40ec496f834a21724b6c0bb12d7180c1354969862a13a24b3c257048e01e2441c23f1106019a33fc67f00cd259626284e492c7050c086496183620a6c4afc5f704d125760e2827492b7058416c4959853209da4abc3a3094d255606982788db317dc3e846d58db20d4a0acc15905a915a61a985690da9254e06783ea9277029c49d4951853209d24a7c17d024125362f988629297033c14182769293097c2ed494781d6078a4a2c5390bb5250e0de82748db71bcc336c3530cda1b6a4a0c059040924fe0d682ad04d124f6111819b03f124ee09f810c9273148c1d1832c926f033c13c4935863a14a427c49338a560792498c5fb0c0a23e2497c55f0c3924b600180b10cc21c64344492b8ade1742494c59f09e5249e2f68774924b032c03c49238cb2062c26149218bd61dea48fc14b05a924762c484f492370a9c169424d849a01e201ec03d060e0d1248cc1c509e9245e131824f00f10886049822100f1198e33186d506a5245606788ec92271c6c3324911864614c418f490f8c0a1872486c5430a921362485c143085e124a31ac32b01020ca2319c6350bba18ca484c6110521241e41d8653106924162d4824d0bb1240e2fe82b104d5240618e83ec91ff1b5c1a948fd890a190247dc2b10fd123e6238863091ef0b04161807891eb070403c48f384aa07b2478c1c503d123be2d2863e91db0c741f548eb8c16187a474c1bd04f1239e15f863e91cb005c17982f506890e1e0fd81fd070e016a471c1c111b9238610f88df827601e246ec2bb04e5236e125807891b30c7427c46958d1e1c6c34a48d791ae094412a87e491af1e7c12f87b291ab14dc0f348d3882a03ea359c71b0d651fbe3f7801691a30ed41a348cf8e5a205403c48cd876a130a465c6490fbd23263f0818b1099231e12f85d2918b1e1c40485351019230e12f85d891830ac431848bf8b22162c45ec06706a619fc38d86d69177040414948b98a5613d245bc471094522d60e284f8916706c427348b187f62012457c5570c3922b6288880a9157061c17848a9804e03a2453c067006a19f438c8674914b180413648a38aae10cc31146878da619ce03386730d0d22860cd81d0913f0964176489d84aa1e8a44dc179031a01e243dc60110f522660b382d4912f0eec25f489580a208122b4c6630e0a15a2449c16105a9224629a826103da02442ed488f8006019c332871b0cfd19a600186678cd2199a446c3ed016609aa445c00306a6199c38b86d891130a1417848878c161872442c0670482220e33e87190d7522060c1817300f121fe2d4863e90fb14bc0e281ea86c30d8400b487b836209a243cc60301760fd41ee4877836a16442734875817e0a941354873874210f42534871886e11b4251486f90de0fcc1fe880490df21041fb880690db0fcc200875090d721ac42b850910b121ae28a850310bd) (q (ReplayFast.packedGroup 6 0x1ea4589c299113d048e09182929623083c35f4b0f898e1362561c0b715852c362f284e89617168431e44c98daa13243344b0984ce0762583c101023d2c1611882a905a51ace359867e960714b40e484f49603086c45e46e58e9e2b3c40986e515ff182c475861d0156067c1b980030cd21adc36a8429052e0a4c10981f095f3204c3ed8ae395262a5c574867f01562bd2372c60b06a22b8c3ed8afb107619643278835107e17c448785430a8a02ac0cf862d0bce19c423886e495c7204c3058af9106a2bf441d864d107e2b8c2a1890e95fb182c57dc55b0c392be60b382d9015608dc1188a9715ef19fc57ac19f0cc92bce33f80670cca1b041218ac895e30a844cc4aef856218ba385c56706a61c2a576c24303b12bae14b8291025a040a574c23715cf058c16c4ae590b22134326885c95c717c4150862e95c3054c05b80e895bf100c4014add8b1a18ba36dc6db08852b6e2b1861a95b30e2c1c784a095af0e2c1c885ba95ab1e9445e4acf959e1e32569c2bf11f92b4614c82d4959f2adc41e4a0985da282448b4acd82c619ba565c15105a92b260c981d8958f06ec0ec4ac586e2170a561c2af04d52b06386859c957f0afc13b4abd905a005400580130e8d2aee2be87a8957317a441b4ab78bd22ad60d288368fa720543e94ab3955620ea558c5e90ea92abe2be8583155b20a400a800b0026005a555c2391553059c16c4aa782be129a532c5c314ca0ea433f4aa584720b4a551c4cd09d12a86325865710a9232e46587e8953f0e2c1c885c0953b059c54dc38b071e129254cc6650d512a5e0a88a95853e0b52549c231053a0b4a548ca910fd2191c3f24a918c9619544334a8f8bd21f82546c91301892a2e27081d89513049c0948630950f0e441c7862c94f3184423a8a7894cb170c2de83a114c92a1630882b30b2618ba380c78b0e012a0e2b086d495030a84318470180160054009870094ff0a845344a7d85320b9a53dc58f0bf218b253cc2b50c6129de23584308fa7002c3e94a7585420562539c2f105d60af44b34a5b8fb2296a525c00b149529c615482ab0cdd29be1d686630dc129b630882a111f11c8e3e080150016004c3914a6b8c2223e2534c611142d299e15082d294cb163437548f98bf623e250bc5f9142d298e33786d1063129860a081490861297e2be862694bb11bc23a88bc949f002c5274a5b802a004c005871a94b3153452bc0670e26166252ac3a111790f9e235831307cd294e2a68a5180061adc0f84a4f8026005437e4a4d805e24e2525c01500261c423e9c0150fa5292637d847a948f1a5c0814687871a1a1c18d4a458bfa09a209fc5ab09e5036e09f80a701b5290e40d888e94830eec32684c2947f08d42ad88bc947b0eec32685da83bf06a413680b301ee077c07c46ff8c0a266416a82d30c3e04a4212847b010619cc37f4a3b8b56155251cc6c5111d28de128828505cd28d612c865905d922c6458881c936b20041fe881c92231cb41fd871890db21b442083fb0ea523fe42a83f3109522c61f9881891431d7420188108ffb1ff445887488ffb0fdc20187508ff71fe43a98403100d1fe620083fd0e911fde02183b901311fd601c80988fe7131c2f3468588de11c436f866d0d0a19c426485e68fe3188c30e84390882181c36a47ef81fe03d420480da8fdb1d7c3f5c1a50ee91f4e009871e8f43265433486a10daa15940d3478587fa255a00bc737002d1d9e39887a08e8f1ce43c2472d8e3a1d1a391c7250ecd1c6e393871a8e3f1cb43f747198e5e1c6238bc7350e2d1c4638f87108e0f1ccc38347038e761c0a380c7210e011bf639186fc8ddb1ca437647bb872a2442362c72b0d890bd601282f486cb008c4504323872a0c8a18fc395063d0c861ca832086370e3418d4319871a0c6218bc38d062d005600a83648017002c1b2401380260d9200bc7f9002d1e863f980168f0b1fec00b47478e8e005a3b3c7bb002d1c6e3e980168e331fc400b47178fee005a388c767002d1c1e3fa80168e071ff400b47018f0a005a37ec7a1002d1bb63f580168d8b1fb400b42f585ea005a1abc357002d0bce17980168ce31b1433846c38d8a1b0a35cc6c50d711abe36286ae8d371b1434d467b8d8a19ea1a9c6fd06a5019e37e806680071bf4001466b8e2219aa1e4c71707911aae38b86aa8d4b1c5c35246918e2e1a42346c7170d191b4638b86d08d031c6c34046eb8e3623fa332c71b0cc91ba638d87068d931c6c364468b8e361a2a36ec7190db919f638c867c8d631c6435844cf8e02133a373c703099d0f2637483c88dcb1bb41e446dd8dca0f22342c6eb07911a0637383c886a71b741a940678d0a019a33ec67d00cd19be3408066800719bc001466b8cd6000a338c671000526ce1cb89b491eb0a0c47a49a9935226ca43ac60310e91afe1c886be90ef180443b499d8a722672519c52b09b500f620a803c92230bd44884a318a6a23ca2cdc3910b350eb61c583ac8b330e442cc459d8722167223fc38f08fd11ee1c7847a88fb0e3c23e43ab87160eaa4cfc52f133d08861cc8220861b0bcc1864049803e0122025c01f00950f061c983c0877f0e4c1df43c387260f0a1dec3930779036e01080da81af008406b40d980420362450c2231141073e01181ce8b630e642d841cd804607320e8c02303a1124e1cb8492861f) (ReplayFast.packedGroup 6 0x1e72632c66916e1318e0f78223052e040c34b8c450cd21e040d181e50a6a1f22630c5d906f2174a50ccc53023e04043ce8c330f9e2cd412c82970c3a07bc50c4c5f8a6a079a62ec56f0c4d315632785a10c85300e3278c0318aa05c448b4c5b8c62086c3164c59805203a262bc0670e25315617882eb04c623da629c9cf0f9e118c3e14c518bae174c29c83be9387007c17882eb043e023c4e14c4f834a1e82626c565189710ec3114c49886a22f2623cc0904ea067411282ca988b067c3344c43850209da34ec69d02d931063008c3f836209b248ec1a9123930f62bf8571157930ee28a85c098730a1402080f4986f00a45bf4c35805630d25cdc25517351a161c7868494ab11c452a4b5b847a2d6a1d0ca9f07412ede54d8bb6941319645044c3587fe2602605c5fb1815164e1c8859293df0e3c4f74a2f93ca28ba52ec38f14b92cf62ff8b3c97e300345f84b5f8c1e2d7a60cc82f1179237e60088de922b103c48a4bfb84fe30625a9c23316a525062bf89409437094c50d403f8a6e00fa5d0c53717f521fe327887e955f14b45d04aa18aea2aba465caa1119530ce32a8a5e949f1e9c52747bb804a1eea191c02506450c86012832098630b4c16c829d02d219ba614c831001630a2617c6150bcd30b614d826a8a170e8c28583289857111c2298014985320c400a80130e05309e1ba83c0984b15d43134c238a160c5459ecb3d07b930860e28c1a983f09745f64c1d838a236629888d8983714ac27c4c198382092c0f2431f804a0c7a502c9bb140a01e260bc1bf09e9305606983ec98270e940b484a692d30e9425245058a0a13144b44c1197ae2dc2607c3a5065d303617c888a981711c447c85e307b1302613c814504e9301e0a483ec980b18143164c0385e20ba41608b9c98030084011827897ff0704162827497fb094c01c81ec961b2c341ee489584a6225201fc03f06120d0a154c5f90552165c3174bfb807e07b25fcc605142d2fde2af890e97eb0ac4534487f858221fa515c5f914552fc64dd8bf100f12fce1cc83970c792fc6068827697df011c0f64bed808a07b25f5c16905a20a440ca8209111d0cde27a833709f92fa620a83cc97cf167c27e4be597ba1e625f1c1c904f12f860f2808f03d12f7e057874e97bb18144c44a4b8eda292a5edc3150bf611c427285e10c5913ee298831d09f52f6611282290339233620888cc97af181c2ae861c97ab10cc2534bd3838a09e25e8c0c704f12f3e1d184a08993131c2644bcd850a097412589bb00f209ee065827a91a7031c4694bcb819e10241f54b73834602b43d0443988722dca21bc43708de12825e4c5a111cd2f1e4ca86c705f52f162d782c10c7d23c614188f097870c745914bc18a7206a40f34bbf854e26625dec283019603f25ddc28310f92ee607f813901f52ede10684a70946021c09a866e976b1aac3374bb3815a19a25d8c20f0416139a5d7c52f131d2eb60e28bab850624da477c64711dd2e9e0d18ba69753068c3344ba7815a19925d2c1a504812e8e10281fb0ae207e25cec18117392e862cf8976973f167c27a494184aa25025cec17100f12e6e2bc8a33040a006c2f6838106192e6603f80810b852e5e0be888896c30afc17582e916c208825cac527131d2d965b2861c97271214326863c9723169431e81490c7d2e3e040807d09492e3658683d8820f041c2184b8b862a0f6251fc2550ba51aee15182a50cfa1aec51f843508762d6c1204a3f8cfa1aec30f86230c1228fc1204b898daa064c3344b87847a28fe2b18a3e970b0c541ef4b83817603a4093896c970310d421d86ea96ff05940744b7d835a06ac4474b7b86ea0c3250fc601143d2c2658480e896f30a9c5224b6f96de0b4a5bbc5fd09f206a41344b75886a2dce304861e96e3187c30e8373086a1b525b7c1d504d12db614c814b05cd2dae16982d916660a8c0b488bc96d308dc0b482d896cf052c07a4b658bc213625b1c67f015619925b0c13904ed2d2e0c0817113762d2a5afc4770bf6163c3164b5d85520aac45e4b538a1a2d4a5adc235147e22f4303861c8b27164c2c688bc937f0b544df80e896b315440fc4b57835213aa5aac50b16a716442e040c1813a03025a8c50b062a0cb2280c5010bf2163c4b24a2b8a0228aa5a7c4330c3d2d362f0861a9697259c1744b49874612925a3ca170bc2139252ac2d70c6623e40aa81690b26163430788bd14ca29541b984a0968b11ac2524b43862a13aa5a0c60d16812a0e2ac8a829683183c45e4b3f804e0cb259ec5e509c92cee307862c94ab0ea452a4b39862a1392291c3a30a46170259bc25d05e12cd630587ce96670a94598c15505a919ae13682690cd604c434980c2965f052c07f4b2d8cca1b3c18b4b2b8bfa2caa126c26104992cae153826a9653114c1d884c2945f12f42618489145d249614089bb04ea09dc0e58924964f0f141e3888a93930e6c2ea425b84b60ecc4e44b2588262c8e24283e4964316b431f4b1f8c0a2c7615385fd0c612c6e2fd84710c592c6612c82f0962f0a44149854702061a6c36f48bf81a623b22a4c5490bcd0e862e185bd07520e8445f4b15856229aa57fc2b110f52bee15782ad0cdd2be62d185d68dcb1d3c567860b0dca2be44098afb10762bfc58a861c95f7204c3058afb15fd048e14f812305a92c5630585470522))) (q (q (ReplayFast.packedGroup 6 0x1d447b48f580ea23d2124c0750491237e03a88de922f01d448b489b80ea226a03cc07500f1220603a8880954f05240a283e8885b046c090842d02192a8617b83cc93cb2f5c0d187a09063079c00c83cc905b01d446d82df01aa09ca34ac0a302061a540624821811a0122226c363089a200240ec5dd125d205618283cc86d7128c1b584a4900320f43bd8461089e2af222fc463089a117c52547d985420b523e0c29b05a51e9e18a850a80eb205403a85eb10591d360d18b62873308f45734397810217021cac169072708f416c43898c220a4a1afc3a9154d0a560be8a3680ef09fc13a407587320e543ec80750c1601dc3a6861f0c3a05f421985570f4e094451b81fd023e0a640f78101052901de1cb881d07260e543ec8075071201dc1af860b15fa187c30e843b086a155c36f87a704a207f40fc81910edb02ac3384399872e20744c5876c872f20544108831072a1f6432883970e9a104c4f24397904220c41ca87d9190a1f041cb83990c860a6464088009043205455085ed10412a865fb83928f1709fc139407580ea1e2a446c61d0ac6209614982d30246187c2148b5a872b0e4c3058395125e20821cac88d104a01d43c58395073214ac279488d911a182c1cb83990c3a187c63b8aa09767179c26681a69543182c1c9812307120a4c1698429170d22361c98a7f10610d760c9888e86ab158c625407580ea22343ec40759542182c03a839315420e241ae835f06aa18742b1855b11d6067c2198bb31496047c63781850e9a20740558c6497672a841c48439176531c62b184410c4501d6080835d00ea043404d8aa10c160e4c14b829315fa0654628c21314a12fce0ca8a50976b2df41364aa1905a17ac40a4a67850205f417341bb976a06ea446c39304720b4c14c888d072e0e64322488d854220c2414c1d30dc920660cd81cc900322344b688188b9f02cc1ef43938b9e299c1cc8393154220a42e886590fb2175432688011061299e3d388290b9e2a841c983990baa174453382590cba2fcc12c87d9045e0b4a5f9c397073231da533c5cf154220a41c983990baa174432a864710621f64400c22f14cd1b762f084e68b9f173c36e882d10020e4c55083991052194c2eb822f18ea299c4184af188ba189a48dc29b112520062e786dd105220b4643881d18ea20c41c48a790542184414982d305aa027c5f546dd8b9e20a4475880118e220545f98831121e246c3e084970dba26fe2128af08dbb18141b98829072a0e2436e874d1796206462886db0e1602b44dac1a311151b761b98389015e02ac22186db0dde151462886dd0bcd2006305880091630a6444c48019052207447588010f1614d4297882111622092400c5cf1052207447588150c3a10ec21a8c7f100214cc63e4801904a074c414881d18f20b3c27f8395071220044da853d09a21c2c2a2854318a2139c40c81a903621f045e5874d051a059c01789be98ff149c63ec1a5104131e62f98c79104a208429781a50f15246e1c48bf310621814153891b0c6218bc48789a505aa150c1078373084a2a2404188bc98e317c4640864d1061314627f85450a86157441085330a4e200459c882497e72a844148393072e0e6432685d70c862bce1178c508ce705a433945cf954220a41c983990fb2173c3c585350a5e097c41088250bae193c32c865510622074416860511d622c621a84c50be60e245eb861d0bce068c05087a08b9f1f64550882907260e642e788b11039173e2e787d915e620a2446c395072e2232579c7c115e620c43278bf295e70e541cb82b1120629ac63845cf8fb220a41c485cf0e9a323440e8af3103217d463e883108e2322c32a882d0c163014055890f0a8631145b84c7d872e0e643278c7e95e713fc3ec85cf0e9a323440e881518fa1f645508829072a0e241c9839707320f941f68407016620040178c89105a182c61b80e902a602ac64185d70c9e20c42f88af318b6126c4d24c89954220a41c983990caa322263ec395072e0fbc1fd8c7c991b20a41c98aa1073222c22e7caa110520e4c1cc85cf1163196464445cf954220a41c98399191222c440e82810b9e193c32a8831105a323440c860511f20a645b68c6f05cd32361ca8397019e0fb25b6c47111f22db425148b1872a0e5c1f788b099172a8441483930732322664185d6990317c46404c878be231d44184c71816631c2642c397073231fa641c2590f4d22c650088b093cb062c4f24bb397661b52640cbf3106131fe15f864298fb0f9440c4aa18aae20a41ae87a71542221c61e4c7b813a09b263cc3950be217cc4188b95104931de14c864498eb191c5f94c73816a09b2638c3ed103131be1ae835f06aa062c0be881d087e292a636c46508a20052635c3a30b7531a650a879698cf069442b45df8bbe09a2631c9a10c61314e4ca86749227244c0604c5185320b4a4fbc9f70f2d291622b84ba9303177430e402d805a260250cc2b1148925063e08a1903021c944a088f70fa20b740c287c702fa05c448b8b9d18a6043c36c8c630f9e30cc3ce4c0386ea0f324a0c79d1432300c171818502fa1f043928171122e06045ce8c5318661f3c59a828b128222bc0fe822718a1300e50c81850f8e05f43e0872502e2245c5ce810f18060ba43e886550f9e1b64631c6110e862694055843514f2243c2ab8c6303fa) (ReplayFast.packedGroup 6 0x147c635474d8e9a0a643fd88990fb52ae62fb87fb0f851d3636488ef0ff61d343ed49e5907617d441985150a3e20dc49a88028e9b1fec41d81670ff6204c2ee82d9157208f411a81230e991a56095869487cf02cc1f347fb8d9206ec2ee87fb13ca17cc2fb87cb057e09fc2f6885719be2184497885f0c9e097c1744cdf837617dc2f987cb04fe0afc3258cd3931a1ec2640c5f30bea21124f2c5f70ff61b242ee89e5015e32043b185ed0f9224bc4a04c8180ee06ea4f2c5f719a606ec36480770ff524664ea8077838a0afc03b47fb8376074c2ee8c810ff61f5c3ef85ed0fc2187430f8bd70156068c21a87a08ff732042f985dd0ff6213c41180ab194a32e23fdcc810bee17743fd87c70f7e02ac65289e48ff71b243fd85a5037614bc48c4c1d83ce009c19547fb990217dc2ee87fb0f9a24bc4f2c5ed0f911fee64086170cbe337c36481bb03a603742ee8c1d0ff617b4055861d0c3e2794428892f109927960b38aa9086a0b5454d82990c8211ac25285b913ca216266fcc810bea1b240dd85dd13aa07142f68cdd908624bc66688469903320466dc5eb0fcd32062f98c8119ae1b242fb8cdb0f8e1f3c45888ee99b706ec3648cd9838a33362978c78990317cc6668c8119af17ac4304c81990233562f58852990317dc6408cd38bd61f3a640c167080217b466982d905aa17ac10681671536219442d880f047a068c64048019002216428d880c99a730740dd4cd18a6213e2400c51f0a2a202222fc45f100133362fa85eb109133262a3829692fb070403c46c98be220fc2f888550d9217c4661885d105e177465346c98be225f20ddc5f10d921e6c0dd85f70f0217cc3ca8cc90f1a17b43c9881d11ce1e5a664c6c90f322a7e2f5878c8d932a7c4e786c8998b24bc41d4bf188a610145f8800b00260bd41f246c983761b246648651198a0afc16085f713aa1c94242889b097a10143e14cc583761b246648cc51999333e2fa8832999b194447e8ccb8bea3272664ccc512df17c44b74cc583761b2466185f7198a0afc663c5ed0f8533162fa865111fa32aa029c0530241330e2f88cc18bda20fa54fc6c90376330432885f50bee2a7c2fb8651196617ac47e82bf0f8533062f88cbf930a21a254fc7cf15a62122526c00b0026005438c47eb8a4a147440446c9953e1fac41a86c90dcb02bc3b746c9956a06ec2f988390bee1f0c473883b080214842fa883301ba177426885e9107a1b94401802f07462934197831b0d9e1b2417e83710876186a372c9350046072c57386e4917f02bc3bb47eb8bda22fc05787ea917f17b464885ed0be6319c2f68a9f0bee06ec45f8cbf128325043e64cbf8376239c4fb4c978bea27544738846917f325c20085ed153e17d42f981a5117e2024526831b01562bd436748bf8bee06943e485f510861774203831d191a22fc1f2848b197e2d3c1e64cbf85fe0c1c17981c9002a16ac27e4cbb802600541794c978bda17ac65048e78c9e16944734c95802600540058716978716ac4734a9f8be232524e4c49f11d506ee0dd878d1392325c2fa81bb0f1e17cc3ca8a9f196a1e5a54fc1bb0bd61e642ee892f0bda1e4a0ddc5f50be6272464b8a9f07de100c0dd87e30fba2f0c3ea4cb98bda215a657c5eb101d2a862f58838953f272464b81bb0fb617d43ee84850be61f8c20283e506260c743ea802f0a4a02bc3b2845715420caa0ddc9c9192e06ec54f8caf196e32e465d8ab5090a10141f28cbd996a0c8265dc5f30bda32d441c4cb98bea17cc6568c9c996f20ec2f689f6995f17d42f985dd195e19341da8cb1090a102c5a784b8996317d46558c9c995f211c41d8cb110bd2a7e0dd85f50be6272464b8a9f195e21844248865196b16945c94caf8be632bc659c5f518ed32c62088bc2995f121431e85eb1072169441d4cad863e21145ca8846995332a441c4cab8bda20ca54fc6490c9a21920ddc5f70be608e42908a9f154a0b64574812701ce067c0ec8217037531de2f58832955717a45554ab38bda20e2555c5ed10792726555883515561f6c555878d155632140b384010bea17cc5558c97156631dc41c8b950b4a149c65483131006149401782d90f5208bc2bc89c9065932a6419883b063a2e52555c5dd0bd62aac3c487990f2217b43c98ca7815632965d48c10955717b45558ca3834a1f82555c5ed155632460d2884c955710040b38aab194600bc16c823704620b540748a9b1921328e0d288089943069442d4aab8be6319c64b85f5193a0c745558c9f8a5a263a64ec1a51085326e00a86ec993315ec1d785d0992f17c43cd8c95907e17c46474c938bda2172648c19f02622d8a647c5ed12dd3236010802507d5322e2d4807896c32d844734a2f910228ba644c021004609ca643c83508ba1dba642cab50f19320e09880e899032d8c09a8b4898ff06a463ec29904e531e62d284f498ef16d45594c758bd220f2637c9d70efd31b6253842508fd2ace559878c95572aac4fb4c6584720b62625cbb705a930ae2ee898880eb01d463649c380ea270a46dc07511b52fc603a8c2a979b01d45e64b9d80ea2fc2502c07514092d2e03a8b4a95cf01d45ce492580ea2492126c0750499282603a8a0894e701d4539400b80ea002a009c0750025259e03a8966802b01d400a49bb80ea26ea049c075012526b603a89ac91ef)) (q (ReplayFast.packedGroup 6 0x135c33c8635865618d4018494d80a617b43c648818bea014c3c781c50376212403b87510db21774614831f1836291442141bb837617dc4a6413f881e0c74023853112f604fc1a383750e46122c1f241bb8db22c040dd8b011786033c4408053153d2f0e58085f50bba1f7440b8841178a0a645e14c29808e14c44784bc58bea014c3c781c505061b646678943018e1c645888a1b0f552f0e14982d305aa246604f8918960301dc573c5eb0e9d014e2fb80530f8622862f68ce080a72b9c45086d9057e2c042fa88330bea014c42485dd11421b6464b892f16c317b44214b01819e310a573c0770db222842fb874300a61d6c2ee88e70eb224bc46ec8dd0ea9014e36c88a10bee014c0dd894d8bd61f0a0ddc2bf050232243644053929a1b64450864b178a17dc03b8743057e2f0c32081bb091e27342f58a0300f22f7c39e8ae708ca014a4e6c00b002a30a24a6c6d91142192c2fa807713aa1d4415f828119122d82450c077114225344e6840d080a1d3a4e6c94d114201dc4e6874513f310243ed49cd929a22844e689f9129a22844b78409081e134403b85dd106a20f440988031856187430f819f125a10d421d809f11363324385489b98ca2a941ca889b15fa055458049f98bd2253445089cd939a102455a49cd83a601dc4fc494d914217d403b8751129a104c419494d8bea32742fa87dd19222124420881700ee1d4445086d90be617744198415100a32b4632861d02aa05a42ad8563154a187c4a6889a9143228466185f7193e27346704c9f8bee330c4508cc7139b1b644e68cb0992317d42f48c9c939b12144e648a19956228465149398bd61f6a450cccb1956330c2fb8cdf19c232440e985dd193e22843f689891941228608780cf114201dc2ee8ca10c3a187c0d2819f086a10ec40f892d0e16027c66448a18bea17cc49c88a0993f1b6418e8bcb106e20f440e8c9f1075337e6558cde99c306943e44cdf8bd62ad2665cccb195732ac2f687da9957330c36c85f70bea17cc2ee8cab0bda1f0c41a80cf0bd220f4646891512a60fa44018313091e14941fe893910761694293861d0f52155c4f5824905ee17541cd832892730ff411c82d9029605540b48aa50a4603dc10d80270d0e24e2655c5f51955330e0e9807713f225be03b88dd8bda1d3a0e5c2811892072c46e46d9998617c403b875d0bea212c36c80cf12de22043cd4cdd881220fa667c283038a09ca5e6c1c517993316028842c98ef098c2ed4c49830e05d403c4a3f8a5e28fa601c48b0c79225644a83bf08c2300a614c0130e593076151823505a52fae0bd807897a7027c4964b938016004c00a870696230a0c5884b298ba2025c2e94b11980226b447a4ad3837a07a2512c04d0039260614c858908d6190a4a6c21b189100de01b80fe91b3010c46c491982aa2faa47ec04300f123660bd80fe9143202440e880e913708e4291488185062f4a416c03b01f51d362a18b108377122c320407780ee1d342f985f7105a19440dd8c8115a61f2a0ddc74d00ee20b432885f70376246424288a10f8617dc0dd874d105a01dc3288919090a228446c80af0ec520b62fa874d00ee06ec2f885dd0e761b644a6884b038a20b447e885d107e10144408869125e219c2978b9f17f6226c4c08b29090230a24c0c52f04fe07141f480d511b6079247ec27f038a14ac5fd8be1140920b636c827f129a07142fa884b0e760b3c24b85dd0cb2232c416886710d224cc497885c91b310140c284571449228615f86408e9b1d342f988390e9a17cc2fb87cb00ee25346408485037610141f28c8d07d20c8406a88a10c9a14e41da824d0972111c4d448a18e9a17cc2f588611142215c40e885e91431d343fdc5f315651d363a687fb0bee1f0a3fdc74d0db201dc2ee85f713aa17ac3e785ed0f9224bc65a87cc8e9b23f4450874d0fb606ec0e28ccf11b22e4c2d2883d0ff606ec0e28c1b062620ec0dd852b15be200c28f89810aae136c17b832b0652039c2dc82d8972706ec03b8ccf11722e4c41e87fb906e1774662474d8bda228447e81bb038a01dc60e8485080a0fa41f28c8d01aa31dc2d28cdd0e9a20743fd474d80ee06ec05787750e9a1eba66ec077037602bc3bd874d0f6931de0dd88a1038a23f42f68c1d00ee2e4c63b87fb8f6602bc3fd877898ef23f445081bb038a17b460e8c770bba24bc03b88a10376071447e85ed183a02bc3ba87fb0f5d31de0dd8077015e1dec3fd87b4983b17d40dd85dd19ba21225f8c92f108d1eee27e87bb09e92c1e28f83289573111c5f84a45925e211c4f2c52f0b4a13da450c8fd0be221a441f85f10bea212c0dd81c501ba236440888a10bda07142ee885d0a3624bc43387b70a5e09544c088b509ae0c4c60e48fd910223f414c82c7058a17ac03b84970bba233c0578c870ede0a4c0c18b0691fb17d403b864911fa31da440c5f113091fee2028c8d090a10141f281c507d203543a68645058a26b4137888104a6291404881e28e9b16bc27780791102094c522809103cd01de3fd85f300ee20e2364c64b16c101de3a685f70ff61b240dd80770f851d363fd88350be61fec41c8ab9080217d43fd86c9037617740e2874d0fb6059c41e88331026337c40180ab194a20dc2958c1b09ea0c4c2d2883b13ca0e8c16c822f167e079a66fc93509f620dc2d28cc498d7) (ReplayFast.packedGroup 6 0x2cf42f2858f09d221440d4824d03c501de4278077050632040238c28990321041f7881b0506201c287831518561dcc0568beb08ee11e463f82d505a6052c0ae80f5004e0cb4195836912f213a45d88a438326290a63fc2990c562d5c1394c4b8cca1aa40db4c2b81ba043c5e9c61105420a4c148819517a501de2078321050623a403b8767007630a607a8bdb82961f625c2c1a90a092a7e2638a9f170a11ac23887dd019e103c19083ec970b2a7c26387e307de2f6c05980cf0fba1f6c20a8b850fa92fae1ec85e30bca18c463f84e897b701d4141895916012eb601d8a6301ea05bc03c4b018c2218c236cc46b0db12a7e36c838f1039298e020817b01e925f60b78bea921732244be827291fb2d9c16a46d98c222a020d7c49b05a901d626383ef01ba01d40d787e90f061f7c3f187e717ba1f6c20484150fba2c043ea41af80ea131c0d78855109e206c3c888530c0a0aa453142d785a60b5411b869c835f01d42638265035e0fbc16b879b10d21df40b0843f12b602b46228c4a85af0b5c5f2875e85af0fbc36c8415115a102406e890b05ae0e445d6882285af11c44ea82d717ba2694487843b086a30a43bb42d788e21dec16b880e8db31dbc118cbdd107906be03a84c707de099406e81af0f361e543c4879913aa18143c68409082a1e3c3c3847116360c542ca83df01832dc434880c0835f0fbc08784c704ca037447e86d9105e218c425883f0a222f0c20a8811062a0f641ee802d08e603043498683046206bc169821b09d51b66263807511fa043c1f7826501ba2a7c20a88ad0db20e444118817175b2f6c3ff46d981ba09941f784c7021e2a7c20a8bad1016211436c8860975b043c06e894d175930a63028c0514f61654603c1a50e152eb6424880f160311c45e18b8a953f20e441e8833102618144d284711786275458d843b086a0f6c2ca86eb185123f6204842d910220fa03ac93900ea2c020e3c81b0f22291454f407580ea033c05984c707de071c47e882f0f36218c425877d015a256c41f8237046210544088c45062a19bc0f9c47307bd071e03a80ed0196031c01088fd0f6e10b402b80510e0601e40e381f3033923f603a80cf0bd623f203ac07516012a7e3b98a71815a31145828a9e94df01f434e4a558c221f6454981230d3a0a8404182d280eb01d44c24919862a1da2485c8170ee20584056895b05aa311453842d792d230aa03ac5eb00e908a61c682d706d608a411883150d7d01d603a88fd94da20ca114c2d706d6129411b8a6e839f007c47e40f18472148452a407580ea09e426382770452103c1908c07059501d62048bad039e03c4263840f064224641f6846b1216047c03a862503ee15542c482a10c65073e20481cf175b17743b741cf898e103c190807701e210240e7891900ae1c7a0e7cbad085a09f403981ce975b10b40a0811a922b08b43dd44c7922a0a0c26387e90fbe2eb4506c7dd0c22325a359c7d5063e146c60d87e0898f131c42a86b30ee61fee30882a10fb2044414946b3898e215440d891501ba043c64086b3063e1fec428861105421f645428a0c8d670a0c0e280cf12aa333c5f182990ece0b5401d8b66898f24542638283038a1acc3be816105b20b541178299199e03bc0f146b38bba3242263c10f122a07141f780dd190232444178bad08320c7c4258c1b0ff621744338395034624b41e3809d013e0f6c2f5847310d2182c2f38293052e131c14e86b303e1324664081c501ba2eb418f8c1b14da324264bc1c512a223e2648c8430c220a8414981a317a5320614181c5008e14c40f5822f12a20b4a615c0ad188a30ac62d866e92d3057c4b44c2b815a178c57a83db18531a3c0604915922a2f163c18bab97561f6a5e1c3c7033e24b25d5c1a5166317b43f04915922a2c0642a881b0f222c14531ca630ee602b46228a9f953e0b6416a8a71846e29c254fc14d02ba19ba531c855148b1e44582881b01ba043c30882a10fb2283609182d301061a724eac2ab166125ee1c68a6292df17b442d4915922a25bc3cd8c8f107d25be44084091137226c4a6c9a505421f6424d8998913729b442446d98c0a26944878471163610d421d854311361b6248cc7b71102102453687aa922b261444ac5eb1103204c40ec61105421f64149891905a51fee0e2852f09f11b6662d86bf0c5917761508892827f1844150829280eb01d408f407781a602a44858c1480a717cc0298c8100ee1d5c2fb87cb027e20e40ddc283019e10245e58321008e03ea09fc5f300a61e5463387fb00a717dc36c813f00a6275465a87cd0bee014c3e180530bee17743e485eb037517762fb8cc700a7014c0e285dd17561b6409f85dd196a01dc3ac807712de1d54580881d0eb5177602986d90bea22042ee8846910307142d287ba8bbb17d403b875100a60714614831f1836210c659881d1091014e09f80530db217d403b873f141a1e3a26bc09103d906ee40e87ce827f17dc26b813f11021f2209fc5f709ae06ec3e386d913aa01dc3a180530f0204fc3e785dd125e1f0c3e6879d081216942978255185618743b18557112a1752440c4d70bee331a26bc4d7038a22045d584d7038a06ec36c80770bba1d6c4b78755125e33343ac44d7910206ec02987990f22014c3c480770e7e177448a878707fa25343c9851b0f1a2f2c189861d1822)))) (q (q (ReplayFast.packedGroup 6 0x85c273467b8cf61b8a3e8cb8f01d11f1e1e485e68f23199433b80348c1f220441a43a18e9620721aec60f08de18c2060c4010e9d01d606087e900ea1f4442a882f05532ccc14d827984d6027416982d504d2020c105835c838f0b644f083a0818309e40e3884110a61f7c03a87c70552030237fc605054e290c13583d313310aa63c882a9109e1814153889b14890aa640d8605054e290c135899905520f4c37f4a45854e2de431781a91961290e15385e716f2138431748ff829a268246cc58f168d21062f582788f230a9c204884104d62de405e80bf05a60b541058083148509e641a81c780ea071c3dc88d90f221f9c13c88ff05621f7444d87e691ff1f9c20488fe93432e9c33f49658a0625924a9c6110bcd071e0e382a7103a22561c8838f0c65071e03a88950f71030606081c691430fc42898315171906be23883f1179d030603a81af0f72236406085eb0fce228447fc2790fb922863dc87e70562226e13589a1133115a61b68568835f01d446c879111361e043cc8605054e26940d78b1c9137295c45047918bd62362184c30909b50cae2c7832a8ed7164c5a0862e845306c4514419d8c2203c663189028183030407887910ee623fc3ef40f19136102420a80c107de01d407887d70f721e0c3b287dd0faa0ac4238896912d623e4319819d017e09a410c843d168103c603a889b081203040788953054e224a078c3ef0ec61d7c3b58771054e11c443d80f110ea302c47c86330c1a183c11482689137226c3ef879101821dcc47fc81b14e1226e44d87da833b18c443d863309422f3c306860f04d20e740ce467382aa19ca44dc0c111fe0a9c44d48ff80ea1f0a060c07501ba043c47f84090182206c3e387910fbe21041538a4510a6266423c893f05ad030647f840900ea03043dc87dd148a1f9c13cc2b11261030647f840900ea291406087810f1e1e642388b1e8183043c2048a57018108a60d6827902d208a252bc2a716dd03061f780dd0f7e1f143e78471018129162f588fe941b006c187495394da1f1247fc8d9148a1f7a479c373084a132246cc8810fb522563df881c8d7f021434e44c7835228621a0c083098d09e658e86330c1a0e4452b419d835a1afa03ac19d11e60a0c3f4885511b21df40b08075038a254416a4075833a1fa403a889511e623643be885511fe3284191804705061cec07d80ff1772031c0c7809506820c1c3db82790e0523fe4318161050620441908bcb10960b5414c85ed04ea2e1442e48d9833a1fa403a88f3050623640e28a0d018e032c3db88ff0076311c38148ff85061cec07f817b10a201e246cc10f10aa0a0c39d88631942212c47f89531022011c46c80ff177201e40a581c105b208bc0f1495381ba143c18a8a9f01660f742f283c71921247e0c9892c922b2e0433f48f3833a2254647879a912b067441f486f89c61702428c1c11955201e5498af68e63055454a432b89ce178453d4279837a32020cec19d00ea2254195895304f232cc3ef4279838a1cc4141803b008209e406380cb0ece01e448a8942865722540ce828300ea330c4298605065620d4650832310de011c5f5884d0c3a157c3d688510a7223ca195c7df0e6206741418075121e20d461587730656011c65680cf01960c8c64f8beb10a2157c426432b909e206c403832106562f2c420432b815a143c18a85cf08ee247c013832b065a0da44bc84e509d216545c4491f8b9e0c54287891f01662cf43158b2f05a9247e63f891f01f9330e2f58cc299670a0c6594cc3912a20d2659cbdb01fd32c62c487ba995709140f14a0d850603e453188de912b06741418075112a32ac4a98a0c9957067403a87e319561f74141847107e6173c3ea8727195a02cc06583db193e178c53d87e4995b011c14180fa995701d46504ca38a5623c24a9c1c50506033c4a9895511d220b417a4ca18506023264fc0470a7209340f64c97808e2fae182853706892f16411881c9787007c07d49d587be0c5440145cf8a1e0c542e78bea8a171a34058419d838e225428587e30f0601d406e89d50c2217ac3f38bdd11d610cc0cf81a5079a24b43f0830b0136027c38d8297039207bc0ce4a1d82620f6a4eac8950fb5226e44989d4912b287444a889a943b01d406786d907d127563b5881c818318144878c0513aa2f0c2a180c107b5142e28581c7838e1f7a4f0c0ad188925361828533067d023606780fb01f2023446f450b978a01d444a894d0f121e6428582a10f1e033c50e83e8929b22042f6894d1941142e302847107e6269421d8435055230144ea8595117a05a416c84c7810e12921d0c2370cdd01de386859a80eb01dc3f48855098e01d466e884b10c60fbc41f841510222a7c1f78863107e1054408831508da143c14180b3019603bc1ef83dd167a11cc2f284e90352218c40883150a1e1cec41781e303d208bc12688670a760e84285858b09a20dc44f082fc953f0c54236850f0506099406e8a9f0efa058405682d5053209cc0d484e90bca13341ec83dd08e6244a54fc315105e03740878a9f004e0cac1968369192e32761e3809d07b9325e4bc8c91925a32260c984e89903078c1228c2984a601e254fc28314c603d40a5816f15a2242a03bca9f0fbe131c4278075050601dc05980cf019603bc6148415106930a642083ef0e62201c287831507ba) (q (ReplayFast.packedGroup 6 0xaa602982a897e3208c089c60b053617dc135829302460b5430e861f014610a40898bf0994b0ac4149498197ee217a2bbc56d0aee002a446c60b111922863028ca48a2f157c28b84d8911f17cc28783151301177e296859f0ba5149629285f503620c54450886d09d611cc26685df04da086c05e888e93070c144c14c5191d6182c57e80ab0c3a158c36d8429052e31441494d07808e14c40f44d058c16014c4758bd70c3a0dcc36d84d31a07109c2f34b738c46187c303843916e532862048ca0861314dc1844963885e258a4a9c05312a53406119823b0d05032606483ea911f00b44474bed8bce24261e383c5164e30345f640c384da09a409880c28a9b338c48482930c5e15340ca809f14a133fe67182b112062864484862f013a064c52941e183c20cfa60ecc1d18e232ec1528cea99772bf421c8c71117a2d6c59542ff860e0bfc65d4cfd8352257a67dc6ad037133e611d81d8833b0ac40ce4aef8c222bba67bc63f19eb08942aa4b7f8c16179a015c02b16fd2ed65618bb4952b144c54a4981817625b459e898107bd33ce30787e899e30ee42ec474d854216de30285f1133218bc169890f0b6e1d323a9c47107bd0e861d0875294db0a9c5364c47824e29ba15ac61d0c3e0dcc623870a825f0ad4149812f0c6133be3118ced88761b5261ec58b187933ae21c82d305aa05345ad4ce998221874672866899cf014c305898b0c3a068c4968ce589a63382671c2b3052208543174b418c5a18cc1068b40997b06f45f548558a6a21525e1c0211785320e38b85030e0d2096305882498af182c148812305a608244424ad5855e04cc5c44ab98312312403a486d8bea0c5428784e88f5b049c641447d8f3a21b462b85f70f560fec05d87a50c521eb456584970c9a1ecc1cc8c1d15fa1a0c37d847d0c3a187c2b18ab915a9315e3d4886d19c6193424284050f660fa40598c56995b0dbc26c4c578f4a17dc1cc8acb183a19fc13680ab03261992511c39118ae166a436ca230f391eb643687a50f5a32b444c486d81ba21b43d287ab0f5a02ec0b38cbc95970a945654a239446338e3d6829b1131338605085e694471ea4511879d0f560a6c4b64cbd81d20b6416a807f05460a944424ab9878a10941ed447d8bc6182423e83da94471e7414d815905aa1d840a584571445282e2428b2316162ae45058cbc99bf15dc2ed4cdd81762122667c08701c603141a084a70d22109437c847e944710145114a2f8a720ed42088457145d332e29c830513d522462bc85351462224426d830b00952cbe5f08b2f03c93326059846b07bd27960e289e4998f25cc5a44cc38daa18245b84cb38c1210ec4454cb183261982656caa9072a1aea591c405164528be4828a2e820f1234083424d849a09540068005001e1bf201cc03900392906520890699570e6c2dd4c9f80f226b42d7863e920f26b44834c9b82760b22648c0450685282e3268a0a987319bc61c8884991725b43e54c818a12139a2d8c64714bd154e2a982270b61318e14d87ce90a71dec22d885295e3205c45e49078c9a190431f8489191523fe2b286228d3f2f5c3d74381950e1814415430d87020c3216bc5450bcd05b62f4812882bb0c04631412982ba1dbc640816d08ba125c3d481291076241c52f412982ba320440982a1092e17c41698235025105b641e860505ae05741508c81092e2bdc2f8816c85af0b5c0ae876f0542320424b82d3047220ec4838af10f510b5e2f88c8102ba204c1508497107a181416b415d85421a7c41b881311fe17c416982d502ba0534442820f0c2218ba57bc5f115ed1a7e4098a7082db18bc16982d5041e020c54482410d3e05b2647c00d000a1cb2640c5f10c520b3c03a874e98ff09a413581b5036625d245bc3f5116d318e2bb84da8e9b243c4d28373084a1d32623c543187b132c27248818bfa220261cc0ab188930b61a08884985728341e64c23884a0f141ec4bbd82ee2ef211bc23716552bc62be8af09817110430f4bf186e62c5a2ccc50f0a0620220ccca19121218bc10c854d0332166438ac6af0e292fb62b284d89603049413541998c22066450c48f3825609aa094cb0105aa0b4c0418128912b0e3c47942298c0208a23b5c8950ed524762fa891c81e3014c07848a18bfe228235fc38b0d7d15a61c58568865717e419548d98bf2236237fc5fb0dfd27562ff89d4975b17fc6114507800a2eb2114c50704512fae0078c80944b00e45124bcf80a630b25d3c05304d914162ff8504971b061c61c49f58cb227d25c4c05304d52e162be8c3c941b0e045064819844620625c0c04103c52de629081d896df16f42e0836d07552d1e11e8b2b82ba0b62536cb2b14da0b52599c4cd0bcd2cbe122807895ef18143178af70c390b5e16b863092b3033c4ac489b97e2210a0a8c151113523fe16982d5047a08d447f4b1f8026002c64d4b058b061c8a094c1290d392b360a88acc958f2b245634af78b6e0b4a0ccc291033206e254fc05702392a5601781d894db049413c42d7960a0b5409482d6820b14e41268a5703820792068c0d1020a02a252bc539049a2fb403c4a45808203fa521c6050c5d247627e831307b9234629c88d09137058c33f488194322474317430d80360c3242ac5790bb5034e06983e890830db42534385870a08123efc57b0c4d183e30787da8dc7) (ReplayFast.packedGroup 6 0x1a8e43087570e2a1ec43e586a30f2b1e545598c66901729f45c446a38d2e10f4427828d03761f8c0c580530e6a074c14281df03c6221c07c80410abe02cc03c826d040e064c35181b88f6321843ab87150b6a10f4427828d03761f8c0c58281144e218c4c08d188eaf1d5c3bbc43314cd1d5e4308697087a213c14681bb0fc6062c029875710c618143bb8cff0f951dde035828d03761f8c39a89bb13f51d5e328848909791c560dd87e30e6a344a0ccc43d109e0a340dd87e30316014c39a81d3050a0bbc14c89bb11ee1f2c0cc88628d2f0a3421e8697109d06ee146843d109e1a5c550886111d610cc550886103761e5430588231526048c38a8117038d1c5638a885f154221845f887cb03761e5414680dd087a213c41187350eee295452088628e2b2a844308bf103761e54305828d01ba10f4411836304721484446861d053a0a7c2ad8cbb05b21afc53785c1158e1c542ce41bb8eae0a3421e884f03761a5e209883883772a844308bf10f961ec4146843d109e1cd40dd86968eaf2a844308bf10f960a342c9874d10c51a5e1418bbd03d207b410e8c2883772a8443081bb10ae2fc43e588230a6a217c3a6888d10c60a7414f875719761dda0ddc4d111221a5c405883915422184305828d00a6208c5f8851b0f9618740dd855d108a068c2698bec8d2f0a3421e884f1072104c55088610c161a5c0238bf10f96328419188d1125e217a448cc670f291d5e21e884f051a05fc141859301fd15365eb8439015a2dcc0d1844111150d8e15082db8c22014c2a6428d9072335c3ab88bf145e217c16d87e311220a24146836310ae182c4834363821e10f44118d0485b70b6c42f8aa1145e218216dc43d109e0d8c16d818511f21dda1b1c9b310c620e421e884f086611544d2886085b70b6c21e8a35109d0b6e21e884f107219644d988630b6a2244029873505320b6c20284c3077626ec3e5828b03a618440cc42db85321d5c21e884f107219644668735108a0b6c44b89bb19150b6e4228a0b11220b6c14c8757136610f442786590e6a052424a8363141201e41dd89f50bb225b43e5827f112a14f2505c2990eae0aec6454a09845a16ca4d9c43d109e196441c875713660a6415f87cb141625b442249b3887a213c3ab89b31412061445f49b3887a213c41c873508a6111c64a85a118aa26cc2b887b0941310f442787351411224641c88910f2a1d5c4118a3d15c61f8a51eca3d10be1d5c45f843d109e19643d88259169528f65178cd6920f10f442787350a6a1d34431890704c222bc51e489195422184448885f145f1d5c30580af087a014c411861d0c3e2bf42b186db084e179c0cb8c5091232d043f18aa110c220e421e884f0e9a218c3d8875710461cd432680af0eee28bc682889110ad2e36150863096831d5c21e884f16821ec412888bf169706141784b41907210f442786590cae21843288863130232e2520c90703062902560c047019e1c5c4718c4894cf23ac43049718c2233fa4b4c28105ce08bc4b380cb01ea25c413946318c2215322c9c041162110f641c8cd70c622acc42f8857086f182c49741af874610dc0d78471087a12944b4814f0b262d042e04a5980a623ac305843b086a2bf42f38353032e133a4abcd1515fa243c311843b0dd62b0248ac29f053a245447542d1846a0b444ab8b49086a04d445e40ed989203b44714a2d882a325a4d5c047050a07b238bc40f135518c668c86310d2f06943ca463194b2218431887cb145a1a5c3f1825f0b6a299c3ab828503a6014c39a82e905e2061c47b88630c221c5a533c6970fc602bc3bb883908c630cc3d84a599a32208c52c8757034602ac3348c1117ae32cc4754a5993161ddc51686970fc6097c5cb4a2d8c621f2c0e986970fc616d402986550c9e218443186050e2f0ac40cc46318d2e1f8c68c88230c621d5c38b86550c9e21844318605194d1c5e34b87e304fe097c17886970fc61c5c3bb863111f302bc3ab471784fe1cd45a587b08c631a5c3f18631057e218c3088735137601ec14c85b500a6208c1488ce3025e296431746318c621ddc34b87e304fe1a5c3f1898b10c2195466946318d2e1f8c13f825f02fa28b44318611171a14e41908a6704fe014c14c82bb11f218c4422846b019e30544748716971b1a5c3f1827f04be1cd468b81eb1a3626ec1388b8c9a371a5c3f1825f14cd345e34b87e304be1cd402089bb14cd30b601d81ec978b06f40f24ae195c2014c61b826d01562df244ac5790f611f1e02987c6900f2da44034697978a345c2da80531046218c68d86970eae059c055883905aa0b64057820d0eee2a5c68e88610c1623ac30e843b086a30e41a0807f01d2333c1e985e70a8a22543854697985a055434b4c2d85aa0a7c34bc839185a043c06e85b500a6208c68e88610c16187c30e8ce7087610d438585450a8e179c14b80a1020602c434686969a3b191c2318a5f0f6130b668d85b510461ddc4ad816111260a64106898b053e21840e386470c8211ac6164d1b907210042f5886119ce346655988569a2f208c15440f3868603cc19f4d158c1210d430d48c18c22230262cc4330aae27f251aca350f61055e0ab8c58835b25ec0d6826c9a27259c3d84d1185e20bac15e88da9a1f193c31f47178a0e1c5a686c283037a342e5c08b109a130a0c0638a631621))) (q (q (ReplayFast.packedGroup 6 0x6621b2c52b03310cde29881988647137429e43218a52066218cc52d03310aa626e836483a313740e8428d89fa0662143c4f7033109f627a819884f313e40cc41d589e606620d6c4dd10d506ae2d28198831f1374191412589ba16ca038c4dd0a7501be26e832080d321f40cc40238a4e066200fc56d0ba1003e12f85350bb5003617682eb04a20a2a002c00f000a003400f871e804309e45c4812505a9007e00f8023092e1cac2f587391a0a0a3200fc27d0046007c007800500420034057871d082603dc0a5818b12fe1c6a012c37b0781008e007800d000a1c7c34b807104fa17dc21e8069031e102439784150e5203740078005001a1d9c132806f004a008c00f872b03561c440be87ef050a1c844d88525034a067c39a8733125a028404e826d07b607542388703172a247439b8589132106ae0388069031e102439784150e52003c002800d0ece008c21f861f0bc21bf40d5819f0326068c390886d0e660a1412889330e6906ae13e843d087202b421f86230c3e181c0078005001a2f7438180250e561e844458525034a31c439a8733172a1cda038c18f04fa17dc03a800f001a001438d843d00d2102439784150e521d9c132872b00e21c8414385250e6a009400f8021034a1ccc07a8b950296319439b4071801e00140068767087a09f42fb8069031e1024397871b10ea105439480dd0e56074c2f5873904f20a8c03882d912b605a433f866f0d161aac0588001013a32741368315037101c60e9827d0046007c395822f0d76079c11e83a500fe13fc39b832d0a5e01c20c7c00f000a003438f85eb0356003c647818f0e5e01a42038729087a001400687670e7206b4154843d004a00844b984a285531cac30c8ca7051906b60558023003e1cac0078005001a345430e8623035a181c21d87370dfa1b546228ba90e421ccc12a8c5e835b00940108cc68357003c64780df001e323c073843d001e00140068767191e09f42fb826b04da06ac394818f042e01a421081ad0e42054c0b28025004602ac51c81b30e6a1a1c60d87330a3617ac19689c90e7106b613e872b005e2b820d5c00f000a00340c7872f00d2101c38f418f801e0014006827d0bee10f43b38c8f00d20f3c20f841b017606ac1ed81ad031e03a20d6c00f04fa323c4b6800f000a00343b3827d0bee10f464780bb00d20f3c20f841b03560f6c2398879064a0aa439a83190e4230dc0d64319804a008c66842a9801e0014006876704fa17dc21e8c8f017601a41e7841f083606ac1ed847308d621e41548703063230fc136872105320c94395821709c6229c03f80810b821cdc29c83cb004a007c1a186410b96191218cc27d0bee137c13641ab84fa17dc21e800f000a00343b382a90e060c9405d83c712da09b414c81ab08d611cc1e88319186e059439080e900fe020419b8199093617b4641449b94422cf219bc069004a008c19b8c1b0b1216943998c3b0e6d0c6610b827d087a1cac33e8675031e03a45be8034831f126c0c741ab84fa17dc21e896d017609b410b83c7001e00140068767064a0f7c0d581b103660c6451c87910f590c660b287d08357085c19283190da61abc0d58193037106ae369827d035619c219bc023066d0aa6192827d017611c44b6875307b60adc15c85e304da2c6c27185890e6a25ec4db8c370a621c820c7c5eb11d61ce2038c315033101a6007818f191e00140068767191a1cbc13e85f7017601c40378069119e17ac2f687390e6609b4395860b032633a20c7c01f004203dc5e1800f000a00343b3806f00d20aa4388818f050a1c840d287330bd2262c39c42a984fa007c01080f7001e001400687670e5605f4154871a8d2f17ac39c443d804a003c0028021001a0fbc21e876707e60fac397443d87de009400780050042003421e83eb122110f634b843d0e720fbc13e85f7004a007c395800f000a008400686a30e361c540e98a6d0e0603dc592817f0e5e1c441fb854d0e52325c39947158d4609f41f78265050e2f0a351c3ef003e00840c580f68d2f003c002800d0e3d10f6007800d000a0b5e2f5871e851b17b4399427d801e0014006871f0bd61ce414687270c161c94011800f000a0084006827d18020a6416e82bf05021cec64789a5015e10cc4708710851b0a3439c82d70c161cbc0078c8f001a0014488861f0c3a1c9421e80ab0e421a5c3b388990532280a34bc005001a003c057871106e617d4034807100de233c39280250e56125c68287331842260c0cc8729062a143c61186db12f2150c272443d8e562b8a16bc73900461c94010860b003e003c002800d087a1d9c30e861f06e610d416b87210506078c579827285af048c029872b16d2201c54988bd01420b5a21ec0230e4a0084167807100de10f4165827c887b01a4038806f0e721c94467843d16221c8221ec4130c16007c395800f000a008400680f7029605fc0918a93038e1c42146c739001e0014006871f0c161c9403880250e56003c0028021001a0fac5e583ef080a101c64783ed0ece1ca42358963015e1c4430e861f194e1bf42ab8373086610d41468727023e052c5a487370e1609642a081f903f90a36305861f086a1874395812311322aa45c3829d068230e20ddc01503f1066641c85eb0f2a1a8c42f828d087a213c0dd87e30cb21ddc34b89230776218412f860b0331) (ReplayFast.packedGroup 6 0x1fa441788a10f120c9437d881d0a36207c409830b0baa1e9240ec7e905ee0ff41c6838b06511fa640987e910260e441c5851b103a209c2dd88d18abe234240ec3fd0df622843c4837b105e204c19289410fae1eb43a5881d128f0c7c27849418df60dec12f85eb0a56284c41548a19142204a49ac611150d23462f5882a914317b40d2881e903b0e3c1c58409094210cc1e643f587ea02ec1ef43d987b2179427646fb90261bec26287e98bda207a3e5c0530c591bee02986fb103e140c27647ad88022a72389c2550f491bee2f688128b730fdc5c544ed871a0e4427242418802059c54d82d90482188c30f84a70f9618241b685b90e1509060b3840100a62a6c05582d91132083421d843505a219b41a9888b12f21bec3608713032609042cd805d00fe0d0427680e907ae11fa168c401072a10d421d816715360b6444c8cc305a22d6c33c80350f591cd621a843b0802059c54d80ab0a82238c443468190b6183e0d2879887432f5c677439d873a10ec25342ab85621cd203ac07505561f9c2f58cf280eb0aac1d0877300ea059c3ec8868874326142f5860e80eb1dcc02980750e9620743ae42ab80a601d43f482ab07421d72155c77308021fa40b38053153602ac16c8899041a234449a8605134a0a9c155890f114210d421d8c390e160d0403f854508e203a4062868f0d02179a49ac93511a21dcc3f4816700a6100454d80ab05b222641068c39068201fc04380e9094e10d421d860b0536221c4718ccf0a8a0f4c2f349358ee61fa414f889891a31dcc3f4816708022a6c44c8afd072a24523f4c05300ea1fa467987d70ee61d1405589a5121e10d41b988d111c62f5c59848e3936a1c2a468c605125e2cc2426c62f0c5a0adc4f7452783de149a030c0e9151a018402e87ad05aa090a41ac2a115ed0916129824500f1206e43181c1128e238a3b9c773128221323b9c8350ee6234440d860b0c3a15942ae80ad087226d241ac835126a2344087881b1a0917562bc853513d609540d585d50bda2dea010c053004115360d1854d125924f629c8bee83ff24f40ff495d8a2a157c30e81a30bc2136405587cb06de2f1a4a0c5ed106924d62f6884c9267145430e85e109b231c44c987f09253061c5224925830e1fba491c87901e9247602081ec922f071413f899d10721ca2488c21b0b35241e142817d05dd2406011873a91f306ac31f48cf919e23de0ba87d081930c7406448f588120232478c1ab0c790a1e1bd828691df101c26f48ed87961552473c37b0caa097c2b783cb0ba5239602080fc91c3286448181b9016a2a6246dc4c500a605344d0829d17620b4a468ccd510690b262c48193032e139a0a6c29f029a0b5210fc1ab06f604e20a2c1ab027318fc31e85d31652052410f88230591035e06b814502720bb2467c8cd05d20aec43148cd85020bac1788263107122fe0598b8891730a1416f827b10c1177e2c78509062a2d5c2ef48b580a62bba456c2830e511e4614181c50f21141e28388a7819601e244bc2831a122ffc588887900d6331244ac0bb120522464e38274800b0014688488d800a2b02440c00512d103b600280ec90fb001455c42ff800a0bfa43cc00512f921d60028b2e8e73001439c486b800a295a082c00502091b2600286c88e3b001438e4863800a31220e5c0050395218600288da90bf0014502452d800a14b242bc00514e5213e002896685e700141794845800a23921b0c00506c10d5e0028356907300144dd4093800a024a411c00513591fbe00288f68fc7001447a4249800a0922110c00504411f46002891680f3001403c421d843a07323ddc0af0eb11d9e21f86228e0f0c5c55147038f7225043b146fd88ea2a242514017802e0b5c3a3401791d6001438f82f30866005c1f783cc802f001402984330e3e0bcc17a87bb0e060f342f687070dfa1f4430484350c3a24bc3b38557002e2c8c208864d0e321bb46118315035614c431e8249095a175a3e8c0ab0e3e17b43838ba917ae1b1467680050e3e10cc2f6870717ae0bcc1e686c50ece104437680af0a361b6c17c856516c91f2e5eb80ab0c3e188c30481a3189d1eee38f85eb0be21c7c36287470bda1c1c48780af17ae15944d280ab114226fc36d47b18a720ee464845df862a143c2c78bad016631f446c44f386f613ca2a9c5a90582190a26ec4dd0aa506662ef81988f2b2ebc0cc47919a0e06623bbccd903311d5e66681988e7731e40cc4739993e066239bc9e503311cd644081988e672eec0cc472f92520662395cc1703311ca64ae81988e4f30840cc46b38d660662392cca303311c865f181988e3b2f340cc471591720662388ca3f0331072e0e581988d77279c0cc46a3996a066234bc8e703311a2e3dd81988d0f24040cc44fb89f606622e5cc1b033116ce5f381988b5f2e6c0cc45ab96ee06622d3c9770331169655781988b3f2e7c0cc453d91de066229dc8f1033114c65c881988a5f2e540cc452d924a0662295c9ed033114a658181988a4f28ec0cc44fd933e066227cc4dd115913de519819889eb27440cc44f3916a0662278c98f033113be499819889c724d40cc44df91da06620e1c1c30331126e2788198837f06fc0cc41c98392066218ec31d033110f62d38198883f16bc0cc43d18b5606621e5c59f033107160e28198874b13bc0cc437b8a5e)) (q (ReplayFast.packedGroup 6 0x1a561e98694936f0a0c2c981ec936b1e3429a837b106e15741208ce6825b067c3df8547052e0a44096809f0ccd26ce12487a89363122431d89ad849a17624d0c05319ca2ea24cfc053099f0d4c40984cf19c12676029899f02520a844ce499f934a1344302805315021814212861d13230dcc4c8499d8c0a0b4c16a8083041e2a2449a498f87f620ca4bfc7db12fe03744c7812892ff1d3c3ed897f0fb6194c3d48a5f14ea196a4c9c44908b20b5a4c8c5430dbd263e2f4897f8e9a20f24a3c659031a05e44a3401f8796007a4bdc43b05f70bec365c6cb0ba925e60fb857503f925de2ba8b0492eb114c223872287430c541ee83df078e11cc33484f480bf017c1d0495d80be330a471c05f11c5008602f80208a9b017c2a6495780be2572495c05f1255236e02f88da926b017c61c41af80be06ba48ac05f1839244e02f89569213017c52c411380be044a466c05f1229201e02f88068a4b017c29248bd80be2422445c05f1a01221602f8a829107017c5f642b580be0ad2417c05f176920ae02f8d04904f017c623482580be315a40fc05f1975207602f8cea902f017c412481380be222a300c05f0c011ffe02f8b5c82a3017c0a847f180be2b323f4c05f13411f5e02f88848f7f017c60341c780be071a3d6c05f14e1132602f84c88ce7017c339416b80be05aa34ec05f0d391e9602f88828f43017c618478980be30423a9c05f18191d2e02f8b708e77017c5b1473780be2daa389c05f164d1c2e02f8b168df7017c53246eb80be2bea36fc05f0e151b6e02f86da8dab017c45e435380be0d4a331c05f0cc519b602f866c8d2f017c375468380be1b7a33fc05f0d0519f602f867e80cf017c033466f80be19f22eac05f0da913d602f866e89db017c3d044df80be2e1a1c8c05f0fe10e3e02f8978871b017c4ba438b8762130a1c0c1c50e290d3e32b8626825704ac48942d78026005400582d6869b1d4c4664349881a0f92199c17900f1073e2068a0080cb0edc0c684c080c712141f2405f9026014c2f6881f00be0e2c413405f869e017c032806306920d341c081cf07e62bc41fe87ff0df60c642d38935035620ba0e7c1cf0bda207c19981a50f110cce37d85d50ffe0c641c087a510560e3c1c88c05153620bc0a581ab09e21cec3bb85a7066606a43df826d102e02ec0ef874a839f26444138977071a1d2c20a8381069e0d341a4806500c6017c26f83f315e21bec0e744df871a1d2c27a84ec871b17b440f838b104e1bec1c08401126a20bc1c7838d063206ac2d3881707be0e043d687d701761a5c3df41cf86321a8c2d3831d09be08ac1a280cd039d13d62198be889db2b641c0c3810fd220bc326899287171e944158391071620721c0c7a50bda207c1c084ed0baa1bec4c887ff104e0ed40d287890e2613d44c746c5831603e2276c34f069a0d24032806300be17c42fa897b105d0e062f6881f0702140c26285f309d90e063d2899307020f644bb8319076a12e426084470d8a26a42d283cb0126205c32185f5131d0f661d8845309710e064c987a5071e0e341c583ef080a104c20888170e961ffc18f85f512fe207c28d83d907be0e0419680bb105e00bc3df87370f110f6628d83d892ff25fc2fa87a50a5e263a4c9c82713231e944158391071617b440f881d8abe20724c7c381105d260e25e8095097126062428b0a92ff143c1ecc5ff071e0e341ec497d876a176a4bdc48515e125de2ea87fe92e712145004969890a18f24b3c4b9098604f40c6894780f21f4421e85d89283105c0c584c2926717f44b8484d8bfa2132495c55f126518063008c7e8b9f17e42e745df8bf2177a447c60b05250fe61fc888e92531844671412f8c2204ba23ec1d308f923ce0938b008b7317fc2dc48cf8bfa23ca40dc28510351d4e14088ce8bf717fc5c543ff8bf61d4a015c3ff0055234614289288193103c06448c18bfa2302446c2811119001613f80048aa7193c2a9487d80da21f23b9c53513d5196e22a8c8680eb195403a4497892e196a32ec4970cb9106624b84188843125c210441b892e106a233c49708cd197e24b865e877f125c1df43c3892e0f0a1dec4970779124e24b84928923125c24844c189821dca25dc4bb0ee512fe25f8772897b12f43b944b989721dca261c4c30ee506260c48772831b06343b9417382e61dca0bbc1770ee505e60bc8772890312043b9444b88961dca224c4490ee5111e22387728317062c3b94405880a1dca206c40d0ee5102e2058772882f105c3b944ad895a1dca25ac4b50ee512c6258877287770eec3b944af895e1dca25bc4b70ee50ede1db8772876b0ed43b944ab89561dca243c4870ee5122624487728907120c3b94485890a1dca1d8c3b10ee5114e229877288b7116c3b9445988b21dca326c64d0ee5115e22b877282ff05fc3b9418383061dca22ec45d0ee512a625487728cb319643b944b389661dca209c4130ee5115622a87728ca7194c3b946498c921dca328c6510ee506160c287728caf195c3b9441188221dca450c3cb125501d6323865300e91b1600a801300161b1240ec5150b751a8e18e82788bab175428f8ad7102617b4468881e8bab17543b988a10f120c9437d882706f61fa441786a3128d1fa602989348bab014c49a85d48f4b17ac40945d587fa0e341c587e905ee175458388268bab) (ReplayFast.packedGroup 6 0x214250479b8cb2062c1774739854e008239ac27f0e511c5e13f8657000a27740bc886105d11c1e13f825f0e0e196417447078cb22772336c66d14911c1632c88c68dcb02ec05b84f5071a1b4438346bb805233e2358c3b502fe105c261453d8c2e14f2350c61d0bc2181c30484d90c4602b41b78753178d14f6434853d0b6315942ae855f087202b4471453d90d2068c2d88811125614f443345b18a3618742f086070c12136405687528a7b06943cd88690a7a1536057875c8a7b03743db81d3107e02b4665854d10b9137e2a2854301cd10b62c480e687270c5464e892c85931c5c067887d11bd05161bd81c50b3d01de34b807681a3031c53180d100f101f62af8b4d0a2d0186030814510760d8c41f82c90f1a08e416c8a9305a60a7c0cf807d02c61cea03ec2c90f1a014c0a2883b0a42069441b819f04720b4c14f87c115260b641c98b4700fa31d44968ac70c162bf405086af0dce179a1c9c83709ea31144f080a118ea242434e42c985921d3c168c2d105320a6c45687c285a30b4c11780210f8607141418d0a8593051441d82d10f860a6c16442d183a6051441d8a9701560b240578299053a1aec1c4883706ca1c9c63a8afd110e23ac2ab856305a2136c36d842313761f4c180831e87132ea43f8839309e90b2605582090c160b4c16a8c75046a1fc45d4883684130a4416982d5015608240ca86690fe10516164842d0de61f0c3bb878d0f520b3c0a28579156905160a2802315690b26164883d071220fc0d581130f8618f424181ab0a621ce41dd89b30f5227242eb4389859220f430585b500a60a844ce862e85930b3c164897f107d0b2629e814d956e1e32073c50f1671018626f85b5029a018454981a5033e20dc63a860b11d6221c1b9812d06a210a42b382970e0a1ac40f84061829a137c029878d01ce20dc28184c503461ea4030880307122b7c1648b8d107d0b263c680e7106e140c3d48629059220ac5eb824085932a5c05584c5107a1a842d8865b1826059c16482d4871304a444b883e80c320dc3d482550a7201843a781291361018629c87a904aa16d406e80611392176c4be839b075e03040b384a70fa61cd435040e78712039c49187a90af225f4372842c9247039c3b783890a6a1d3c02389b7107e0a8449180210f85248e1418ad3185a07ac38f81c1018e248a4dbc74f0a6a27d414d89b70f8527d63a780470a6a079c4db81a912be1f0a073c3890a6a200c28780e70e9e0d8c4d8c83f136e1f663e186f385360082073c8030a6a16d456f87a900c215e43b988550ba60bdc1cd8375065e1f4c07385a10fb220fa1c4c2550f51053626f814d13620b4c16a808302221bcc1c4883e8de702b45ef80210f861bcc4e3c209051d236e28188da936302b45ef814d05420a6c14e883f0f861bcc03d823716221e32379c7e90cfa20dc57a878d0a6a1ea412a89b689bf137c3798c75106d0b260298299053a19f433282c90c7d1bce41d8a7f107e137c41e8509034a068c3d4878d1362236c379865b0e62225c39d82351551225e3b7874f125a225c04e89c693632d1c11e876f05b21f040b187c3112e1d3a379c83b034a1e343d481a3098a29fc41f84df107a142446d876f184a189c2ab858309b21f4c21186f30c2626c4055809d0e9e225c4e3cbcf0f8526c64968813152e1cec1b482350b851bce02981230bce02843338665052e0a4c109867c8d431ea4219883d00a6309431385570b0613643e9836f0846111437886f3175219b405086130bcd137e41d80530c1623ac443892f02460dcc40b829d136208e411e84df0cde109c3508bb2936320ec2848053110e23ac1b9881705361f0c14e8299138e10cc305812315fa29fc41f82d913622aa40b186db0e76109c59949b182961dbc3d4883b00a61d3c4d8878d033e24b4050809f0bce0a5c0f886b700ce021403e89e7951617024d8c2831a1219044a18963153e1c7a0c1c18300f10cce2058332923b120c4784587923a01e2295c52b035631842ec858707761fbc35d453d86f614f44788531090626c412689e693df112422c87d2890f05e424384c086670ed424280650aa60ccc26049058a7224124d4c53904be26a24f6c07b0c01173e1fb84710b9d277641c818d0009251612a8944938f053440f829d103926d61cd8b4491630a643f7887b077606ac2eb413b8276271a385c1b1143d092612485d68d7b05e40c6807880c3108c167883b00c20a8405789ed0ede20f422889ee80c3108c41d883f0d7a018441b86e5090620dc54b80af015631d4305861f110e0dcc38582990c811b963d48167015631d454b82d5110e201c14d89b48d7b23c447c88b1090501863d4805301ba20ec28184c50dca03040b382d9015606940d18bb117522a5c16a87d70d7a0a6c03f8341189603a44ee80608dcb27d422586e493eb02bc2d8882b107927be41e8abb0c4e20f24f6c6050fb6243c30f83730c0a17c416a82d3010618bc5448543041e1b52377c4450cc61bba4f3c3b1077601e43e985a30ade174a4f2c3bb098127460c282ec939315fc2b887d2904b1f0416a80831049271e1128078937f06a459f81e292fb14e44be49bb890a19024dac7c30c521e3412a80530b6a26d430589b70e9e03040b380af1132187c16c829d053e10d421d80ab0fae238c1a0807f01d2151c2a282970bce))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac2d8861c867b3274658871c82c717ac19e4159952e02ac0ac82090c2a0b5416981630e76199c4e343c58bda1eba19ec33d0f690d6e057882a867b182c05785ed0f5e27d441541bf866e06fa13dc64d11f1098628689e283ff104c36240a5814a02ec1e440fd8ca203f20f4c65901fb1af417740d1880a0faa046c27f057a20e4430899a80ab095449e404d863e0a3201cc3f70bbd006e141801b011a103c01c806f038a24da01cc01b009a01541418955038200e2026c01b019e0234204828311d21c7c00d80cf050600ec5b3804d15a20152046c055011a052c568804c811b015400d80cf050603f40238041126e07040e28079029201bc50040559296006a026c01b0506033c47480ed009a1c6c4aa8a0f011a07040e2840f00de00e2026c0ed019e0a0c01d89f901f500e614180cf01a202a460a8141085e042a00dc01b037a12dc3d5401b807201343fd82830f56006c5e88b110082094c02a8007061e234c188405586b60dfc02a81fe80371eac01c87fb0506164c179801b03c6286c122882304f5006e3d587fb0b26006c01c828310a201340e281e90ee221e404b80ff17fa0cf403841e98f561fec2c9801b108e0714026884301da1f74034c8db047a2cac46d401b8072006c17b804d10860a0c12a8069127a077426289d909b100e625683c5108e0dec29c87ab0ff609843fd862901da1f7414181e91036164c38c877110a2015c01c8096878b1eac1e281c5096f1fec1418bd10b262c446048a1b197a1c621e2c5b5095a0134038804701da1f743fd8283162201ac65e83c50e32013c01c44ad8ff618a407687dd050612dc588806b008213fc3d58cbd17fa12b227fc7fb1622010414184fe896f1fec5888047050612dc27fc1c5111a07aa25bc047031e0d1420a8832809b01343fd8283008e14dc0f6888d162101363fd8283009a06f42c98c0917d61eaa026c31f0e4e1fec31480ed0fba0134256c1e90e31013602687fb00760c7c39380ed0fba0a0c40d877109fe025e1418506809b00ec18f8727050601b404b884b0ee221e453180ff063e1c9c4258771009a01b443c803b0ff60a0c20c888d0fea12dc25689af0c81223612987aa812f0c7c39387fb01da1f741858a2510361dc201fcba1012e00fa425c7fb01da206c3ee47fb8ff603b43ee884b01ba2f4a3fdc0ed0fba1fec425481b80de0a0c40d888d12b2224a446c40d12e5206e588883300f6236c5b044ff90a21eaa1e3c5f3062a0fdc1ee83c70be62c3459e82190597064c62541e983d213fc58882ca8fe3247c38e42cb818e026c076828304ca074c41f8ca10152212c38e81a9032609cc6258141040e0b2a38ec86d0a0a133433044ff80820f16063828309fe09da0f4c1e901da1f540638283078a2044376cb1104ee010427fc29911f90f1606380a9020203b409fc13f0fa907a640184ff1022164c27f8811078a0a0c0f481bd0dda2c4438e830b003a013c3d1471d80e22ff43d141e9878a0a0c0f485ed00e113fe07687d5078a29fc40643c5878a13fc37642619a1a098458844ff81da1f542f987a304aa343438e43c581da1f542da81d309fe23142f983c50e3b2e3440843c581da1f54141803b0f4609540f181c10be6077438e87f103521314273858901ba074c40183c501f603d4209814b19ce0b54407829900ea18fa1e2c8050b121e8c26280b3019609c403c804f003a0bdc26c890d0346191423583db078e0f142f584ed101d1c7601d82830e3a20143f8cca110051c761f783f3177226c407f44ff850622746168bc50dd9077614184ff0a12143c281880d1012077451887a283bb00ec38e86ed018e02a44c38041050607740a081e5038201e20eec283049a0774604471d850606f45e28c090499092e0c5841301fd03b607680050496206a16fc3f7062a143c2f98b0c81db03b416f81c110c60a0c38e80fd0082077441c82e68e3b0b7c0e088630506032c138886105cd0b7e14188b903c6010441c89f681db03b41f7871d05061fc420686510cb2105c20982df05ce0a6444688031076177c41f488d908e29a442547f181da0a0c3f888611172032c0ee80f48fe31fc438e888d01da0a0c1738839057e010424b81ed0bd201c23f8c0ed0506097c3f888390082078c13880f4911b0a0c446825f1279223644682df84ba0b7c3f1488d882a2234023871d01da0a0c17389ab03c60a6415f8537035227fc535883e93ff211c4258a2b108527de40d82e68e3b0a0c0e2871d03c6010429642a18c220a8410441ad835a21944d9c5eb107506b630581ad136621644fac61d0aba26843a541ad907617b40d649dd880a018a0d6c1ad136f20ac42c41ad835a1eea4d9c5ed107506b641d85ed0359077e0ef8177831205dc03c41ad835a2164400853b105506b641d8413035a115c0bf881513ee231c14189b28e4b011c6508a2d031e1c920d6c6f30f9a1de441d8cb7035a14ec495c5ed10b114ee0d1892a835b13fc0d680470a7526ce37987cc9363062403c499d876e01e24bfc63d0c82208c1168c9a925716c435041bf837e1a8a491c0b3174d06b62f681ac82db17ac0b649098822237e1da84c286e318741b882fc918f105c4ff42a7854e16da456c5ed0edd225e1e380bd07b51fc614287f090fb1b442ea47f184be0b9a125c24b10c5021604284a28f83011c20a80fe810b) (q (ReplayFast.packedGroup 6 0x622dcc7750b7210dc3bd45b98bd61dba2d8c64b04a30a1400c8251131a249417845938cae1576178854b84a200622a4c27f0d92261229dc8370bd6216a298c6cb05f914ae20283e48a531e3c39f8bcb0f19145e3a784050ea113c61bf8696884b1094253447d88de2cea212c425094911d60aa81690cf90fe610d86e2843f085c0db41398a6206ac2e987d10271072629881ab06f6087c43085d2833b10140ce418382e6060a026c1c90a5201321f3c61119490ae64198b150f850aae30882aa84c314242c785f711b209ac1f38632844317dc1304065881612144dd80650fdd006600c87a8826f054c15c813682f305e411082e8849b1af425e84c3091226720b1c5b511ae14e42e940198b6200642c987b2803317b42da801902c61edc126879f0f5e1a7c63788d70a7226ac3a080af01561d845d4847d0c161d2a00cc5eb0f6a273c00c87a282c7058c499879c878b1814487855d0aca26944d084d31a0617521d3c55f0a2a2d921d2c4c30c7212ea1cfc64d13010dfe2a58548806700cc5bc4137816e233c23a8136861f0ed4260424d82c61bcc3ce41df87a219120bac8bf01e901f62dd820f0f4900662f587b50bda1ebc00c84370f6500660b1879d0bd61ed400c87410bee17b43d785b500fa15942ae80ab1752134c471888d01a3179c213861e80fb221c3da40198bda058c3ce85f701a201f43d9851f0bd61ed41928019063e1eac3d7855f02ea093420983cd05ee145c58785e103be16242dd839b073e0e9c42687b7083e05dc25d86370985077e20981630f3a17dc0ea828d0a7e070c0ef424d82c61e742fb80d100321eac03e87b30a3e17ac3da81750abe147c1d185bb134e083c48941f3874616ec107832d1732075c01886750cde02fc0f94175898a141418a8517036630f417b83cd117a104c1ee846d017a1d4a066c4d9161e13142ce407d8bd61ed42f687af0a4a058c3ce85f700321eac3da85ed0f5e034428d807d0f6e068c0d2877f064a0c7c06e8413079a0bdc326824d0f2a1d8418a80ad18a618d203ec1a30a3618144878bd709a6220a02fc46b0b7100662f684090f5e17ac3da80190f660f3417b85170bc224ba00cc0d10f5e146c204832500fa17ac3da83cd05ee2834187801902ea017c27880cd02fa218c3b0887f17ba1eda066c1630f3a03dc05980cd10962e220bac40901a21ebc28d85eb0f6a0f3417b81630f3a17dc1fc839b06520c4c1f28485078901f620483cd06ce0d6419280d10f5e146c2f587b508120f3c17b8a0d06fe0dd41fc805f00fa1ecc278817507d20f94066806f0fa2175c1d285da80fb146c03e855f0a2e0e8c21a8b0f098a0ca42ea86d1063505d63da84f10a561edc2498bdd02ea050c08e87608a57123c43f81a500f223443bf44f182c61e743da879f0a761ce43b0824d0f6d017e0b1879d081203443d7851b0bd61ed42fb852b09e211ac32e864f17ae27d402f879f0bc2178c01082170d6119763da87b300fa2d2421f814b0e4913c60b1879d01a20c941f483e501660c4c0378b8906520a641d184f10f6514ae3da87b70cba2f744a7876089e306ac32243f989e20fe425d817f0a761d821fcc1630f3a11ac24287b70c0a2c743cf865907f113c60b1879d0bee12e4261846b090a062c3db8bbf0f3d034606885b0878b06743db40d181a20f143db43f9925e1eca1e2c3f70f560fbc0b1879d072717dc0ce40d18f520fdc3d584030e820ff41f7832502c61e7424283e500de03443d983930ca21e7c48a876108ae05fc1e684bb184e022c0904393890a25a420f83d102ee12f42298447149d0346242864d161606ac1ec8c03149d017e2688c6f0f52017c0b1879d064a257c5d3829901660a24037850501a21eaa144c64d03560dec32184f1090a0c7a02fc1630f3a17dc3d48c7b0bda1ebc4eb869f034627d45d4860909da017a126c1630f3a093414481a9113a257a144c9010eae31ba126c7a302c61e742fb8289021e1ea4037850f07261eac1e283f9036206d43bf852b0e8224b4204809d014217b41e683eb07ca2e243d7869f05ee03342358299049a241c3cf84c50d63179c30484d90aca18643418673094514ae05586610a4b182c4fa43f98a1e17dc63d8ba7125a19a406f839d111a257430e84cb0a86139a1e2c1a307890e4e0b1879d0bee0fe418a8525193a1fc2144c10f02c61e743d4864d051211f43d1806f07260a644af8b89032602cc04e80d1125a0fe43d5447d88ae104423e881518dd0e4e1c98193032e26ec45c447d8c9a115c0b187190d621e7c23e87408727058c3ce85f713761eac1fc83928513193444e864d0b6a058c3ce861712be2e240d48193013a24044968c6f01ba11f446b837b03ca14ac14448b990da1eaa459c2170371227614c88f8911b181c30485d48ccf16f433385ba90971f444e9482381762e9a40dc22f03b11fee2fb851111651c960908760811b071419b808c8e3719644be47198cb2061422b89088d8b16f42dd820d0ccf021c3d2461581562942286cc710a1916c62f587b48b27182c49783c48a1b10e44f08afd0ba9141e3278bc882c71ea40b183c489ff2ba439d4163834a058a25bc1a914520712256c59b067b086c10782d2859702ac16541638f521dfc02981630e82006c1e785eb0f6a12b43d787250f460c7c1fb8727062a0cf2256c60b13ea) (ReplayFast.packedGroup 6 0xdac25185f7036209b405d8c73127e02f42808865086a15e22fec02906822c222bcc2af0dd61b541e4837e8ad72eac0d8851104ca052c07281d9045e074c4ed454d83622a4435d8c450dd514060d886bb16921b92110c1a110f60abc14c85f7036209b450c893f12c202f42c48511131614043a281310fce100431f8221152114062fb85110342262c43d82af053206c4136893f017a1624280854d0eb610041108d0f10c91536280887b053202f42c4864b0c7d14060d88a190a9908860ad81b10b161aec43986e50daa0e8c21241a190f60a642fb81b104da28644b080bd0b12074c0d082210a01159e0578ae68a0315ac2808643090a159c66e875a8ad721a42b3c5eb159d08860d081b110f628644b080bd0b120cac00c8299031632fc280864309120882280c8cb0ca21f9a195ccdb0fb506862fb81b1017a0cac0d043ab81ba0e5a195c0dd143224fc1958397833e1ed2195c50d072d06862fb887b055e0a640d8826d143224fc05e851106561d74098883f03421df421c839715fa1aec6388c1883430eac43381a119250eae0c28659068f227c00c432b836209b4059887b055e0a6450c893f12c216241a38397075602ec119832a87571d14119c23300310e5e30584390c3a187c2a1844100ed0d1e2c481b10b1600641a387450a1a08ca1a3c019016602ec35d832b046610e463886d486571f6c3ee8327880a12141f442338ca2190c2428489109e2744114c73d01761dc2110c84f05d904c614d88fa822f274c43d40e1833e17f205ec0e101020f3c1a34081826208a408b8511036202040ec80bd0475020608b808101c203740d885110bee088427582330b820c9c019867b16dd08861148131022e08e41108a8f0fcd08860708081031604c41148117047608bc43d82990362144417686570ca221a41108c4107ae0caa11dc8490bd2210a098c117026206c428885f709d6038406e808103ae08cc2de85c10ac60c9c1d5867b006508ce11d83968263038428881b101ba045c43d85f7114a04c40ec888b0d26140428881b1022e076405ec23310f62294098823b09ea02f462241178ace063c08b80e1068f03740d885f70ff613342fe41c7876a14cc2ed411780320d1c2b581c701c202042fb851103622d0c08b87d5031615ac2bc8b1310f5045e28881b110f60a9436e81168af3196432687d50dfe20420e3c08101c206c420b83b5129a2e9c43d87fb045204c414c85e1022e1f8432c8578822f038406e82a30c3e1edc08b81c68af3020407087e11192227a1a3c56b0ff613141a3456b907608a449543718ae61604556434786e20d1c41b4371810206c428885f70c9a31043fd84eb0bc20f5c316883e868f17dc28881b11686020407080190af2200c20b83b50a660d1c1b885da8acf063c04080e1036214442fb8567109221945a1880f082e0ed4114885b129a20f22b3c2290bd214ee2f588368a4707643348b8f09e9140604e80c2872331b42524371804e206a040c0810ff6132c2f081b10bee31ec622874b155502063fd85e10452038406e808110b626243db40e393161dd2040c87b0452038c1b882290c2e144443d829903621fec26588a50262038406e864b04b202041b6c299045e083411d82ed09ea05f44f087748103148c0ec85bd0b8202041b680330ad61ba433b42598c9621641c882ed04b2275a1c8c87f10c50dc61148aff10b9038e14d87e081c30e4438583910a76038c26881b10a2217dc63988a50ff613ac43d85e1099a03842018b2c81c306c42808b2d0a2203840178087065e19c436683708a77038c2f6883d0bd2038e07182290a75019649c85eb106620fc0328ade8a032a5459640e181c2037c584820d0719038e1c881b10a22069443d8c41016e02d407080df01c62c243fd86dd0c3e083462284cb0c3a0dcc27a87090d76159a1c8c5010cd61d6c3db850d0f6e19ac268875b0ff6278421c85e109960e4460586de8f6f310404e87fb099a24b23dacc7b125919ae1148ab08bfb31ec335450184521d5211fc4c50b1e17f4280887708fa0c5c36986d10d8622142dd85bd075208fa2c1c5bb0b822214368867906360cb403f8030870b160c12c838518651ece238861114f51ebe4c680188f570e5439887a18f4208d427a47a990720ba220ec3b70839023604687288aeb15d400c47a3876a0c644a3479f85362092096c43b02591e766198018885b0afc262842d0c7d15fe2bf801884b7096c00c47958c9a1214478477f8632169a3b0c583003105b60b6875b11ba0ab62f883c4851f2bf436a402d862a00b2108c2ad12be084414747578eae170a365c55f0a2a0e8c3658757841e16ea3a9c57900311d062f9896485930ed4164472594be00622bec57d003109261248018865314dc4d542fd85fa0ca238cc6330bb5116622584588dc70ed44a04519802a002c00982f4834306c428c86bb0abe06841c682330b2216f226bc5d918c2135c1df44598dc6116442946e3957a117452546c9850a1b2236ec5f30db90e061c081c511211b2e28f89a68d93062c32882ee88e711cc50e46b1862a0fdc2fb85e10bc6277c43644b9876a193425c42c982ee1302021c0cf0502310c55f82c9008620e234fc43b15b519d632880648cbb316c042867c8c6f27ac00c463590ae00621d0c315186a17fc50f80bb036606d41d0463384b2))) (q (q (ReplayFast.packedGroup 6 0xc3a040c0770c6603f43b185f700ee193c0ed89bb04f602040d88589075608cc13641db81fa1d8c03b864f053222c443d857f055e1aea07ec07710fe03f424287710bea1dbc03b85070906292c22982bf0c9e22b43ba86bd12121da4216827a81fb076c03b82bf115a154c07e827f0fd9076e319807683932774199806e81a70a645fc40d1880a034a041c60d03b615ca03bc8ad0eea072426285030be61d942398bd701a21b845ba8c4d0d561a0c34b86c30e1a086c4d286230abe06940d1808307f21a4c339873700ee129c04382a4843722b43ba86e50e7a31345ba86e10866086c30c89a0843722b43ba8bd703921314281876f09b218745d482f705f6178c04e83cd064a10241ee877081a322b43ba847317ae0724262850301a2086c26c862306de1b6a10dc47301a222b43ba876517ae072426285030be6155c2af85650ef21b6c3418697134a1cb435786c30e1a1df43af80830c9a068c14c869313761d14132821a81a322b43ba81c9098a17cc30480d088e724843b743dd8be61da448c83f707b900ce27a86790142027428885f318ca08e434e83f3193a0f6c18a849d10de00ca153c19f15262a5c27f42a387460ff419740b1834e000405841c98ede249c239877d05460a9c26885150fda1de40e488870ef511ce1b18764854f1dbc26a892685471d943b787970ebe17ac2f6877b0eea0a8c0d1876308e61de43bb874d0ef90a8e3b2879700a60a9c45680210efa1dd414c82a3034611cc3bc827b0dc21aac5d481b918f511ce029855f125e2f5c1d386230bc618241b788130db61a5c17d80ab0d960e5423a83fd12260e8c23985828f2f074c45687ec8f130a741c447738be22a1235dc6bb11e10ca62a583288ebb095c1734759866e011c0df80c91089072603a857d0391184e30987f28e8b09544be447385b20b5410684730cf91b8e32c86e28d77120c525438d8d760e32264c19709921982396c61f0c46181c3df471199822172382c3cb0e091c2e1d88cde8e13061409044fd8cb210142238481097a1af41f2806f09f91bfe41f840100ea21a405785ed10562172374cb75025b182c475812d110d1b9605586e4854b0a9415187d68dcb2ea4370c789189a223236bc57f0e011b4600d87c48d9b01e4244897f09810e9622b81830749144e2898b388127024c2eb46c183ea01e2358c0ef0f2d020e0298503098a0b4c16a8bb101062e92349c911043e139a00bc015002d086e3b487710ec6131428180530d62220a0fbc1f70aa9005e009800b002e1cb200cc21b00310dc61b88018870b0e1400c467b90a2006202ac055003119be4bb80188cd7272400c461b928a0062306c9790031091612280188bfb1c4400c400d801a00622d7c881003116062d780188af332f400c45738dae00622b8c855003115ae43a80188a9b1dcc00c4543970a0062291ca1b003114065fe801889e32e8c00c4499963200621e2ca3700310eb64278018872f265c00c438794620062027c04f003107d60fa8018848f091c00c41f783ee00621b6c5730031015e02b80188407080c00c42018402006202cc05900310dae2c0801883fb07f400c4205840a0062157c5710031094e129801884ab095400c425784ae006212cc9c5051907fe27686a081df07fc0778779136605020ffc2591076090c0778779015e1d6414281ff01660abc328890310cd0abe121883b01de1de4057875903160a1412589c303fd0a5620684bc84b303bc3bc82430f9a03b43dd414193162192077c0ef10750146028801881df17ac432810f01de17b44db40ef8c1603bc3ac861f16ea02ac21d888711c62f5c49540ef81de0a1412140ef835a1f940be80ef10ca096432b845d172e0bac08f814110c109660d687e501da1f3412c80ef10ca16c44338b15108e102441d40ef835a1f9407687cd02fa096430b801911ae0a545cb829902ea03bc020883b0fde125c0ff425984b203e405982af0f9a03b412142af835a1f9446b880a84b305f4121c1ad0fc9086e142895f174e0a640598295146e061c41683868433078c0f2804700e106d610c821b12bd01de1fe8503098a2f5c03b862309b234544bd407780a60ff42008bd703460fcc2af8565125a0f144ae8c7b0da226840da83170c1201dc3a041fb83f6006201ec0c9063a011c19b81bf007a21120ecc7b900361e0a0d0c58f017904c63068adc805300a409885f701ba06c41cb41318bee06844c58131005203740d8887b055e24fc4b0819f034a038463d83f303b208864b7883c83b324e428881b110f60a6405e85890bd2192c12c836d0c8611ac2914131836228640988869036228644c24131805203742fb81b10342262c1cb40298bee14440d881a110f60abc14c826d143224fc4b080bd04421d7409884010a0221a430581d906d6090c24c83ad0c36150c5118029010e2c22121c0bb0722129c21286f90dee10ec05284f083b306c4288814b02ca039403381d90d8208bc12182ed0b6a125a280c1b1143208844c243ad83621aec1d186e4844308841d681b10bee0e5a1d6c5f70a2206c40d0887b053209b449f8961017a1624200854d0c8611ac2b5836b83620abc252836b0bfa1404033866f0d821b841d6802f15d9153643d8299017a162450885f7036231cc288887b053209b450c89610a9a2eac327856b0a2221ec0d084010bfa) (ReplayFast.packedGroup 6 0xa5c26681f10d6a1adc3528067034e08f463286bf104e279a01dc01d06c608cc2f4883d00760c84034809715fa018430588eb037a221a030c01d0bd2025c2da82cf0cbe018204bc2cf04860d8c119801d00760c843a981390c9a17a441e8069012d06f62ab856309b61b6c180842308521f4c293829680d30b3c0348243003a17a441e83630466245428687c30f1a11745ef4063863a018a034c01d00760c8402985e9107a13441b182330b6a14bc3a98ca9062604e4326843f02c20fcc23687670c3e181c42086de807700742f4883d06c608cc1678069048600ec4c5801d0bd220f41b18233059e01a4121803b012f2dd4089812d0f861ddc3c64069803a014c2f4883d09a20b3c2da8afd085a182c09188eb110e197c2b18817053a207c36d84270852179c14b819708a207c201dc52f0f2a0c7a00ecc85106e115c3a782d1003a0b3c1218363046612c43ec8255098a0a0c00d80710e3e00ec0f18055035221b4401401d906e115c3a782d109620d8c11985b50de61f0c038801d00d201da038c283037a34346048244803b0a0c38f803b00ae19ec00e809710f2094c28087f5067201c2258c7d906c608cc14180c70dd90b4622b874f06c60b44119447584aa0dec616445d850607145888bd100d6010429185790e3d115e41b83630466115c41e845d0c8e018222ec2cf048620f41b18233059e10b4324816705aa02ac54b878888af0d6c41b44558c9a08ca1adc6e506b50d4624282328413082414e83510c16014c30f8429084e179c14b81970c29114635c86e687330824087860b073210c6055866087330a7414f8001032a0e6414b440f910e0dcc36d439982061a641cc867e8413182c104403d882a00f21a9c25f0cb211ca071c0e301da094649987c881c7074c06e82330b62094442d864f0ca22164071810f16ea2bf41aa83530cc61a9c34480b081c7094432885b101c6216a07dc92301f508a6076879311d6262c219822900ed0fc60fd8b59040903ce2e385c501e504860908076823f047c03b43a5877231da0edc65903b50cc640c8554860f114403b42ff96ea2644487405980b201da13dc3f100ed06163028b1a827f113c03b406588022b7c09f8065088e2c7c2f68185101109362fb819c827f019456f85ed101204fc58f8185849a0614119424d85fe203c06e87fd08020e7c4ab880c830b2b7c2f6880905fe0ab4407413f95be0fbc1e685ed141a037440487fd05fe203c2008481086214ac080806f015e01dc305892f101a1e541198709027d019656f8caf00ca1f5412683ef15be10042f6880908a6255c40683b107b212ec3268bdb0dfd019656f83ef0802019411982ff101e17b42298605101224bc40683b10cb2130c0c2827a85ff17ac56f424d880203743fe8485046617c436c4065880610041f7865100ca12141268adf13ba01bc17f8307088e114c58f43078ca2260c25e87ef0d7a107c32142ff87a225a2126c4010cea019620086510c520b3c1fd824d00ca2122126c30701ba0fec3fe898f08020fbc305824d090617b425c889a849b0fbc2008651131e03743fe8307049a0b0459082ff07990c1e1fd898f080210cc22a88eb1091034620080d108ae09ea068c3ef080212141f2831d0bda17cc1f480b30cea02ac18380d1079a0bdc19883a709761f843e4814b18ca09b40d98660860f100433a848507de0f9418e85ed0a120c1c497840f0fc10c1e2f9831308020fbc2f084e5015e16241e680770c8a0c1c179833117b20e92207c401081e277441a8232881f182c1f7861d0abe103c1e6830705e911662668c88881f064405582a70cc107d60fa8554852b120414a42d7906602ec3e141298ca604a42248724825317a4329845902520b5c4c987de8253103c11986530ade17ac3ed8129015e196c313445988b2117403b86530ade17ac20785e90c4e1354283863308ea0bb425a84ff015e2b9c1a684b1059a0524164831f0a8e14f43e145478ade23b440c85b28a7b02f419189e8896312c420b85d70bb60c8c1e544ff8c66117403b85670ade194c313847505da12d420784fe8a0f17ac26a878c89ff0d342068aa70599135612f865308e62b9c22e827a896b168c67a44758d7a12d457c445d8ca6117462e447383162222207c40f08b3194c2be85eb13de189a207c6530b42103c31e442d80c21f6a207c56f0b42194c2448249091215bc32983bb19ee01e21f8c10f08b10f76223870087572474119439786a61ada1b7c05315aa23cc5a443338a8e29420bfc17f00ed0c9e01d82f4861f103c3ac42fb808205d2119c83f192608cc4c2852510d10a9614c872884672614119427b815e01da119c8690e2214f4415417788ae01da093c17701fe03e402088a680672a4c55281270d3a00cc403422982fa0e5c41c85ae84370fc43d341db88221e8c46f41c9830a01da07ec75b12da212203bc0770ef222b42dc4081836a16f4105820d12bd01de23980770efa22b4156877480ef22b43ba80770a4a11ca03bc0770ede03f43b185f701021d7c0e4829905821fbc35e826b0166076c193822883b7104c14288e4839301dc040875f04be03f43b185f70ede1b2439e81c908d6120c242877104520fec1ef81db12320a220edc64f08220ed448289a90499072603b864f115a1dd43b785530c861af42c481ab0e8207243b889190822)) (q (ReplayFast.packedGroup 6 0xd342b34049800e0d642f5814d0caa17a418c827903aa10f40878049018e0a1440c81cd00120c4407983a50862016c10140c7829a0c640ea843d0092218c32a8498809315f40a6831904f217ac00381d5021e012432a81290862189c20f84330736030406384a6809310f41ac86550bd20c6409481cd051600440048311027a0e94313804908560d141a1841b0b9a035c343413d8b92171c17888210685043e3ce8655069a001c2b38306818f056c5734007829a0c6432a80c7021e001c09e872f00260ebc2bd8c99074a189c20f843d06fa0d0c024834d039a09e209ec14d0632195409e849b193214642b78633033104f6063810f029a0c6432a859f027a004a063c14d0caa0c6417a80c70b3e0872063c3190336126c0638c9900290bd60a6831903aa053418c86550796087609e8014821f17ac0a686550632043c187821d0b3e0bd210ec3190caa08741d7800b079615bc181c6330ba5087618c81290caa2284005857b0606107c2ed85d1043a126c1a6841b067d0c3e0a686550632169417ac00b027b0ebc2bd8718821f17ac0a6865506320d8417a82f306ae0ee43bf86a3087a043c0e687b104be0c3c03c80d707da052409e82ec821f10f418c81290caa0d34279857d074a189c41c804900f2043c1a181710b9a0bb21dcc5eb029a0c640948655149a2c54391834d09e6106c19f8345077201220a6c5eb0afa200c0a68ab706b21954218879d086618cc09483fd0caa1e3420f839b077e129c04a815b05e20a143a74431860e189a1c2c28502fa0bc20a6c38511ce0532216c1a50f19107e1bd8948870b0e143e94419863233c2207c7e502521f9a203c1ab050d100e202835107d10fbe028811c87d7014409043d9941a04821e6c1770799082e10585c08603162c2dd414787d6051c18043d3857e0b441468351063d0f462b582450386161a1dbc17b00f1011602283b700a202620ffcbd7034a02b40d181fe82e712f44c1817300f10e7e01281208733096c03c438989560896157824883e7077c163409383ba1554163822500f20eec04984c28237180c0f9410f821e119a02dc10f00b5042e087810a80ef046c03b411d823a01da0b9c17300ed0dc622d807686cf112c03b416f82de01da0b8c17100ed014602880768233046403b405780ae01da0c0c18100ed05ee0bd807682fb05f403b435b88c601da1a0c46100ed0cf623280768213042403b43398c52125a166c62905990c063148492824b18a409242df8c521252119c64504650b4631e82328593190411942c78c7e08ca162c64304650b0e24482328583194411942bf87a208ca153c48d04650a8e2d6823285430b0c119429b858208ca144c2c50465094e16382328483122c119423d891e08ca10ac41f0465083615f8232841318e411941df8b5208ca0eec5a1046506ae0d58232837b18ec11941ad8c9e08ca0cbc64b0465060e20383e882cf1bf432e415d8bea137a073c5ff01cd05662ff851282a3147c15141278506049a095c4170591028e051812a811b09fc046413983ba13e2083c25f0e35040e3018896803f008c00f40e184aa15c2068c75306e1031e2b788ec818b03bc634406588060192012c08b004902c600e87da812f014c0704087842a294a03fc0630f561a3435280b080e3060c03b4069881e23aa033c4830465018e03185ed0039018e057806700c6216c03480ab0c162a5c15388eb110e19841b98195052e10a422181030d361bd2034c05300ce018c42d84010156059c16c8899041a2dd405780770c161cc4153829b0732198449a8195032e01fc1a082970bce1a54074406380d202bc03b801d00c601c422781070802059c16c82d5041a0a64055873103460e2439d81ad00f60d0403c846b0b521912038c40100a60d6c0b382d905aa083414c80ab0c52037439881a307122ea439d86f10df21c3c5db808700fe0d041c8842501d211ac1eb83d3088a184c1b384ad002e1d040ef4063803a0374034806700c60d6c16780ab152e0a9c34081a30cca056434786a905320a6c14e81b702a21cec1c482d900f601fc0d680e90c9a03140388411076a24143664071901e1c741444069854208ca033c5eb0039018e2f683ef08060fec032806310b6210c0338485073e193425c83d9088e005a031c35b10922774031831300d212141cf864d09720f642238abc80d31314281835b00a621940d281a30e8213a4055833d18962b2c1c4406781a206b2030c6490465013e0568812807f1334640403b80d609140278204803b00743ec40378552080200ec0370f1a0184167842d003a20f432f898b0b6a1ba200ec5e9003900de030803701821d3c00e806102ce0b3c21681d300760d8c03382d90e620b5414e8195007e200c29b85e9107a197c305824111d616d40ae82970a8210cc3eb87d3020229dc1a04067803a1344218403f83a6143c01f85b50a6a18dc3eb82f700fe303a01fc5e90cbd00de030828306c608cc01d801d1622019c14c803700e21c7c063889314c601da01bc01d007601841b182331622019c14c828317fe006c1e7818f007e224c20c807710f200da033c01b079e063c1418275128609dc0d480b3018e1c7c16f803f1005018601d801d09a20d8c11982cf085a19343248243107a182c28485f30c3a156c2b18817024623ac14e881f0db6082421384290bce) (ReplayFast.packedGroup 6 0xcca048c53b10b6182c3f0802500a6038c3c9809105da0bac319828110b21f2430e80290ab6158c5ba819f099d024629d885b0fc2182c5a7837c80670a841d6402580660d8c01980630eaa029c0bb84130a76216c305817f004a014c57284550122032407c8793142a08e4552861d05b20a7c14e88270ab61afc5bc8ac911d601a42e08429084e0a5c2f381f109c2114207cc283148a1f8a048c0630eaa05fc10484bb0192094c1448079012203dc13780fe819314ec12540a7803a00ce01287e103920b0432c883702ee00cc3aa80c90566029c07c41138a9609fc17340f98a76216c42c8605121e02ac2ad8bf3052d032629d885b111e029e080811e806720dc01287e105820724019828104a100ce0bb8413079a023c07f80f9023e0cec05389630975009601280630eaa05fc064817708260f3425e84c306ea047408987c906c6018c3aa82c306a2019c4218b93058e077415f82a310b201e4093807b0f2600cc632411d804a018c3aa817f019205dc20984bd0986044c3e48363029205fc033828900f2014404889f10239044e29d885b02260092064c01d004b1f840e4883702ee03241768633075a091c08f8121028612fc0b98411004903263f081c9106e05dc06487c901e30fac41c40c98fc2072441b817706fa0a6402980c910b22424047875512da0674421408f82ee104c04740c98a76216c3f081c9106e05dc1be82990c16285c064875512da210c20280f0819305dc20983cd097a047c090814912c610bc50680c905bd0df614c853b10b6182c0ad88bb07dd0d6603384bd06af12fc20b839e868b10241c942958892062c14a42a7854e10bc1d683ef02b60bb21a1c0290686105c25e846b1182019a1a1c53f063e0aac0ea80670b1232ac25f43418a960e1219fc7d11155005e00b84c2863306f425f400b897e002c2eb431785da12bc2eb431180f20854163430f868201640904301937a03a217ac63502e206041d687a885e7060403c4275831a2cda12ec25d02b508fe1448274802708fc1b1845505e60b441d5801305860e645c942f3879615042da82af0aaa23ac443860b03de0dcc14b84290dbd0ae62f580b0856f062c32c84c0854b0b040c5804102b60bbc430829b85860b220e5c15b03950a362fa85f700361f3a139c27300c61d6a139c5f307fa0d8c3cc8299051a141418a81a90e821624631828304e63324119428d8f32006c631427986a20b22131c1dd058d092e42d823f82261f22017c02f02a108d60ea8279063d084610682810a5a061c3ae41ff84c606b417741cb835606b4163412f825e06ac0d68161841a0b1a097c0ed0f32014c097892913c213d403d852c81eb083416082ee8113072c140863501f212cc0e5828101ea0484044852c8223203c1d183fd022208fc3f3839502c2256c44984a5046a04d412541118f9e203c0e980af015a014c0ff814f02be044410887e909ea198434884cd03660a320ffc3a307fa07fc21288730442068c5d48813110a0c02146c86d0185092e3f48220847f03b4101c0af0eb507fe28a82208257216c1b1812b0fce152c0d18053107a080c3ad80af0eda1b4c11f827f03fd08fe029854b04960a340e4823f05cd0a362a5880f00a60ce429c81e503520a340b882e705320af44af87ce851b06a4407886b020a070c3e784c509d22c5418b424b85d208fe14c86308407203c0e987e7135603b41428047127a0cdc3e7824b10ca2c5411f412b82560a341e7885b064a20f4101875b0156068c33886d306360d8c3f380af027a30d40298929025e1cea146c12b04061d6c029885b03a60d8c3f38849051a1f3c13f82a50c610a36055896d0176068c15b8ba7000633ea101c05306c61f9c07681fe8257014c09581ff92e21f3a09ec177080a072461581208257014c42d81d306c61f9c13280ed0eb602ac0958929025e0b2c0d18a2b151a1cec432802b0e0d04ae262850501ce165c165408f87b20f3200bc0150982175c21582df0379005600a85430017316400540158016155c21989fd088e04a441e400b88aa002c0ef810f002a10ac0958367088e2f7a00ac00b0a9e0e0c09489cf1579002e22a8203055e002a009c289058d002e047810f08aa0e0c5c9800b0a720694380400b802a004c00582f30a320ed42ec833f0c66105c00b408f821e0ed422a83830ada14cc2bb8519002a004c2ec82f3067e0d0c2548417011e0b140ad8016821f1d4c146883708aa043c2cc851b0fd606ac09e8786821f0abc14d838303fe2c7c215810e83ff0a3414d8129107a0e0c2a78b1f084607fc1b3429b82520a3441e855708660a6c17c81a30cd6108c1b386210c0e013a14dc55708662d3426c428d888e228c2a1427986a20b4210ec3510a55080e21582d083ef02f43a141cd8f3202f43e7419b845a04940f681998082056e150829b00f1053629c83b50cb2230a09ec37b05a20b1c25581491359043e22a82d081e70dec0e281e4802f005c52d40d78cb20d3204ac20d0591012632a800703560b44024842b0f39012632a800703560b1c15087d1053601e4024820d012a146400a81d5051a0dec0e640958252001c32a81ab058e0a841688491041a1f4414d807911ce15bc2a385d707c20f8c048809505e203dc14540c783ee0d82024c57b0766175a003c57d029a012418e80070caa17ac09484310572)))) (q (q (ReplayFast.packedGroup 6 0x9d403080330026024c057806102b606341f581770bdd04564b687c281270a140de815b031a182c497809301dd040e0bc82ea82030a14522408f8c160a4c3108101022a10cc08f403380c20b04047809500c20b04047820d048e00ca047c033011e018416087cf02060b242fb8299049725b4424826b0166100c41e41038f9e17dc3cc82c108d60b0c1a883ad10920fec05d896b02060a6411c8157105d023e01980610582032c0b786b10c66092c12882c503be023a128c06105820a64106815b0f0206341dd84bf0982002c00a81ab0bb60c8c4b6840b0f1d092e030816f0d6218cc160824b05da019c16182c10d7a12bc0ef8249044a1b5a125c06705860b040ad81bd0776096c1128700848f0b0c1d68243815e08e211fc3bb00ce06f412d82250e4500ce019806101960b043c0873f046f0a040c582368473072417641898f9a07744ba4033802600cc3074143857e0b1a049c63305820bb4150823902b500ce01980610582004c64280cb0e7e06740c584130d6218cc00b818901260b1425e81dd07b9024e03082c103120b0c033870102860abc049418988a60e2a00bc18b05820a840ad83bb03120d4400b42398776096c112800b00ce2732019c2650066321211bc0f502f70eb4048c2c30129023e35e82ec806701840e482c1011e0a2c006803305e1023e0bb806103920b04209808f079a130c08f833b0121049e31989f281b70a0417a4061816217ac0bd8063002601843ad81491055018603082370162036c3e78283082605fc09342378de605ea06dc0130292036a114c5890465084e0d5837b0bb106260c489e484132e0403c417b8656004c0a4817a833b157c28a81a30d4105fe0e0823e82f720ac0094173835617f20b7c43700250186065806105721e62030c01300c205260a480ad175210e45eb85d4809f10e40274149888223fa0a1c1dd05860e22091c41711bd03de2f5879880c3032c3c1806100c61cfa075cae70eb5018606d817f01961e6403081290cb6189c2ba876106b21c0206dc0130162104c1e682f701b60e9c12140db82ee05fc22a8909011d032e0d28012812312f407b835101b500960d684190395004e29d885b004a262c048802501d6004c3f080ed0195004e1b1801281d70094065853b10b6009400987930f5a1f8404882810a1a2164319879b01c70a6416d4091804a0244065c0af0ea902463e480cb0026038c04840cb8f26004c3e48091059e14ec42d8605004a014c30e850d015e21643aa86591192269421c8991068e0a6452140918e721f82009c0910196004c075411d84fe03cc2a580f481e7083413f89cb0d79004e00980cb0122018c3aa8283008e105c33d81268027032c048801301d71f840768755015e0092009c091019614ec42d802500c61d5400d8053101203ac2da8439002604e418a860b056903ae29d885b1012018c3aa801b050609940e9802510b22004638881d05321ca413b80b3078d032e3e480cb0fc202442a587e10582024401280af0eaa20dc14288c908260bbc468815a819714ec42d809103a6032c2da879e819714ec42d8025122a2162064c2810f35029e06583ac8123009405787550f2614ec42d88370826029c16788c9004a143442c89cf0121029e3c987e10a76216c012823713c2182c0918a9309e9004e29d885b0356004a048c2c1098612f41c583bb00ce2e4c0ad826280ff0a6417d815a804b02440318755004a14ec42d805300fe007405387390f9203244218409019e0fa4235890f180a26945ba8990819318140c282ff0c3d029e29d885b0c0a018c3aa87390f92029c3c9801b030a163c2c6861f16ea16dc21d83950ffd029e29d885b04722a9448782d90ac6156c0b48b750ffd01fe053809100c61d54079817b02de01e4012807f01920a2429d885b0dd21e4c48580eb0cf503ce04880630eaa007405380c9023a0244012801d00fe032442c80a70a76216c30580630eaa1ba430f8b750f2610ec12a87c101e6221c404815d0dbd01fe04880250a7601fc42d411d91ea210a03fc60b0c3e2dd403f843b02460e54549828e814f02440318755004a14ec42d80a701920a0c3748792814f14ec42d860b0122018c3aa8025014e0a0c3c98239154a187416c855b02d22332053c0c9012314ec42d80910c0a1f840128053014e04740be82e305ca06040b8875500f2081c19c85b50c3e2dd421d8971015604b444387c90f260b2c264899101e604142cc84e6823b14ec42d80250fc2024408e84350866029c19c85b50242047c028810107ce1f2441c8113025a1e4a08ec53b134a216a053c0910fc2009429d885b00a6029c0be8755134a2dd4055897108761f2417a827f0f2603fe0cf80f9825a2bf440940a78a76216c048860500a603e43aa89a5086602ac494890f023e0404053829681f302443f0802500a603e41a689710f9102463f08091035a2164012853b10b603fc0be87550c161a7c5ba80ab15fa204c34181950d362baa07fc7e1012206b442c80250a76216c30580f90eaa02ac30f8b75086610ec08f810115fa0a5c0ca881281f314ec42d860b10b2038c3c98a15045218743e485630ab600a45ba819f133d02463f08091030205c403c83ad02b614ec42d88870aae07f411382c6812314ec42d860b01221d5430f84330156047c080888705260a5c10980a7832a) (q (ReplayFast.packedGroup 6 0x22141e2814b10e1015e0dc81b50415006602685eb0066219400d80ed0f9e0a142a5802b043204440d482a9082a0062001c1a30f321d6c07687cf050a152c02982cf00ae0174407851b07fa02b433286cf0d1e01ac43280030746030c18d89be80d70a141bd83d100d6072a02ec3371355015e3cc875b050a03b43e7854b00ae044435882850105015e023841503c606a407d402b8026069402685eb00361e6401587cf006b083413f811302e206040bf80788057004c02685eb006601fc3ad8401017e006c0d6809310ca00ac01a83a30156068c33286a900ae2e9c4598b8880af02dc0d180bb016a2ea433286f90d9e0e4418d80e5065900d63cc8401101e0cdc0668ba7171206a410b81030a9602ac01a80e9004e079a01ac45f029605940a9830f0242047c33e8abd00ae042433281910e8d00ae02685eb002601fc3ad8033080202fc00d81ad012621942628877006a068c05580c5175200ac04e873b15aa2d2201ac4c5080221dc0d180ab1752199433b80c5013a042c074805d006902760b2809c818b02dc06f810a817f006c02685eb0f32152c03f80330026026c13f80f5017e2194062817103020b7418840c58eb61f3c006829902b603f45c48051016623bc40783a30802037c5ea8120817f1e642a580c5042605cc19283790a8602fc1df844d07d503d62a5809b04fe1f3c3ad8053098a140c06c800d029605c40c08079040e2b0c07a8865021710040d180ab0eda19a439d86f5075210942538885195a111207ac54b0eb6026c13f80f50f9d040e15f827c80ff004c02685eb0036183c0be80ed050a0f1403f87ce809b20f40268bdf0026069400d878d050a065c2ae87af030e056a026c04d107903d606c800d02e206040f9807881b30a644f6815a804b06ac3198024809b004c0d2804c810b00a43e1404d80360134042804901261e3402486b1032e152c2a4809b00a61d3c3e180d90c4a0c1c19e87d3028603ce0ad8051040903660cb82cf0c4e155c3b0857501021f4c56186670b120b1c16882dd054d0216019804d0036004c3c685030182065c2a4854b01b216d43a787c301e611ac07a8433010a128c300814b0532003207ac54b032e03cc235874f0136152426286270aae1d842ba84d90fa60bdc15382410302063c20d82d710660f0c0f089d481e7065c16882c909ba056c02881fa81b3152c0cb86b10afa1e7410280510232056c006404d803601343c640cd816602ec4778848818f05c417940c583561e64407825f004902fe0c081ca81531e3407687c28143056c0b882ea813b1bac300409b85d20bc40c0815a8107020c17488f705d5022e12782ee81070a8419f815a80e7077c02ac281041a218c0ff89fb00f101360be8285032e0bac12e838480070fcc28a80ad03462ea4001870f0d5a0134040802103722e9c13480bf0dd6199c0af80cd10e62f1a026c5590ac2134c4428713185d00861d180810b8616ec0dc811b0b3a2e9c1ea837e80370ae40418063010601cc0e98033002602a43ad80c7011603bc01087cf0506006c026809b00aa203a04dc4c504e6039c16a82d3041e05a40aa87d6809b006c1e78283035601340e2847517a21d1a010c0ef123609543ad828d03a6026c01081a304e624b44078c7b008e2f0204dc75b051a0dec04d408b8eb616d432f86f30f9e0274045839511b502763e7801b07e60a0c045809d101e105402387c1177219ec1db409d862a0312045c01b07e60e54141828d038a022c050809d07b611ac16882c9045a094c1228208818f007404140c580a60e5464e808a81530184019409b834624b40d5872b013631ec0d48407064e079a045c73117521e82041c0330106004a03ec07d0b85020e29287e680e70ae401980cb0f3201862928012806700cc03080730582040c163407380660184160815b031a095c178403b90ee1b52019c03300c203141428ae7058200ec1a8827902b60b7403984bf011602bc0904073850a2b9c057865a80770b041428ae7007602bc0bc403b858217ac1428ae704fe0a840ad82dd01b201cc06380f3050a056c16e807304fe0a8406c84490216264c2ba803b0152020c1b040c782b60a8414c82c100ce06f408580c70c4e1d842ba866f12da2932063c625015200ec063899281e7260c20e84be818b00cc04880128127004c28a80c4812317ac21640738cb60faa019c061058200cc039827f01e603d4048886080e706740498061006601cc160854b04720bbc0c58202833b024c0308033058209d40ad409380c200cc03987cf050a1d6c04980af04a1024e030829900e600cc142875b0bee092a039c03300c20474049803300c20b040ce80ef04be096c0f4879b05de01cc0ef81c9058a12bc160825f0bae0b14033822504c5096e019819d01de024c030828504be0b0411c825b0d7a077c162831700ce0abc131c57f015e273212dc061050a0b04006419d812600cc0308013033a094616081798a9608e2049c09300c2056c0c68033054221841608179077612fc00a82990c1607f40f7829082f305e401980ef048f06740094179812601840ad818d00660a8443082c100a205e41dd84bf002a08120bcc061058200cc150815b01260634430801301de14542af8179073616ec2c482d082f3014425f8371040a07ec2a88584820306342098100812701840ad82c10066) (ReplayFast.packedGroup 6 0x126003803d01da004c0d2807f01ed00f600981a5000e17ac000804d000600f45ee87ce807b01340018013000200f42818bdd02561e6201ec003009a00045f28003009a2c54000803d17ba212201ec04d00060004009803d0092146c5ee812a80930004026800317ba203a003c049000e2b9a024c001000601345ee8202800f02bc000c001016217ac000800580fe000c1b187e68003032c02680030be2004c024826500d60b3c002851514f21dcc00384c51456163c3d9895308fa199c44286ab079200040db400780d60014001807300921e342f8804d0ee629e403e804900e61e340e2806b000a000c2f88013000e013420085150ee629e413f82cf00ee1e9437d834b00ad01f6009856100af015c39a407780f605945cc88390601015e02680030be20a6441c835d00ad012600981a5000e0134001801300d60b3c002851500e61f0c09b8077013602040248a1880ef001c00980030be201342b085590c22230448180b50d0901ce2f5806a800b185c02680050d620d6c3ce406b80260694001804d00fe01ac2f880130f3209fc17a83390c22024403b80730b2a18bc25b895080e7004c003806b00fe1e6403b84c5009a000c13f82f5067202443088401107a152c03e8b6d109217c403985b50106024c26c836905f21284407846b0306035408240938a96001c02684010aae15a4253814b0226018c1024077809a000c13f82f5067220f403b814508bd0246281851b122e203a041c06b000617c40268007080201fc3cc807d00e6004c308869702ce02ac342407d802601fc0358003009a1e6430885f104ca10cc03b84c50a06254c213807d088a1bbc37885950d56139c3178b1b043e00043e3407d86e632b203bc27f05ea1cd441c82e107d501ce026800308de0d7425182990296044a035c013034a004c03f80030f3201ac281812a80d7001c03f87cf000622d450c81b50093064c4704011814a291a003c00700222b9c13285eb019602a2008c07d000e013400180db02fa0a0402483390c660b9c15d8839057a01440908077027e043400883f08093001c0be80db0502000c02485f9059e013441e83390c660b9c14c883900f601443fb880307fa020c53c8a43133205ac2ca839d14b9001e024801300d6013400185eb0f8606945fa800680d7000c009806b055a1d6a035c0cb00c20b3c02680bf00050126009804900d62b9c076809080d70124035807d009a000c06d817d05020ce431982e7057620e4028812100ee04fc49d872109e101ae03f883c809301cc2f580730092024c02680030be21d3c3e1883b02fa2c5441980cb0f1a0a141e2829902620d744af81a900d6200c060802702e9030602683a307fa004c196815106360be443e40bf8e061e041a085b5067101ce039807d80fe1d6a039c073000601fc41e87cf068a2122039c013009a000c58a82ad0f9d015e03d876a809b004c0268003017e01f400980570a3a074c039804d0162072409486570cb60d3c41d80db0aae1d842ba87c30fa60a541a1407d80ae01cc026807c817f0ab441e407d816201b60e4882880af01343c6807301620724009800300ae0a141a9859310762fdc41e4057809a1e343a7800300ae01f441e405780e6013405881c9000604a432b865b0e2e0d3c41d81790f861d842ba82990fa604545308833059a2fd445a88c1090201b402b83c1097d02761cb81f080e7004c0d2804d013a01cc41e409d813a01343c6854b0cae11cc5ef40a79886029c17340b78b120922050c18b01da0a043cc86570c69027602680b08137000c00984c50b1e21dc33340838be20acc2cb8a4280e70524009406380a220e202ec0af01d50136065805d009a000c2f5879917ee004a02ec04d0106018c00980730006027402e80130a2a091c04d409d86c6336a041c04d002616d4400809b00e7157c487800280c7000c039806302d901ce0418cdb000603ac0578177013a17ac03987ce813b072407881128137000c2f5812a810705bc026c04d00ff000c03ec2ad002501864998002809b1ac4094800306c6103c3cc83530252000c3ad87070f9e0134030807d112a212203ec37b080a01fc27e807d0a861c1203fc65908a60ec44b3407d825213f455e4061802604a43ad87cf000617c44078065098a018442480bb062a039c4b6862b07bd0186057813c809b19643198003076a01342088539020e053400a857f055e076c2618125031a08ac113883100b607ea003c061000b1ac4001883d01621e343ce8655000e10cc03e80c10e9e01fc0378421010620cc58a8005116d020e4e0814707c901fe05886550f3a10cc2be8003003a058c30d85890736129c45a8005829600143e1407d8c660a142be807c80eb0f9423587ca808f011c14280ed127a1ef2023c00300261f9c3ea87b903b215f403a80470a720a0c23881630e6607ac2c4850303521b743e5407d8caa1ebc2ae8187027607f202ec28500b901ce158824d01f901ae19b86a280bb05f43e040578b1218ac67e84fa809b19640e48177121100ce0a98165093e01f2015c09b04ae02841d64021835a18cc04d401b80e6058200cc1df0ba5000e01980610026069401580af003601342f587990a9600ac009805300661d6c07687cf0346000c0d688650126006402e880f07fa0e8c0568ba90cca1c3c34786a900ae09a406182990042))) (q (q (ReplayFast.packedGroup 6 0x4b200ec053000a20f45ee801c80a7004402980ef000a01ae12f806a80a70044098827f0b6a0ce417a8053001d01ae077804d0121018e026828501de097c007805703fa0aa40f2405397ba0442025cbf50f9d010e007825f0022015c04d820500d607f402882a90096079a008c0490021005605787508023004400140138102199a008c0130022005400285b5021a030a00ac00f000a00540c7883b0086105c00886e3076a01dc1bb82b7085611a200ac043082e20ec37183b50cb2121c00a87d10209010e001898b0021004e0388011801e004400980530a220724002806301b6010c1604063800a1f0c009805300c300a4007405595fe003a029c10d0089004e0098002808f0b04106817b0471001e00787990f9e0a2c00340138022004c01ec00500d9001e0d080068027004401e8013008b00143c6403d800a1e3400781c900a61ac428485f3059e0114302858f17f218b409a803d0aae1b1201ec1c9008a00f403080470255014e06f80cc803f08341408055035a022a008c01f0021008e01487ce803f000c007817d021a00143c68511003e273c09080630b5d007e007810d000a02143c640198fa2006403c4013807a152c13f81e5183e070441c80c702250046002883d0e9e0044475888716ea02ac21d8557002603fc3c64013807a152c13f80bf178a07f460f81e50e3e088c5ce4011801e17cc41e874f0f86182c475802915862dd4055843b01ea0e3c0d9819516fe2e9c0088296801f012400280b1001e004c108801f001e004c0028023107a03b400280d70185008e0028023107a03b4012c0050185008e5ee812e803f003c00f80250025007e00f800f02fa004c14085f1004614b40448257019e0b9c308831f053209c412c404384ca010c0544023803e003c00980db00460ce200fc00f0026007c1084025841a05f4140805305cd007e002883d001e004c012801e80a7095c296401f803e05f41328005015220ec290804385b60a642d7401f82fa196409183b5003e03a2012c00f0be2032c00980430026001441983f3030a16240ea893106260a641ff80b31885003e00280b1000601c40098053041a003c01282c1028603a4160801302060252012c0c1000a01f4062878c801f004c0298025011a00143c6883b00da0014046800f0f19014e0298071800a2f7a029c005016201c40028013039220f430285f1000a20a4029878c80e30014118807080fb071407080d517f609fc18f8be110bd01c62f88005026e004c41e801d0c0a014e13f80fc803b20f45ba883d0f1a1d3c4d2819f015610ec07c40138092014c00e807d0026000c00280b100e2030a009c07d003a014c00280b100fe1af4160801317bd01f600e807d020d008e00280230c66024602b8090820f000c00280c300460aac3e140c38f1a143441d407d800a02c400e854b000a1f0c5ef8285098e030a00ec1370262007402981c905820304015828b00fa03a40818357020d03a64e7827a80fb0afc03e80e8820f07241608103097901c6011802500e1040e0e482c105860fac1d6815b047103a61988102819b196409340718356115411a401d826e014c00e82c1068200740668053058201fc038854b001a047c0ad807300fa01440fd81bb06ce048200ec0e9000a0072074c0cd01c2049430288af023d033609b8053019a01fc03880458582152c0bc804502b5033600280cd003b007449987b8819b001402980e9019a1f0a074c1c9050a231a06fc659076a0292066c0e1000a1d3c158896d10660c742d54053826e01240018131000a014c3c680c1018b20ec007c8eb086a182c00740c18356008c0d680570605014e00280530f8501fe10a80de80a7001441e800500a604c4062883307e60384002807f10060c7c08f80c103aa155c077858918d501fe2a580051066074c167810d004a1d3c077896d05ae09b40d4821700fe0334345802706260cd42c48b8301d20fd40838165093a155c3d285be818b284c2a580e1023e07f40df85a7018a088c15f81f8826f0014058411f800a152c08f810682630014095c9330f85049615587ce8123024408fc30d0409046e4b8878081bf070c06f410387a6032c081411980e601f455e40f186722f7406d404d809a03ba007c69f15fa067c078400380060882000c00f000104563858000821b0ca4000410b800608ea084c00305f9041e27b8000820b071c00040d181a2000207ec381000103ee001853081ef000c4c8401f803e000207ac0030cc103c6001899e81cb000c0d340e186ca000206fc715000103563938000819b172c00040cb86420002062c4e30001030e27780008047008c00040c18b02000205fc309000102d600182b4814b0384000409b8a9a0002049c0030dbd024631b800081070e1c000407f91aa000203ec36d000101de299800080e70dac000406b86160002030c4db0001015e3a98000809b14d400040498bd20002023c305000100f629b8000802700041b2854b050a07b40cc82ee800f0b0401540058bda0002001c4d10003001402680030bba0002002c013000e00140588061034a02a2002c007009a000c009803d04ca012402b80050c2e06943c181d90506173c3d987e511ae011a02bc049000e00f4132804d000617c40098001034a1e0c0ec8611038a1e441e783f308e21f5418f86b30f96162414381af0fc9) (ReplayFast.packedGroup 6 0x74c2f9801100de012440781cd0502184401c862d021611ac0e740138092219400786330cb201240c585f300261f3c06486110039004e08b800e800b000c004801b001e004c0d08bf905321434002802d0f85004e00786050a2217cc0088013121e10e44d2801f101a278407b80b50df2290c3168315026a11ea00fc00f0c0a17cc3198131003a0322009c00f0c0a17cc03f800f059e1964319801f047226e438140038026012400140138012004c28680228027003c0088013079e1ff400485110c0a17cc011890f0c3e10e41b98093016a03dc0ae8545148618b43a483f913c211e41eb815709e9008e004801b0079007e32c8633003a08e2009c0090036004c00f803c8027004c00d807f001e004430285f300de1964319801d047210e400a890f015e269407b8517140d007602b865905320af441c862f077602da009c0090036004c02a87cc8027003c32c863305b60a6411c8439134a243c05780f703ed002600d80090026003c0c58049003a00cc00785090b1e17cc0088605005e1e1c1fb8315142e2eb427582670f020a042ef401d80921ac400e8799001e0044358801d0f0e0c541fb84f90be618144758c2301690076007863300ae196402680a5003a03b41428c2d022a0eec0f2805b006d004e007801100120f3c3fe85f3059e0124011858f0a12004c3cc87870e7e290c18a8b5f175a039c61e84eb017602e42668217036e199c35485630d2d004e007801100120f3c3fe80230be60124284858f002603ac4078315175a236427580b301760a640d4878b0f9d004e00780090046006c2c7860514f611dc0098afd18e2175435280270062003c00883cf0ffa09fc2ef807c806302bc3a14027801e17cc07281b3007d004e00780110c0a29ec23c84770b1e17cc2848a430532072408980130f7a0c5461e80688027003c2c78509059e004c2ad85630db62692011c07100450026007801b0012009c018878f17ea1b42019c0a10095007e00786050b1e17cc5218a7b08722bf4638801e8063003c024840d031600c405087990f9e0f1414c8260806300140c5878d005f003c06983c4804f01c4013402980ca1d3a013c01b001201140248005107a003c0e48605142e0a64089812a803f04d433640098012003c06e85f3002201bc00f852902350026008800900ca00143a74009801e008c358801b0022009c402878f0a1e0022013c00f0046006c3588129002201bc014850f00121e6430289a5121e10e43c680f7080a01d2004c00f0c66015c32c804d013602942e9811505ee0e6c1dd832f004e020c0f3827f055208ac0e882010012016a014c01100f9008e3588633003619640718238803f03b4031401d8cb202941dd804d068205e441c804280370124007801f00360074008806f004600a40178031001e14241fe83a313161e64056819f107a26545e586c710920c5410d8b510212075c56240318022203c2868786805f0834016c17d0502029a014c023003600a403680af0a1a1d6a014c01b0046003c01683a300521d6c02c873f06aa2bf45ba819f16a60272014c045000600bc1aa8028805b004440787490f0e0d5457e8b750156067c409402995fa2dd407d4023803e03b4038801f003a00d200fc04900360074014801f0076008c0168061008100b600783fd01ba1e04305836f06aa2bf45ba874b01f61a5c33c815104361bdc018847f171d007e008802d003e003c1fe85f307461424088843f06aa2bf45ba898906be129c2f0814f0daa2ec45aa402d8022203c4c5801e8053006c00e80110ff200cc016800f0e8600a439f402d801e1424019802d0f9e07343cc8591036231040cf838c805b00b4020c0050f8500b6030802c807700443de80610f0d00ce0088033001e1424088843f00fa02bc1aa898915fa2dd41af87850e8617840a7803a80670104019875b1426152c0fe81ef00b31d6c3058afd0e960a5c04f850a8067003c1d1854b03a614242da8011059e01640ad807b03020144102855700e6170c3ab8033077a1e9404c8153026622a202cc00f0746152c28485b500d61f3c1d0884900b2155c08c85bb048208a202cc00f040a07f4028805909ba08cc120823d0d822af2035c00f03a601ac59a869f15fa2dd4055874b01f6132410d87c680d7074c0164033801e0e8c2848b4900661282020c1d30022203c3a487bd005b003c305888706aa2bf45ba80ab0e9613b426481b310461f1a00fc00f0a960a140be83c502b6010402881e3055207ea00dc049003a01ac016801f028206b400d401f841a05f400f800f0d6205f400881390b5d00b6016800f0d6200a43e6402d801e0074035808101ba004403b84f91316203c3e7879907fa06c443d89e1012e00b43754085801e311405e870f036a166a03bc1ad00220a14026825f00ee135c0ef88628103003c1678703010200a4358408182fa06b402b863301e60bb203bc00f035a0044142804d04be0bbc26b81dd033501ae03b806a80fb02bc3a4406b803a01ac00887f900fa01fe002883a80fb08340d680570c660bb40a580c703be175c4da82c480d701c40354077815e262c3ad406d815e1cfa035c01d059e1c0c01080610d610086010828b009a010e021806a80471e64011800e80d7004403580ee80a7003c2fd85e502b10076024813100a6001441e878d17ba00745ba80f10b6a)) (q (ReplayFast.packedGroup 4 0x11ac1a887c507ee014a00ac7c30826062425e401380ae0b142eb806705860eec1d8872303ea01e2006c00f036202f42c482c500ce0d4416180d1001a20340038846801b09241dd83b100f2003400381f5149900360fa8b1e80130114000c18b0582013414280ef0002268a003c00f0be609a443682990bca017c16240058006006c00280eb000e02bc0234007800e001402e40078036000c00280eb00921f3c0068009058205e4003400d81b2003a004c0050092000c0108864800b006c0018009023a0014006850d00d90036004801b0006011a004c00f000a1424008801b000617cc037800918e22bf45ef821d00fa02bc3a8831508b2013a004c01b0392000c160802b051600342a5829902b601441028557011d001600d8003000a004c00c800f002200240cf85f304ca0b04037807d015e1d3c10e860b002a02b418a809508d6014c1ef808701460a5a00cc0030026006c02340138036000c00281d30516003c00882c100de00ac05780ad17be1d243a18085043a06c4265886d00290026007806f0ffa0874014400184be0b04008815b077600042ec810f06310016358801b00060b0431980050e7e002410682428013006c00186b1000a1cfc0578020800b015c160804d014a0eec0ad829b0031000e00d80090006001400780130b1e) (ReplayFast.packedGroup 3 0x9b801b0006001400082c1046d0006007801b000a000c008806f00020024006800b000d003600080490f9d001e16080110092003c40781cd0f3221242c481b1000d002600d800300120012005c3510691000600d800500060004007800900160a64022887b0081002e00485b5004a003c284818b058208e411783ad05860b142c485c10736273c25f4009850a0a940e9818b0582152c177829902b605d408080a88003062c16080090542056c1d680010f9a08fc1dd801500150006007800905420eb414c887b00021ac400b84130f190026008818b0582002400687bd0f9a18cc0098589002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451689 : (runProg 6 (evenMask 217) (s2451689,get4 s2451689 0) p2451689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h29 h30 h33 h42 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2451689 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1126 u94 94),(R u60 Z2242 60),(R u57 Z3014 57)⟩,⟨(R u7 Z341 7),Z1426,Z2409,Z3385⟩,⟨Z599,Z1750,Z2648,Z3773⟩,⟨Z798,(R u101 Z1938 101),Z2798,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4121,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),(R Z2275 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u10 (R u1 Z396 1) 10),(R u29 Z1557 29),(R (R Z2456 u64 64) u176 176),Z3488⟩,⟨(R (R Z704 u74 74) u94 94),Z1814,(R u60 Z2665 60),Z3900⟩,⟨(R u18 Z868 18),Z2025,Z2834,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R Z1205 u22 22),Z2349,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z514 u3 3),Z1588,Z2486,Z3550⟩,⟨(R u71 Z745 71),Z1866,Z2700,(R Z3941 u22 22)⟩,⟨Z948,Z2060,(R (R Z2884 u64 64) u184 184),Z4040⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1227,Z2373,Z3317⟩,⟨(R u10 Z548 10),Z1642,Z2607,Z3689⟩,⟨Z774,(R u101 Z1899 101),Z2765,(R Z3961 u22 22)⟩,⟨Z1016,Z2201,(R u57 Z2923 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1132 7),Z2253,(R u57 Z3111 57)⟩,⟨(R u71 Z361 71),(R (R Z1443 u90 90) u124 124),Z2418,Z3412⟩,⟨Z632,Z1754,(R u60 Z2652 60),Z3813⟩,⟨Z802,Z1958,Z2806,Z3988⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u71 Z1172 71),(R u37 Z2285 37),Z3211⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1562,Z2462,Z3500⟩,⟨(R u7 Z714 7),(R Z1839 u164 164),Z2676,Z3916⟩,⟨Z917,Z2031,Z2841,(R (R Z4008 u22 22) u42 42)⟩⟩,⟨⟨⟨Z188,Z4145,Z188,Z188⟩,Z1212,Z2358,Z3293⟩,⟨Z523,(R Z1600 u93 93),(R u57 Z2497 57),Z3633⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),(R u37 Z2712 37),Z3948⟩,⟨Z958,(R (R Z2086 u33 33) u42 42),Z2889,Z4044⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4167,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2380,Z3322⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1654 u94 94),(R Z2618 u179 179),Z3701⟩,⟨Z778,(R u37 Z1906 37),(R Z2777 u22 22),Z3968⟩,⟨(R Z1020 u82 82),(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),Z2260,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z367 71),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2430,Z3425⟩,⟨(R u10 Z653 10),Z1763,(R u60 Z2656 60),Z3823⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z2813,Z3992⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4131,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1187,(R (R Z2325 u105 105) u125 125),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),(R u29 Z1566 29),Z2472,Z3517⟩,⟨(R u7 Z722 7),Z1845,Z2683,Z3926⟩,⟨Z926,Z2051,Z2855,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,Z1219,Z2365,Z3300⟩,⟨Z531,Z1614,Z2541,Z3645⟩,⟨Z764,(R u37 Z1885 37),(R u101 Z2736 101),Z3952⟩,⟨Z969,Z2181,Z2906,Z4049⟩⟩,⟨⟨(R u71 Z328 71),Z1384,Z2388,Z3327⟩,⟨Z591,(R Z1658 u94 94),Z2639,Z3745⟩,⟨Z787,(R u37 Z1911 37),Z2783,Z3972⟩,⟨(R (R Z1046 u5 5) u22 22),Z2228,(R u60 (R u57 Z3000 57) 60),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R Z2270 u124 124),Z3166⟩,⟨Z386,Z1553,Z2437,Z3446⟩,⟨Z693,(R (R Z1788 u3 3) u33 33),Z2660,Z3866⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),Z2829,Z3997⟩⟩,⟨⟨⟨Z179,(R Z4135 u42 42),Z179,Z179⟩,Z1200,Z2339,Z3247⟩,⟨Z500,Z1572,Z2482,Z3525⟩,⟨(R u71 Z736 71),Z1856,Z2692,Z3936⟩,⟨(R Z940 u3 3),Z2056,Z2875,Z4035⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,Z1223,Z2369,Z3310⟩,⟨Z544,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨Z770,(R u101 Z1891 101),Z2754,Z3956⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2191 u171 171),Z2910,Z4069⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1391 u89 89) u123 123),Z2401,Z3353⟩,⟨(R Z595 u74 74),Z1724,(R (R Z2644 u113 113) u123 123),Z3753⟩,⟨Z794,(R u101 Z1934 101),Z2792,Z3976⟩,⟨(R (R Z1075 u69 69) u93 93),Z2232,(R u57 Z3010 57),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R Z4105 u42 42),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R (R Z1127 u82 82) u94 94),(R u60 Z2243 60),(R u57 Z3015 57)⟩,⟨(R u7 Z342 7),Z1428,Z2411,Z3386⟩,⟨(R Z621 u5 5),Z1751,(R u60 Z2649 60),Z3774⟩,⟨Z799,(R u101 Z1939 101),Z2799,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4122,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),Z1558,(R (R Z2458 u64 64) u176 176),Z3489⟩,⟨(R u7 Z707 7),Z1817,Z2666,(R Z3902 u22 22)⟩,⟨(R u26 (R u18 Z873 18) 26),Z2028,Z2836,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z185,Z4141,Z185,Z185⟩,(R Z1206 u22 22),(R Z2351 u42 42),(R Z3262 u123 123)⟩,⟨(R Z515 u3 3),Z1589,Z2487,Z3551⟩,⟨(R u71 Z746 71),Z1867,(R u37 Z2703 37),Z3943⟩,⟨Z950,Z2061,(R (R Z2885 u64 64) u184 184),(R Z4041 u42 42)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4161,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1228,Z2374,Z3318⟩,⟨(R u10 Z550 10),Z1651,Z2613,Z3696⟩,⟨Z775,(R u101 Z1901 101),Z2767,Z3963⟩,⟨(R Z1017 u82 82),Z2214,(R u57 Z2924 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),Z2254,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u71 Z364 71),(R (R Z1444 u90 90) u124 124),Z2420,Z3413⟩,⟨(R (R Z649 u69 69) u93 93),Z1758,Z2653,Z3816⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z2807,Z3989⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z3231⟩,⟨(R u26 (R u10 Z443 10) 26),Z1563,Z2463,Z3501⟩,⟨(R u7 Z716 7),(R Z1842 u164 164),Z2677,Z3919⟩,⟨Z919,Z2033,Z2843,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z189,Z4146,Z189,Z189⟩,Z1213,Z2359,Z3294⟩,⟨Z525,(R Z1603 u93 93),(R u57 Z2499 57),Z3635⟩,⟨Z758,(R u37 Z1875 37),(R u37 Z2714 37),Z3949⟩,⟨Z961,(R u122 Z2157 122),Z2893,Z4045⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2382,Z3323⟩,⟨Z577,(R Z1655 u94 94),(R Z2619 u179 179),Z3703⟩,⟨Z779,(R u37 Z1907 37),(R Z2778 u22 22),Z3969⟩,⟨Z1021,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4114 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),Z2262,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u71 Z368 71),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2432,Z3427⟩,⟨Z656,Z1765,Z2657,Z3824⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 (R u71 Z1988 71) 101),Z2815,Z3993⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4132 u42 42),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1189,Z2329,(R (R Z3235 u64 64) u191 191)⟩,⟨Z493,(R u29 Z1568 29),Z2473,Z3519⟩,⟨(R u7 Z723 7),Z1846,Z2685,Z3928⟩,⟨Z932,Z2053,Z2858,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1220,Z2366,Z3304⟩,⟨Z535,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u18 Z2548 18),Z3651⟩,⟨Z765,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2742 101),Z3953⟩,⟨Z970,Z2183,Z2907,Z4066⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u89 89),Z2389,Z3328⟩,⟨Z592,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),Z3746⟩,⟨Z788,(R u37 Z1913 37),Z2786,Z3973⟩,⟨Z1050,(R u60 Z2229 60),(R u60 (R u57 Z3001 57) 60),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),(R Z2272 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z387,(R u29 Z1554 29),Z2439,Z3449⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1791 u3 3) u33 33),(R u60 Z2661 60),Z3868⟩,⟨(R u65 Z849 65),Z2011,Z2830,Z3998⟩⟩,⟨⟨⟨Z181,(R Z4136 u42 42),Z181,Z181⟩,Z1201,Z2343,Z3257⟩,⟨Z503,Z1584,Z2483,Z3545⟩,⟨(R u71 Z739 71),Z1857,(R Z2694 u124 124),Z3938⟩,⟨(R Z943 u3 3),Z2057,(R (R Z2880 u64 64) u184 184),Z4037⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4156,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1224,Z2370,(R Z3311 u124 124)⟩,⟨Z545,Z1637,(R (R Z2590 u82 82) u113 113),Z3666⟩,⟨Z771,(R u101 Z1892 101),Z2755,Z3958⟩,⟨Z1001,(R Z2193 u171 171),Z2911,(R Z4070 u42 42)⟩⟩,⟨⟨Z334,(R Z1392 u123 123),Z2404,Z3359⟩,⟨(R Z596 u74 74),(R (R (R Z1734 u2 2) u33 33) u42 42),(R Z2645 u123 123),Z3754⟩,⟨Z795,(R u101 Z1935 101),Z2793,Z3978⟩,⟨(R (R Z1123 u82 82) u94 94),(R u60 Z2233 60),(R u57 Z3011 57),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1128 u82 82) u94 94),Z2250,(R u57 Z3106 57)⟩,⟨(R u7 Z343 7),Z1437,Z2414,Z3388⟩,⟨Z626,Z1752,Z2650,Z3810⟩,⟨Z800,(R u101 Z1940 101),Z2800,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u37 Z2278 37),(R u122 Z3201 122)⟩,⟨(R u1 Z402 1),Z1559,(R (R Z2460 u64 64) u176 176),Z3491⟩,⟨(R u7 Z710 7),Z1818,(R u60 Z2667 60),Z3906⟩,⟨(R u26 (R u18 Z879 18) 26),Z2029,Z2837,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z186,Z4142,Z186,Z186⟩,Z1209,(R Z2354 u42 42),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z519 u3 3),Z1597,(R u57 Z2490 57),Z3613⟩,⟨(R u71 Z748 71),Z1868,(R u37 Z2706 37),Z3945⟩,⟨Z952,(R u57 Z2076 57),Z2886,Z4042⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1341,Z2375,Z3319⟩,⟨Z551,Z1652,(R Z2615 u179 179),Z3697⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),Z2770,Z3965⟩,⟨(R Z1018 u82 82),(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),Z2256,(R u57 Z3116 57)⟩,⟨(R u71 Z365 71),(R (R Z1446 u90 90) u124 124),Z2424,Z3415⟩,⟨(R (R Z651 u69 69) u93 93),Z1760,Z2654,Z3820⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z2808,(R Z3990 u42 42)⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,(R u71 Z1175 71),(R u101 Z2311 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u26 (R u10 Z446 10) 26),(R u29 Z1564 29),Z2466,Z3505⟩,⟨(R u7 Z719 7),(R Z1843 u164 164),Z2679,(R Z3922 u42 42)⟩,⟨Z922,Z2034,Z2847,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,Z1215,Z2361,Z3298⟩,⟨Z526,(R Z1605 u93 93),(R u57 Z2503 57),Z3641⟩,⟨Z761,(R u37 Z1879 37),(R u37 Z2716 37),Z3950⟩,⟨Z964,(R (R Z2165 u74 74) u105 105),Z2895,Z4046⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2383,Z3324⟩,⟨Z579,(R Z1656 u94 94),(R Z2620 u179 179),Z3706⟩,⟨Z780,(R u37 Z1908 37),Z2780,Z3970⟩,⟨(R Z1022 u82 82),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4115 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2264,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u71 Z369 71),(R (R (R u29 Z1471 29) u30 30) u157 157),Z2434,Z3443⟩,⟨(R u10 Z659 10),Z1773,(R u60 Z2658 60),Z3825⟩,⟨(R u18 (R u1 Z817 1) 18),(R u101 (R u71 Z1997 71) 101),Z2817,Z3994⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4133 u42 42),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1191,Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨Z496,(R u29 Z1569 29),Z2476,Z3521⟩,⟨(R u7 Z725 7),Z1848,Z2686,Z3930⟩,⟨Z935,Z2054,Z2859,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,Z1221,Z2367,Z3305⟩,⟨Z538,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u18 Z2554 18),Z3661⟩,⟨Z768,(R u101 Z1889 101),(R (R Z2748 u113 113) u125 125),Z3954⟩,⟨(R u18 Z971 18),Z2185,Z2908,Z4067⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1389 u89 89) u123 123),Z2392,Z3351⟩,⟨(R Z593 u74 74),(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3749⟩,⟨Z790,(R u101 Z1932 101),Z2788,Z3974⟩,⟨Z1053,Z2230,(R u60 (R u57 Z3002 57) 60),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4119,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u71 Z1161 71),(R Z2273 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z389 1) 10),(R u29 Z1555 29),Z2444,Z3469⟩,⟨(R Z700 u74 74),Z1799,(R u60 Z2662 60),Z3896⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2022,Z2832,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z182,(R Z4138 u42 42),Z182,Z182⟩,Z1202,Z2344,(R (R Z3258 u123 123) u125 125)⟩,⟨Z509,Z1585,Z2484,Z3547⟩,⟨(R u71 Z740 71),Z1858,(R Z2697 u124 124),Z3939⟩,⟨Z945,Z2058,(R (R Z2881 u64 64) u184 184),Z4038⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4157,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1225,Z2371,(R Z3313 u124 124)⟩,⟨Z546,Z1638,Z2594,Z3668⟩,⟨Z772,(R u101 Z1895 101),Z2758,Z3959⟩,⟨Z1002,(R Z2194 u171 171),(R u57 Z2919 57),Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1393 u89 89) u123 123),Z2406,Z3382⟩,⟨Z597,(R (R (R Z1737 u2 2) u33 33) u42 42),(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨Z796,(R u101 Z1936 101),Z2794,Z3979⟩,⟨(R (R Z1124 u82 82) u94 94),(R u60 Z2240 60),(R u57 Z3012 57),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2251,(R u57 Z3110 57)⟩,⟨(R u7 Z344 7),(R (R Z1442 u90 90) u124 124),Z2415,Z3390⟩,⟨Z629,Z1753,Z2651,Z3811⟩,⟨Z801,(R u101 Z1941 101),Z2804,Z3987⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R (R Z3208 u94 94) u125 125)⟩,⟨(R u65 Z424 65),Z1560,(R (R Z2461 u64 64) u176 176),Z3495⟩,⟨(R u7 Z713 7),Z1825,Z2674,Z3910⟩,⟨(R (R u18 (R Z887 u2 2) 18) u22 22),Z2030,Z2839,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z187,Z4143,Z187,Z187⟩,Z1210,Z2356,Z3292⟩,⟨Z522,Z1598,(R u57 Z2493 57),Z3632⟩,⟨(R u71 Z749 71),Z1869,(R u37 Z2710 37),Z3947⟩,⟨Z954,(R u57 Z2080 57),Z2888,Z4043⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4164,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1358,Z2377,Z3321⟩,⟨(R u10 Z557 10),(R Z1653 u94 94),(R Z2616 u179 179),Z3699⟩,⟨Z777,Z1905,(R Z2776 u22 22),Z3967⟩,⟨(R Z1019 u82 82),(R Z2218 u105 105),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2258,(R u57 Z3117 57)⟩,⟨(R u71 Z366 71),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2427,Z3424⟩,⟨Z652,Z1761,(R u60 Z2655 60),Z3821⟩,⟨Z808,(R u37 (R u7 Z1973 7) 37),Z2811,Z3991⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,Z1182,(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 (R u10 Z452 10) 26),(R u29 Z1565 29),Z2470,Z3506⟩,⟨(R u7 Z720 7),(R Z1844 u164 164),Z2680,Z3924⟩,⟨Z924,Z2049,Z2850,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,Z1217,Z2362,Z3299⟩,⟨Z529,Z1606,(R Z2511 u33 33),Z3644⟩,⟨Z762,(R u37 Z1880 37),(R u101 Z2729 101),(R Z3951 u42 42)⟩,⟨Z966,Z2170,Z2903,Z4048⟩⟩,⟨⟨(R u71 Z327 71),Z1373,Z2385,Z3325⟩,⟨Z581,Z1657,Z2626,Z3742⟩,⟨Z785,(R u37 Z1910 37),Z2781,(R Z3971 u42 42)⟩,⟨Z1023,Z2223,(R (R u122 (R Z2998 u90 90) 122) u124 124),(R Z4086 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1146 7),Z2267,Z3158⟩,⟨(R u71 Z370 71),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2435,Z3445⟩,⟨(R u10 Z665 10),(R (R Z1787 u3 3) u33 33),Z2659,Z3854⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 (R u71 Z1999 71) 101),Z2824,Z3995⟩⟩,⟨⟨⟨Z178,(R Z4134 u42 42),Z178,Z178⟩,Z1199,Z2333,Z3245⟩,⟨Z499,Z1571,Z2478,Z3524⟩,⟨(R Z728 u143 143),Z1852,Z2689,Z3932⟩,⟨(R Z938 u3 3),Z2055,Z2863,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z290,Z4153,Z290,Z290⟩,Z1222,Z2368,Z3306⟩,⟨Z540,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u18 Z2560 18),Z3663⟩,⟨Z769,(R u101 Z1890 101),Z2753,Z3955⟩,⟨(R u18 Z982 18),Z2188,Z2909,Z4068⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1390 u89 89) u123 123),Z2394,Z3352⟩,⟨(R Z594 u74 74),Z1712,(R Z2643 u113 113),Z3752⟩,⟨Z791,(R u101 Z1933 101),Z2791,Z3975⟩,⟨Z1056,(R u60 Z2231 60),(R u60 (R u57 Z3003 57) 60),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4120,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R Z2274 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z392 1) 10),(R u29 Z1556 29),Z2450,Z3472⟩,⟨(R (R Z701 u74 74) u94 94),Z1813,(R u60 Z2664 60),Z3898⟩,⟨(R u26 (R u18 Z866 18) 26),Z2023,Z2833,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z183,(R Z4139 u42 42),Z183,Z183⟩,(R Z1203 u22 22),Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨Z512,Z1586,Z2485,Z3548⟩,⟨(R u71 Z742 71),Z1865,(R Z2699 u124 124),Z3940⟩,⟨Z947,Z2059,(R (R Z2883 u64 64) u184 184),Z4039⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4158,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1226,Z2372,(R Z3316 u124 124)⟩,⟨(R u10 Z547 10),Z1641,Z2604,Z3670⟩,⟨Z773,(R u101 Z1896 101),Z2764,Z3960⟩,⟨Z1004,(R Z2195 u171 171),(R u57 Z2920 57),Z4072⟩⟩,⟨⟨(R u7 Z340 7),Z1425,Z2408,Z3384⟩,⟨(R Z598 u74 74),Z1749,Z2647,Z3757⟩,⟨Z797,(R u101 Z1937 101),Z2795,(R Z3980 u22 22)⟩,⟨(R Z1125 u82 82),Z2241,(R u57 Z3013 57),Z4103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451689 ok2451689)
