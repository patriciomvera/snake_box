import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2443280 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522835) (lf 286725) (lf 286725)) (node (lf 53328528744465) (lf 12214362166) (lf 53328528744465) (lf 53328528744465)) (lf 1556656) (lf 1013431976714764496)) (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (node (lf 10846928735012479320070) (lf 15301640271) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5436448781) (lf 136905372803301)) (node (node (lf 117110136283283) (lf 3506545) (lf 117110136283283) (lf 117110136283283)) (lf 1062946280693907596) (lf 121510599237829) (lf 110621361574202983892762670)) (node (node (lf 32437673631771) (lf 100065759117336) (lf 32437673631771) (lf 32437673631771)) (lf 3557072917) (lf 53332555702301) (lf 17114833147))) (node (node (node (lf 9463472261) (lf 3391779) (lf 9463472261) (lf 9463472261)) (node (lf 15100813457) (lf 13893058618) (lf 15100813457) (lf 15100813457)) (lf 55530505183301) (lf 15772475619)) (node (node (lf 82209907429036952849055752) (lf 3408215) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 15637733513) (lf 131955623329876) (lf 15637733513) (lf 15637733513)) (lf 663631) (lf 16040943787)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 119311441649815) (lf 62129856946257)) (node (node (lf 981871590655615122) (lf 94568469331996) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 123709890863261) (lf 139105067180253))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 14362001475) (lf 12013887651) (lf 12013887651)) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 139653010145376) (lf 102816082665643) (lf 102816082665643)) (lf 101553310987325458780586000) (lf 59930162339885)) (node (node (lf 118208171548823) (lf 12080701492) (lf 118208171548823) (lf 118208171548823)) (lf 16174686383) (lf 1117015867454570708) (lf 1085498367919390896)) (node (node (lf 990879889489084556) (lf 139648446742556) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911276715) (lf 53332690001951) (lf 140203706269886))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 1695816) (lf 125905692565667) (lf 125905692565667)) (lf 745551) (lf 1071984270166999238)) (node (node (lf 46732801122323) (lf 3359083) (lf 46732801122323) (lf 46732801122323)) (lf 59926403964965) (lf 14295916691) (lf 139104127393965)) (node (node (lf 2214797321) (lf 15033491552) (lf 2214797321) (lf 2214797321)) (lf 3691405331) (lf 14832853147) (lf 137454121795762)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 12819325111) (lf 8265145767599913156766) (lf 3522821)))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 13893025846) (lf 10805829789) (lf 10805829789)) (lf 1441952) (lf 1013431976446263456)) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 15503515811) (lf 16107044943) (lf 15503515811) (lf 15503515811)) (lf 7315628109) (lf 1117024664621465828)) (node (node (lf 99516071190661) (lf 3424627) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 10404368998033204142098) (lf 10201137176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148162708) (lf 68725718556701) (lf 17114816747))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 6644080675) (lf 125356808634426) (lf 6644080675) (lf 6644080675)) (lf 55531042086981) (lf 1876069)) (node (node (lf 10805715081) (lf 3539287) (lf 10805715081) (lf 10805715081)) (node (lf 15637815433) (lf 123159664394326) (lf 15637815433) (lf 15637815433)) (lf 1712335) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 999917878962077846) (lf 13577312605488510795824)) (node (node (lf 15944730714125) (lf 10469531676) (lf 15944730714125) (lf 15944730714125)) (lf 104465887019158) (lf 139103053717661) (lf 139105000063196))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 15301640259) (lf 29140078338083) (lf 29140078338083)) (lf 1035941177349128326) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 138553766936676) (lf 102816082649251) (lf 102816082649251)) (lf 1080987069898670284) (lf 132507057873069)) (node (node (lf 118209782210711) (lf 1105987) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 1117015867454554264) (lf 1007699)) (node (node (lf 2214846491) (lf 13087637548) (lf 2214846491) (lf 2214846491)) (lf 1126004372998078618) (lf 105784551419033653416149022) (lf 3195139))) (node (node (node (lf 112711552868493) (lf 3227975) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369347237) (lf 15301640264) (lf 15369347237) (lf 15369347237)) (lf 1679555) (lf 1071983720075411622)) (node (node (lf 29138736029701) (lf 3309933) (lf 29138736029701) (lf 29138736029701)) (lf 11068532857727317475340) (lf 8043744303020015894674) (lf 9298240007368015970476)) (node (node (lf 88520954929289) (lf 15436144742) (lf 88520954929289) (lf 88520954929289)) (lf 12550840499) (lf 16846119067) (lf 16712007896)) (node (node (lf 14966579355) (lf 12080185396) (lf 14966579355) (lf 14966579355)) (lf 12819292335) (lf 53332690051105) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 125356540198966) (lf 88521223381137) (lf 88521223381137)) (lf 680003) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3342675) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005875298467) (lf 16912449615) (lf 127005875298467) (lf 127005875298467)) (lf 15906513101) (lf 7449960491)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 7449468971) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 117657945423896) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 123709890977949) (lf 16846119099))) (node (node (node (lf 13221666949) (lf 3457325) (lf 13221666949) (lf 13221666949)) (node (lf 87650737709102135901454371) (lf 138550948364346) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125908377247941) (lf 13134568226422340206660)) (node (node (lf 14027071633) (lf 3277151) (lf 14027071633) (lf 14027071633)) (node (lf 127555161342088) (lf 16644751446) (lf 127555161342088) (lf 127555161342088)) (lf 1712209) (lf 68727060930661)) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 119311441764505) (lf 132507192107185)) (node (node (lf 10478164982626875768844) (lf 116558702215196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 20938391576) (lf 9298167940976811344028) (lf 1720444884832075838))) (node (node (node (lf 9739988966106397196292) (lf 3227961) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 16107044931) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453641) (lf 61029808365607)) (node (node (lf 14161240211) (lf 3506533) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 138553901154406) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839167571) (lf 139104396091621)) (node (node (lf 7896026205551422750854) (lf 1695751) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16174686353) (lf 6241869851) (lf 679987)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 140202833862875) (lf 3285391))) (node (node (node (lf 918820095555379332) (lf 3424585) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517413499013) (lf 16912449608) (lf 99517413499013) (lf 99517413499013)) (lf 1925327) (lf 62129454243913)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 130303739125925) (lf 1531274456545771588) (lf 62129856929895)) (node (node (lf 119307817394325) (lf 2031751) (lf 119307817394325) (lf 119307817394325)) (lf 12282388643) (lf 68725987057755) (lf 8389615723)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325151) (lf 1585320401457348640) (lf 3260687)))) (node (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 15100813469) (lf 138550679928886) (lf 15100813469) (lf 15100813469)) (lf 1728707) (lf 106993846205060452603936802)) (node (node (lf 2214731785) (lf 3473749) (lf 2214731785) (lf 2214731785)) (node (lf 11208532105) (lf 117661971955796) (lf 11208532105) (lf 11208532105)) (lf 15906611405) (lf 15906726115)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91277957943850287122169894) (lf 1540278906820018198) (lf 9372026984762365821102)) (node (node (lf 120407194820755) (lf 131951596797976) (lf 120407194820755) (lf 120407194820755)) (lf 30239992635415) (lf 123709890928845) (lf 208915598884972))) (node (node (node (lf 73735) (lf 3211569) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 1695811) (lf 15235063971) (lf 15235063971)) (lf 1026932878448541828) (lf 13134568224772871192612)) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 32438613270563) (lf 126458870415456) (lf 32438613270563) (lf 32438613270563)) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 87421443301523) (lf 10469212167) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 136904298930389) (lf 132507057660081)) (node (node (lf 121506840682637) (lf 126454307012636) (lf 121506840682637) (lf 121506840682637)) (lf 11585104751532957909018) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 684626317392527492) (lf 3440955) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 16912449603) (lf 11611185315) (lf 11611185315)) (lf 12101532526851584983048) (lf 13208364209916567142438)) (node (node (lf 29138736029715) (lf 3424615) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 2214797335) (lf 14228185172) (lf 2214797335) (lf 2214797335)) (lf 3959857203) (lf 104576584825608357357961242) (lf 2056371)) (node (node (lf 6375858207) (lf 131952938975276) (lf 6375858207) (lf 6375858207)) (lf 69823216705583) (lf 140202699612375) (lf 3416479))) (node (node (node (lf 647199) (lf 3162443) (lf 647199) (lf 647199)) (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 1053962173398220994) (lf 15638257893)) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 130303739076749) (lf 1531274456545656852) (lf 69826572574767)) (node (node (lf 972861642219094152) (lf 17046757502) (lf 972861642219094152) (lf 972861642219094152)) (lf 6863008549520194945170) (lf 53332555767885) (lf 8523833435)) (node (node (lf 53328528793625) (lf 16644472884) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 123710025212065) (lf 3490065))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625473221738958618640) (lf 13087719478) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1556640) (lf 8302034753247350751392)) (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 10847144907794593103878) (lf 15302516836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6241755205) (lf 16175145189)) (node (node (lf 86321931657349) (lf 3539313) (lf 86321931657349) (lf 86321931657349)) (lf 1062944631225090188) (lf 121510599237781) (lf 132507192090855)) (node (node (lf 32437539397651) (lf 102264782405656) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 68725987057693) (lf 16980599019))) (node (node (node (lf 10000343173) (lf 3457315) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 116560715481146) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042054213) (lf 15504007331)) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 11879620745) (lf 16644735060) (lf 11879620745) (lf 11879620745)) (lf 647239) (lf 9224444023324234498218)) (node (node (lf 30238247673875) (lf 3506557) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 999917878962176198) (lf 13577312605488510992464)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642742935) (lf 139103322218653) (lf 139105000063196))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 14362894422) (lf 15235113123) (lf 15235113123)) (lf 98531217785703672605851654) (lf 1062977070778040516)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 118209782161559) (lf 12214919222) (lf 118209782161559) (lf 118209782161559)) (lf 1450157) (lf 1008925627905638552) (lf 1085498367650955440)) (node (node (lf 990878240020267148) (lf 98967589650476) (lf 990878240020267148) (lf 990878240020267148)) (lf 102816351084699) (lf 69825498701855) (lf 1148555359906676926))) (node (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229436579) (lf 14227767368) (lf 125906229436579) (lf 125906229436579)) (lf 876623) (lf 1071984270166999206)) (node (node (lf 15944596496389) (lf 3391851) (lf 15944596496389) (lf 15944596496389)) (lf 59926403915789) (lf 14698602707) (lf 9298240007368016167116)) (node (node (lf 10330320810210796666888) (lf 15301640199) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840803) (lf 14967070931) (lf 16712007896)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 12819325103) (lf 9371954918371161129118) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 116560447045686) (lf 10805829785) (lf 10805829785)) (lf 1597507) (lf 1013430876934635680)) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 12282355879) (lf 16107823216) (lf 12282355879) (lf 12282355879)) (lf 100344827939109294114897932) (lf 1925227)) (node (node (lf 117108257235077) (lf 3473779) (lf 117108257235077) (lf 117108257235077)) (lf 4228259887) (lf 990910679573217428) (lf 140203907735727)) (node (node (lf 10404369013426501148690) (lf 10201194520) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 99517749035156) (lf 68725718491165) (lf 17114816731))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (lf 55531042021381) (lf 57731139264581)) (node (node (lf 11879456905) (lf 3359067) (lf 11879456905) (lf 11879456905)) (node (lf 96768164659336) (lf 125358687682646) (lf 96768164659336) (lf 96768164659336)) (lf 1695943) (lf 62129722712109)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 999917328870719638) (lf 13577312605488242360368)) (node (node (lf 10478164982626875818004) (lf 13087506460) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 100617260679318) (lf 139103053652125) (lf 16980476124))) (node (node (node (lf 40133315338245) (lf 3424567) (lf 40133315338245) (lf 40133315338245)) (node (lf 55528357404707) (lf 15302418532) (lf 55528357404707) (lf 55528357404707)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 139653278580836) (lf 129204361715875) (lf 129204361715875)) (lf 1008921229322190992) (lf 139104127639781)) (node (node (lf 6715326495144419672198) (lf 1597575) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16174686381) (lf 1794139) (lf 1007667)) (node (node (lf 4228128799) (lf 11543314476) (lf 4228128799) (lf 4228128799)) (lf 1126004372998013082) (lf 105785658228184424664121374) (lf 3227907))) (node (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 15435874376) (lf 12148056197) (lf 12148056197)) (lf 1794253) (lf 1908841)) (node (node (lf 46730922074117) (lf 3211631) (lf 46730922074117) (lf 46730922074117)) (lf 11068532859376786243596) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 119307817394327) (lf 16107044871) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 9224371956933029675162) (lf 16712007896)) (node (node (lf 12819095703) (lf 13893009460) (lf 12819095703) (lf 12819095703)) (lf 12819292319) (lf 53332689952801) (lf 3162383)))) (node (node (node (node (lf 1597587) (lf 3326235) (lf 1597587) (lf 1597587)) (node (lf 10805813401) (lf 126456051843126) (lf 10805813401) (lf 10805813401)) (lf 811075) (lf 6778806307)) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 127005875364007) (lf 16913129596) (lf 127005875364007) (lf 127005875364007)) (lf 14832738501) (lf 7181459499)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 1761367) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 123155503644696) (lf 120407060603027) (lf 120407060603027)) (lf 4228309031) (lf 139103053766869) (lf 9372081034554964132026))) (node (node (node (lf 13221798021) (lf 3522861) (lf 13221798021) (lf 13221798021)) (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (lf 125907840311429) (lf 13134568226422340206628)) (node (node (lf 14027202705) (lf 3318163) (lf 14027202705) (lf 14027202705)) (node (lf 127555161325704) (lf 138552827412566) (lf 127555161325704) (lf 127555161325704)) (lf 53331750395977) (lf 62129722662989)) (node (node (lf 84022336846697872777953286) (lf 3539327) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62125695688749) (lf 136904298930391) (lf 132507192074417)) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (lf 1531963) (lf 9298167940976811278492) (lf 1720444884831944766))) (node (node (node (lf 9731907717) (lf 3277113) (lf 9731907717) (lf 9731907717)) (node (lf 55528357404677) (lf 16107724912) (lf 55528357404677) (lf 55528357404677)) (lf 57729796874309) (lf 13208364209916567371846)) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6107603027) (lf 132507057823949)) (node (node (lf 1253401) (lf 1105999) (lf 1253401) (lf 1253401)) (lf 16174686353) (lf 6376087635) (lf 1666398938913718322)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (lf 34638576148527) (lf 140202833862871) (lf 3293443))) (node (node (node (lf 918828891648401540) (lf 3457353) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229502117) (lf 17046683720) (lf 125906229502117) (lf 125906229502117)) (lf 1794243) (lf 62129454227529)) (node (node (lf 46732801122309) (lf 3309935) (lf 46732801122309) (lf 46732801122309)) (lf 130303739125901) (lf 1531274456545771540) (lf 69826572574827)) (node (node (lf 119307817394313) (lf 16912449543) (lf 119307817394313) (lf 119307817394313)) (lf 12282388627) (lf 53332555816989) (lf 8389615707)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 1585320401457250336) (lf 3293455)))) (node (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 139650191573046) (lf 10805780625) (lf 10805780625)) (lf 1859779) (lf 15504023779)) (node (node (lf 5435957257) (lf 3490133) (lf 5435957257) (lf 5435957257)) (node (lf 15637733541) (lf 123159530176596) (lf 15637733541) (lf 15637733541)) (lf 14832738445) (lf 16846266603)) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879702699) (lf 1540282755446259734) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 16644243480) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 139103322218709) (lf 208915598884956))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 1695939) (lf 11476983971) (lf 11476983971)) (lf 1026937276495052932) (lf 13134568226422339960868)) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 58826892337187) (lf 131956428636256) (lf 58826892337187) (lf 58826892337187)) (lf 53331750363153) (lf 62129722466349)) (node (node (lf 100615582834835) (lf 10470088732) (lf 100615582834835) (lf 100615582834835)) (lf 11879702701) (lf 123709622493337) (lf 1085498367919587536)) (node (node (lf 720662262378037388) (lf 131951865233436) (lf 720662262378037388) (lf 720662262378037388)) (lf 11585104751532957843482) (lf 53332690034775) (lf 140204511707358))) (node (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 12148056227) (lf 16913031292) (lf 12148056227) (lf 12148056227)) (lf 12101532530700077023240) (lf 13208364209366475784230)) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941055131685) (lf 16913465468) (lf 26941055131685) (lf 26941055131685)) (lf 102157552558725185994768402) (lf 139104127590605)) (node (node (lf 1677910025) (lf 14362001415) (lf 1677910025) (lf 1677910025)) (lf 3557187619) (lf 14967087323) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 16644407340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 122610245099679) (lf 3449251))) (node (node (node (lf 647215) (lf 3195211) (lf 647215) (lf 647215)) (node (lf 30239724199971) (lf 14362992726) (lf 30239724199971) (lf 30239724199971)) (lf 1679437) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (lf 792728653582860428) (lf 121510599237843) (lf 69826438324327)) (node (node (lf 972865490711134344) (lf 85772107743256) (lf 972865490711134344) (lf 972865490711134344)) (lf 1482805) (lf 68725987057749) (lf 8523833403)) (node (node (lf 18143888220177) (lf 138550545711156) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833759) (lf 123710025179297) (lf 3522833))))) (node (node (node (node (node (lf 1106053) (lf 3211543) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 12214403126) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12752126112) (lf 1013431976714764448)) (node (node (lf 1695889) (lf 3440973) (lf 1695889) (lf 1695889)) (node (lf 11745419427) (lf 15435874383) (lf 11745419427) (lf 11745419427)) (lf 7315497029) (lf 16712016101)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693858444) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 50031738724379) (lf 10201096216) (lf 50031738724379) (lf 50031738724379)) (lf 99517816152213) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 15772442787)) (node (node (lf 10805715085) (lf 3473751) (lf 10805715085) (lf 10805715085)) (node (lf 15637815461) (lf 138552693194836) (lf 15637815461) (lf 15637815461)) (lf 778319) (lf 1941613)) (node (node (lf 47830433718291) (lf 3539325) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 999917878962176150) (lf 13577312605488510992432)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 139103053717709) (lf 16980590828))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 15033172035) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98531217821735768159698950) (lf 1062977070778040484)) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 131956697071716) (lf 129204227498147) (lf 129204227498147)) (lf 101553901350691461298487312) (lf 132507057873125)) (node (node (lf 100615985488019) (lf 12483354682) (lf 100615985488019) (lf 100615985488019)) (lf 11879686289) (lf 1117012018962530456) (lf 1085497268139327664)) (node (node (lf 990879889489035404) (lf 100067101294636) (lf 990879889489035404) (lf 990879889489035404)) (lf 855786745484361882) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 95117487743109) (lf 3227973) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 14362001480) (lf 12148121765) (lf 12148121765)) (lf 12175328519692063703106) (lf 1044962122311188646)) (node (node (lf 29139004497941) (lf 3441003) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292772) (lf 14430134419) (lf 9298240007368016167084)) (node (node (lf 88520954929301) (lf 15301927012) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 14967070875) (lf 2040040)) (node (node (lf 10671579287) (lf 12080144436) (lf 10671579287) (lf 10671579287)) (lf 12819325087) (lf 1843297) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (lf 565315) (lf 1859683)) (node (node (lf 1695903) (lf 3227987) (lf 1695903) (lf 1695903)) (node (lf 15503581351) (lf 2031695) (lf 15503581351) (lf 15503581351)) (lf 14027432133) (lf 7449976939)) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 13892780056) (lf 102815008792731) (lf 102815008792731)) (lf 99517749035156) (lf 123709890978005) (lf 17114816699))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (node (lf 3422871587) (lf 131953878499386) (lf 3422871587) (lf 3422871587)) (lf 97926090784102505085681668) (lf 59930162520101)) (node (node (lf 14026940553) (lf 3391835) (lf 14026940553) (lf 14026940553)) (node (lf 127555161342116) (lf 126458199326806) (lf 127555161342116) (lf 127555161342116)) (lf 1827023) (lf 68726792478821)) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (lf 16040583343) (lf 123709622509781) (lf 13577312604388730732592)) (node (node (lf 10478164982626875817996) (lf 10469572636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 104465886920854) (lf 9298167940976811344076) (lf 2089087))) (node (node (node (lf 40133852209157) (lf 3506487) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894275619) (lf 15435874371) (lf 55528894275619) (lf 55528894275619)) (lf 57729259987013) (lf 1892455)) (node (node (lf 14161207443) (lf 3424613) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 131956831289446) (lf 129205167055019) (lf 129205167055019)) (lf 1080978823360118928) (lf 130307900350637)) (node (node (lf 7895918115861830975622) (lf 589831) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1450129) (lf 6376104027) (lf 811091)) (node (node (lf 6375612447) (lf 13892943916) (lf 6375612447) (lf 6375612447)) (lf 1126002723126591642) (lf 105785658223678075989245982) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 3375433) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369412773) (lf 16107044936) (lf 15369412773) (lf 15369412773)) (lf 1925325) (lf 62129454243941)) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (lf 97318390292645) (lf 51132995624981) (lf 9298240007367613317292)) (node (node (lf 119307280507017) (lf 16107233392) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 1810525) (lf 2056315)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 17114325175) (lf 1585320401457348688) (lf 3211535)))) (node (node (node (node (lf 1597603) (lf 3391773) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 131953610063926) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 7181492323)) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 8486322024707295297670) (lf 17046683727) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (lf 7449468967) (lf 1540282755446358086) (lf 9372026984762366017742)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 4228309015) (lf 121510733455517) (lf 2072701))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 589891) (lf 11476967587) (lf 11476967587)) (lf 125908377182341) (lf 107598382910851810972958756)) (node (node (lf 7674638256168252833928) (lf 3342687) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (lf 62127843418185) (lf 62129722662957)) (node (node (lf 84023517438318590189256710) (lf 10200743943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672337) (lf 123709622509721) (lf 132507057856721)) (node (node (lf 121506572230805) (lf 123155772080156) (lf 121506572230805) (lf 121506572230805)) (lf 11584834533905444192282) (lf 9298154428528259072156) (lf 1720444884026638398))) (node (node (node (lf 10268778629) (lf 3359035) (lf 10268778629) (lf 10268778629)) (node (lf 55528894275589) (lf 2031683) (lf 55528894275589) (lf 55528894275589)) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 16644964464) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704933395) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 1695879) (lf 13745439023113) (lf 13745439023113)) (lf 1466419) (lf 8255168603) (lf 2056419)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (lf 34638576148511) (lf 123710025162911) (lf 3326211))) (node (node (node (lf 918828892453707908) (lf 3490121) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125906229436549) (lf 14227767375) (lf 125906229436549) (lf 125906229436549)) (lf 1925315) (lf 132506789404901)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130304007577765) (lf 1531270608053633044) (lf 69826572574823)) (node (node (lf 720660063086346376) (lf 16912539772) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 68725718605909) (lf 8389615675)) (node (node (lf 18144022470681) (lf 126455917625396) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866551) (lf 1585320401323032608) (lf 3326223)))) (node (node (node (node (lf 4630814725) (lf 3178785) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 13087752250) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 15772459235)) (node (node (lf 5436088337) (lf 3539285) (lf 5436088337) (lf 5436088337)) (node (lf 11879637129) (lf 125358553464916) (lf 11879637129) (lf 11879637129)) (lf 15906480269) (lf 15906726059)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 119311441748119) (lf 9372022478413690945710)) (node (node (lf 120409073868947) (lf 138548666662936) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841255) (lf 123709890928797) (lf 1711436586065690716))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 14227767363) (lf 12013854883) (lf 12013854883)) (lf 1630279) (lf 130307766132933)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 16644833376) (lf 58827831877675) (lf 58827831877675)) (lf 62127843385361) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 11543830572) (lf 118207768879251) (lf 118207768879251)) (lf 1450159) (lf 136903762026649) (lf 1085498367919587504)) (node (node (lf 8117288054694580748428) (lf 16644276252) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104749883086422042) (lf 69825498701915) (lf 140204511707326))) (node (node (node (lf 24740957921293) (lf 3522875) (lf 24740957921293) (lf 24740957921293)) (node (lf 15369281699) (lf 17047249022) (lf 15369281699) (lf 15369281699)) (lf 12101532530700077006856) (lf 128108608643239)) (node (node (lf 29139004465171) (lf 3506535) (lf 29139004465171) (lf 29139004465171)) (node (lf 59926672416811) (lf 17047683198) (lf 59926672416811) (lf 59926672416811)) (lf 14430150867) (lf 139104127590573)) (node (node (lf 2214797333) (lf 14362402902) (lf 2214797333) (lf 2214797333)) (lf 3557187603) (lf 14832853203) (lf 1859763)) (node (node (lf 10805829787) (lf 138550008840236) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 140202699612319) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 56628540137507) (lf 15033172047) (lf 56628540137507) (lf 56628540137507)) (lf 5436448837) (lf 16175145191)) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693907620) (lf 119311307530437) (lf 69826438291503)) (node (node (lf 972865490711117960) (lf 94568200896536) (lf 972865490711117960) (lf 972865490711117960)) (lf 3557187605) (lf 53332555767837) (lf 8255266875)) (node (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 9371806279240076607646) (lf 123709890961569) (lf 3391763))))) (node (node (node (node (node (lf 1204357) (lf 3326231) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 12214460470) (lf 88521357631641) (lf 88521357631641)) (lf 12752126112) (lf 1013431976714698912)) (node (node (lf 1302663) (lf 3457357) (lf 1302663) (lf 1302663)) (node (lf 12282290339) (lf 15436734566) (lf 12282290339) (lf 12282290339)) (lf 5167947789) (lf 16712081641)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 121510330671253) (lf 140203907735783)) (node (node (lf 32437673615379) (lf 13087473688) (lf 32437673615379) (lf 32437673615379)) (lf 12148162724) (lf 51132995575837) (lf 16980598971))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 14026940557) (lf 3490135) (lf 14026940557) (lf 14026940557)) (node (lf 15637717129) (lf 139652204838996) (lf 15637717129) (lf 15637717129)) (lf 909391) (lf 62129722712165)) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 972895731106496662) (lf 111225344864161882050265136)) (node (node (lf 51129505521691) (lf 102265050841116) (lf 51129505521691) (lf 51129505521691)) (lf 104465887019174) (lf 121510330736797) (lf 16980590812))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (lf 963883583311200390) (lf 1044961022799544484)) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 16644866148) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353681) (lf 139104396091627)) (node (node (lf 118209782145171) (lf 1597447) (lf 118209782145171) (lf 118209782145171)) (lf 16174686381) (lf 1117015867454570648) (lf 1007715)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (lf 1126004372998078634) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 15033172040) (lf 11611185285) (lf 11611185285)) (lf 1695949) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 3457387) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786292748) (lf 14698569875) (lf 8855504637150434525356)) (node (node (lf 84122774184073) (lf 15435874311) (lf 84122774184073) (lf 84122774184073)) (lf 12282405043) (lf 14698569883) (lf 2040024)) (node (node (lf 12819095707) (lf 13087703092) (lf 12819095707) (lf 12819095707)) (lf 17114325179) (lf 53332690051153) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 123157516910646) (lf 15100813471) (lf 15100813471)) (lf 581699) (lf 6913040483)) (node (node (lf 1695919) (lf 3277139) (lf 1695919) (lf 1695919)) (node (lf 15503646887) (lf 2031823) (lf 15503646887) (lf 15503646887)) (lf 14832771277) (lf 7315742763)) (node (node (lf 99516339626117) (lf 3539315) (lf 99516339626117) (lf 99516339626117)) (lf 3154468903) (lf 990909030104334484) (lf 131407411994799)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 12148048020) (lf 139103322218715) (lf 16846250171))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (node (lf 6644129827) (lf 16644522042) (lf 6644129827) (lf 6644129827)) (lf 97926681115943859833552900) (lf 59930162274341)) (node (node (lf 11879587985) (lf 3211615) (lf 11879587985) (lf 11879587985)) (node (lf 127554490237064) (lf 131955757547606) (lf 127554490237064) (lf 127554490237064)) (lf 1958095) (lf 59930565189677)) (node (node (lf 47832446984211) (lf 3473791) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 136903762043093) (lf 132507192107241)) (node (node (lf 10478164980977407000588) (lf 13892812828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3691421721) (lf 8265136760400524181660) (lf 1720444884832075870))) (node (node (node (lf 40133852274697) (lf 3522871) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140078338053) (lf 15436636262) (lf 29140078338053) (lf 29140078338053)) (lf 40136939708425) (lf 61029942616103)) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 16644882534) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 139104127639725)) (node (node (lf 7896026202252887867526) (lf 1105992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1974449) (lf 6241869907) (lf 811059)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (lf 9224227823600260169882) (lf 123710025195735) (lf 3260675))) (node (node (node (lf 112711552966797) (lf 3408201) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281669) (lf 2031688) (lf 15369281669) (lf 15369281669)) (lf 1794255) (lf 57731273498697)) (node (node (lf 29139004465157) (lf 3260783) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577771) (lf 51132995510293) (lf 1957999)) (node (node (lf 88520954912905) (lf 2031623) (lf 88520954912905) (lf 88520954912905)) (lf 12550856883) (lf 53332555817045) (lf 8523849851)) (node (node (lf 14966841503) (lf 117659824472116) (lf 14966841503) (lf 14966841503)) (lf 17114325167) (lf 12986944728738600452128) (lf 3244303)))) (node (node (node (node (lf 873787397950718084) (lf 3490077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10805813393) (lf 16644489270) (lf 10805813393) (lf 10805813393)) (lf 1630403) (lf 6913024035)) (node (node (lf 5435957261) (lf 3424597) (lf 5435957261) (lf 5435957261)) (node (lf 11879637157) (lf 17047347326) (lf 11879637157) (lf 11879637157)) (lf 13758931085) (lf 16040960235)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449600047) (lf 1540282755446358038) (lf 8855513644349823500462)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 3691307031) (lf 139103053766813) (lf 1711436586065690716))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 12013838499) (lf 1597512) (lf 12013838499) (lf 12013838499)) (lf 954875284410613892) (lf 13134550210374361710628)) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 125359358771296) (lf 32438747504683) (lf 32438747504683)) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 84023517546408279781031942) (lf 10201653272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1369121227842879504) (lf 136903762043033) (lf 132507057856689)) (node (node (lf 121506840682645) (lf 125354795368476) (lf 121506840682645) (lf 121506840682645)) (lf 11585104751532957909034) (lf 9298167940976408625308) (lf 14093884496544365527102))) (node (node (node (lf 10268844169) (lf 3391803) (lf 10268844169) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 2031811) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12101424440460528091144) (lf 13208337187768711561254)) (node (node (lf 15944596496403) (lf 3408231) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107619411) (lf 139104396091597)) (node (node (lf 1677910037) (lf 14227767303) (lf 1677910037) (lf 1677910037)) (lf 3691421747) (lf 6376087579) (lf 2056403)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (lf 69823216705591) (lf 140202833862815) (lf 3350935))) (node (node (node (lf 647185) (lf 3539273) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 14228774996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1925339) (lf 136904835916005)) (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (lf 130304007577741) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 972865490711134356) (lf 17046683655) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550824083) (lf 51133398294557) (lf 8523833451)) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866543) (lf 123710025212121) (lf 3440913)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277089) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15100813465) (lf 12482838586) (lf 15100813465) (lf 15100813465)) (lf 46734412161093) (lf 15369789603)) (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (node (lf 15637815463) (lf 126458065109076) (lf 15637815463) (lf 15637815463)) (lf 1695823) (lf 16846282987)) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819243183) (lf 122610110881943) (lf 1974385)) (node (node (lf 837756402579759250) (lf 139648178307096) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 139103322218701) (lf 208915598770268))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 14228676692) (lf 15235080355) (lf 15235080355)) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 62128917192721) (lf 68726792429613)) (node (node (lf 100615985504407) (lf 12080021511) (lf 100615985504407) (lf 100615985504407)) (lf 16174686383) (lf 136904298930329) (lf 8892402629997261095088)) (node (node (lf 990879889489084564) (lf 138548935098396) (lf 990879889489084564) (lf 990879889489084564)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 140204511576254))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517413499043) (lf 647240) (lf 99517413499043) (lf 99517413499043)) (lf 647245) (lf 128108608413863)) (node (node (lf 46731190509587) (lf 3539303) (lf 46731190509587) (lf 46731190509587)) (node (lf 24741897609229) (lf 139654889193596) (lf 24741897609229) (lf 24741897609229)) (lf 14698586323) (lf 130307497500845)) (node (node (lf 1677893641) (lf 15033171975) (lf 1677893641) (lf 1677893641)) (lf 3959873587) (lf 16846135515) (lf 1728691)) (node (node (lf 10805829783) (lf 139649520484396) (lf 10805829783) (lf 10805829783)) (lf 69823216672799) (lf 140202699579551) (lf 3514795))) (node (node (node (lf 1187975) (lf 3260747) (lf 1187975) (lf 1187975)) (node (lf 56628540203047) (lf 15034081376) (lf 56628540203047) (lf 56628540203047)) (lf 7315529805) (lf 16712016103)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 119311307530389) (lf 110620845065368920025317422)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 68725987057741) (lf 8255135803)) (node (node (lf 53328528777233) (lf 102266795671606) (lf 53328528777233) (lf 53328528777233)) (lf 12752126112) (lf 123709890896033) (lf 3424531))))))
set_option maxRecDepth 524288 in
private def p2443280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c12387ab09360c123f2c60f09a213d458d8c971125179e3c08add0bce2b4c3ecc67f0ec9179e3c08add0eca1e044fe8add14e6326429b8ab50a7e2b043c38a3306b21db433585e70d0a2b2a2f3c43f09a2108c3078b1b120a241c3f287d910da224c450845509e2179c28a4c998f021d9c56e4c979252241264ac1430a4d324e21186730c75319e0648c66992314dc3b44c8f81e23212630c9df04a219ac63086370d6a183c56c867b15a52e565ca8636991b16e42f74c8b8d6a3182644c53314e62ad4643c423173532162be8c83884613e2640c3d1074d31fe29b876698fb09a43224c7b8a7e1d9a63cc147075531de07684f498eb0ee417583d106620ffa639c2130f5631c624e81c498df0d3c3a24c6d82d20aaa635c6e10f5531a614383a690ff10c432447d188ca1f4443f423b864608ec16b4c6783ca068a41fc8c110151f6e41f88410fb61f7448f88cf18cb1e743a38632988b186c33c8c4498c7312c13782af0c8a191c24a8027086d300e3ba83d718061e62630c66b0c6218ec30782510cfe275a62fc6790559317631987470f31301660287a50926301a340c6810ec931362c98c4c913f24a444f4c5b86de0f841e44c5989321a7423c4c57818631562b081a098a7086c1a6840698a3078c401c0af012103d600180f50f8a24544014c4f88621422626c4df0a1d312e13784350c8d312609f809096732ce442a4c4789be1422622c25d0c89249e49389291075310e34f87609883042c2864c3f8c460a243324c3d86a60d040484879815e0c8404847c78f8e21e42324c3b8dea16fc3da4c39922e1f2261bc4bf0e5930d63b7879898670d641c18b170f3130163d587a70d8e1b5c6024c3189a2145a617c45901361152616c60f0ca930ae3bd83b698530cac19082b0984f247c44bc913112d30961a18c1a98470ca41584c218dea1c8a43dc7550f51205e43d84648fbf1f7c40b4c1f86ce0e2260ec3590705306e12c82aa98330b0c1e64c17820e16a426e850a982b1e1c3c68ade8faf1f5c4414bbf87c62efa609c5bf0f652fc60ee83c9079a07845f84c1186720242607c3f5075130362df87e5124e1eca605c3570705302607e838895d30e241c380fd15d1301e3c18c058f0a11e2601c7b318032d3c48c4bff87de0fc40484bfd856208cc1594b718af617d246acb7111a92fee1f083a897f30a2c0484bf78a7a041c0bc4bf5867e0ac25f9cb3707052fc6192809097df186c3214bed8dba19125f5c25f070d205648e881497d3186c3234be78d4a2f962b687a297c70fec1d44be1892a124c3d14bdf8f021e8a5eec76915792f6e1b383aa97b303e41c543cf8f1a0f3a5ebc76f0d7e1e625eacb090cad2f4e2c48bd18eea1e6a418c2eb10621e625e7c8ff12412f361a1826505652f2e14282aa9793087c29f817a978f18dc5d8cbb1119d2f161f687bc97870d9c1c34bc185f60bf424e8070977f0f940484bbd919e23fc44c4bbb85160fa41d64bb99182248a5dbc31f03c202425dac28706e20eaa5d9c33d05160ac25d8c3830fba210240cc7e3103120c649088ff10612ebe19e8090975b23e4465c91d11952eae15982b1046609da5d4c25b070d2e9e1b58386974b1f6445c85f497471b643d24ba189be142a5cfc7a50f561e0c57d4b9d8b0606c25cdc4d109e92e662c4879c972f2014407c917101d2e563a684f497270db407c838896b717d444acb5b11292e461a1834f13b12e3e1a1826505552e3636e87a497170da41c34a3f947e005a5c4c95914ee02425c3ca37129e2ba2466c9131199287650e8945002d2e16136838e97071f6c44b84f897030d3c1584b7f869e1d0a5bec6850ed52dee342876496f31ebc5bbcb4f116d2dd60f481a096e714bc3b34b71925223da5b7c3d70f652db637b86f116d701f423287ed122e21ea5b4c3a7075607ac0a644fd8eb613f43234b678b521e9a5b2c7810f492d8e33b8764917f230445f4b618a7a1da25afc5f116bb246c5adc91d11712d6626e852696af2c4447c4b55969e23da5a9c36d02020e2246cc91311b12d4609d83a8909f1f8c4274b4f9252249a5a6c387071204045744b4b86ce0ea25a4c7870ec12d1e46a8654968b186c33c8662968716a43d44b41925a212e489884a967f24b4451c913114521163f18844967b13742914b3b8ea61e6c4828b399252246259bcb1510852cd607d84e10a152cce12382b295eb0fb457a4b31920a1d4a597c4d10b1213ca596c34f0416101a1c6c11307192cae0338304965321ac3fac07d0fae1fd2593c5830be12c9613c82aa964708ec14a4b21868e0ab258fc20f0442024258ec34f05592bd61f8834f0122015c57a435186a2015c1584b1b89a21d4a58cc53714c92c5e579891e962b1f7c44d4b13860a0c0411a82d69623247448d4b0f8a7a1d9a586c26d07152c2e273876096132324583c92911a9211e4948846960b08e43134b03836206ac02f818303022c06001807d0f92245c3f64aff8d0e1d923e6c0030f971f343e54afd91fe233a57dc5930b4a11e257cc91d11292bde00184650f96244443e4af585620acc119829495e71f6c41f4af180061f5c3ea4aef8eea1e6241ec91d10792bb63f58915106d2bae132838695d3096c135801695cf19f414782b095cb287c5148a23084613c223ac475002d2b8e13f86f70ca92b8625b85810be9) (ReplayFast.packedGroup 6 0x223c26d448b910a122a3fdc887091511964408464863320d418c4231904608c23fcc8210461076e40d81da817f200405f47f78ffe02fa3f9c7fd017d02863fd80a08fdf1fdc05047eb8ff2028203ec7f300f91f863f5807c8fa71fbc03e401f8fc2007a001c7d300051f3e3e78002997b107c65e4d1f8086347a091c03b0245318e0058c629a6f0d2469b4cbb882632ea602c41518092fc60468bf098e716ac6394cd589be3352140c03d050104ce01d8132850700f414144db8822136a30cc4130c31130e25084c28dff129c37f4701894e1c022e6c4a50b99172625285c88b9712942e5442f881a10ba216c40d0859014601c8050888b00fc2224443807e110a220c03f0881130625084c0898b12842624137807604da09ac03b026933ee2578cfa99f30fd46b74cc78082331a43cc4af10f131462568c5097d70dac5f54437882a10da02cc04100b1132e25484ca899312a4264414d808605320a8c04302a1052e021814a96470c8c5914717895e1c5a14ac0450529178e25685e289d310642744439882a10e221dc41508751c5625787148e3312bc38c471b895e1c6a582c41b1609189e20d86268bc312b42f04447882e111a38ec4af0e39112620b8448829f010c0a74ce1864e33e262bc04119c106d60da8c569aef1bd46164d75824e1e6a6b9c28f055935c61f6840698731344095851687970f2c03e4805800630e44024d6f8f1a1f0a5f4c67917d135b630d86448f931f240014d6b80a60aaa6b4cbd102fe24941dc885d90c2217242ac92910a92ede0578bb69acf1d3c3194d65828e0ea2598c92916611f5600186190faa217c4634d6385860f1a6b0c78f078d357e09c84e701a520be07987cb8312000c3e588108faf11943eb882e9abb01540bd4d5b8b72148a6acc1490751355e3ac87be8abf157c2ad87be9aab126424d83009aa700340218005008204740ba4d51828614a267eca2119f9353e24784990e81353634b87bc847f08fc11ec23d0ec1352e02b81749a931a0c3a245c78b8e17145b54d478686102240ec5ed08961452101c07d04061fac48a881c9a8b1b546a1c2690c953506041808107f934fe38687bc9a7b12b425486088fe31a7417d43cb91e21fc21e2c3cb0eb20f1269dc5bf19dd34e65138a330b7e289269bc221081134d613382b2968f24a45a345b5834a16d2699c76f0f3534c609e85249a5f247c3cf4d2d8d4a192a695c2bd076d34a626884f29a4f009c3234bf987520e9c09f8bf89a4b084c10f85b09a4707ac0484d218aba156c2914d1f880610240f58bae9a3b0fac1f480909a370d345d7469f8f821efc25787590d3e0e9c147871687f70fe41fd80909a330d342044d17891e133625484cc9a2b015c05a4d138d0634463628d0f8c3a1912686c34f08112ee61f684009137226c5dc879e9a171e6c3a484f09a130d340484d0789a21462682c6bf0d722b12681c0270555340623b85ac8b6f12e439645b18b6e11ac2d84cff869e101a67ec945012133ee30d861d0e390df63a8837d09e933e635082d299ef09bc3224cf584b20b0c17d4cf385860912678c4d70b761452677c76f0f651f1648a87c500052196488886499db048428c47e992221fa2675c6230ec133a6338843f19cf115428a889f10d931663ab84190f4e1e942ae8c5899cb1b5c3d14ba58a4e14a427185e292372e9448d4ce386861002670c0a9004605bc02c4cdf960e246266ec6870ed1336e2d4850f0a2213742a34cd98eea335e2c1879a9107220c2324cd58b2615aa669c4bb08b5334614583a6874b0e9414c838a999f07841d44cb1996232e2666c78f18b5332e1b3838a99930e2c3af850c998f009c02c4cc58092091c1554cc3919e18ca660c4d1084613d465fcbbd0c6132f633884251976195c329827d0de22bda65dc6150c2e2bda65cc57b09e5049e3a484f28247049c0918b00996f09e41d549058846241265ac4d1196713cc658c89b1182248c3cd4caf8f3a309c2794cad8a661d9a655c8cd0c61328e343868519462b62654c799194f2d5c3964ca38d622b2a650c43f0cad30461438b68980f0d246084aed866e2bb403e4bcf919e18c25cfc1fd0be9233e5e788ce90172ee4405480d8d621e623b1c67f0ec51f8e3f1880c969b14e43b34afb8f02179c553897914ba1d6457d8b4d13f92bee3c08a5d152e179c5538ca315ba32843428acb0cfe2b4c3078afb173d1fb63f6807c95f71e1c3c08a3306b22a5c3c18a5d0bce2a9c57d8c070eae1a94370849513be143c12880d5194b2ec43194ca38cd632863c0876515b9327e21f8c9d8c1e194a64dc3d1080d07a60f481a299330a3c1d345e78f02179c5394c978922123c3d54c8984da0e1a3eec6750c89179e3c08a5d152e301c3ee8acb0db6179c3aa87ab092609b43244c6195ba2bfc56c47dd8f022b743ee876496b712e42fa47dd8fba2d6a43ec87d08c92d6e3c08adc96371d641c34ae996b6320a482c60f0c611f7633584230bce1e043ac876707120e1c06a8247120a1eac2b68c8311321f7446786370c1e19fc5694905884625e452e86a50c76233c3ee889909f23224560857d15d227022f3c78114ba2a5c6038787146627f41ac8add14e6179c4cf80ed0eca1a145658423120a233c3ee884111320e0c64182510ada31ac4ef49058cfe2b4c3428acb0c1e19ac63086370dc2)) (q (ReplayFast.packedGroup 6 0xd245954e3f89aa13d271ec40308120d245ff48eb91d61bfa71dc10f01fa242271cc36509aa220271bc6110c6138d63a686569c6721f430987cc9bcf205c1ee8de716d538c631182910cc538be13983869c5b0db447748e987ae1ec2361c6c308ca23a20e8c3bd076e07440c44e2b89a613c2714c96b14a22daa713c6f30f6138960e783b89c470db44724e21950229244b18b6a9c3f1bc43294ddb8812376c2014e1d8c3e19226f2cdd11bca1acc40b4e1b87da0e9a70cc3ed0751385e35986a70c5e220c57884d501b613d270aca93002a002c00988f09c2716e43d9491394ee244a6bcc7850f0626340058d789c2310743244e0f8da21e8a706ca8b002a002c00980169c1709e432a4d898f061e146c443dd87be0f743f64d79931a1e0c3c28d789c1307fc2fa4e0781fa043c4774e058ade17c2701c4a1094e1caa700c8bf0be537fe20c841b0ec137f625b85790bd9120e279848309e937ee3e488268b9315342e44df987a236626fbc411081a13d26fac6dd0f511536269854d09e537c62ab8df09b971dec0eb8dca9be7072c0e687b29be302f43e54def894e12943d74ded8822104c5984deb8ef6170c6e54de98ef60f646f3c6f90f6137966e8863b0852205a43dc87b0c91378e0d884f900b6107401a4de1925e223c3294ddf84e20e3a6eec6b310f9376e1f58c3c9b3b07f42be84b91b39376625c8ae89baf326c6cc4dd58b72374e37a87ae9ba31a9c30886329b9f134c2b784f29b9b1bcc35387249b970f6c3d94dc9951e1eac3d386c70dae1e14594406980d22c4a6e3cb550e49244e00589129b8b102420183eb180d370e55c8aad09a236ca66ac00b19a936d66da85269b2b1aac6ca47c789861f1c4444dc1919621ba6dfc8d30c6d36264f58d889b7b1a5c38b4dbb874e0eac0f58db9818205326dbcbad0e4936d60a485e30a4536766ce872a9b67039c2be84f29b6303343b04daf8ef6304a6d6c61b0cee19126d5c77b1b3136a6330866506561c626d3c7af167f2cfc28a4da586421c5a6d1c4230c6d36862b785791105367e25d84b31b1d36764808d9b917e17d26ccc6f50f61365e30786569b2b1aec6c74d61801635826c9c1e703de15aa6c8c6d90f552ca60058b289af72a3c6be8d7a9b1f16f42e18b6a986729dc6be8c32972f002c5cb4d8d89aa13ca6c5c9eb0f561e9c36386d70f0a362600a80130016238a6c3c77d076d361608780fd11cd35be5108d6e9b071ad4649480990e620226b7cd7d1add30261b68c089b031a446bfc003105a0afa6bec7a70f561e0c3c286e1001519ee33d8764972f004c00a88b2826b02f40c48b97026935ee3d387ab0f061e143708b289af3005400988ee9adf1e9c3d587830f0a1b846b0c0150026287266ac0150026231a619c7a70f561e0c3c286e1122700544894bf18aae1f2a594c0150026239a580c2b716012c8e21284f895eb128c594844494bb1a5c38c4a5b8cee186c52bc6470c8a125421b47eb80ba12ec3f54a538e1a1982527c1e501920542525c34307fd291e1618d610029290e3c8856a947f18743b043cf86de0fd41e74a3b86ee0dd42394a3786b60d743e64a0393ce355418084970a1d279e24c84950a1d27263c683c69357184459849878b7a16fc44187d10ffa2bc43098b3092970ddc2708139032e034a4a3cbbf012206341e2419d8ac21e440ce892986ea0f3248ec7570a19245e0be81750a62054248ac75f0a1d06763c88473033a0ddc1e6419d833a11ca489c0131211244620a850e921f0fbc57a490d8eea30ca485c08717e1005e4b6801691fb258447e48f192ea23c2477c93711dd239e4b888e691cb250c47248e39282238a484c959147d23864ae88e091b725a446d48c79276231a462c965118923064bc88c0916724f445948ad929e22b2483c78519a911e64aa847890bf00dc42f4417808e105a205c949081523fe0228b22888f12ac223444989561122455c9551155111625184448887128c221444189461102222c40f0889110e20784428883103c2204479929611e200ac01508f1002e00584788027004c23c401794a6005a47eca47002d23c652d801691df261c00b48e794ae005a472ca03002d238e4f3801691c3290c00b48db949e005a463c9ab002d231652580169183297400b48b39392005a456ca37002d22ae51d801690bf251c00b447388e6005a20bc417002d102e20580168833106400b446988d2005a20ac415002d106e20d80169057217c415481390be204a403c85f100d1196459846480fb22cc03e40039166000a3e7c8f10f9d21a647888ee8c33244430c44db9222136a428c91110a120a6488882890c324444344817922e205a3e4c9170f911f8648a87e08633218418c40bf90c202fa050c8610141007e430801e906721844194885922622123fbc9130fed21c64898870910324744404821923a2082400c91d10011fe648e87f88fe724743f94857923a215a3f5c8c10fd5229e46088a690eb230443a482391fe208a3fdc8ff0ff508c647f8230912323fc47e488f91fe236a439c8ff10e520d649488348ab324a42ac475392161d4a446c90d0ea5221e4878752910b24243a94881920e1d4a34ac8e50d2920d647086949047239c34a482191c61a5230cc8c50c31206e46386188ab322ac2ac4801915a156226dc88d09b51ffe44884da8ffb) (ReplayFast.packedGroup 6 0x47c5188b9b09f228942bd8533144d3b067608a2a9e370d743e44ec38cd6047c518867f1d853c6635487710f313c5e37c86f316d532c6268857b19612d7e5af879a96bb2d743cd4f15804600bc1574f13804e00cc1574e4b823e28c4358866b0cfe28ac50f860f097210fc7254f118d0a09a41564f0f897219c46104f0d84ce01ac18282fb0d3a0b5a73ec11f14621a9435c86b1138e39f45144f0b8cfe199a72bce5708b93c2625c857b0ede1e5c48f89211246225c44888bf0e46394c2fa86f90de605740fc8e6c9c9f1ac421186731cb2057c7274f0790ea1172782c685068609a41598b2b198e192a781c6b10ce632a2780c6b1097224145b888bf11a13bfe6008c349d8728ac7618cdf8d62327c099ccdf186902e605c81329dfb19c421f845a9df722fc40e84f09df31e5c5ae85ec993b19b437a8c9c9aef19b46bb4c9f8dea327a77bc6b114513bd6467879e999304346644ef38af61e7a6abcd5707513bc6755851a910f221c5988845112624641c184f70c5e1e72777cc0708013bb621b86db09261ea43aa86449d7b149c29181ed0182052a6d6cdad1d7a190a775c4b90be53ba629086649dcf15e420f8dfd112b22542784cb786aa32da76dc7771db53b962688514985b28ac6168a289dc711543298b0710d937763538ddc9dc313742844edf8dea36643da87771b1d3b7625c860f0d6610846108bad0c613b6e3bc8b6a9db316fc6c78af50842115276bcb770be53b564958931125e232c43a88910c6e11743958ed3848e012419882aa9da31d343294ecf8b26142a766c7790f5d3b2e46c892d0f5d2cce59986369d7b00cc21b4eb595fe28b2752c5b90f753a863c285930f4d35be6b789c699d316fc2f6411f8eca3af408f8a2519d23ad43528aff145a1d943358ea5144e1a145148a1f0c1e12e421f8e4b14662bec3d385931d421a5c3dd87bd07e21782725c6f51842358646a865299d3047c7528ce90a861d9a69cc3ef0e2d33a608f8a250ece14f451184d1143e1d943358ea5144e1a14343867f145228b4515860f084612e421f845519d221b42dc8d39160e1e0473a4d4d8ca6237446c88a7125a14543a48e70823f047c63f8982823f1d945b98a23023e1a945bd8a290d0e392c51689ff0d6a0ebc4e389e304ca2c6e58d87a4823f287c5b98a230eca353476187650cd63a9451386870cfe28b451584b9120a233447d8c21023d353650f8b7314461d94335868514521a1c33f8a2d1456353446689049a9b23ec45d8a1f1d4a289c25c871f0eca19ac3268c211466179c6a689a703fa15f42f785b90f7e1eec1f78dbc9a9b28844a287a70b2e16ac7648d6117fe3532763c4b915d3039c5744e4b9d8e1d943428a29143e3a945138687145a12e45108945175e269c574c1fd0afa2ba208fcb651465046e08d8007023d2ebe7648e4b1a3a08245d784009d93085c68c4ec781aa03b460f89e29d7f134427985151d772be44504ea58eca2dec5148cad144a2d345118a1f1d8e2dec5148ea51d7e271c35a8eba9d7f28846b7859f0b1e3afc3d24ea594421e143c18d610b3e1eac7528a290d4a2d345118765195a289450f8ec79d7a3b06337860f09a23b04211856d0c623b165de84f09d871a145144ec1887e13443078423198218c446488d1113e21d428c851508aa11642dc84b102aa180429f89829d7f1b3c6b04ebd8cfe28aa75dc68714593ae626884eb15c92876080811514393ade3c287a69d6b1e943d587831d413ace26e87609d630dac6084eaf855a0abc05580589d4328842c98ea0981b0f4460688b6980b1b443d28c050eaa190a756c4930c953aae45388dc9d4b288475587850f063a946b0859f0f553aae3d387a50b1e3a92754c6970f493a9e135825b143939d673a87ba9d4b288436586db1ac13a7e1c58cc906da0dac74f4ea38c361992750c5a51ac13a7e21a84149d3b221448f4e9b8a5e2cf26b1c3751ac53a661bb81910791376633580e71bb21a1c56b867f0d0a29c45688ac90e4232b45594e9783d6052a390c4230c1e10fc6608b9b1126226458388730ca61c8422a4e9584ca2e2a749c02f02313a461b383a697f70dbc5fd4e8f8882218443e4dd981ce2afc0fe857d0d0e1a1456b8a711bb22b22746c6550e9a36ca745c1df02953a262848e878a163a1601884389d07032c0a84c499a3a0e9c1d4829318913a0626b84d915ed39fe1678244825b2dac43e85c10f9a04b46184e7d9c5e09cc1c7875d06da0dac3248031143939ee3d78b550e4539e661a8e7796ae1c9273ac6ef0ca539ce57e89210f3139c62df87ae9cdf1e645ab87229cdb13e46e7841f16d539ae1a584089cd318c43a684f090270ee405e868f876e0ee434781891026220a733c4d30aea390c3cd4e658a56052c0f5840296f32de42f64e63957232b45564e61934230244594e419372043c7204e5f934a043c4724e5d935a396e08788ac9cb315ec5c1cb830f2d395e43988989cab0db41b588e69ca712fc1008b7083eb06040fa81aa9ca312e40fe8b7096db1cb439284bf096e2db2726c57b0f2e247c44b88cd1c99393e2bd84b90f2e1174438891e9c9b0d9c5e18389048e0354319874d1971392e68e84029c93225c466863b0c62091c3a6838f01aa13d2723c3d507a61f4a722c36d0ec12e0e5c1891e9c87247c44b84f09c8326e407e88da9657))) (q (q (ReplayFast.packedGroup 6 0x3e1a666c35901da15ec7db494786de0f841d483a705160a1c7dd8343069a02444a381e5199a0b4a7ebc2791f192d5e358857b0e4a2d5c3cb4fd584de0aca7e9c57b07021e7c6138cb89e8b1dbc3588f449c5b0e3c1c4825b04d638b27e8c25b04d623027e4c6f50cda3f227e7cc091f9a23f45d4c36b17513f360878fc29f6b16fc7da4fcb87ae36ba7e4c6b11cf1226e0738589113613ca7e3c0e70b1232ca7e2c8c501fa26da72fc9a518123f041b588e51cbe3f0e135838e9f83269460483870712096c72f4fb589a23f040ae81591f6a32e27e0c57b0be222dc45c889f15f230c40ab8d289f273e4c4954fbf8d623e9c46888cd1f7b2c5448f8f6c9e831ac47a08fa69f7731f41ff4fb98ea23ede7c283829f6b3aec6184fb387ae36aa7d8c50b0a12040420a4faf94160ebc4f64fad93e20ebc5074fab87c210027cbc76f0b7e3e5a7d4c3ef0e161ef277ac57b1de93e9e3588fa29f4b0f743f685c30f653e8e307866d0c653e46358876f1f212d0609583d71f1e2d046094f8b86e63e2a7d0ca0d075e27ba7c8cf910f2d3e7e4f583af14113e2e68e8f8b01213e7625784ad0f753e6e0488bff080e078c3df480b9016058a7ccca15075e27da7cbc58303fa2d7a7cac223080d3e4e5888bd69f231bd448c8b071f193e3e1af83d7073504ce35886f502663e36307866d0ca93e2e0a283a89f13104420684f69f0f07940a6465f8cbe11226b3cd6707053e164218af3162a247c6ba4f8386e2105a7c0c2ad01560aba7bfc0f101ca263a7bec047088d3dee3b7858316bd335e3b78cd69887310c38c4c7986e631e27bcc61b04de097420b86649b4f2b2c5398aa7191e27f266ac9af19a9225644a85ec9a9b10fc2df8d4d0e8e1d346d34f77951e1b2c36d8b28900707744014f75951e1b5c3638b289ee71e1c3c88e149ee3098c5d34f6f802a3dba273c4e7018615aa7b7c013001611e41bc8dfe9edb049c3cb4f6b89ea3da63a686309c2f18bc70b84d309e93d9e2b985bd0be13d9625c85ec9c6718447194f63869a0cf468e8091027e0eb27b0c1431ebf14c45ac4f5d81aa0e0a7adc11f145d330e6618bd69eb315cc2de85ec90c71f14431842c9eaf1c4c1f787bc9eab04fc0bd4f53861a0c2432a4f51884613d27a6c24d0f993c8e06e87c89def19d45f74eb58b56339273ec30505f61b2416b4c7d842e31f26abc7030c42198a69cc373074d31f61048090985b06fc0dd849b00e528c630d86d518f9251610984088abf0fb420184011aae21e204dc55b0abe34e43dd4099813602642f94733887e370208fc73314661d9450f8ef715fe28b408f8a31144225147a3840108120fbc5ff81f3163e3b2451389a70b0612e448dc91b0f3d28963ec83431c7a09941c3838f08020dac62b83ef13c70a5415547338e6627fc75a839313c6235c3b2866b0cfe1a147918c2c93c71ccc4ff8a25075e278c08f8a31162239f275ac11f14621dbc3b28f231e9a30043d84e7d986a39f475a4f4f8a5e1da27a6c11f14621dbc77b87989e9719ac3b24f4989ba14bc2854f47869a0cf41a78bff080631443df87c10f121f6438b4f458cda371a7a1c6b118693d064678c349e7f246461a4f3d887e146a79dc8af0b953ce61f78b1e9e6f07b40a54425884a13d279ac7b316ee17c2799c4dd0a5e3a6c5ac8ebd03da142c2ad85e29e6304ac21f8d069e5f24ac46586309e5b15d45b54eb981ae1f326e3cd990dea371a512ca1f1306289463d8a269ceb30046cc4a25944a1f645154ae58a7a2df2512cb7b0e6627fc08f8a31145219bc5728c91144a10fc5b08a230af63ae473a8893072e3cae44f8d0695cb1a1c516811f14622b945878a229b8318c46e084549e531dcc6788eb19d621e6a572c6730d62108c2bd8ae5179f1e7c3a68bce825b227c583887315fa04b277bc11f1dee28c2793ca4f037d3bde34386851dee28b2792c61b0c3e0a52791c67f0d0e28ac37a8a2c9e432be42784f1d87a23b0e0f983fe9d8319dc3b44eb196222282753c5c10b762daa73ac6290c1e3ae432b8e4b911e2262399caff0e65386e2dc8e748e671ccc5164a1d8b06329a399c73313c61f645158765143e2dec514811f14621ac43358a1d14462414466891f11a22c54464889f08461d9c1b38f1d01aa332c14d8ea707561e6409081470e92289421f8518943b2dec514873313c61d943b38367161e2dcc29c8a25144e392c5198a1d19960a6c70d4a1d928a28740808eb097c71bbc73847339442251479087331b8a271a399cf211d82288c3b38539144e287c5b98a25161e260c3b2866b023e28c451089451d8628cc1f6840706621ccc51684b90d721cb465488f712021db43a4889f117e1efc2dc8eeb02b2145a399c3ed187a1ccc5e287c10eb207b45f14f219d8628cc1f68f209d873b045118a1f16e628943b28ec31d693c867608a230ece14e45b989451aae100443c8bc50f821e2c2f04d5783be078c6ab4eef842e082468e8eee9d833b045bd8a28994f329c3cf4f1f8d721e7a760ca1f023e28c457f8a2d0d621d9c2118ec10a6e14cc4c18a2701da2b943a48e589d832bfc516811f14621ac451284d115ca289c3ec8ec095cb108c33986b10c5213ac2bd8ae51132225c57e891f0c621d1c3cb412d884619bc307843f120a18dc6788c2f0ca6195c35e86ad04aa093418a812c9e3b) (ReplayFast.packedGroup 6 0x3fba80ec9f9075e285a795cf2b0ec93e7e1008f169e5712e47cf866b0d0a19fc79586f51a9a3e8480e83af128628445b98faf08462ba476a89a51d92406c1e88bbf203f36ac08f501d8cfe3cac6a68fa10dea1a1433584b91f3e25044f98b731f5e108c57489a31d92406c1e88bbf023e3f5e6d58ed58c1e24bc76a888f1fad406e2008403067a31f26a6c6710dea353280cc00900463c5401882b30c8e0c7430d8294a02f039c6425015980236aa76bced71825404e5de8c929b2f188c144866296bf19bc6cb41598ada05645af4c1180223042758c2bd10692d7e758851a82b31dbc0ac8b5ea023227c28a500f8b723cd2709ce130a552d765ae85f4a01b13940a3852a9b4719bc3078da2a01712ec2f94ca18cde183c650500984d604546655007872e195a801c421084e2bda7fac60f0cde108c7988fbb0c6d055e21f84230cde183c0ab86569f8b0eac0f583a682af235c46e8af9114e2e6c0ab8d069e7300c421b49e393c62672769c76f0f5d393e39e8743092202c426549e3875e28621fccaff07f224ec4b68a8b1fea2b5a1fccaff07f224ec7278ed287f324ec57f83f913c53c062118e6893c72bfc4b68a8b1e02047c51289d916f62b1435f87750fb22b3430787650cd639cc4f186329c9f0fe47cc4c15936e043c7e2493b982a1d9c3b2866b0fb21c7c76983f920061ac449d8539195a401c8048f39150e29dc7278a7aa01325a44ac8e4f12b9401e530894f1e713fbe50283af13d13cae4fa83af1425393e4828721087e23240ab8f2a9277400c3ec893b14c2253c5358a05075e27a4780811f0eea3f8c4f1c2470fb22ea47a390090812020c05489e292771d9433587d9127629fc7d68a0f1572258451289d31e02393c08f4f0187ce401a727c77506be393a3fcc35f0c1e09f415c824b0cae1fe446b488d8a32229c44646958de20af434a4e4f8c1e257c53e8a450d621e647f18919123e092c1298b07166223344828631153610845b98aa9087e387c740493b8d623fa449d8f9f135e2ea46048fcd115524ee3588fe90fb21d9472789a5137224ec1d78f472012268c2048401010602a45d483e7052a047c7f782aa9c9f3b24804894312d20ebc4a08f0107ce047c3ba8e4f1fc625641238113071d3c063358403080207cc1528f01071e044c4ac500997fe401e7a38400a00b102420083ef18f9400e5bd8a6912ca2a0c50883af13e628944ea86b91e8e102420083ef163e31f455b8fe9136d4006268858901ce32ba60acb7b182a25945418ff515913ffe1d789f29ffb108c25c8e5719053eee45388d0982b1d943ec871f1da60fe460a83ef07e23eec4ba8a9314322ffc1d789fb1d9226fc6ec8aa5069a10245d48b5301520a54478826b05553eee3b387650cd61f6438f8b7b0f023e747fa87a70f4a0104022807f129e250c4b4856d0d4a12641d78941171e1b9c23b86970f7616e42fb85e112c214bc25c8b890846241472488d1117621d42f7816108b93a963778ea49d531ad41288bb11f4538560738720982b1c7c1fc8ed3182a342619e8400982b1c7c3ec8d090eca19ac3d68ea90eda2bec60a87890f1625cc5488a59152629c45688a19023e1c5c70a860f075e0d7c3e0847b13f616e451289dd0d6a3eec559843f02563e5428d86f10dee22a445088a5113e21744658873111e22dc4828657154a0e4c5a68abf0bc212e40e3845b009e05845b585ef0aa20ee27ddca930ece3eec3b24ea98e3e1f6468487670eca19ac7ce87bf0f7a16e43778ea914e22b4450c860f1f2a2acc7ddc52f0bbe2a940488dd9069a3eec4df4f95887e04ac77886529d533e747fa4d09811225d43c087bd1d521c5a1fcc3ed07f217ee021804507590fe61f6876707f21a7c25687650bf63e5463e8ffd080d0fe61f6808b17760fe43ac83730f7e147c0a645fb8ece32b42fd808b17760fe41b9814c8bf70fb434f84ad0bf6175c6848d709f2b0fb47ca869f095a3ffa7cac08301160cf47ca4fff87da1d9434f8bb91ffb0d3414f809103da0eb2734c79d123e225c4668e689ff709441c14ff78ce6108c44b88cd1fee3daa7fcc7751ce53ce67a384011e7210227fbc38119253b4e7698ff7133935866b087229fef263449b8ff58f021f643b38aff16f63d1c5b287a70812100424c85fd03c20f9c5ff83ed1d923fd404d86e7144a3dba7fac49908ee1a5c2d787bb16e61782796c6a50f493b4e57f899916f6265435887d9132e183c3b387650cd62624796899309723bd44c78b73132210fc76987990eda1d243ba811f07ce1efc3de85b90dde145475586529da71ac43078919123e24845838871119a224432b845b1f4e1cb413c8ed29e5b1ac43078985126a262c29c8cad131e2644211890509a210fc46488d1119a370444f8b07162a247c25a84bd0a32145432984f11e32075c37b8f2c9fe713847f8875f07153fc612d826b0831342e57c8b111a153fbe3ba82471fc53f7662584351fba18742d3859500153fb6286850b092610e27f5c043008a0eaa7f4c4b9123707f42c1891a87f30a2c1fc83a69fcf1ac43368ef59dea24127f2c7470e92195c75585189fc71ac47398fa69fc30ab401282b098230dc46084fdf868a014c69a4c6986e231a27eecc4b02221d6c2874fdb89c203042874e359c6a14627ecc28f07553ee67dc8cb29f0f1ae461a40c98192)) (q (ReplayFast.packedGroup 6 0x336c4de4cc586b207cc0ae8383108222441ff8be586621cb25d2ca6f0ce612e40a98ba513b609448148acf051e0eb41d58bfb07a20d54517877b0f6624cc4988845117e0e0c0ae8eea974b2e945588bfb145e1dec5ab8279051e2b3c37a8ecb1f192d5e1a18a8f12e231e41d683ab1a3a0dc45ab4ba586862a3c4b885131a9a2b3c14783ad18220eac68e837316af239c5a3c2671ad5258e1b783a692b33f84156825911cd25562df85bd1d1d21ee634825d1f02347241cc13713f1202621a864910f618742c985a50015201e1e884008c5f326c6d5444f8cf23a8a100c7830d961e9209bc83912c63fbc5ab8f2b0bca1eb4338820116f618bc09b852f2042010c4aa8047010e2e9209bc6710c5e193425c813712b22a747699025089240a40fe89cf1fbe338c45b83d107c22d3c80f4137807a353433886f509720e440768be51bee113c3078edd08462d1c6418ed509ea3b8c610872b0e92135425186a706121ebc6d08d8f0b8617a4403804f026e11744048162889f03b4338862f0dea193425c8965150636cc22484cf0e921d345d789b703fa15f42fa84f916f222dc46185b9160e1f8c29586530242113c0b14be58ce21bd425c8899112e21cc57e889111761cac1988cc512ca2a0c70b81fd17c9385e54189650bea15f45f24cc58c1e108c22e8cc50c6d2d1e47c88fb15f2232c4388e171fed08065ab89631fde3cac1008b7b168e1bd40218965075a2fec7c683d1023e3a3646c892d1b552d1e6a6867109723a345558a83168e0d3419e8d1d012205241d64e8d8c9a112433884b9204e40aa5a3c5e50f5a2aac8108a830dea2a746d987490e9a195446c892d0f620f4420381f3168e2f926d9ca831b662f965d789b684032d5c33886f512c612e479585e50f5a224c44c8897160e2d3c44888bb1f1a1954610872b0c1a1d1c35283310f620f4463483a7075a1d641b98043040240847468a9d080e07cc5b885f517ca2b22746c68518c610543214b478afa36cc2fa874d168e22da4b1cb7b16ae20e46a686710dea011413c84b91e5617943d6896315562a0c5d79021136e2a740fe857d0bea22dc45c8b0715f23a324b1c83912c63cac1478b57008a112413c8fef205719cc25c85e50f5a1bd431790291f1a235c46e8b0715f2232c43a88bf11ee308470b8fdf03fa4084812ca77175e26c27efc4b90bea3bac2b685b91d362a94619cc33139d385e307867301da108c6fb8ee308ba2e5401f84a3009a093470b4ed79fbe408a769c4b9153e2a74338902692c72dec3b78f2b051e2d5c0228449050e0a2c25c85e50f5a3d2c100883920421bd48138a9d150629244b18a810af63c245bc86a50d7216e44ea900d068623141338e01204601941824e018ebe0e842954bb397660a2c19e9025004a0ab241cc7d904022d5c79585e50f5a25a48108a9f10722ba65bd8ac290732a1c4b484b915d22ebc4dc42018fb23d2c7f78b571e5612e40a987650d0a18bc526896912ce2a145568a87158616fc815820113ae094441c8ad1175e3b4c4dc811f03fa03941ac85f307062114461483989721dbc77c8bd71cf615fc2b88f0312460cd445f8f1703f23baa100caad0b7e2a1452684b905b23b5c568876f1df239ec2bf85710de61be440b88391e0630d419b89230402380276bcaad0b7e2a1c4b48153175e3b4c4dc8ce3023e07f41e8877b1dad40ae54389690d4a1ac435a8ad113ae338c6e287ab0f4a0f440f9856d0eda3cd2317c4b902a61bd46a68a7b12ba2aac8138ab3175e26cc0728ed3023e1dec1ac902913a2338c1e887b1126624bc76a884511220e0c3178c20a0531ad46528bad18413b4e1f087871da5409e37a876f0d6239ba5aec58316b92da67f58b689b5b186c3308da908da1a5c6d65025810601645d950239a3a35640484fef96f627cc7958b571fde27ac4a084b90bca1eb481089ed15d22ebc4d143f386de0a2c1f983a69fdf27bc6a687d913e93bfe45f8eea9caf395c2784ed386de316c06483a89bcb16ac3d54c3b874e1d7c2914b579e5617943d6815314c2253c4f48b5714e21d94342867f14d229ac5d789ad03fa37940728a632042299460885bf187622dc46485f10ada32944e587ab0f4e35f437086cf0f0a004c4564ca584a21ad47d14c3b8eca19fc53586f50d0a29a45838b4f1f1a30ec13c83d119493796530894f175e26b43b2868514d219fc535860f0dea1d9c3358a35129a297c2f2815309d603b42a185130afa37946718ca5139609e412886b51f1a2c243194ca58eca1a14534867f14d6183c33583a706aa338c4e582510d6a32926f2c60f07a20f8408f877b1b5624ac4978af9119638e444784f91b9e3274215844110ce1f241268de496af1f640a987ad0bca253c77f8a652042298c0768a35129a0e442248a6b16ae29a43428fef1da53efe1a18f109da71bd42bd876f129e298472c8797083a246448f8b4f112e3b4c6cc84f30b720f44267900d0a5631a40a488ad04de191c3ae83a7051602446fdc34d00a60aca5abc6f50af61dbc33686b11f223efc5ab8309044e09547e9828109aa37ea810cf4f09ba14bc342867f089236d674d8db508d6156c7a48e850a113bfe3b7894f02a6144c2238fef1dfe39c437786f514d60a3c7854fef8d4a1ac435c8a6913961a141a182690566192c013805901460c12795d01d1e56) (ReplayFast.packedGroup 6 0x1f8444486f509851b96372846d0dd9261e2528986997719c465d4de79bde379a701cf891cd92db67018b6c997b103465e4ed19f3a3e6a765c40d20053a9e3398ffc9b3f12946cf4ea38cde3bd221dceed0875026e23b809a9d1f129c78b4e81894a3a9a2e3c4a50b8d363e2528d8e92ab12944aa4e158cda38525a0c77b168139fe0068f8a946319d45184863881a218a733c0091e19392e2088e808e4319c43904e29951238a23f5c1ff0fd5291e1ba8a469c7719e47bc4c11801e304264fc66d193d387e3b98e66968f0d145a349058cde24123eec61b0fb9385e1ba8e7e95eb00fc57a490b8102242a708c6d11ded381e0898e3a9c0304147034a538c42294a5cbc9cd172d2ca65478b28929703ec4a54da18f1e3dca224c047089120de54b800b106d220e26984d515e221ac44184411c3d04b621184d10af613c4449812d1131365630784d1087e108c32b8d6b9c9613d20bcc43f09a2183c33784230c6e2324468889f10ea2c5428c845909ea048402480d502f1336e59888c8998b3c844374cbb887e2324468889f066e21d428c86f108aa12d47404c778d9e1e9262ac4b90ce211525aeca7316af1ae47f44a2f83ce06d243dc08100ae05440bd4839884e095431b4837952e005400988c08cbf27a46a689ee8c6b30245d48fcd1181123624684cc8bd32a8c26e8ab087e7183c3378632873f0f8c1e6823505a50cde338843f113e2c1c768851880a71c7c3d681531e5604dc41c8971151e0e7c5638053145e0f841b783370bd2356463483a70752251c1f98acf012209e40908147137a239c0fe80e5003209bc6fd866b14de12e431a865f15b61dbc5ae465f8f0e0f2462a87a88c6b12e437a8a8d12de1a9461088f711f6240458388bf0caa3bac7b38ae10bea1d3c3a685b91976160c2be87f715b62a8c0bf89071eed0cde795813710720e7c19b8ac680a704dc41c8f2b073e2b1c0298336888f03fc4de443386e6239a19bcab112e229bc2238d4d159e0586147844e80a7014c3bd813710723cac1cf8ac70e3e1eb40a985e9159e18d437a8dd304f20a1c4998931125e211442e8875117e223c448833714de12e43388eeb184219540b086a50c1a384422e433786b2091c13788e706e6051c27283a907a20ee40bf8f5d01a5014e41c81371e560e7c56389710e3e1eb40a985b90b7e2ac42f48635050e014c137887a80a704dc7958839073e2b1c2df8ab102a61eb438f85e90c6a0a2c2dc8a8f12e2014c81184491c01014e09b8f2b10720e7c56385bf1562054c3d6871f0bd218d41438279159e1bd42e185b9151a25bc52a8093069a014c159866b14de12e4219860d0caa2c1c46c88f7125a30843958de90fc220dc6ca83368867054c3d68f2b026e20e454785b90b7e2ac41cf8ac7069a1c7c2f48635050e014c15989710cbe40344738e0114de12e4335809304f22b3c37a877b151a25bc52a843309ba10d43b086490d4a1a6c61088f7160e2d3c32a8de90c2a363c23d8b290f0a385a219c1371e56179441c839f158e16fc55881530f5a1c7c2f48635050e16e41a68053056625c432f900d11ce29bc25c866b01260a2c5478a8d12de295455185490a46133c2718b570c921074016843318ee13245948893112e02d43458b4f117607cc63e8de90bea26f42c08d8e96af2a344b78a550d4a3ddc7848ada80a725c4029887b889240344734635959e0d6431a837118d2097430f83d1048a36ac15a893310ba30aa43bc6dd060918d663c8a8f12e2239c13788351a3a0eb40a48635012120d61a68d6a8c6b0cf41f484008bd32a3c4b8828f0c3619e443d8c791766198c4738f790e323c4c34b864a873f2a344b78a5502a629bc25c8673073e16e42df8ab1198a19341478963145e18d44ed83430bd118d635a82510b8616f433984b906b220d45ab87230e5a1be419a8ed91b1e21bc43b84211196184c31a4b57920623e442288cb070618cc31d80d90c26400a41ac77b0d6a1bcc3088dd1057a20d446448778d6a0944339887710de211446583831ba218ec06c90028bd316fc5588153097219cc2dc8cc5051e31e438f87ad19b628bc1ac85e911ce0dc4634862304b230941e883e9048a012415a82c50e3219a421e8ea28bd30a3c5ab8149024219cc25c8a8f12e2099c5a382ab1a3a02440248027004600841d3875d0ebe3a3c334843d0a42116c286887715461f8c0768ffd0bd2058a662c629151e25c438f8acf08921a24814900d1766276c1a18959050e380476b88e6873f29bc1cf8931117e3bac0fe89bd151e25c45d74ba58222239a1cfcba514de19cc25c8a8f12e233144ed834319b628bc3bd83591ba62b3c1478da107a234741cf87b51b5e1bbc5588c79168e239c3118259184a19a41228049087a0ad4751c45b10da21546154da199b628bc3bd8dd3159e0a3c1a18673074e31a43ae875f06e6239c13382ab0092009c0118da09d1f0c9c17d4e179cde2b6a6d9c0ed1ea136863bd8dd3159e12e44b88a8d12de29543d78deb0dde19a421e84470a42116c286886f10e22a8c57c88bb01da37f46e78f9f1dd5336e1a18faa998b29bc33984b920522b3c1478cc5145e258e1f08962998b1ad41288673097217943bd8cdb1dd633141e887b299b70d6435a82510ce6054c46188b9117621144658b111fee0e0c31d8bd715460354072841d15b6)))) (q (q (q (ReplayFast.packedGroup 6 0x7142b081a294c338ec62f4a2187a21ed2504c95913b512be33c84ae93d71424018850a939b164c2d28b28935f14242858be11d0926363528cbe91572bf431844af8c3638ec6318eae895b409c65c44ab815a02cc15844a983e63bfa238c7830f0a2ca2237cee90755119e56d8abf0a662aca21dcaa3137a16a456d42ef86de0eaa121cacf0d0e2b32042c085151d06ce1b38c88825b19fc5b0408d920a2eb43914085952e2a2c3ec8a87010a28840968a7b195a2dec3b28a6114fe2a0c33584b9011a0f442578ce3141227346a8902913d504b63ec8a87152e2a2c0968d3d1fcd04b60968a930fb22a1c54b8a8b095212b44c68b7b150629846a68a7f1f3e26bc70a8b4d14ed023e4658ca4811b02145108a8b152e1f6454386f5095612b474d8cad14ee29fc21184b91fad02160468085119202340d9812d1526119c6d087a50d4a1e9c3ec8a8708e22dec3b38a830c4e1d8453084fb120a29da046c12d15261f647e08ffd08ce36843d28a8b0e3e11c41ba837716f622ac373834319c6099c15583c100420bea042cb07025a2a4c3ec8fc11ffa119c6d087a50f4e15b4545871f08e212a425681b3010a22ac0468f9f0b5229fc53b8b7b0eca2a0c373866b011e0d0c1338a61099e0aac25c84230092395a042c1b3160e04b42338da10fb2001c04283cd01a21d94047c4710d0a189c3b04085825a2a4c3ec8fc11ffa119c6d087a5150e2a5c545808f010a11c416982f105de2e341558a8314c2016464f8c7f14f502360d9812d15261f647e08ffd08ce36843d28a87152e2a2c237808f011a021423888ab03420f3416982f105de2e3420482ab150601545308223193e32b453d41b3825a2a4c2338da10f4e1e94545871f08de02342388011001206cc7f781a1079a0b0c12186e70d0a191c3b5850108753ff609684671b422a2c237808f011a0a5447f801103660dd40d083cc9fcf3ff453f4fc192c60f843b2829f08012a5e0968a93152e1e047e04fbf8eb22baa7c6c43f18a9208e37988229c1312fc7044d51975212ac256900d183e400c5e14af189a203c42794a3995d61b9a4a8c26b205924ee06c80e915e1209614e83fe893f2c44699412d825a2a3a0abc53716f904de3ba8fe2825b04b45bd8a82825b2a2c3ec8a87026e1bd43b7812d0d623d0461a824712322e2c5838b4f14423e346cc83d704f20f447488a08826f1f645438a8b152e24ec63d8b0f16f629fc53b8a831fce2982096c7d9150e2a2c51c8951093e27ac09b8a9712762c3c5bd8d3d18fe29dc5418a6114fe04b453d4137826e1f645438a8b0ede36640ab892b04f22c443cc86b10d722a0c7df89cc826f02341e8902f152e055c13c839314120eb41d38373026e29fc6568d3d029904de1e8902f152e055c1c98a090fb22a1c5458137131a35444128a7a82af1f645438a8b207a263409b8a6114fe32b45a68b7b14f629dc0ab8a82a07b40f469e8a7ea07b2a2c25584ad104a29ec74d853714ee2df42bd8f91150520967fe8a8a84af000c4128256a0771bd473c503980b20aaa81bc43f0a2940d635b858b0f3d40ce35c8798873f0e7c1e444af895a12bc1e883d70f822a5a818c21307fd40be25684af0f81354625584ad0a6e3542816c109071d40ae21186b109e2409e6138796820b04141c74d3d8a7e34f2812c1210a353b661338ed8a04309941c7501f8a622cf2749cbc31d26307a78ec5bf18263c742f84d3d843e34f2801c02f11552f56307843f17aa2412545ca8f15fe2a2a7d4c68304da2c727cfc2190b46181a0d9c3750e3e3ea43c38f9f08ce11c43d287a716f61b9c1618343079a06cc2044ffd9a9a29827f7c25d04b21b9a7efc5a30f4d3f0625784ad0f762a5a6dbc6b5194a19b46db4fa995263e7e0078f9d9d922efc80d4f9b9e9e3df2786cc930ce6233447d84b90e4530667868fa2948f2a740768994925324a400782c3148e306467a8bb704b23e6c181818d1f3d30661618a471f3a0f12494c00f001230641618a47002a3e744944c5d90822bcc57e891f18b93e7e24c81c09f132c1c5a78c9d1ba610f46ad480581da266a05cc0f301c2201405c4a47801e002460c806f1f12291a679c28919e53e760c68f9b801e301c67a4f8b86020bec35282470c6521fe5638ad50d622b6a130c2610dbe21fa7c4c00f00ce2efa7bcc6e10d9e00527b9c6b10c753d9e29b8f7c9ebb1e04795c7a509321e9a680c46d1a013c861b48388983306543c88a3b18313c5e06d8d8c9e2712743d449c987ce2722786c6f51b6d3b763ac8fa891cb239476e44918e86124439e4f09859e24a2780c57b1c2d3bde2bd84f89deb0d647fd4eed86520aaa76ec1a5071e09ac7118fc09db301ac1824e2386d6388a76bc7b3062e1eba166c3e3059a0f1a76ac6bf1e013b4e57c8b111ed939b657f8a1691cb069408780fd11ca0dac7e04e178d7e09446f749298f1e24a26f7c775183a2c5c3ce4d2385820bea18fc6c70f4902ae020840908060c7c0558d229a6313946984cb58b1232d23c9cdff08ea11cc3c94cf386ea188c12c8cf2930f137459e8ebd03da3fb4003814a92ab164c3d1481d9bda261a04dc78b01351bb620789548887189470b403b8af61dbc3cd8919169e39c444f84d10b7e145448f889709e2248c45f881d18260c5c61881d5094e00ec2f885ed013a1f4c430844308fa) (ReplayFast.packedGroup 6 0x1b1c38e401f80be094c026801f1b7d440e01182aaa07b31a481e4e738ce639ca880c6b108461e6448f8897119a3daa7b4cf6909ed43fe02b817c996f2c1c3078b5f196e2cc27b9cafd1b0539ce21186b11ce63dca87ec26304ea005a87dc40f0826194a87cc4d1206d42ae8558b8b1e42031c01784189b2b19bc6ca4eab887e341c7558658a1ef09ac46350f584ca096c13588b2a1e343c44df402d805a10da879cd85137943c608788f0a1df0ad417250ed9aaa126c6a78327162543ae135825b002d43a65d4838f071209ac132836d116535be3d387871add439e1b38aea9493104c206863914913ad675a8d790b56439636b87aaa1c7096c13588ee9c5b38b45d48e00a1c30c4c32a50df8dde1cfa51bca3709b62cc286ec4d51661384657f89988fbb383c3ee8e10a1b710a427c4d738cfe35ca86cc5ab0b2e413275aceb50f4e1e942cb86c72099435e2d590d58dc21ea2869c7790b7a1eca868cba917263f4481688c0a19f03e408488c0987f19fc61f5007887e19bc3078881111a235c8034bd986da2f627fecba912a22e4c47e461d8c3a3ff2767c4df1d9d43360f185e2a0e70e2c1369072a19728545068d4d14093a1e7438ee0a19304847c75099a13226ca59bcb3709f142165d48b931212421481650c7857a367a862cba920f2430e1c7838906da3892860d049071d42fe712838e9c7f038471f4db78dea36da691c3391a4542f62df8f64a17729643b78dec83430f1c0d083cca173125437350b78c460dd45a44cc58ce6108c66284549b1b03846c650b58212005a0d0c1e7034142ce0848dde96170ddc58550b18ef63d6a7f3c5931fcd42be0168438a15b18fc3d250ab86d22d22854c6cf0026002c45648ab91321d1c45550a793aa108c4e54e9983223a643ab80d2a14b3fb4019850ca1471a1c54382b099ef33dc21b8642a143042c473509f9a9a22b284ec61d0d45426e1d3812104f23bc2812c4b914c538f644f90251c793bc6650843f1de142664dc89bb1a9a26b284bcd4d1531159e4e889cb1a9a27620eac1d50a2d13a62b384e8a12b089415f4e058b7a38127c1c75f1f063252841c279210535ae26884231ad6327a849c6850d0e2adc64f8abaa123327c4478752a11f3534550508d8cbe27da845c0bd15ed42266a68016a10f096c13588fc904f1f2441382809c7b2d3c71e508584b609ac484504984b609ac4704e3d913e2c1c28a87490e9a1ecc71e8656840f0154081820692231064488421180ae08440ba420782ea081c8245083848e0aba7eec5fb1fba0eb2709c4cf0e92384a762c60f08463b1431b50818f0e1e9283fc9bd0a7a26c283ecab10a7a2a6253bca7703ce06ea578c57d15e1402e0ff900a8fbb124c3ee507b8bc614aa3eece110da210dc01987dca0f303e408488e69df71344495893115f2229c77d4dad8cee36b283bc0f7020623c283ac0f702062382712c25b04d6239a409ce25102541ce1c5826b1fd941a65d4838920d20e1a821c623208541c60248174a0df11646178050a0db00c4323500587da17ec802504d80160054826506b89621152620c435188135f61478d7c9a7f1e2469f5069805e239a833c28f1afa0ac2832c0551fd9418e02a817ca0c3012406a8174a0bf0a3c1d6505d8436082c048505b8dc235e282cc50d004e3fb282bc14317f5415636986c51651414e3c585d90f75400e80189bca0a321bc22a504f84de09744734bed84d22fb236fc6df0d9a2ca260bc531182d413600988eea09705dc0be814100ae0242824c211012123ce0058013002a2312001c701000623ca823c21102ea411608180f711cd306e3899026868b2d1c1a28c1b11cd1cee39d80b30e7940fe289857b154617a4298903ea0870a4433243fb9fd60fec5474e779cee1e62820c67f089140fe2b685830a16041c4de4e439c8634ca81ec4331aca239a817c28f074e0dcc25750279efa19a25d2c0ff1749408e3678b28a037251c51550058f02157a801c5970b562ca24a3c947008a258a7fec6cb0c913fbe3ae828f0cca3f847c14fe78b4a3e727eec28b01213f5e7bc8646906f16942c988369f8313943b04f8386e63e0a7cfc00b002600544704f9d8026002c00a88fc9ef310d421884790026005420a4f6f8ada2f427b1c013002a002c46d4f478c3e1d8279bc7a71e56164c5944c0f86de303a77fc78d06de1d82219c371086512b62bd84ac8abf157c5e248af8f9222bc2e64c7d98fa2fe2777c905177a36ca774cafb16cd3a1655b8905157139fe54d85a31361395e3d386cf0b2e244a70ac56d1c2938f613c83d1075938ee3528e6e9c2b1a945ef498789ba261c2934ddb9e6e148a042c0851f3924a60428928815702140554d1b810a346a602c085180937160428f789b4302148024803810a200a404c085101135f60428f629aa3021480d4d3d810a3dba4a3c085128d347e0428e7e9a3b02148114cbf810a3f725d7c085175d28960428a2498fb02147774c59810a3d1a624c08518f930f60428e3c980f02146244bff810a376a5fcc0851b89002e042800a802702140094bbf810a35f25dbc085180d00560428014975b021468e4b1f810a2eda1fdc08507f52a5e0428bfe9527021468f4a8f810a2fe2545c08518b12a1e0428c3c9507021458f4a7f810a2efa487c085121d0246042809094f715ec8154a778376)) (q (ReplayFast.packedGroup 6 0x28ac1f38ad2a3ab265c5c98ba912a2236a5e5cacf17962ba28e9c36919112f2e8e68a9f080625a45e5899708020d3c68d8d51159a083c4dc8ab91d8e29aa5e5c40312d2417419e8bcb04d6096c5c988da97970e3c08480f902de2f2c46d4c29985226e28e8c5bf15a5473e1a08400a39b2d4c5d488db239709ac8e4c115071d471e3428acea38b26e46efcc091f9a377a8e1c57d173d0c6e176831b05a547061f48a82a37f102420183eb1a3539067208acea377045446d4e41a3760d9c1c38389005e1d9472091bf034a0464060829b075546fe4b48baf137146f601d8aaca3770d9c1c38389005e2d4c6ef4e4f95fe2b32720c367070e0e245c9802f1bbf2ea446d425f84e2097c46d4c2998122fac7208ddf11b52ce61dc8b390f31243e08381c482e70d3c4878b2d18a6101c048821f02e630a472751b98d6219cc31851b786d6096c1c64c6591962c4463248238ef60af441141e98aca07a28dac3590ef62cc26fdc26f1bf546ce33e8fef193146c6272813d0a4d46be2c18f1e96a30fb45a84f379b923cdc3c189cc9bc31024200821b14fd2cfe6f087b70e9a2cfa580c77b077230ac0c08183160146b610d84089f273e4c69d51ab9a7624ac5888cd6a3532c3c8d3511589b2135c7258ecb22292c266508b0907e5469e57f8aa09bc337843db501184a22f1c1c18421084e20ec7259010a34b1e043d3507386da0404839414f8182053a745c16501823a2a8d1d01d133511e623c80150016004c20a84190a11121e36082eb090e18ea8d0c7570f0a1e0c28789e7001610e2474c77b11d1467e0a18c0ea33b1dd459841db8b82060428d88a303b52c8e0758b22a337078453b519983fa3dea828cd0b20a1465e432888a9aeb2be45888d74a32b24a44be51938b7e146a3d9c3db0772074c3d951358de244d28c8c8ef06da0e2a6a1c6851a85463e16783c6a31b0f641db83110f6137163d587a70f0a37128c5cafb0f4d46265848c9ea30f11ac23b86e6a30b1e1c3d351838a5e3b828c0c46b08ee1baa76dc3671f892ef65de8c8698772c1c5a78d77193a36646e98279087a0f442dc8c3a8f6b1ebc3da830b1db535961b783c898370d9c6b24275851a306a131c27504c610628bfc1df0299435e467863a9caf09b434182b29a1f435c72b87a48d9b1b34687517d86e635928bdcb1119b145e63588a9ca2ef09a430e50238dc2408a19ccf8106720ab28bac6b11fd11b4e7bc86d2a2e709741564f37863e3cda8b8c4990dd145be54d852f15513156207840d146a3154526516d8d7e45ae12883f2a2d309447f151678dde3e527a6c2551e9945965898067012115e62bc856f09de4532613c6b1184d443e358867319821d1c8804c27884619cc70f86310e8e1d344068c27221d2cbe0738b2ea2c7272c37090a8a1572ea485586270f494586224852a89d327e44de836709d1457e4e98a67156e324e1288c92a1b715e486d49ff86ae0d644ff45cb8fa222c42e5515d83ae172a8adc3f5074d456619583a69b0b36144de4dff84a20f3e5bd8ab681a303441e74be197c21b6c5f746a19e561e9434b8dfe864f1a8419387169bff11e46ff515789a613ca6ffc0131bfd45562be81aa81930f3c0648c0e9d77321c75d90f88dbf1b7c4ed515382a60fe28a8c6970d420bfa5bac56516e9453e4ef83f913b54536719863686c70d8c15c8c2aa2971b443d251498f0a004a8a3c285048945063c79140805b125c016449f8ada127a86fd0df0f5d42d65c990b5071d38ae2ba8e2aa24344843d55145801a0014477513989a2226a797c66d1e5d42de1b39138969342dc5a451439f9a30245d48908a2831a741e64b49969244fe1bb8416a27b045408088e6a27715d42698cb2a2732d4c834513784a2330a262c7e111121312369c6d30c8544d630a8652a26744cc2854fed89c23fb222dcc99157100e601f803908b53ec64f58fb0a26714244f580ff082944c608a8101002d261e29789869b6b14bc26e8db49c0f0e3c1c3836b1c0d330e35f8cc2a25f42bc21c849505fd428607d90a0a25b44ac59a88e6a25710d40858510a2531bd43388652a24f00cc20a51258eae1e3c3c88f790a11447e88f8998a24703fc08888eea2431b5c6bc511f9a9a264288ec115020223ba88dc9911a9a262288cc10904ea0e2a88bc03f007a195a88ac6bd0c6142fe2b68d289b0b2ea46048d85217d13a6604906881a303442744dff801600546ff506da0da295a887c6b1205616148874e5fa1ea0e3a4f0ce5f13c13da621486b31ed144164cd90c513f12fb633c8bec9107134444140e38536441200fc0e3003d3b163378ec48d2b1aac34a5105851e441200fc427003d3ca62b88f2899bf19c466f4c198cda3062046c671011938ce2098e3297ab19bc5ea46958efa1a5280cc26f203140a63369028840f00141034e9986ee3a626a5c21b1a95098630f82609fcf166c7f350af892e42ba711c3671c452fb630d8beca227010c0a4809086730ce40484d6d8cf235b2797cd990c1e3cba313c6990c4d44461d78a0499db13446438893196f10fc44f8ced196d443e21186731ed618c406d80eb1c65443613c8d76a21720a414050ad8f0e42b2854c9cb1b8a42a2884c7830f0a3352635c59f18d542b68568b8aa1e326fc07e90f0850708ac1415107881a104c318510585160a5c6dfc7430e8a) (ReplayFast.packedGroup 6 0x1d6424483d1001e0034002890912821a4c4638d5301e2087c11446938082010c109817501aa3f7c114c77b06b225244a98037001e001400688fd0f36257426885bf182624cc4958931108a217457c8881114e0e0c61583b91b9e2e6c241822918620074349908a8f371eb40438047008614ac2f1868f8ab61e9a2a8cce71d4a3b8a244c2ef12ea27d44a0893712ba1dd44a18047008a0104007800500860034509875d075a0f441f6897912e2122448484d1007625845e4914501da253c2a887b10dde19a404c8dab19da25b434089648aa324ac57c8db316f62592244c943008601141d683ed12f20f4417783590eea01044a48953001e00140068b4d11fa46ac60985bf118e24cc495893117ee217458888a7117e45141dc87990f36154424488130a2e146c26c868f129e07e421f8eeb12d219ec4b64a139fd6250a49bc975001e00340028a1312120bbc4a18047008a010c515893707560eb43af8f8307a20fb4295853512f216e447e8cef18023a3a515c9f5128601140078005008600341d6897107da2bfc656897912da014c47e4a13808e010c5ac852f12e127d64a180051c463faa177c9430112021c03f804500860bbc67e49d7a26a171a4dcc01505ad030e06181e8932f3784201834d14fd259e3c687bd0f7e259c67083c7078a0ddc5ba496780220dd45ba83c8814310746a1409981322ae40508c7b159d0e7e3ba903284bf0cb438e40a1932e026455c80a113ea25a41d78acf14262d345bd8aff14d62a7c5618acd01da108c3b28e63190e226457e89d717f247046714099813239045674099959e29ac6ef8a9f04be2b44574839f159a02642b680a113ea1ac44b3425f94d6377c54f8a8314262b3c04c839f159a097c4dc8ad30bce1d9404d8b7b149a2b0c44c842315fa275c63b8f5d1ec5275e05089f51916275a4dcc0a113ea02642b6839f159a25a42df90bd1df622e45b78af914562bc404289b895072a0c5674aad8f020fb43df4a83813215b41cf8acd12d21d9c29e8537153e29ac5568a8315a21d945268897117642f45698afb0abd293626880990ada13c42118a4c9507179404c87670a7a1e54680839f159a29ac25c8537155a15b46928a83117217b485e85b915a60fb42038da50f812a0e04c87670a7a17943ca85b10ada2c445e8901a92cf3fdc69748db8a02141c0be41e587c20dbc1e34099959e39045678099161e2a7a04cc0a113ea2b3c0f28ad104be026446d89b915e2225c45d857d073e2b3453590bd12cd236e6398a8283cb07945098099159e15ec1cf8acd12d2236c55684d100762b4c1f68b7b18a62b0c5358a8f20560dbc3ba8a2a83cb2b3c2bd839f159a02844fa896903ca26e40788d751172347c4eb8a6b1d2e12e43ba8b71145607cc1a44d1f8af602844fa839f159a0d5c56781e5137203c47db8f850d723fec7e98ac309a2347a0f2c213013225a40df81e503ce346c4a241e584260264567896907fe079462c817715a614dc8de4e8f8af62f4268fc157155917ce25c8f59217a16fc2c085f3201607dc74787b50e5505ae82e816b177507960df83ff03ca346a46dc9690286352c5da8bbb20ba347c0ba805511b5026604c8ace9c9f179c3d34a859e9a21f2541ca830f4d026604c8e4086931024201834914fd026612f8a6b1c9e2a7c06a8ed515a229ac7278a9f0eca1a1456184230cd60e7c56684b901aa321c44c887308ba225c45d8893169e227c0a9809912cf46945694099953e0e7c5668a8512ce16fc85e918518623bac04c857d1456372c6f482029dab0e7c566910f15d13a5e2bd8a6b073e2b3425c8d75117217b42dc8449196232cc55684cf0a6e148a728c7732275393e5678e4f161e265a727c1531c83265c1cf8acd0142014c1fc8ad29bbf2c3c5674dc386a6085c6248a7f239d0d4e201840906a629fa1fdc34f1ae2314c82e8edd07f534de02a8fd498d70a1c8b94c2989ba14c42854bcb961e0fe25dec02501692dbe3bd8b6e93930da44e44b2f83fa3cd2526c68515851f5e2c48ed484bf31fc55640a181422b0c13680a115863dc41c783870eba0db446d8031238e191a121c38f070e1d7483640a1a3aa054c5e583d1150a29344b38acf0486275c12f8ab91cc60e7c56686b50eca2d343358a9f14d6108c6ef8e49137221640738c871982227444c874f0c262bf46c183f9048e094c5698b8b145630ac58082db05be07ec02784bd014115765de8d82873f2bfc567425f959e393c12189d70d6a097c56885e5159e18a48ea8153179639048e68a9f1bbe26e41cf8387048e29ac8099016873f2ea43ac87670aba150a12fcacf23aa393c8e2917514d5090e12f8a9f159e30a46358ad10b122f2c8eb82d923aa0f447208a13150a29344b482430bca0e7c7318ad31a6e04ac2688b2f14fe224c44b8a2b108e215444f891f06be3e3c61c8b31076e1e742e286130c220c3c15f86bd0fad090e5678ab90eca29ac80b8897117639441214c6b959e475412f8a9f185206945f5862902a62f2c7208c6b1b863efc2aec7a70f4a3cac2d786270ab6157474b4dc3957239045098969155a370c449889f144a474461c4e978ec245841b68e9698d731ac54187a70f4a163c3678f6295071e143c18f62873f0fbc5418c3c836b0da47908b8b07ca06d48a0839e84bf2d4c12f8beb23760e3a8ebc7750ede))) (q (q (ReplayFast.packedGroup 6 0x9442ae80d501e231cc4da4d1f94ce2adc2b68d1b13a633cc08f8c7f1552134421184f1112646d430787d89a3731fc55484d104a2299c2118ec509e219ec44c8f7315752f2e1cb8658811f2afc5e587d91a363f9c68e89d309d6023c5334d1d9b8a2efc3d587a711fa1b848a44d1b94ce1e0c63b89d309d61f64047cb7b156e1d943b3916f15fe424c55d808f11ad2f2e5e58ac0984f0b64358862922bd2d2e1468090967f309c4678f42822f00bc08b45ef887e341c7dd8904825304843b38d010a7a14e4557899914da3df455d8129025604943b28a150cd61a1433f8ac5175e26ec2f78a2d87f22b622f7c60f17f628b421f8a8912d6294418e88010bde227c5838cf1206e195c329875104f21bec1d683ab150e0d9c04989f70fa638a40728f4d08422f1a2f7c43f10021dec0fe8a8912d6294441d886d116e334c3e985ef0df62cfc1e883a916960d544fb80e51e9a0e0a400c77b07b21bf459f45ef9a3617bc2598e2909ae33c40c288011141346e2b985811c51334e0278cd29a0314bc7a7904116b133f644f8b071c690c762dc85bf1d362aba057c403063a077c057809099e70d2463d820b151d33b60848b93002d0b261ba82c9228d24a61a68d14834300441618929034133ae56a8ce7a352266265dcc451a2a19345254cad8b4a164c7064c998c9a024448583fe800b00148df4997800a265a0b5c00502d50d26002834898fb001463e4c95800a370a1a9c00506a50fee00283fa82e700140b94263800a098a645c005224d31ee0028de098bf00148b24339800a0ce25e4c00517913166002913298ab00147d84c51800a3fca624c005214524460028910958700145614c45800a417261fc0052095157e002855e94a700145294085800a021261ec0051b411e4e0028792900700144014c07800a3542600c0051fe12ffe0028d1c97f300147684baf800a2eba512c00514492f3e0028c58976f00146244bad800a30f24aec00512b92e260028e9e963f00145ff4a97800a2fe251dc00514752a3e0028bb6882b001420a441b800a106a239c00508e511d600284748833001420c419d800a0672234c00508d12a1e0028bac94ff001458f4971800a2a5a43cc005151d204e00288788f3700145434693800a3142326c00514fd024600280908bf7001468d455196f62b52114c2890ccd02268bc8aa0810f39b450a407f8b8637cc2f84047992a050c29a907a808b0a3c33240439bb6149a020c70b07de1f0201bc58901e2003c1c1884315e63ef2007c74b0ea232ba006c57b0ce6108c3588bcf008900164b8800f001a00142a8803711fa17ec02188ad09721a14462804104520e44044808700fe011c32687ad0dea35344708f331712023435286b10d6a23c4459908107fa338a326c971001e003400288130aa3003c002800d006e23f42fd8971008622b425c80410d0a2314307866b0112021c03f879b0a6e14f44708b891a9a10fc211869309a21544460425f8c9a097a193c64d1b4905ce326817284eb1934193409984ea02625fbcd6d01312fbe8d9809897db19346de4be98c9a45825f0c64d18a92f2632690aa97372f8404c4b49969202625c0c64d1b7d2d8e6cb80988c4f19343134b459fb20262582cc99013105860b0809895d32fb404c4ae79ae60262569cbe901311f763ee809895a330fc04c4acf8c9a4262566cdad013119ee33d8098958735f404c4ab9968a026254fd02f01312a0e3268e8494f73fbc04c4a6ba0be0262530cd3f0131296e821809894a7419c04c4a4da04e0262096c12d013128c653080988ec71d8c04c446f88de0262257c4af013128ae6798098889f113c04c4a139eae02624faca5b0131026e326809a92f328c404c49759b5202624b6cbef013125a66ab809892cb3c2c04c47d98fb202624b0cec101312576603809892a738c404c494f94a602624a4cceb0131250e62280989283317c04c429385260262146c28d01310a26144809885230a4404c47098e120262389c71301311c3638680988e071c0c04c470f8e1e0262311c62301310a3e14780988cef19dc04c467d8cfa026233cc679013119fe33f809891ff193447f47178c9a1c5a14ac64d052919a633480988ccf199c04c46638cc60262332c6650131198633080988e2b193438a47078e0e026238dc64d0e35197632e8098927b193458246218c42026230dc61b01311c76326871c8d13193434444498c9a112249bcae7013119d633a809891572d8c04c4041808225a2409c3f9118117ee2fd896c808b108c2bd902b115613c2021c76512e101063ec8970806f25c465685fb12da257401b8b4d12e100de4b88229001e00140068909008614fc8a28037075e250201bc2290256253c4b88045008225244a980370fb22dec5c7809912ca24f47fa84230d6a094c1258cbb1209010e007800d000a24244b882290082010c5e4876b228a253c33f8685013225943908ff501aa03b4123838f12811e6e3b389708d2713443b685e714f625d22fdc9710d0e01140208b8089130d3c6a442ef8aea455a114c943001e0014006822911820fb42fd422992e208a44fa800f000a00345a68b0f11fa451457f805312d908a64fa8941001e0034002890904524514076897115fe1f645bd894f12da02644b280530e422584656895c8453250c021804513ea0bbc1d683ab0ebe) (ReplayFast.packedGroup 6 0x11210cc2190089274e24c8eac937309a45fb4993951a1f644dc89b515022a345878992937326d45408a8d06f6262c57f83f915122a5452f8053008a2d344af49b596f62a324c9ca5f12bf24dc53a44a1894e128c250866b0d0e1a145448a810d62183c6b04937894e128c250860f0cde108c77146c38bf6101a27ec14103e10f3e25184a70ca50e967a087d8811f2a143614045957a01144c9808f136a13f45d78fac808b023c4da8945068601120b9cc45051631b45dd40a1937224da047cabd0fb20f3c27e89f10142023c30783a5161e2a6c533858901e2108c27c889915fa46e455d868702e61daa1d2cac10142299c047876f09fa27c41d28abb0d0e2d846488a9b155203c465a43a589fa27c40478cdf0d623d0c554891f16e63fdc54d40a1932602841d28fac8143264c022808f157a2bfc1fc87d914ce112455d8ac1068619c437a876f12be2a6c0508ab71b6a337c55440a1811e0114134868516fa3c44159916f04f2012421f865911ae237458888750f32116435280a092bf023c3b786f50ce2011427e834313e2039453e8a4512be162459f8fc71aea2adc3a688d71c163c424a7c60f0ce244d45af865310fa0c5488544f7884613dc3a691b88c7f10245db83292071172e1ac8775038a06ec2b68d6889db2c4457c85891ed9130612d82890cfa2c7222dc36b04b60e2a216c47d085a465c2604045808a27c41d2c4fd15790df61af919c85df086c87f42d380aa2c92149c401043625c2148c34f18f5034602b82b281730d9c5dd8d4b188a2a1c1d28174808b2af402284ed141e023c4e980b915761a045878c7f1bfe2adc54d8aa914ce1afc26880d1158219ec1f985ef1192048465b8c0f18b503466ff8b0f1536023c3408ab70d7e31fc5548a67006e26d4268876f192a289c1ac87d90c1e336c1f940b9808a13b4507808f13a629144af871f06fa2adc53380b90f5a2df47b385370a7a2b344eb8aa8817301141be8ab718fe02e45728a9a817313ac560837d156e023c4e986b9008a13b4507815314fa29144af8aa91efa134406887991232247c44f8b07112e0584338843f21f244d428c812103ae303c51383591662185c05c82ef0906172a068cf7d1552023c3ba8a2706de303c8ad812104f2116c30d8677129e0a4c1488eff05a6034222dc671087e3f921bec08f13a61ae402284ed141e0944533837d158218fc54d8e730eea289c1b783f5181e467c22d81210bde2aa231fc08f025a31cc7f18aa90eea2c24513827906de456a1bec9d3008a299c128808f0ede3d04739812d153501164e98abd157e01141be8ab704a22adc55d808f07f22b047a0876286fb2af43428bdc808b274c55f8abd008a299c1be8685156d0df60478abb0d720df48b587d886fb023c35c863e808b274c2768abf15762af44c98a0f011e347455b8a671a92011454d8c2701da108c4688ffb162a0df2022ca67011e1ae42978f7d008a18fe466891f186a18fa022c67304a2023c35c916b0c6618340224d499576299c3398251011e1ae462e4d1d96f62af24ebc43f0ce21ae43b78c350dea40ec48c8e6f06660cd45838e3d096a275a55fcaff1579258630f841a8ea704b44b08f67159913b64e983af13262af455f8b7b156e09440478abb0d720d5c3ec860f1f4e234c4668afd108a247c5878ffb153603c44da8085144e1dd43a984ed0f39316e3ba8a26957f2af41d789930e3e46a455f8681156d2afe1d78993157a1a1c6ff8c91155213445338357011e1afc01b89b5010a289c3ba90070cf52a0e30d876089fb13f47fe899293932e4c086853d07120e3c3af836b1916143247ec185035508d65c583e713921e3411a42ed8eda1dd47ad8b8b07ce272411ac4010f7a08d41768ce089fb1f641e7862909fa2a6c0478aff1576299c35884231506234458a8fcf136a162407384f889fb2ea447e426389c2098c27e45058a0a0e2a31fc3f91581023e04789f11ffa2af43b38d53136a264c62d8a9b01ce18fc2b6808f13e22af455f8a670eca19ac342867f156e183c21184f911322bf4482863716371a941238b1a98b718fc2818c5a8c7f354c04789f1157a2afc8d287a70eb21d5c3c2876507120e1c31f8d1d16a6421a68ec02f0ece0464060867f054a150c20490cd17d118fe55f808f13e22af43d587a70eb20e1c3b2863f156e1e143c18f9d1a9234744e98247071203543b3853d18fe2a6c554855d14cd354e0478fcf13e13546105879a9a93439455d4d3f86ce446262dc08f13e20e241c7836d210d23f65a988fd210e4722047c08f1579200e3c38fab07c2316c201833d1005340e6458d029a5f19f41a786c70e061cf2580c363160134963af8c4504360fa443c4d1b988a05ea639c4491ec12fc632683c893732fbc02b8a8687f70fb41fd43bf86b203cc07880e11afe2fc41df408f811e2a6c55f8c7315822bec4dc8d25079e274c68d856d234934965d18c77234a3d747ce809b0fb126e655f808f1536264c5338b7b1371347e8da88c9194931ce54d8b7b18e6264c53389b981da2adc21187d90c1e19bc68f856d09f2226457e8a830c6e1a9412382512102274c1a18ce30f4a0c1417e87850f06126c19289b89a3f461408f83590f561e9c3528783120a347446989d3108a3fea639cab71a3e299c63f8aa90f561e9c3c287831f3a347436b89d31576)) (q (ReplayFast.packedGroup 6 0x232431d8a63084e327c576885d11bd112e5838c9f14c510b66108b551b55025e3bd87d90dea32044e79143136219b435a8957147a025c39388f7120623e45a7883311960b941758487057a0adc02e844a812f1f6437a866d1902273c35a809712061c9204bc77b0fb21bd464089cf0d6a255c51e883305ca0bac15e82b70902025c2168b4f0897112c6c78dd28897255c51e83cf1a3a2a641e885c70f6d10b635a88c91f450e9611a8aa51546450c4d88aa1153a1f643368c81139e1ad44ab8a3d048e094c1c383550eb21d9c3d387a51e561b9c53184770d2e16bc1e78d1d0bfa17dc54c83d108121eec21f8331154e327437a88df160e217447b8aed05db12f4393423595462a7464089cf15421ad411a8aa70ede0bb4511839f1232247c4908b07169e23343ec860f0cda1bd47a0903b193a374c31888231cde094c19a844b08fa1bb421642ed954208d45538aa3153a2e2c12383a4846b0bb411a8a2285db32044e78aa30eca19ac1768a9d15421ad44ab8a3d14c6242c25c839f1cde32a448c891f061a0cc419a889f119a1f647d3860f0de2094c12586310842355c54c8c7f131e45d461e89b09aaf183c5728e81206d242e55187670a7e0fe22f2c7870bc90c6e6408aa50f0e42040da87a683bb0da420084030bf6242c0ee878f078a2e2c5d4831a9aa72a1c11080049a9321545764d458306061455f4d1d8802100c10785fa99bf2a9c6408cdf1549343e1f885fa99bf2bec8d28b651e56336e3738cbd88ee16ba65bcf7d0cc12c86132828f0cfa2c82640cc8104ca338c1a18c9599261022512d0e71449324e18282fd014a309a034c46d08020fa40348a86984f07846134c8199022a94842898f0dc21b3c48987850f4e163c36c8beb192a324c4844c959a1e26c40fe8aa30f4e15b45508e95144609c45e18a0b192a454c5534c9587ae298c5ad88b7169e36ac3ec4c8195462dec54e8c8115422a8c5f58c93121209c45e18a0b192a28945534c959d2a288c3ba8f4307ae24645a78d990fb1324e1b68aea992311ac23b86e299032bfc5514c6d841e088404849b5936a383a631c61b04da19e46318a5698b71d0c3a286970e39309e1928090981f174c3df4c058a7e1daa5eec349080208843264bc98a663df2476c8ed0dfd17962f287a68fbb2c0c3ee4b6b8282178a5b0c5650bc52d366888fd6967f060c06b81aa96730d9c3b04b2581460aaa432c86510f90b1616286cf05f92c763e687d296072dec4da4b018b3e35e457bc53f0ecd023e1ac80f1070620ec4218b07169e2c5457884f3155e1d3437a865511d2366413c8c81219501de03b808e929f01dc4a74aed80ee2c022f9c0770be52b9603b9114958301dc6ee47b580ee1ed23e3c0770f8d15e603b8578957f01dc57b44c580ee131255ec07722992aee03b8e32840701dc101488380ee220a55bc07715d92aa603b8eca953701dc7d24a9580ee3b7a548c0771c952a3603b8e02951301dc72343dd80ee0f72542c07716d5119603b84648fa301dc3e8481780ee205a3fac0770fe90f2e03b83ca8fdb01dc3f6407d80ee01f23f0c0770fc121f603b887c8fa701dc3e94a7980ee32f2091c0770245297e03b8b02900b201455149b5936a11c2503c161051e31e47be49b594f2297c5038afb0f0e1db403d826f04ba09a42348f5b13b627e41ac89b50cd619e4341829b14de2b5425c86f51a9a2ac463c8a1707ae23a4499892f10ba22441db8f0f05ba1caa540c98b133526d652f8755136a190a53cc26d140d29d61108a8694bf1e145bd8f76940f1e143aa8b7b1eee11c432489b589261eaa4c5c37b00a5257e10d80048ad315a40d149378af63c7a300c6f706661caa253c34f177112961078090894309b45ec4077951a1d94546807709422a42251c5390ecd118e2ad85630a11118626e8e8688bf18140588600879f14cc3b3407b8b3e1eaa03bca8500ee2a345bd8b7314be257c540407794f22a1403b807b136a2a0430783cf11ba229c22f8a7508c22a2454684a5094e297c6a68a950f022c3c4c58f950abe281a230ca8d0d0e1d94546445f894a128c772407b950a01ec544867114bd01ee3358a85180a2a043378a5e80ef01dc5464079854a0e1a03bca8508c6118422f807b00f201dc3b3853914be29d449b8b7b1c412a163ec8a8c94fb166c3d34993932640420edc1f703b5299e5e487d8948b19cc8804a278eea2ce2507c77b23191ece3bd87b2904f00f441346d388d61b4a250c4a10cfd243e109890e93e31ad46494929843624a2304c6831a8917962cd8e7e8a8317942a045498bca1522111c5e5044516ce2f285b28b5f17942d745ad8bca16b22a3c5e50a8d150e2f285428997179426544c98bca13222f1c5e50bc517862f285e08b6317942d840458c120112301c6030089181e30380448c0b181402246018c020112305c60b0089087610e804484430884022420d841a0112107c20f0089173e2e780448b231644022458f8b1e01122c6c58d008917f62fe8044843f087c022452d8a5a011229ac535008917fe2ff8044898f131c02245f98bf201122eac5d50089175e2eb80448ba3174402245d38ba601122ccc599008916862d080448b3f167c022459d8b3a011210ac2150089168e2d180448bef17dc022453b8a7601122cdc59b008914fe29f80448a6714cc02245398a72) (q (ReplayFast.packedGroup 6 0x21cc4478633107211fc32986af0dfa2a445d78291104e41fc7ad835d01ba060c3f943fb84de023c09d8173209e2b1c558813f0bf6091c04c826713b6109456e83fb15aa1a2435a8fe104f22c22212c26f02e6099c4ed801902ca0264123808f02422ac409d904f158e208c551853b1c4a27e421f896f14aa05ac09f85fb1a9a464c56a88a910ba2ebc148840720fe3d6c1e88a8706b2024c576426f811e05940b6816b027e17ec09d8173013214fc6b8868d084a09bc12e80171b422382212c08f027e05940b5816d0d1a02642fd8d710a7e14f40908173048e10940bc8db3104710fc6838fbb1b451a362fd8c490746101a212c165011e14fc09d8173048e026483e8aab2092108c307866f13de18dc4688b15191e2ebc4d941658ece05920bccacb1a9a2b120b2c68d084a086c543808f02ca349409d8173048e0264558887918d210cc645826f0a1a05e4563468d82e6009402b82a7150e1da4219887882f305e45514425884a2a1c6cb442582e605f4017808f027e17ec09d809910461a345ed88e7084a2ff25edc8230d1a05f45d7808f027e17ec0b9802f02763374132825b08d22f6a66ec173005e023c09d8b0f02392f6e26480751a29264e23a847308d216cc23c468d82fa023c09f85fb1ae2337404c8173005e0354047813f0bf604ec0908247072229544b78ab11c4a239c56e843f13f2089412c825d17fa16fc8c989db158e19ac45088a50c1e3bc4465888f0c6620e4329868d0dfa264c1ae8826904705f4047813f0bf6365c1d182b1046a05cc017808f027602643b3842591ce0974344408f97763114152817b02e62eec622808f075a0a5c203408f811e2ac4411853b154613440b98bbb188a0a940ba802f0866386456e896f14aa0354123809907a22a1c1f080931eb608d456a8d6b158e09b4134825d13f2276c8238359137a0e0c41d884310aa2c542128aec9047023c5dd8c45054a05d42a08bb52141023e152853d011e14fa152c1730532015c54383ac811f2eec622817515fe05cc0178bbb188a0a945da809910462f6c13c808f153236ce8478aa697b70eac5ed837302390a966b882a50ec9023e06a8bfb1eb62ed404c808f156a36545bd8aca811f02640b9802f104636b42be80d50ef6023c21f85bf1d7d208e411907501ee42226d6cacf1381023e2be8173005e091c04c88e1155e2ad405c80c50ce2023c4f74b19963229ba6d4ca6d15423654562417382e600126d2cbaf1381368684f88c082e734fc0b94d97880e3d542fd4ae79256384a561c55b0bc129ae8508aa292bf16246ba495d990a29b204cc28f1586026457382ab00aa015c219895c81332b0c04c8057054e29ec4ae409992be0262529c9f91eb62b6c43f890c814311d420d871914990266147895d150e1d743af837306e229ac645813f0286024452680990dde29ac0a18a530cfe2b0c0508a8b080e40c410f816502d6143456a8add137a29bc7ad8aa315621dec2df857d09722de26bec511091a02b40be4d739e7a2aba23fc48508fe1152327c21d041a024220cc4e10831189e13c866b0dde193c3134d6d8a76166c59a4d6997262ea446390f72059358626c812f0a2d0d061a0867d051a0ab26abc98312f646548914c39987215ec4ce4d3f867a3112114c61b0cf2312c11484728be306fc01481c0813b02742f84cd18c36191204ec09d0bd932f6080811508d131865f58c6099030d2c73e82fb064a1002630cb53118e09c48e44b5d89a210fc6624a8b851e258a49ec221041e0244384828d15710f061b68fc0832f0ddc5f8819701210d261a487870686200c671864d014a02a417d82ab05662a2c1e088ff0cba1d8241bc64d080918d657d8c77106e1e9a313c61b0cc5010e3af836d0085131631a84c50c4e2b7c5ae8b8b183e2fec0608fd08c4f13141b390d1190206cc5e18ba9154e3a4c60f85e7018e03045a28bf50ec2189c49e87a908da32f25facd531a392d7651989c121a2267c3ba8b5d15ba0f3c3b28bf5012e2ad4651900097ff2a1c6688bfe96bb13146308b5d21ce277a66fcaff15b92d768688b5d133d32065a98ba91fa2472446044c595ba13145538bf58ece2fd456f8afb0f4e2d4c2818fd1071d2fd631a89c115fe2b645bd8acb0ece14e453990d122ea267a262c4c51596242e5bd8adc898b13142118a72898b242c56f85e7098a226457e87a50d4a2b743ec890514e52d566a082229217242c58fcadd15fe2b640068a729217242c45090d1133e286c56e83cf0fb229cc7988ab4898b4344262899e921743444cf8af9098b18d44e080e709f215b42c48e4f15bd0c561468bf483af075c18a84c4867f09b400480551a6e34fc157833f052902e607c813b0171237e21f8919123e227c43888971a0e3bf4694812120c1208e08180f71181171e2cd87a2812f2a8c5bd8096828b0fac0a283ac890f191439e832b19f512063ec8aa281a303440484097812e2a8a23ec58f0b3e244a225c20f0baa01121d2c605091e011218dc59f0f4508d658f8a751a39025e57f8235012e288c18d81dc812f112c5518aa1153a0e9404b444b846a2a945519143154e337c3b391a5179e17f420440978fb219b464089cf0d6a025c198840107a2112c812842c8897025c198840107a232044e78335228626c43ec866d0d6a255c51e83cf1aa62a64505835f0896) (ReplayFast.packedGroup 6 0x211448f8ef50f3a039407480d90a9e28dc3ff881112760ae40e842d793f245ac537429f8c520b64289829f05ae0f441f68f9315b90b5e1d6840722fe001c0088277055602a402c429f977227e41288add1e8208d456a416582ca42dc55141659786389463c8ab104da2b1c12380a106ce0eac090882314dd05760fe880b19ad02ae0558a6e828b38945e140ab86620284023834f068617ec1a689db07d602ac4fc815d028a0eb4090814903da077c7e28ab115aa19c43ae8165155a2b7437a8d4d066e23246528ac7209e0a7c24684cd0db6192214fc607008a166c2a2416586de3d6c3ac8ad515b61ae43ba903b15ba0fec3e1415d869e0d0c4ed834d067a17ec1988279052e0a7c0ae875d0eb21d7c1b7843307423d6c56a844913360b5c56e81651562149c29585d5097215248148c4b158d0b5e56a8baf178a26f45f680e50c8a04fc563416595aa35345fa415d95aa19c41f58d59156210fc0ae816515ba353437a820f0cb2235c4658ca5158e0b5c24684cd0db6192a16bcd5915620ea409081ed1d56181c2cd8aa282cb38640f68aac82bb0fac56a867115b61ae481d8add1c3207b434f40ab8bf63b6c14b8bc28143058438f828f008e266c0508a6f02ca057456386e501560b5c1a38c7909ba11bc4e686e7092a279c1a2850907560e9c5ff852107da0fa438c86690c46106c017883488df1e0c34c8b39047308e48028adc868f0a3c1a386970d3229321a3c6e5139a1b9c24a834507563f6c5b4434588662454017910285af0a3c2fd833d07d63f141d6875d03da05245268aad14b90576023816102ca2b1c05582d7178602844ed8165158e1ad45458f5b0e3e0a3c4cd89f906b209441538b05075a1d7c219834515b605741a3850f01aa294a1a3c8350ce61c7c20e848d198e18ec15588cd066217ec47d85b703da077c3034345854e2c143ac87a3047227345308adc85af011c0b28ac70156058405089db051e266c12382d71d222c1463489f906aa1d7c1b98433191600bc287823915ba057456d8a61139905762b686730d6a1f6c7fd8c6502ba039445c89bd16b6167216bc04702ca2b1c0558161133642dc153c3ed15ba08e60298bf482cb0a3c54f8679140e2a1c8278f808157011c4cd8aa302c202844ed8a8b1eb60a3c055816501ce13a20b2c9f906ce05944688b15190e2ac463c906882cb360c1238bc2819b210c4208b1515fa3daa055caa306b209444028bb113e102860508a8719c502861478b4708660eac0508c79068a02a405540a195160a3c5a38433074e0fb41e883ab0102020c38f82390cf219ac1a1899b156230440508dbb019a40844fc82a7055605946218a4c82cb091c7ad835915ba1dec38f860d0eaa188416b834708de059462f87a90b7e26f42b68b2e88df2b1c38f8adb10fe3fe43194347848e2b1c352863311922cc42688aa3140610e45948c4d0dc50a9e0418343054e028c1a38a4d0c420b5c17d4347a2a21c6211cc343051e256453d8c79074e0fb41f48f7d0cca199c0e4c6210e310586147804715aa19f40b08b21068e27e4545895914f60ab45f78f5b14de31e450383ab07a20fb45588dbb1efa2b1c0668add0cce1dec37782350b7e151c3db90a512562a8c4028af9190d058656a867d051e05841b38b451f8a1e6c1568e250182307a0b0c9db15aa19f4147804712de29544fc81c915160d3c7ad8a6f14f60ac41568fe117de0d64024805907a20fb40498add02c2091c26e8c79046a413c4738ac70472296c4a9846f087a1bbc23f838301aa429223fc77b1076210c42a8b4f10ea30ac3db82b7057a363c6cf842108ad05866088f7d02c209da0e4c9f915aa19f4147899b12de2014545834f1eb629ec15882ad1fc22fbc1ac83ab0092091c02c83d107da04841c1809315ba20ec421877b10aa2d3c41f83b9076e058c0e482b7057a1fd447a86ff0f61109657880f117e50fee3778e7687eb120c2a683c9902e3cea1ddc6b50bdd0ed60c2818115090a963a78747077109be1da874b0775087602b821d02f508ce0f98eea82e71e341fa836f078e0f245ba816d84ea1f0c67c8789047505ae02a8d3482cb1e8c2cf858f0025050e3b78fb8827f0d64754413b88421b046e040b98efe135c446408f843e14ec0be4047808e04fc05c808f161e298a05cc173054e0a940b68768811f04fc04781430a6e2eec68d408f827e011c0478b7b14d1023e09f804714ca134405c89e902e602643078165011e22b4119825918d2258c4e58aff07da29cc50f8d1f14d9023e04c860f09a204fc02380b913d20dcc09d8b5117762fec0478a73188a287c07b817b236a26b429f889315e1059604c813f008e299405c89e902e6099c4e58aff14da32944688baf0ece2c544d68af10a7d02e6023817301722e1a09fc04714dd023e5dd8c4502e9011e0b98247013211240478c730286415c5dd82a5176a3d6c622817b02ea14dc29a80d5005e29544b78aa320f2411421988e7207a27e44de8e1917fe031c80683d107d60d642be8add0126011c2dc83830ef6152c41d884310aa2d3c58a83b90f6e13e40c086fb0dfa107c542408f82e6091c04c8391011e048409d813f0bf605940b5816d04de29544b78ab11c4a10fc4fc904f158e183c3378823154614ec1fd88e7044a09645fe89db0d1235c456e85bf23263bc445088a51196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab456d83ed02920ffc0f98bb7137a160c0ac8cd882e7020456185e102e636e42a38ba082e7137c70c84330a8e27aa0b1c0ab0066034c1f6828b0122058c0f1840682c700cc06984a705160fb434f415d87da45f456a828b200a0ffc56d81f3176e31b44de81730b063d6c5e88159924622fc5ad8a6e81d33fa453740d3808e0284055803301b22a8c143828b13362b7408d80e90d0629bc069814902ba058c56d81d1156210fc7cb8159137a138465f88e683a340f45ff875d1895058e4da8b810b4a132a0aec14914de1a0c56e8dfb11ce40f42708ab1087e056420380b11701056656d876f13362ac42a385bf1f2e26f40ac8c5881a72b744cd80d901d211243418aa3050e0fac1ce83a3150e097c6fd88e709c2058c56d815d0a8e14ac2dc8b612332111c069415d96b205745584163960626d451f89cc82bb2b742df83d115b63e5c67789bd1256127c62c40e993f22b1c56e8aa3050e0a2c13c82351e6e2b6c3078aa314de03a44ed815d137a2edc5d283ff07a22a1c1f080670b963d6a0aeca6f089203947cb858303fa3dec66b8ab10bd216e448c8925124614ac58387e3117e04845af816308a217d208dc04715aa2b745fa80e380a6266a06cc28b1336046c07180d918da354c1ff40e381c62b6c4cd828b13f203b408d815c82cb16e477c415d87da1a7c20385b903e62edc63689bd0af635d445c8b268237129c56e80e315b6266c4fc80ed09d60a2c11a857b02ba101c0f98bb7007634cc6ba8143137a046c5588925123e22e4123903d1032225c8e18de309620a8462d415d95ba15ec3b783d10746112401d8cb31aea2b9c55840e389d627e4145899b02ca038c4ed81d102920fb40ae41d181da200c7ad80e313b607445d789bd06b20a2c0ef8d71155a1e045fc80b101521d141598f75048e17642128ab083bf03b44018f5b01c6276c0e88baf137a13ac145815d1702101c058809103be08e456386d1090e413c1b98cce847315f41288c1d10862c546418a6e83a30d64335868314de2b1c3078423068d057656e88031eb62ebc4de896f14aa0f44543809314de05745638683136a1b445c0873b091e33ec67b40e399c61b6454b9005150e324c05880e282cb13ac145816507da1e045e28149175e2fb438b846d08ee16bc5ef416595aa266c275828b02ca0fac1d18bf5089229bc56e8d4d0a922ac429385290ac6178a0b2cad515ba014c0a4c2d7094a101a020c269164a21da019c0a1015605944fc80331546011c4028041074e266c0a481d1054e2b520e8c3e11eb60d6454381d1158e29bc307866f08460d1c4ed8bc7152e1b641238c92829327e41f08f5b06b20fb454383d115b629bc11c8345158e183c3378423178e091c15683a10ada05221a2c68304be0ab41238ccc84732b6c56e877b15aa0a7c6d58a4513b624ac5638b1112be09a43cc89bd0d4a2caa074c66f226d01060b2803313f2011c4028aa3015602844cd875d06aa0dcc1b7837108663d6c7f08d030cd629bc0748a87075a01041d0904f0d060aac3248ad5009208e435281211eb62b6c1a28aee874329bc3358ac70d12183c211834713b6364456d81490af608d21a3c251178d03a6219835501d10d1649287e31d86058a0a4c77514de19ac4b78a55158e1a243078e1708461c7c4438e69178e134c26a86ad0d7a01da020c3ad100a29bc2198fe10cd60dcc3af83551546101c0ef917f00822ebc11180e9868e20d456382470c1e108c5e340418bfa17e422485228067059405580a1008e266c0208adb01d20eb401983a706e60dc421983a10292340c1a284070b52088c2cd43a186e60eb48bf84068067266c07489f915b6020404983ad09d6266c4b78a5514de0e84563860f0cde258c1d38f5b06aa1d7c1b98433029a2d1c41a802f0066276c12390a5068a147c2b68407139a10ec55681f30d16039456e8383178e0574421842107b20f6c3ef88fd15090e861d3834786e610cc827883485af088420340e995b62fd479b80e883a31a0c36884ab0e89057607283590c1e09443378383003e352441d40e987da036656e805315a901f621f86f50f6e24c449788a7111e03a428a404182ca27e405580a1008e036402083d1150e0fb41f0807d1aa503a63a6912880fb276c03e858303a101f64ed8b4701263d6c1ac8add0ede10cc3ca896f17a2246442a8b4f0f660edc6d78a0f0f621a44558807d18f220b484a8792808303644ed89f913360eb409089631eb61dd41d387590ebe0dcc219895904ce2d1c33582ab0092008c0138021068a143453780e90a8e444c28f815d15ba1f0c02086ef04ea2b5417f84b91c7505760ae81d198fa26f20aec0e502b903a62fe840681b3258c06c8ac701d22ac47ad81d107a22a1c1f68add053e2b54341825f055a31ac2a38d3b2356413c49589bd09c22c447b78c58853f40541cf425f8d06131c3a187450d2e097a0e8c0d9158e03a40e886831fc210cc1d341d195aa0eb4558896f14aa0e9c3ae875906e610cc827814d086a29bc04581ed0c92275c5f687c315b903a616c879518f213744b1904f1eb60ab4155868315aa1ae45778919169e03a41d6903d074e05240118435106a1d7404886490a1e45c434e8697065d03a61e883ed1b562b7206cc9f909d6266c4b78a550c1e1afc14f89631eb60d643ba82d71192234c46688551662) (ReplayFast.packedGroup 6 0x1bb44df86b10eea1bfc1e787d9135a26cc307866d087e128c4d88bd50846241426888c91b8217bc8158b31160e12d42ba8399045a253a37fc3b30d3e1bb44df86ff0bab2ea42ea46ff936e26c400689ac8ddb26f44db8ba90fb2175404b86ed16ca1eac3d289c10eb2442437a8aeb070e167c0a28247135a1ad478646ed9ad225ec3ec89b70d4a1bb41e78bf5135a26cc4d2812b0bdd1bb635287d9136e1c7c37691a50f4e27043ac86f5070e091c78689ac8ddb2ea42ea84990f4216bc8c38f2b0f4e35a41a190e719c631dc512840903c2350466a82230b1d1a7e4de89b713460a4c4df89ad0d3e27043768c7f07f11bb64db89bd0fb21d9c37684b91366056483f83f882b310fc336860f084605645ae46ed894614fc29989b112f626cc07687208d3f268c4d687d906b21dec34f86ed0dfb0f3c4d946ed8c1e327c46b888109a2128c4d8469f8fb21eb438f8dad18fe014c4bd42938526268a346c60f084610a44414293852619cc4d642938d622bbc48f88cd0526051465287d885270d0c34689c107f20a4c2aa468d85b21ac45778921112224645a7885506b224e4317c7b31bd2058c37a87d88bcb0f5c14f45d596a643dc8e488c68aab100c687840887d3183c88b8deb0ef61bd46f48c9d0ade39c40b1844110c22b0208dd00502360d3c002840107d22a1c0588b810d0e00ca08dc11b16f600ca08dd005098a2ebc4e0855515b22fd4565860f0cda046c5398b7315f62a9c6d387a5084626322aad0051b4a011c802899f17ea2b6426289fd100628cc072811b0ece2dec2a18acb0c6a04fc0a2442f881a219421744d7913e135c5988555206d172e3e681310fa514b62968b3c8b7b1abc36088168a9f154c2a785ec8adf16f476645678ade13c22b1c4f10a9b13542698abe862f0c5c870416182c2285a2a2c76315b514563bd83b906c63512274c4d30aee13c2253c36d08e9129642288cb1acd121e19a8c36874f1bd4220886b10c20e9c6108725013e12dc3fa83df15290e9e35586bb0dda3b3443e41e983d20e9c2d18219012e10242018bf50bf63ebc0f7898f0c0a14fc55143a795462bfc5d780970fb2301c7648aa11f5e25c44c78aa7071b31fc84b41e983d20e341d3848716e63ba40838baf15fe1f6486583af223d0e9e1d38baf088d125e0498217069a18bc57a444786f6468a1d3c5a9182e243c1098107008e06fc5278d4b02ea01540398497088e143c3ab8b42871b07a42d483a7071a27e21d3c4a50b520d543d58b671dd2121c3c181130dce12548c1908d0fb10e361d3838c894b16a46c58113090d127e14682aa888f16a424a849d13ce14444878446890f16a41aa87ab23422d9a23fc033142d11be128863a871b044c287891509c230041c64451897a1cb20f4c5a9034a086453e85e50eae1e0c3c281e9002a004c23c800b0a72239a0f4c5a90f56325c4f3849d0c0e03fc0f481c0888f13742a3443b8f1e0dd48c74435869a1932219c7550c421e9479586e687f734fc4cb43eb8b062e7a1ecc7830f4d0eb60ff81f7156d0eae02b864c874f044c8db838f1812322a1d1c8290fa50e8630f83750ec10e766be860a86e729f43d587570f0642e428441638e4a058c391436186c243721b8c21908110d5658187a6868b2c0c541430b88060c2c20040af815e1002185c20f0f350a1e33e874284bf1c94391830b02c7027c55b415d960a44341d3409d8b7a1de47028ed7013a01fc1014147a1ea381a0a2c9db028a2bfc4ec41459396058c4ea815d028a051c4ee89db001a273c3ec8b7302a61c7c2b3914e828f276c0a2815d02c627540a389c304be26843ec8ba921d20a1c4e789cb054f405c44c8afd1b462c6c482428796a60454459425f828e270c0d28ba91f9a39820a3c9db04be27140b189d502ba054c3ec8baf028d097e1d7815c828b051412f89dd050e1e9412f89dd050e1e0c3c2807b172d0a1e35289db054e14cc4e88539139e13444e5815d068a27143b2866b02c62754307828719810d1635289db054e14e44e789cb0a6627440ae812b0bde2dec4ea42a78ece276a12fc9db0ece276c5bd89db0a66274429c89cf1396097c0ae89d50d620a9c4e2812b0bde1f62153c9db0a66274429c89cf09a2272c0ae87d90e420a1e77780d5183e270a12fc9d915fe276a11cd1a51eba336c5b241dfa30a420424c8cda83a30fb43df87c10eb21e248ac871682bb05744be41738b261e1426f89ae82db164c623415d93b605b40ae89de82db05144ed816d0d0a27544e5868713b205cc10f8b0f139e011c4e2860f132e31fc4e389d106be1dec268909082e731fc2b3416d8eca276a0b1cb7b13b505763ec8b7b13aa272c337860f161e273c8538aff18fe1d9c4ec89d10a7e003421f84d10972277466281599c2a37020a3c9a1229e039457f876713b2051c4c58532828f272c4ec89d10ace35ac29c89ce828b1f644ed40d980be01741af8aec81572d4c5d48e25227a0e3a019c03317e9028635f890514dd00ce0698033014202ac558827903662b1c85b8c1f154603546ca8a6e815702ac56e80d306f6011c4cd80d91eb61dec274814503fa42dc60d8aa307a215f40a384e515ba3cd42dc85490a490366069836707c2306c83440ab81562ee2069c033051602ac050804701b22a8c06983ed094e2b540ae8163029205cc0b680c91eb6)) (q (ReplayFast.packedGroup 6 0x3de229ec78d07ce1efa20bc0150016004c20b441b8c46106a108ca710cf62b5c25c85131efa2b442df87ad0a7a286427584d1159a2b243398423112a15b42be89bf0aaa2be464380d50abe084c79382108abf13ac2a185448423084c10881750092015422e88f110da2d3c7e58f5b0c9a3a622aac57d137e22844378c3118721174090821320ee41c229ec76514e21a1c56b86851592011c4ce8baf137e376455287d90946353456f81d10b7214f43ac855e8a7b0fb484d8e18895f298c2bd8a7089572c0c5c6426984d2051224bc7430922118e26584ab010602b41f4cbfd05290ece5bd899487472dec4ca8aff13320c8e0068988836f0fe44cf41479a8e051c0db85b10bfa1d9a0dbcbeb043230240db838f04e20c4a0a3c2d909d62d4c0a38d47074610045a98beb05b20ecc08a83230442309c87a8bc087672d4c5f5838f04e211a423985b309450e8e547820f04122d4c5f582d91cbe0c8e08a850313250c4e23484730b59075630a8694826f052409b87be834717040ea40eb86be0f5c61540db81b62bfc4fb40db8fb20c4c4f480eb13fa24fc191897f16f627cc0d187670a6614e44f789ed193e036c46b432395ee0c4e07589fd064625fc63f831286e3281c14784ae86971a9435c832f9e0a0512191c0eb00a627f2189c65f0fb10b9e2bd879685ab1aa421740eb96f603aa0acc43f113e2c1c70d90f881d7454c4bf8b0f13da2bfc4fb89f30ece2bdc29b89e913de003425c89fb02b21f6206dc42309a22be44658c8709e238ac8dc80eb01b6161455d42d18eea0d7c74e42af8f1a0f9c3de42978d6216da149c34b0289070e2d28ce4834727ec3b3853f0a6614e44bf89ef13da068c2d189a301ce070a0d1c7670a7227b429989ef0a7e25fc4fd81a303871c843ec41a381aa039c4d18219038a1e9c3d5849d1b1104de2eb85fa824723dc26e8f88813f1a94840406d90c21f4a01ac3e719c6259a010c4150c8d00762aa8c4507de342200cc6b10eea183c336809f101a24644908b07169e224400c86f50f6237a488b83db02c500663ba80191fc619b4358860f101a247c4668631003a441c48c8b070c5208b44bb89fd06b20934598868d154e128c4bb86b10cda203448f88cd220e183c3188919160e3f8c00e868d154e29cc22484cf083a3fa425c899f1cde14f4378850915ca2ad46808e9b1a422daa00cc09f028a0d0c336860f0d621dd40d2801906e20d6457781371232247c490824d04aa2c1c5a78ded1662233444891170c6210743468021154e112453984b91cde1bc45728ab51a023a6c29781ed08c6178a010c66d0041006604f8293028a0d0c1b88137048e18a400c86b10eea27f401a88f71e1e27a201ac9fd0dea0dc45838b4f193a35dc1688de91ce237ac24b8279008e40e2010cf0f07d100661168baf045a095c004800703860ecc38f8795034605143728123004200641cc86b115de2494422829704f20a345db806d06b23fec06a8a77038a0ffc2b6803480db2bbc48c8b4f10aa211c4f289fd13c23e3c1eb8dcb06c601b214bc67f000e0ecc7f08f150bf6466c1048402831f3ebc4c74035845a17ec10481c706621ac412b8aef123e233449288331232211c00c839904f20a5c14e82af14920b9415c806d1c2e03540dd81c5006a063c249800a80db24fc03642af8d622bbc48c884704a2092c49f89e500db27f44f08f8f06be0f5c6018df1144d008633f86b10eea016c014802100da00ac00582b3066217ec104818f037e16442ca883104a227b400689e88247051433f83990bde0ecc310829f02461bbc38782d500b6008401582b3055e0cc4147839f028a1ac448c8925169e20cc175825105a10b565db83990d621dd41d98baf1d92301c0488a7703ce03540e0856d0f3a385c48c89fd13c22d3c47442d193fa23a44f041238c4211dc236867f00320e6435887950766198433186a31f3609e4146828f0ed22edc5e48f670b5a2bbc48c89251246211c4228833117e17c42b481e707fe0cc4091805b038a035477a89fd00a625fa091c6b105ce0bac15b82b904a227944fe897f13da27847c78e5302450a7e67082d10646198a0d1c34300d6099c14f81a283870e642f781c3013e05141a1806b04ce0a7e3f88ed8813f19b430786b10eea0b5437a9137053e330c7e481331cde24fc18983d707b6092c04f828187460a0216ac775065d070e1cc85ef0eea1e5438f83b30e2a068c0a282d503860cbe8b489fc83870a7c7e4813307a20cc413c83ff065e2eda0d1c34300d6099c76c8e6705f63244371808b047612640d182ab0046070a2f7c6b10e3e217c20d88e3082e11d41ac88c11e86246448f892110aa2d3c4668891141e1ecc2f7866d194a1bd40b14399979e30f212bc22d1f9a30245d488c504ae0e6447845ef8cfe25d21ccc7750d6230247e68ec9180e1f641e889710cda13146e3829f066243d44a2863e84af3f345d48c0908d211d4462871f04ae1e9c3d587591471095e5d788e50fb23b246038971098a1dec1e883991b3224bc4478d7704fa224449588cb15f224b41af860f18122ea47e6840b10be0dec2b685a9228638e444284d111c231fc71688ad16463c3c6d186b504ad0e667e68ba9181211a410c8d1d1d921f642aa840907a2131419883430bf63d1403981e711e2168c0e0422d876626a44db89bd0d3e) (ReplayFast.packedGroup 6 0x1b3e6aa81448d9333d40a246c7984a0512354cbcd02891a7e5c781448d2b0b645d5406780ce0512032c06502890bce179814485ef0bdc0a2433b8676051203ac2d900e90b1e16381448aa30b6437442f985f2051217ac2f50289153636781448a330b6437542f185e20512242c2d90dcd01ae035814485870b0c0a2434386860512039c2d900e50c0e181814485ff0bfc0a2430186020512037c06f028910d6370814484ef0b6413b42fd85fa0512182c30502890fe6364814487b71b640a243998dba0512133c2670289096612c814484e309c40a2426584ca05121b2cb9321662fac00b434798f610d40ee431d942604da153c26d1711089e29a8604840f0cb438b41d79a0a30d2094cd47028902160428ad481af18b47ad408581ae02144cc8207137615444fb8ba9172633b41cc4085825202144fb80d70dc626ec3ec80e709d625ac314860f044e2b5c2c482a7079e2abc53684d11a5236a475d843f084619bc44988991982227c58388730d7a14643298c2f03ae1152153c22715ae18a404289f701ae1b8c4dd87d914da405c44c8afd1b46241412386a51a0a05145c88c9519c5089e04289f701ae1b8c4dd87d9054e224c44f822701ae1f641e78bf5155e29b47988a14854f02144fb80d70dc626ec3ec80e7044e0f3c5578c8714d9089e1538a6c810b035c0428b7b158a089c18e8ad70d8e1a7a18ecb7b158a089c06b808501da2574042822702a6225c48f8cd71459089e1bd8bf51f3107463ba858909f2227444b8845123e153460e412996f62b12042c0d701da0dec4dd8f99010a3d6c53680d716f61f6463e8ac5028a183c211866f068d035e8d386a901ae3d6c8d381d102523e620e8cb8b16a643aa094c0d71eb6469c5b98aaf008e200c4a3899915ae26ec1fc871515b1035e8d386ff16e6285402383f915b226645578a6d1efa04a43ec8b7b0eca128c21f8ac50cd6035c18e860f1de2200445088a5119621cc4478cd30ca61bec0e886ed13ed0746307843f0ef62854528896b06b220e444680b909b2209c11383f30c6e1a542428145150a31f41ed81db1375035e28d91930b72074205fc3650306035c26c80bf1152146239dca8903b61f4a37fd1a70dfe33aa38acf9709451bfe1c88f990ddb2ea45a99131073343ac1c742079332084c6738ec9180e25145498399067a081a36ac0e1105d0e6637189f707322b6410980851d9225147ad83430bf62e4453681e703de30b406a86ed0daa2b5c3ec8c7f155e10fc2df8ebf1d7615b41aa8ac48ddb14fc372c0451a2e181236acf0100761b5456246e398122ea47e680168c5b3a540a245518dc62b5431686ed0aa21b9456246ed9126227c63f8aaf0b7e31fc55787d921f229b2372cc8f14d918b600e8ad88a9b15343168b9883a3074456c46e395aa14fc3718b7d15891b8e29f876b0cd6087c078867f14da108c63f8aaf190e3aec21f88990b7221cc83580448dab055c557454d912e247c449824d04aa1dd41ac8b9916621ab435e854c8d8f15445628ad511322bf444e884501ca0ebc50a88030fb23d6c5368c1d120a091c12886a5028a2e446718c93152d1a7e80b8a6c8d2b2b5412886a50d7e2b5c8408f5b0d3e26ec34a8845183a03c40728ce68d532c3c4cc469f9bca1e943c187851c191a5656a825111a622a43ec87650ece41045368da3234e14e4297831d025235ca165ce8d1aed0a16312828505960912045c08b041630fa343c5310d0d0b0616081448d0f13747708b3513d610521fdc3fb18f519de12682551afd0bee17d81448cbf1ddc71342e185c21aec324cd45077918fe0bd80c102f9185610f85ef9cd60512202c09713d908e64cd85ef013701a40db8f2b0f4e1d9c3b284050c2a08e433b82010136413211cc76700d21d94202823913311856716898900d21d9c3b284050766185485681de847308e44ca461580d226044cf898307ae0ecc4cc87650cd606dc3d286a5097210b43ec4405836e1e943d383b317463ad439b872f0be21004204854303c206d48298b54847318a40348981036e1e9435283b30e3e38b411c8a67133e260c1eb84048be31e9c79585ae83bf2e2c0ef9081230a09c437082f1033a16ba11cca25047117be5d48b53223a438c1c741b78bde06dc4cc45ef95fe266a0dbcb03132a06dc0a2806913021e1c4c18781133e0f5c1d986b5133610163ec866d085a12e44c441b79af21b841a187ab1af21b843c387830766436424d8d551626020c04583250446101209dc4b3027501a64cd81b713362bfc4cc83b30ece2dec40187d9132a1bd44c484b91a9a2644297898f011a1a9435a8f2d028a35e41a180688abb2c0c8a544f1950e10021d9c3b31335114619a845082b3183c0ac43b3876613c42ae81450f56416c3d3455d89e21d9c29c898f0a6626444c485ef13321e9c3ac8d790be225fc1c4838701aa091c2ae45f18bde2664128855d01aa03c44bd8de5043231c2278c7670a72263c4c484230a662644268856d160213c4796889915fa24143ec45ef8bde44843d345ef8bde1b1c2cf8d790f4905664828159119117be2c785ee868f0d641a345ef8b3e4132139c6a50d72192413981448b832fac0a245b19bea05122c8c6d502890c36396830d0e4508161e5881f040915a65c98f7121fa42d218fc783063d157e3b786bf0f39155682a896d12d2))) (q (q (ReplayFast.packedGroup 6 0x660698adf063a286c023899f19be021453984b9009a00644218af3117e247c1b7404d863a286c023899f19be021453984b915ba034c56f84c513fa25dc553857b01da00346ba8e51159622e447c8b7d07d62dc472985ed06e2150c01a81f90ce2144c1a585cd061a08b200ccadd1436011c66f8019051e19fc5d98f9b0cca07244b2401989d60f8418e8a1b008e267c66f808514e612e456e80d315be13144fe867100323d3c55a843f1e523bf47c6804902be01340ad82d5006a251c1978a33123230748418cfc85ab3fa48ba86b705a90f8618e8a1b008e267c66f808514e612e40698adf10de21c458888bb06df0cbc1f58034803329cc56e80d315be0c7450d8047133e337c04284c50d0a328c5658fe900320dba197c3e115ba034c56f8a1b008e337c042894714661dd4577880d0d4a0cbc56543e181a62b7c18e8a1b19be02141cf91af06df28cc4a3803481a7286c26280d302361f621a9c04706e10c764858a1b008e2b2c50d84c513fa267c66f808501a62ebc1e784a30fb229cc01a8ab5154e0394390430b8b3a00d2061c0c30c0d0ac677c85f5039a080a10cc21900690abe19582aa82e305c4185427b86d63d1a13ac6330c62094c1258862845b1fd445a415d8212418a0acc77d135500d601a89bc826f0ca414a40c9856a0bf201ac7d916f626dc57f89bb045a269c01a8123019226b457f89bb0d6a128c4d8890511922c1c64f86fc82470d0c41a40c996f626dc57f89bb006a26b4339822d134e27043c683e7026e0c7460784a3055e0c844d989b1106a1ad40ac403596f62bfc4dd822d134e03244df83fb0f0e200c3ec8f2d024600d44e0412388922bfc4dd89ad097226dc56786f5130e02344d840c9935a2dec57f89bb045a269c4db86b1001a26c409189a5008e1f641f0836f019227040ae88d51e1d032657f8b73055e09d40644123935a2dec4db8aff137600344d88673045a269c09189c10a7a2c3c3ec8b73055e16e44bd860f22ce26ca091c9ad16f626dc57f89bb001a26c4358876f04f625ec83f812d159e048c787427b96f62bfc4dd89ad136e00344d885d500a509ce1ed87a50eb21bfa118c27b046106260c4880f0fd90746282864682e31934110835282cb091c128838701b5053e1948406828b24146d186a5048e094441440d78846035a06fc3e90561035e07881d081372bfc019403189aa037c2794017a1d21704018810901f222b48748031002e05c43b34017802e025c87480d50a3a00c407c85c101ae380408488c70afa31fc47084d109e6225c45d86eb0bde433c85e81448063035c2e080310ac623ba018d0e90b82035c0188017012e14741388029171620bc4cc809b06462672018c0d70b82005c04b90e90a3a12b43ae87590ebe0db41b483670ece1d947ad84af013626540a788ef0dce267434088ab00621dd44cc89890a8609cc25c816517d112be256876721d20e141b685c1002e14740848c7f02e2231447089f50dd617bc6d08568895b035c2e090e9070e1ba4138899501f2231212bcfa3183223241988b4f03bf37e420040d7825218dc06b86290a3a2bfc00b84ad21d2170412b863503be3d6c3bd8097135a15f43b281530ece150c0f985631d26053c4568a0504e20f5c1c38f350ebe16e45f4867e895b18dc28e825715fe29b44a68a350eca19ac06b8017012e054c2e090e901aa1484257876f0d6212b47698e591c9a134c45c88f9125610a4502807f1ca6379c6e6865f0662201a12bc76501ae054c2e08017012e43a406a851d04ca0e1c3ac86e71906095c44c867b052617bc57e890508021a9441446e78ada15ec3d3852084af09945c58f5b01ae18a428e8017012e0214763825681af2bfc06b8017012e2dec534851d21d2170460a857d158a07f431b8b5b116e2d3c3b2867f1b560f4438a463790be131231acc091cb515e66ad8b6e8ac70db437f42f588561a320a3cdd10c762e5431b86b30af2184c2b1401790be005c3b3850321d1005e0a386350a3a12ac2e08b530f02005c5b989c90f561e9c3738911086a1d643b681b70f0a238408983870b7e20c417a90a903fa10046068eea802f005c65686e68f031e0436e87670eb2140c1c4414784ca18b4275851d1eb62e9c0a383871c0e2d4c4e4838f10621d7c08a911d03fa315446088f11c4614bc3bd858307ae3cd42df88e09003043488e4521933a3764878451da1d2099468e8343081231b462b8eec89571e0c4004365892a1264284414f829e3a2c290851d0a3e39920a2c36502890b662558144828f051c0a2416b82d6051214fc2d9053d0dce16c8372808301040a2487985b2461a219c2d9086507a616c81e890ef21dc0a24865a1da051231ac6350289217e5128144907f43540a2483597ba0512418cc6102890b16162814486930d240a2482f99020512414cc930289209e6798144834306840a248239976051240fc9b90289202e5158144836b0b640da480198ee05123ffc2d923011fc66a181448fc7348c0a247dfa04605123edd17702890ce619c81448d9b1b340a246098c1205123d0d12f02891e4e57481448f032e8c0a2477992f205123a7cf8b02891d2e6b1814484c309840a2471599c6051237fcaeb02891bb654b81448dd72eb40a246e99c5e0512373cbbf02891b8e52581448dc32a3c0a246dd9b22051236ccd7b0289) (ReplayFast.packedGroup 6 0x1c20cfc1a5033d00d60dd80348383070401a41bd837a00d20dfc1bf0069168e2d180348b43168401a4209841200d2033c067006906e60dc803480d701ac01a406380c600d2081c103006904460888034821f043c01a4217842e00d2109c213006916a62d4803481ef03dc01a40ff81fe00d207ec0fd006901be03780348b4f169c01a45ab8b5600d20cac195006906360c680348327064c01a4191832200d21fec7ad07f9178e3d685e28e371eb438d471d8f5a1c7238cc7ad0e3100663e180188ed31eec00c475d8f7e00623a9c7bd00311cce3e080188baf175c00c470d8e1a00622eec5dd00311c46388801887ef0fdc00c43f187e200621f7c3ef003117662ec80188bbf177c00c47138e2600621f3c3e700310fb61f680188e171c2c00c47058e0a0062383c70700311c963dc80188e131e2c00c46fd8f120062375c78d00310b8635582e08dd31d3444143f59bee0fd236ac0f10da919de128867686e70d541b946e788da2192369c3431045049620987d4817f049405f4041868601022cbc57d0b2d0b363be82cc86ff2c0c1bf42978ce60a5a2b3c4d30acd0cfe341833e8d97138483946af95fe3722346c79116151486132852083430dd40d043158cfa0c52340ca7f105119ee57f8f368c9f011c5d945f18f0617c231bc37b01350c3e57f905485070c3c141463595fe3dd2315c0170a3917c6365909c8bcf05447418db08bab01ec0424311862236022e9ca6f15fe29b22e8c96f15fe25aa2e7c5d10031171e708899a8b63295457f8a508753169441f436781de037455f40af86ce3a4405783a88b3b311429890a1187d165e07381fd0361031611b84eb14d603122cac46d0da515a604086e100ca099c182456391fe0bfa2a2c2930cfa05aa09bc2b3055604dc33f41cf891e132209ac1cf026914fe3ba83591bd914f674e8798828b174c00c40f992a203e41c7825b1726231207cc95101f22ea4462401d803a1eb40a28ac6803b007400c41e981ca03b40f480348313283c0c483b88a430d0c17d450b89be14ec2c6850a8a3b170483c90e8838b071401a438586be2212166c6af1d61045e1668196818b08dc5d280c5070a045a282c10d0a762e22262c597006912be2ca803484e309c48748023005208ee34f834304760bea1bfc5c70db61b2c1bf44ad8b32313a15fc101022a23820abc3b707720afc0c28156844f16345d042118b9e089a066c0cd1086210458a8afd042218e223ec28d0ccd01ee03d84798b1e3ada232c2b9057a2afa18fc64f0a6a30fa03dc31f15fe3dd403d8b2881372bfc04d901c880b1844357863287d3166c23e43b5876e0ee415b83b487c3087c686437f8b3614ec23c437181b627e21b7c33d07fd00963ae80251a4d0d2e384875d051a19f4331431d84ce1f8a089c1130069097e0f98b5a84af10fc67e42118e9a18ac27a417988460e0c5e388430e9a2c547a841659dae23b20a2caff010a05143ec415788ca20b20a2caf702f200640ab821100da1dec082c3fb1eb501b6275806d01b6005c35a8b9304ae091c0b28105071e1d641b5810908e617c2036c60f00da24ac4968af9119632940a284d1110a0d647ad8d6f013e15b47d1837f09e5051663f8715068629940a2840880db1bd4738806d18fe256a036c6f50f620f4403686b50e2901b637a87af0b861ec4738825f0cda183c46488cd160e23ec64e83171e1e308422084bf00d9097e37a866d0c1e24146528fa3220e18c412a824d063a23dc12f431d8cda183c5838c9d0d1a11045988f1b10cd08460bc815700320c7406d8af704221dbc35882e71232247c4908b07169e2334448834b0c1e19b437a8ca5222e374c6cc8c210e4a170c18b84bf156d0d2e00c815702f22bdc108800d00760b5658c87628423006457b815702f208441b782d506950dbe18e80db04a21ad437a8f0d14e1084600c8a5912e62bdc0ab8179063a036c108860f0cda1bd41b78769208229c411684b9084602348d886a50d4e1acc1b8804900aa1174478886d10de08945a78af9119615bc71f83a790722afa1b8c343008e0e9c133837105550e9e1a1804711e20964363837191fe0bf21b7c53704590846108834b956614dc3b14215842a00d218ecaf7002e1ad41a5876f05ce24844488919063a003458c87690cd619fc532894d146a2d3c583860f187632746cc8317074e28121a5c31d002e1ad4559853714e212e42a2832f8dea023218ec03b05ab144c116821082f31d9c29b853f15fe2dec5348aab02f21f62137c0570c7e21ea116ca711a9a2aca0fcca4f079a0f140f58e8282af006457f8085161e31fc3ec8a9914c6353429f821f180a2df454e8c9f11ae232c0ab8128839307640b1415b95fe02120abcaff154210145be867f194a2a7200cc4c513fa006456e83af133e055c5878aa6820f041c01a4157803213144fe83af133e2b7457f8ad902ae2b7c3b28af714e62dec2f38c7f0fb219ac25c8acb156a183c79684230e65055e26289fd00320ebc4cf8add15fe2b641ab81c90af607e456587530d0a055c5398ab50ce212e421f84d102b6414401a841d084a091c6968fd283f32c7c0e4c4c513fa00641d7899f15ee2b720adcadd15fe2b640068acb097215ec0ab8753156a084c21f88df20a21e7c20e86a50d721fc2069cb030b610136199833505b62a243f6818104dd)) (q (ReplayFast.packedGroup 6 0x26541d7813714211cc6109872f8812100c1f886e08e4b0864376826784ce28420d0c37503411a661f68afb0d32188c002811b0e261a4e34984008e2f0d2400e8995158e1f640ad807904ce2844029811a84cf00741334349803a265403c89f3075e2fd450840618b0e018420f8483096a225c24542f187ce1d4a133c99500f23ffa0cec34905e2099c0ce46d78bc21d722c7c58f043e0842365c5a30f551b163c289548d832b1c57f8ac5008e1a860298994836b1e1c8c281b5210103e63768a7501f11a7e10981c502ea00d42628c668d371e6c8d64245869e0912303c213080610241f8879a8bfb1c9430344f18b4e01bc0e2436997e20634048433b8e0e1d0c24884c7096501e603c8ac684b7085c20440af87da02ba09bc6ed0412085c37084f081f31004201833b18d9031e1108d1880f304dc57f801700f22b2468280f917520da44ca88c51f86031c087413784b62bfc00b80791592341456287d914d219c481d81371a3a17de1a6825684b70cc409bcba906d2096c462838f004604dc200436995fe03e44ca801700f22b24682836d16a60e2454e80fd018e0f3c89c8aaa818f2bfc34d8ac480f301e41b480f90bfa0cc4200840903c206945d480a9026e096c1b68b53071217dc06380c115f61e143b287670bc641042958542826f2f0c09b45fd975217f45a9825b239223122fec7d901f226541b4807915fe2b1404b85f715f61d9437a866b1b3a29a22fbc01715fe16be3d387a51e5621e42d7436986d20db41b58c151f8623122cfca4f00690da61c4838701fa096a03cc369048a168c3d3875900f21d921b4c3cf1556005c1b9809715ee265423c8aff158a039c68e83d106d21f645fa8a6914223cc445088a315f224b42cf87a723161db46cc459f95fe2b142b6859f024e23cc6cc87830d4217da1b4cd1d07a211e457f8ac50eb20da43b287670f4e1e947958a290cd617f435288f308121a5c19885f70ef6371c33f45f78ed217dc3b3437395fe166c29c83728d373fa4534425b84d6096c46243c78dd60fdc1e3430184ae101a015c30105fa00ac038433d843e015c12b8407069e17ec19e85d70e661c5c37e875c8bd712c42f590de8d330fb43a944b38e0e095c202855e869712cc1a5468f957e35143bf83b887a70f4c5448eb914bd17fe0a2875c8bf30214182cac70ce629ba150c61b19a2154438686fd0cc20a847be406580ca12642478bbd060916f65878aa48abf1c1c3a9452d80d6040c0e243c785820f1a282c289088513ee0038fec886f141c79c43f987ae0ed21e4c5d70e650a860a2876882970514296414982620f22013c49900f608d40a4872f0d2e1cc41fc82a1055a0cac0138519086d009e15982ad15fe052c7928647004e295a21bcc6d0bdd0fe611a8aff0d1d0ca6196871d01be0a1602b825682932bfc11a868f00f612640a482a1050a0fe430a85190d06141469b84a106510fe603d849902920a84142869f05261cdc28c833f094225843238505086d0ca64b08a56854309b428c8264850b052434f8235093201ec1a7828518da17fc3a186830b7a14641948714850b0d3c03d84070bde1464341826d1f52016419480090529052e2c68b28829308d424c807b15fe11dc34d869902960f848d1834f048a16d40a4850309f6116c7228474848b0864204414995fe08d41f0834f2346052c34e869907f2126418586cb00ea11d41b5825b00b2091414287350542052463680b5008a07bc048425787e20fbc048414f95b629bc56383710abe233c8b6414b8d3e11240a787370cd6001c1fc869b0d8a11dc11a84990ada01ec57f8409041e17e410c85fd043e052c2da852923460454628826b20b20aac13c876915fe1c7c56d85c7142e29bc5638ab10abe04ac12b8918829f002434f8235069e1d0c7f085ff029e0a5234fc69f0e7217fc204447d82ee04e409e80911efa11f234fc67d16fd1a3e1f091a280b31d0c15984c700b1188e1f6875c8b7b3ea428c90e918ae1a7a20bcf5b15622d042e344058eaa1c2437e84170cc102c6058870715f61da434786d68333004c0cc8d5e87b700241bc423d8c4608f21a5c6c10b02018421087fa816319ec05842dd98522ac2025c3d70ef620ec421884110aa2bf407583b906c6101415b818303020614554863b0d820b7455e85bd00961faa139c3d710aa2d3c50780eb06c623a415e87c911d505861a7878a81631b5c3c6827308d62bfc3ee807b0e3e2b1c0b0834f019a1e2426580b1081103361ab834f00f62bfc551842307b60c54066878b100903361ed82510d4a0334605431584a203c45f98c8484e71b5c3c28aff06e200cc13987a70f4a0d3c1a5840918ae10040f08315036a0ff23c6c71f0ba51e2e109840886970d3c60f8f2108120e24200834b03c20ff236bcd2f15fe2ca436b8c970f1319f463745bd8fda2a142de8e368f03041c61446458d4a1ae41348644879b041c185851083931bd448c8921160e2d3c4488ae31ba607246cc41a1858606840ca83cc8a4f3b3c2f144598b521e9a19cc52703da178a068c24704a20ce4370828d01a10eee2d787a2840f1da4103875c82ab1ad448288d110ea108c338843f0e420eec0aa84588efb06340f845b38e161d4a111c7050e8106960d282228b5f06942d741bb834a16ca08cc1a5023104760d2811c80eb069403a4071834a) (ReplayFast.packedGroup 6 0x22fc25c800d0696121c391830d0bda025c3788e8116e626421adc66d0d6a183c1cf877506be129448c8fe316622c1c12582f48413097c1a685fb04ae082420142db82be0b6c178cf5b07ce077216dcaff000a083c30781510e3e171c11c8adb08fe0d3c12f82f11546160c0fe86bf0eea1e744928819167e24641be891f119a24842e885b114de19bc00f83f3069618c4125841d0f9e0b6c1ad86ef1a9e0d7423b81ba86bb001438f85b10ba22bfc56d85830d7e1dd43ce891903fa249440c8b3f0cde183c00f89210696247c46683f304960d6c3778923117e14643a084b107d50d6e583885506be183c166865507261a3a178c6bf0eea1c7c15785d285b7133c284850f0a8e035428981ab030a1ff212fc4090802085c12b423995f6057c79587a70f4a083c5d4825f047216bc24280ab16a61d9c23a85031f8508e60af8afb04be054411c80af041e001457f867b069e025c204840104ae02a4360866b05c629ba12fcf2b0f4a0b44242825b9752063c1c48fc3094d063e07e810f08e9057e0028151041e063c1b882d302b61ad465288d1119a21d448f81e31eb62bbc09f899d14e2057c07684b91dfa2a945b98ab283c71bac1f382f10eba100c20081e31025063e1b88151041e001412d82db010a0b4c0c78069100603940f4c13f1eb5063e65288d110ea2f84336860f11922c1c88b88d3108a227c128841102e6063c5b9825f130228340f4801f087e0e0c89a813b19e20d6c1ae8abe84bf19b43078ca511922c1c88b88d3108a09441ab8383075e03bc06e8991087e135c65091350276097a208d1111311096e0a88afb023610441d9875307e2095c2fd825a88232bfc8d142db95fe0b4e01991a285a31e9435784c50c690546002820f02a216f416980850c1e011c11182d1097219b435a860f068e3d6c1af83bd0c0e00343ba91af0b06025c7f18ca91cde2cec48c8921161e092c12982db0de2104442a834b12de1922303c4b915b62c3c63f8097156615f45ae42d194de29c45878767068e025c58c811f1d1e134416842d38c1e1c7c57f86070522174c56d85831eb619bc1a786bf0eea1e7448c891f160e23341f989050c62091c04b841d199204342988bd908b62ac447382d3194116f60a883f70e2e0ef21fbc69b08023544201417384a215f418a87511d8905461b8820f000a054465288d1119a2c5448f83bd235e05cc5388adb191e16f20b9c37102a20ef40028ca5119a23ec46888751192011c1fd8f5b13fe04fc0ea80d501e203740b9872508fd05ce002866d0c1e2c1c88b820f02e62c3c3b38a630a6e0fdc83e4173800a19b43078b07222e1ad41078a6f09722f94551871f0d1229bc002866d0c1e083c0b9853115620fde21f8f8d09ae1fe4554417395f6083c0b982ef04ae101c105829709ba1b5a14bd065214a0aca111c47f140a2864587800d1415070e537829715b505460028371041e174c2d885d102b6021423f834f0f16070c56d86bf22da160c466891f0f3a1dd47ad83e7165a314c0a88090838700141b8820f06ae0d3c3c583151546094457d829103863d6c39783f30d4a088c36287a301022ca4062851307ed031602b8083154617a4558859d0a6208fc31282ef055603143b0472f800a083c1ab834f0f160c54551866f04a2183c46488d310aa2c1c4228c0b01aa03bc06e872f0a622ac421f8ca109ae04ec3fc8393157e11946c3472f869e083c17781730c6a088a34dc3f10d36095a392cb0f14151a8609086a08e2f083c57d87a50f4e2ea424c89510b5e2d4c23a84848dc3011c10d826e8bef2bec1a685fb04ae1b821dec213080617dc3c540b981722afa171c60f202e108c44e889910322bf46d1863105c6165a0d4c2e903520ef237ec71f0bf229bc56d84b914391b862ef875c83d707ac0f0817484472bec3d185a5139a132c11146c19846037a0d1c74903451a8613c839a8baf003453745b395f61e922b5c10301ee239a273caf510c22b04186406b80d6239a252c79f1cd2247c3a38caa87ef2bec4e68ac30e0a1da20e0c7130ea5030e2d181c5018607021d9c7a51e561a5c2424365a1023cac2424349895634f2145cf2b1a790a1e1b28e888443088429d826e841f0a2c143820f0e65089e384858d09be089c273819f0ad50b0e144913c855f039c2c484231705083e2018401041e204a145c5d70bf61004143c0c704ad035e06b8a6e84cf1bf4386875284bf09f455f41d78e0e0a1a03cc8a9094a228200cc6eb07ee006419082ae803b0ecc4ce400580f20d240028ac70d42056a002c717159200141a4807913e62b1c57f815b003a26541d78a6914223fa41f68d050e29054637583f70b6505362eb8150800b01e413381d70d82075c13382c30e2e2b2403c89f3008e2b1c57f815b029a29a46828a9d148e15ec76980051172097a0ebc71715920b0c145876f04322b1c57f815b14d21f6468281d70ce2246481d8327969e0cc46eb428b864e099a0a6c267008e0fb45b98005042e08247ee8091029a0a2c69c4005800a099a193c21907da101c1a785fb0bae1d7439987590dfa0c9c58241d78e2e075c564433b869e19f419d46cf84320f9c20143138e5e085c10482570dc21002161c725158d019603381c5006a06540c885ad0d9e019416183128e4b2bfc56287250e6201e4350c01d0d411cc603c89f30e62)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac426d87d30a620c1c61f412b969e000c00286110c262aec40e87cd02ca15ba072c0bb00f62b5416983e100061e542c1814e81af1afc0788b99162e3fea03dc15b015e0344057815b000a2b5403d8371017602c40b98a6e81a32b5433d8aa28177056c042834f00661e2c8d140a9895e15940df40958e1217643ae400380060294001834301a2025406d812b2039025606880a90006083c00280bb01ca07f42c180d70d6245d43cf892510320ebc0d5817f140a0fb44a680951eb61bac6b240958b061ac43cf8925075e11fc07281fd10322e740d589190a7e07d40c28f4b0b061ac43cf89211122246458387d90c1e2db47a98095156d035e31b808481a302a410780bb0b060014001837101a224d44cd85c70d621e7c3b289891242248c33584b9112222fc70485ed061a329c2fa81cd156d034606881590006035c1ac80a90eea000c1a1820f0b060014358879f124622fc4908891123221540bc8b0f12ae298c33984b902be3c0a0bcc0a90eea000c1a1820f0b060014358879f124622fc4908891123221543ca896f060a29bc0e184b902bf0c3439186ef02be101c39981f31919057e1e882570772024c0c08ab682b30fdc04240d18152083c00280d10646171a068c00301a2035e4138f5a81a302a410780050006035c042834301e21ac44868247008e00345028ef3123e233444b89251032246429f8b07108e1dd46588b19049a09541ac858302be07cc105915501a23da4537894d0ed619fc6a286e902b10346335866d01a1057e20383d104ae015c15586a102f5035e38f8aff0b62174406b410584ae100a054c003020a005c0af8ada814b09941a1871508120f9c12b8681014a02a4290869d0475057e00181518956046e00b82650dfe2e2c1388e54820b041408d89fb00062b6c587899d06860ebc50c812b87da100208dc00315f63a841d48afb0d321c541f38348820b000c107800501760414552811b154a267456d8dd90ec9046e4fd8adb015e209c7ad83590afa03c452c89730686011c5388673191e3a9c0bc889d113201241238255049a206457e82b3055619fc47f89050d4a1acc35382ff1a8a016c0d74105820a000c08d812b15f60fb4376862303821a4a095c7d92345046e08d8afb068604ac38f84010b660f9c2a687a7051604ee2ad82068257056c80e85c6820b000c09487150436095a07ac3430f1503a626289128177000c18940af95b62bfc56b40ad8a624294832808b02fa17ec24f8c44800702ec057820f000a02b4042820900061ad43ec8adb01d2266a001c00306f6054c10780af017602b404283b110a621a44288209000a1ad43ec834712de11fc56d8f5b235e1dd41af8919124221544488a6f0bf21bf425c84871cde0ccc5448d2b0e0102fe87990c2815b000c05d80af041e2bfc383867d069e1cf424887430ffe101428c84b3015a1da43108081056617841e08e248177000c057820f15f61e943d380b1093210cc1d984850ea61da41f88ac30782096c2d78eb306d6472c23a40b9808e282a008c0bb0ab1000e1b88011017202bc3ec800504a202bc1078a5512de2b6c23f86bf06ae02fc7ad86eb07ce157c04291af124a247c4908845119a22441c180ef01ba29bc2fc86fd0972374431983330e46184c00140bf86ae160c35f896f14aa09443ba8def0f3a03bc06e8919124a248442a8819106606a415c82bd0f9a29bc1a5868f1a8a2a240ff805d035902e605787d900220dc41698adb000a1afc23f80af041e084c05f8aa3020e02e453785f9010a12e407a8f5b07ce0ffc19885fb194e06342b681be81eb0d5c12886bf18ba0e0c0a9896f14aa1dd45778f031cde246448f8333066a2154466846f1ba218cc21387010c2623d407a87f5030e0f5415240bf84262b6c00286bf04a2083c2bd80bf1eb60f9c1ff879f066217ec492818d106643bc1e240bf95b6083c0028f0101aa02e42eb8084817302bc107867d0e0e0d3c0eb84910e7a101c26584050ffe0fc46a582ef0ed2147c2f04011815e1f641698105077a02bc0588085008e1f6450b839106e20d6400286b5015e02c457d8251041e1f6452a896f017e2a8c53785f9097202e42988ab100220704629875d0ea6311404885b90dde101c0e383310e4e23dc481889f108a20cc6b0838305ca0bac07782b9056e017458e40118a6202bc1f882570bf6086c02b80c50d2a004415582890cba42842f38d4a802303140578277002208dc48b84ff12910316003810b122d02e65518afb01721b847be82570382099c3ae8c450122273420381ed135e05ec3ad829d0552199205ccaa315f6144c05c40bf800a083c18a8a6e817317a42fb89af139a099c0628256815f08e40af8151041e001416d808505e202bc104835d04a61d9405f80b9025645d4502412b9432376455283ed201231a474888f10536040466540bf94b245d451a40b986be19b435a860f05c6025c5b980b9235e45d43ba891b0a7a247c4a68a65096e1364466827481730d7c336860f12e629c4559812b087e1fe41ad80bf003e04ec05c435b83aa236489a42e38cda15f41718dd9129a0d6a129c1fd0cda1ad43078a5512de2b6c23f91af0b061dd41af8919124a24847f18b0710322244125825315c62cfc24383d30f92289c0c087ec86bb19b435a899b130a24d44ce91af0b06248449189891122) (ReplayFast.packedGroup 6 0x12c008808f001e2dcc0508d4d17522d4c15f90c081432ea45a991cb1159023e0258011012e030c0478ba90eca28145e180470ece09ac14d80a10a85030e007801109721f64002800f0d6a0cbc001408f809600445388a3514c61f640d18f5b036a0772025c01100060014007837100961dbc1288fe30fb101e6029898e80bf014c1d1404b86e2004402f804b0a720dcc008800504a2000c00786b514e21d8c5b98fa323122aca02fc00f00220dc4002805f0096023c5528a7113e21f644648b0700f1023e008800f000a013c1e78af7011e3dfc3ec800504a2000c00786b50e3e3e8c09f88c91eb62c1c3c3908106ca327c34e81e51419023e5318a050fb203c440181e880bf0dc4025805e80f3000c0088005001e327c233876680bf00441d78af70039013e007871f0432168c36591850f4e1e0c03c84848097003c001801106e2001402584b920521f62025c00f0022012c07287d88097001433687d88023013c0558011009611fc019800f000600140278a6f0e3e17e44b78a550d6a0dc48d1825106ae14ec62e8c351ff6246448f80d510aa2d3c466808f0c7610742108427079a144448e805f0b1a16647ad8b2905de193402a84fb20ca239c3af918e8023012c23f800f009e29bc38f85f912de295400880ab06e1004600784b900061dbc00286b504a244dc1ab8c3518ba3c0c3a686110c26246448f8ffb06660cd45a788cd153618ec21084271b1e205c3e485710021012e0278adb001e000c002847f006602ac1b8804b04a2468c2cd83570e3e087c29d83fb0c1618147ad85b901860e0c06a8d7c818720ec5a78b6e80f3325c061404b94de003c25c800308fe013c56d871f0bf225bc52a80050d6a0dc412883572052057c4cd80d900963d6c3c380dd0c7618cc6e88421084e18343a3874d0c2607040d685bf038615cc55d836700f235820e1c0030b7e003c08190bd116e227c1ca8516838325bc52a80d521420e0c1ba883b108621047598b4f117e22442f98ab081bb11fc1ab800314de1c7c2fc896f14aa232446988d1119a2d3c42288bf11f60e0c06a85f30359012e0028a6f001e12e4001902908fe0d5c128804f0e3e17e44b78a550ef6012c60e83d701aa03bc06e81ad1826040c49985730b02217402e41ad89d62ac42f480ac8207304c5bb90bc81b3013c56d85a90066266c1098781020e06fc0e28a4f215e352c0ba850f00aa1d5c7898072809f00140078a6f1546013c001876f0e3e17e43eb804f000a003c5378aa300061dbc06c8d8506e103661288e72809f2b6c0028a6f1546108c007871f0bf225bc52a80030d6a11fc08181ad06f6361488280c71a3a19341e88e491eb621643bd835f01b20edc15e81c107f207ec19a804f097a1fba0e0c587096a122a0d6c003006611fc5518a6f001e00141b8825113e20d5c46488d310aa21148d1821f07f63d6c3bd83d707060ee406a80f102fe168c0df4103954629bc007800502060dec6c28ec72209040e5518a6f001e12e4001847f035a0014211871f0bf2295435a837102be09444f8835713363c3446888cd062a084c37786f90de621d458a88bf11f6115422e8567090e10f402481030a82144c2228af510ce170c6fe8816820718fc0be81030ad6106c1448668835b000c56d8005001e1ad45378aa3120a233447d8f0f11922c1c6bb88d1162a215430786f508461c7c2fc896f14aa11fc13e81ad06f63614882801f1a3a039c1e881b51ea213e47ad87510e92161c1668d45077106b6007800500062a8c35a8a6f120a23245838d7708fe09f40198b4f10aa183c37a896f14aa0dc41ab91a307f63d6c3bd813f07ae46d41dc836101e203cc3db84d303a61f2a0d1c005001e000c1eb82cb007a068a0d4c42b085214520d1c005001e19b4307835f00061dec35a8dab05963cbc495892f04fa220444782f4830b110c38c4181800a003c00186b51e7d030e24e80c282e70cac38c415f801e0566029800281cb00141b882510006003c35a90290dea183c7d18db7097e12dc4648333113e2c1c5a78c9d222e43ec2b78a9501ca11042df8e7103461ed2072c86710d6205c3fa87770b86374a007c00f010901ee2c5842121ae1e72007c07b15fe057c2e98159000603943b780050d7e0abc007824482b32bfc0ac899a82cb04f447340e5801e175405740a198f222b202fc35f07ae03ac07288e880bb1194075400f810a2bfc03d847f02be000c002817301422f5c49188bf123e225c492881912322d3c490858302ca171c0fe876f0d7e17442d880e711360abc2cb91c31c0a3c5c03f800f21b61d3402f805d09861f1c44588890f9a1f8412582bb046102fe2e885b11eb60d7c13940a180f6000c0b9876f000a1afc57f80ab15460b9c48f88cd0142130405f40a195fe02ac55180a1000905e62048401042e19320b9c165000601ec057817315fe00cc1a78409080206d40f083fd010606920b9c6af15fe0b443c1900282cb0564042415f81562a8a0accaff218a01ea0a7c235234504ae1f0808481cb1a4428a40d78df6208203dc15b00f502ee40b83dc80f700cc8d180e506e202ec03d847f06ae2b541f08003000a1dbc06b8aa30d7e09442e885b119ae160c48c8925123e24844918b4f108a233445f8ffb01aa03bc06e85d3069604ac661853d0c72114c77c807f0a9e17d42df81f303fe)) (q (ReplayFast.packedGroup 6 0x17e014800f001a005c06d8003000a1dbc0ad86b100be03c42c48b991232247c44b88cd09ee26241d78a0520021f6453285331875017e10c812880532bdc006c00f00be00340478bf5088d003602f8003001e1dbc23f80330686468c04690e904ca035400680970b123d6c3ce8919124a215440c80eb056a148417e805b093a00a40d8807103e6020c04083fd07fd003602f800c813f003c07a4069843e1b8c1a1803300d20f8c326856b063e019c2cf8d4a812f003c04b862d06e1025e1d7899a811b003c352808c811f0dc400b815115b5023613283430e2a1a04204407b8d7a01ea03cc00f0a120a1c857830280ef04bc2e5406f983a060c33b40498092017e007821f02510126007804900be01ac1b889e30946166c36c40498092003c00180050d620d0c02f806b06e2468c41a811f13fe1f64577866d0dea04cc7e48919124200f41848855169e22443d9816280d7005c055406983421b243c8878f00de2ca202fc4a3006501260428049001e1852024c08502b6003c024805f12fe003c02f82352039017e874826502e209142f780c70b8204540808cbd18ae11d4038823a809302140ad837b029d010e690803f8672148a000c03f0002000c0078043002e056c03c800f002e017c0014043807e001455185d700062a8c000899b007e3ed4558857b001e0d0c3b78085008619f4034837121d2130435490f3004607f408c84e50182152462b85251936403a021c003154600044cd803f1f6a2ac4019800f08921524024837104ca010c1c34069810a0004025c637133500fe01f87d9007e056c000804b001e005c0ac899c8097000c007871502520f440f9804b186615b45318b5b116e22f45a788911b323c3c3b68f2c80cb16ac074404b8006003c38a812903c21bd400b800500960694041806907fa019404f84b9011901a6029806880cb003c09480830e2a078400183fd210246140ce91628097003c094871507a20014336860f0006005c1a18179042e3d6c6138dab1256232c3a781b900de1e9c0298d78809300044cd83af08fd00fe56d800f0002266c23f800d075e0dc408d846d08ee1e0c2a683ba801b00cc6c291a28003000c000876f0f2a003c0028343008e00fc0ad86b1009219fc111816b001a255c53186730972012c0328cd70b0639bc78189230df20eb46cd404b8cfe3d6c60185bf153214dc025406584261b8c1a1880b0c9a242407b806480971dbc7ad8c031cde16e43778d3116c62422006c0050d62000c3b7857b001a0b9c48c8923169e22fc007834300063c7416a40498002001401f815b0d62000c007876f0c1e19b402489570172072461a4049800a19b430786b1008e003c001876f0af600341738f91007a0724502403f800600043b7800f0c560dc4002896f154611fc2bd8357007e29bc0068423010a151433e803b1a66342c70f8e431562246448f886f117224ac26784d510aa225c03f8c8f1906084c06a86e307a233bc3d885b90dde2d8c473813d02ea352c29580490c9a10f47ad84570976062201fc00f0c560dc423f83570af625bc52a80030ede0014307803f14de108c7518d331676387c35686bd123e135446680771b4500fe002860f00061dbc00786b10cda07241734001807e120401f87d9000a012c211803f001e18ac1b8800314aa11fc56d80b1010a17e425c80010afa323c44c889710e6224445d84551c1242f47ac85f50bda11140e684e6800312e400180b10bf2003c00284230686084c1ff83d100d63d6c000877b15621504609808f12620124783406b8426202c32683e30ad6019c36981cf03890006007834304260ffc1e884b9000602c42fc896f14aa0014211862b06e23d6c035804908ba21b44378855169e2be44658deb16de434c32f8de91c7e025c000824d028d025e71f80030ef6003c00283bf21b62e5412a8abe80d7084c036856b02ea1a7c09e806a811f084c0be856b00db0a24363403f8096000c01f8aa3071a056a01fc04b08920014337860f0006011c007862b06e2108c047815b09721bd40468ee30d4a1acc353803f081e01b4111822d0a6e46c404b857d191e224c44b8b0711762b8c7048d8f0bd9025e00186f5000a12e404686a5001e0d0c315837104260ffc1e880971eb6193403385690d9223c204bc0050c1e108c33780030dea12e4771840f007e023435386b30ef60b2c474827d12562be44658e390ace0e9a036c003000a01b43b687a4811f001402584230cde183c00783430c560dc423f8adb011e021434480f501e215f46478ea71132012457e8b32811f003c1a1862b06e2001406686dd05221b9c07a87150252086c613802a8097298c025804f8fb229ba025c00f0006174c0028a6f14e201b441390b0803f307449388e880233c24517843a801f0044001800f000a012c00f876f0fb2183c3368181160e2d3c88b8d771b32374c1e8831703b207747ad8fe31f92179412583350501007e008808f0946001400780110096000c04787d90cda183c57b801d079e1ad404b80a1084624140aa88c911a22acc4ad8a4110aa2c5402784e91a3a039c00f8bf5036a3d4427c8a0d1eb613542c3805c814300440258097000a000c04787d90c1e2bdc00e83cf001e29c44a68a3514ca013c2688d1d01ce2fd41e881b5140a3d6c3bd835f070a1f9442c81d50351023e00887d90006) (ReplayFast.packedGroup 6 0x4c55885bf042606b427080fb069e00140a7867d011e285c0f9850f00da02a40d98b2905321c0c0ba873f149e132c05381bc8153084c07d80a903263d6c0de83d716de01cc4998d4b06a2080642786a0833301b42df8ce90bd63dea0bbc29911b500361a7814f0cfa023c0f9800d02de023415682b30682137c1448057188a105404880fb027206640bb87590a02364c67f41ff888e002a054c4df032a02a452141a98f2206a2005c7d900150006792800083f7191400041f992c200020fac2a1000107ce2ca800083df12b400041e986fe0002012c025000107962f8800083c3122400041dd9a2600020ecd1d30001049658680008007000c09241d183a200020ebc27b000107563ed8000839f0a9c00041c984d200020e3c30f0001070e1cc800083831e4c00041b985b200020dbc6df000106d640f800081a7034c00041b38aaa00020d8c355000101060208000835b413c00041a9874200020d3c877000106961a280008347000c21741a1840200020cec627000106265818000830715740004181867e00020bcc93d000105c6114800082df2d34000416b98c600020b3c2630001058e69b800082bf274c00041598cf200020aacab9000105465fb8000829f186c000414792da000209fc243000104de4a1800082672e6c0004129889e0002091c9410001047e56980008237395c00041198366000208ace1d0001044636680008203182400040ff99ee000207cd12d000103b6895800081d3449400040e594ae000206ec61d0001036e620800081b33de400040d19f520002066c2610001030e404800081833ddc00040b9a0320002056cb7b000102ae5c280008143000c30c409f8006206a04bcc890001023e6258000811b191c00040898c7a000203dc25d000101e636d800080df10c4000406d8c820002032c6430001017e325800080a7187c000404f8b22000201ec683000100ae368800080531a14000402184da000200ac3530001002e1b8800b002a0076000810d0c3619e4625826d0942116c01040158002186c33c8c4b04da3abc14488012321004e0008531020e084c0458177187e17ec09e828d1461003e000867904d20d0c1598285080d003600086751a21002e00081530c360dc433c8c4b04da39541c582c31d5d00163bc8000800718a4000c00f0052000451e800300da3a8425580150016027a001c001005228f452a85b100060192000c00d000200ac001c00f0006007400680050066056c02786f50cda004c029876f0b06335c7e481330d6224644908923007a0c245a78891117e01fc0b1401380060034007806d1d4212ac5b980150016004c84f8f9e80a7056c0068003089208b429784dd008600fc2358460809f000c04b803280570034000800300520034050802b00a60222015c02b01420dc40278b0f001e017c75084ab00da0ebc826406d801e10d42d287aa80bf00140ad866d00060034307801d0052003c1d7805f011a1dbc66b86b10391013e0158003005200340078343009e034433d808f133629bc3448d4d0bd22ac42988297214203ec12c8a09058a23fc4e68078809f25bc050837106ae0014015860f00060074014800d15b61dbc66b8919123e21545a788cd075e266c537866f107202e47ad83d7141e03ac4748b6f07721bec0c1867700f62072015c02b0fb2285a015c7d9000602841b8801d00563d6c1eb877b00de0d5c014800d15b60344047899b00da2ac42df8fcb126624c442e88bf0772013c08181a71dd501b600780030686003426e8531015a42840368259058a05bc0b389cd0dc6149423081ef08d6178a015c7d9001e02841b8806f003a003456d8343101602c43c383a9011e266c85081ad0992144c0558c4d0fbe2ca416381f91a9600aa055c00f215e10e418e86d2811f0284047406f86ae0014001801d00520034007876f0b06335c48c89251246211c42a8b4f108a22fc1d7808d0156266c05c8f5b07ae283c0758fcb11d22dbc1dc86910bd22ac42dc818300de14c429280ef02420c44115839a8173003c41340ab80060034587815b131219fc85e8f4f13210286007806a813f004c2054065801e005c06d8a0106ae00140018413081a296485d88c9237228d200ec0a1001e019400e806b0006003404f805380a6021a04fc00f00ca0074035808f875e0dc2032c0a100ca023c055809f133a260400680030ede001449a860f001e266c2e386b10cda07243cb8aef0ada355c7a4911a815700a404f898e8143003c09b409795fe0a3c33f864f1f36199433386210e31023e047806580ca025c0db8458812f01942d4800f0426041c58781c50a5a13c423887a90fbe0bcc17c82f70f423132032c029001e30cc2558064811f000c014800d000a000402f876f013e266c2e3867f0d623d3c7cd898913222b4425c86730b7e39ec37786610c1a1d6c047811101fe23ba047c0050d620034001876f09723be42b6850f083a42bc8dc81c509522342046c96f12ae2c3c49a40899416285c587898080bf2a944ce8b0f15b501263d384c5051500a6275801d800200360078049001a00745528c3309560fa200ec00d0092003c551801701b6000c8d38aff12ae0014044812314c6288c339835915de24644908855169e2244317400d801e001400680170052017c07c80db003a056c07683af140a0f3c3ec87211f41))) (q (q (ReplayFast.packedGroup 6 0xd5c002800f01622b545518a550426004c03c80c10a96131405080a3156213442df8fcb1dce24cc495885d110203ac1b182bd00dd028e27181a481430564002814f000e039403d81ad0ad6028a04cc3fb0131004e0c480130f5102661b8800f01622a0456a403b8382003a01bcf6516ee2dba009c005029e051c24980fe801f00145518adb0af6053c0ac800f03b200840478d85011a3d6c04c86a5083a1dd44cd879d01ce247c44b8ef6801f00145518adb0af629544b783710076004c56a91a3001e24dc35c891f1246225c45f8a6f097236345b885ed039a0284078803715e202a2050cadb06e200ec0098ad523460034622800f000a2a8c49b891f112e285c1ab81590af602845588f7d0a8234a4094826f01aa095c412817c81432b6c56a8aa3126e248c45f8a6f0af612e42f68b71039a247c44b8d8d14aa25bc28980a11f6e02a6728824f049222ba050cadb01423d6c3ba8ad5154624dc49288331232215435c80d5070202fc05481ad027a352c0ba825705460ffa054c0a9016d02fe0df81c502fe016c63a40b782be16b2054c46b08ee154402f802d006a15840e2401382b2053c383834f0e7a071c330870900263df201dca1706e20d5c0ac800515462b6c0a7901d234600ec66b80f1124a247c42288970706091c77b841d011900ee56d8005154615ec07a8d3312322d3c4b78923117e00ec537809d1242224442a884704261dbc1ab80a915aa1ae425c878b08060cc42fd83d10b6e1ca41f2819d1eb60e6c09a83b881532ac4109835702b20d3c67f816307a21ec4377815516c609e42b588e7073604f409a8d4b077219347ad4049831206840f18048814f06242f383f103da1d72007c00d188a003a006c7130019028610983e707fe17ec0a085df0ef9025e0ac8097175202ac010836d0172105408f4099800a053c0b58b9300420a34144808d188a10540ae810902c601542a085fb028205d2047c02102a101be050887c80cb064423a401d82b20d0c0b1801c807f1e442718d93041605042ed819b03e10076002814f02b207240724007800e0f6a002c0a9025a026400280a9029e007401f853b019602a4002801d007e166c29d80ed016235b40f4858f1efa031a00ec01d015100fe01f8065000a03040378189029e05640538151028e06940d680d906ee04da032c03f000a02a40a78133011d00fe50b803f000a030405b837101622b541ab8a6f14aa25bc037815902a2051c0d680d9017e1a2c55880650b7e3d6c3bd83d71f96040c49989310b02217445f900b076900fe01f8f7d08ee0014058812902e605ba01fc00508ee00fc08240cb83d204442e78177041a089c10a40a3819e032c0de8175014601ca09bc70d0d46053c0ac8137053d04e62d487808267137429885930bb205dc3c08b350266241a063c15908ee11cc0b8828900f6031a099c5250282067a047c005016201bc0c480a9029e00740ac808f07f60ef47be81330cca01d433084c9065624a43868257012234f42ee875c822f166c29d821f03d2182c108816d04de1232082c159015200740588189029e3acc05f837900f6041205fc0a901f614c405f410596c60a24063c71906420ab205fcd310116149a032c14f02b2023c0c480a9026e1ea403285930a02105406c86e106ee045a01fc0a9029e14c426e817701b600fa037c1c1000901b62d480d2807f02a40a78531169200fa002c0990009003614681548017087c0638104800b00340028adb142e002c1bd80bf1eb601b456a839f1232211c00580a906ae00140b7806f0e2601ec0d68c450b3a42847be812904f20a640ba812102720e6c04883d118a505be0ac80a9029e19843318b631efa0a342ce40bf801a001405f406d8152053c383867d03e6198433184051efa14c426e8eb3047a0a7c1bc80fb1a6214342ec816f1a7a01b435140bf83261bac0a78159011e02fc037870d00f610643b08a3b06ee0364234855100c9064e37587070cfa02fe0a78661011e2d8c05f8f7c82ef137c34681a901b611ca006c005001904462e7858d0c0902fe89f8eb2801b02a40a78159011e07241a1800d05660ab426f870900ae0a34144876104ae02446228473019e032c2ee81f08133026405440058152026400240a98fb202a205bc1890b521ea2054c01503fd029e0a78159011e137c20c80c1026d00f601e8084802717643b4400595b607fc0a78005142e2b54009853b043e056404781fb186a24645a780a701521bbc4748f5b00de01ec0d690a10832252c28582ef03de02443878b2880df05640a78151011a1a5c03785508153053c0ac808f16c6239c85082ef08f9029e0e4814f02b20d0c00682ad0a160a248504013800a2b543b781ff029e05640fd8a6f014e06b407d8c351232248c5a788bf0026160c85e8ab10a6230a40458d310ab6178a009c013016e2f8c55840a794de053c56a815903f60544046806f0152154461a84770d2e248c5b188bf2142029c05bc14f02b2004c65b40a982b203d41a18807055a46ac14682890b3a2ac2053c583037642f416e400d811a044406c400583fe002c0a7871f0cfa07cc50b835707c200341238005069e06b405b80fb09c2029c66b8919124a248c5a78845117e0e0c07780bf01521a340dd40a98b061dbc614850f03322ac2053c67d029e084c05384af038e06cc0bb8064814f) (ReplayFast.packedGroup 6 0x22fc001847f0b06054c25c867112de17d42f68e0903ee012c578843f1dfa3e342dd91350036068c02886b70fce0c343f0404b800616e44b78ab1203e2a8c0788e51197217343a688b115c60f2a024c00315b6012c35c8a6f097219c423f80491eb60e7c3ba89191246016c654889f117e1bdc37883350006054c52a896f056240fc2b8857f15622a14740843f0262146a025c033005900661a181c907ce1bac371874b188a0f1c160837705fa0f1447381b700aa159400c40498006084c53784b90ce20f9c375836f07fe0cc42fd834d194e06341b481970ada15ec0df837511ce042c5514047831242048c2804380920302020c24f183900fe02887e70fd21f84098873a807316e43b4820717da11b423b83ba806b06242fb875d080e16e4119402d80060d0c0e482130dc6095c02b8067055623fc17d401380222b5400a8047002500ae0e380d900bd004e001803d069e004c24b870b1889004e001803d069e101c24b870506510046008803506e200ac021804700062954537802d00722be442b883d102a12e437a896f142e0d5c00980f10afa0e0c01884f909e6049c6e7824f0492107c3a68b7900ba1f3455f85c310221aac06b818b05be06ba01cc0030ce221bc45c88f9125600e2009c00302a629bc25c86710dea25bc01f856d002624c449788bf112217d47b2872b0c02170c19a82028027000c38f803f0b561324801856d042629bc6a68ab10ce229544b78189001e01947ad8901002622fc38d8f6503ca16e4167856b00820d3468a806302ca352a020c2130c9a0da404883c309f900fe001821314de353455886f503121ea435280c11e1e138c47b8b4f001e3d6c0ca803f148617ec2dc8a2107fd00b602384eb005a000c06981c3068607240d382fd093623fc02082ab00aa01c2021c0e3005500b60699003068607240ea802d034d00ae01a802b002900e600186f50ade12e478780390e56180435d86ab066a2a545428d8f03963baa015c047005500d60018adb14de1dbc01a86f50ce212e402d804300061dbc1a180f5100e39d466b404381c600d60088adb06e200d401980030af634cc492884514de2b54025891f112e363449188bf12322d3c58388550ede29544b78a17007a0d3c02180f1028639446598ef7048e093c124874d083e0ab455f82790df6196c226865480870d5c0a9807f013a010c7ad83d706c60ee436a87cb049e0e0a021c0030426004c1ff83ab01bd00d60088015008e13ac0018085007a0d3c0e48101009e0ab40168562802300cc01a91a306e2000c01586f512de29545378aa3142e19c46a684b900da0d5c55885e9027200447ad83d70ef6003c2168933125e1aec355885d11220fe419a872a8023010c07d90a1035a014c00889cc80a714c40c487a907b2014c770834d00ae02245fe4043800614c42248043185100ae0018085007a00ac357834f0e8a123c231406d800606240e1806d07520d0c0e481a701860bf403888ff0081019600186f50ade12e4787872b0c021aec355833501762a5201acaa3000600d403286f515b629bc3b78cd7097219c448c805b169e0d0c0ef40538a621a1c77080530592036401f809080cb000c8d18085069e00d42248adb142e1dbc66b85831232248c5a788bf1e3a2ac42f4853100ca15e47ad4065800614c422480430a6202141a7803d0d0e03a4029807b06ea2ff41648057193100d68d180f50426041c3c584030bf60d340f581e700aa06fc01a85a700e5016e35c8e6e805f00bc08e4049800611dc09d401f800611fc0ec85e51eb50076195871c802b266c04d8ad4801f3ecc001c7d9000500361b680fd0711002e00681b0800f45746834003802a001c00280070006007c00180070016468a001c007000600160c4847901821e92001c09706e22b6c3b78a17000a2a8c52a896f009201bc0018f5b2346003c5e98b170115003e1eb83570ede007435c839f1806289c48c89250aae074c4238855169e211407583630cbe1b541c1824f0f9602f41b08f8f013e20ac14140038e3e056450b837106ae1dbc0028aa312de001c8d1821f00f21ae43cc8925123e211441988970116003c009856d0b422ca4345808f063e2ac42688d290a7a36340798003044a092411782e905ca016c198803502c60192047c0f70ad606b4282408b82b2285c1ab80051546001c0a780f1196a0e0c55882470a6a023c04580b901c9023e0ac85fb0566048c02b8b4a801f001c10f81590026003c07b856b035a0a240c28b62801f087c009831f001d01e60db81b480df012438f8159000a053c2358477234600742a880fe8093001c56a834f02f2102201dc18900f20c6a01bc1890b461e9a00fc08f02b2053c010808d092a0cec0fa80a480270f8c1b7400f837e063452785fb1a9620da006c1a12005001e04b8037001e0dc405880051546285c1ab801f0afa03c401d807909920304009800d02b2053c8d18c45000e2ac42a080a7084a357412380e4800f07040518095000e095c03a8928806f0fec8d1401f801e0124009c09701323d6c3bd8a1707ae00145518a6f06e20d5c00780b115aa25bc0a78159002615f407880370206170c558803b0182028c00380e5048e0e0c00f88430df21bcc58a88bf1c122a3201dc15902a2051c123841d166e0e0a009d1a302b202647ad877b142e0f5c01d8a6f06e2)) (q (ReplayFast.packedGroup 6 0x940924011803a000a005c0030022004c0068583002a002c3158006802b000c0038b930042021401e818103f202340728415021a073c1b581d08027000c008800d0b06004c00a800b9e3e1ae40054015800600440098d4d000e112400b86ff21d21d7c00a85491d7a2ac200ac06b000d004e006801102b6021400980870b8e000c52a896f03fa160c3b780070892076401e80d104f23d6c20b83d71e6a16e400a8f8f024214a42a481670a5500560fe876f0b060f5c79a835f109221344258857117e24b40758a0f218e0faa009c003000e0994027829305fa23fc068400d800e00345d48021071e044c087818f027e11a423980291651004650285d30022001c0ec8a1f001e45ec4954011800e02ac5d4800d1cb9001e0568006801724844488f0e800f00cc00182d3002a0dc45378a5512de002c50b83570032009c38f8671003600d455180f1005a2ac421f84d1005e2b6c0238f5b06b6004c41d8893070600446948483049215dc3e88d45157e22c409780070fe62282009c003087e19c41ad84d101e2227c58380131a0e43e437786f702620e5c2dc873307ea195c12b889d0c2e024c422801100ed00be00184d1087e1ae42c484ed00c232bc75f88a10ee21dcc0a48d06805b000c169800b06e200540138019006a1c7c10f8449028a14d4018802d0dca0fbc01740358006009c38f821f0892052c29d833d044205ec31f814d0dc9006e0018019043e11240dc8adb00362a8c0788589005a2ac46948897123e209c5e98f5a805b051429a8605074a34842da401b800611240a5821f04420d0c18040198006285c1ab821f14de29544b7803715b6009c38f8671005a1ae400c8aa300362ac421f84d1067a1b3c7ad877506b600d465785750b0a1f444588007115222844528845109e2be4440888f1122307427a824714f204bc3f98187007209e413f865105562a1419882ec8073000c1cd8eab07a21bbc1e486c2800f001c77240358006134421f815301aa03cc07081750242341c44688a1114a185c58888730f8a1e743f384ef20dd006e10f81450a6a011437280b304bd006610f8034802b00cc001800b14de0b4c10f8a1706e2006400a803900362b6c01d86f50e3e0fec7ad877b07ae045c55180f1008200fc26686e50b721edc49580490c162be485f8ab080930fec01d821f0b1e2ca422586c307fa0cb419281e4807f0d3401f82d68083000c07883d70ef619c437a835714aa25bc29a8ab1087e134403e835b0b8a010441d88930022307424182490a2a2afc6a28859025e1fda020cb07002500fe041808107f9006e00183710ce21bd40a9896f0ede3e1c35c805b1232247c73c84bd096a2d3c44b83331b321ebc1ef8205079622c400d8aa301e232d42e4401b800625bc3b78f8712322d3c6cc83dd07be1bd43d789251032247c1ab8a550a76006c2b685990b1a2ca43458de70aa6155c44281ab0c2e03bc79140398032285c0dc8adb0ede0d5c01f8aa30b1203c465a8d331562246429a8b4f0072003c7ad403f800607241a181b915b61dbc37a8a550a7600e47ad83d711d224cc495884f10ba2c440758f19186a3dbc81a82b50d4a03b407c82ff044a03340ab807104fe432410e4039800607241a1821f0dc60f443268d9900ae0874499820105550066001821f14de00dc56d876f00721bd433880191f0e1ae448c83271cf10066001803715b600e43b78a17043e0d0c0e486e300d20f447ad8d99126624ac42e8b1101d6006461a403982c22b5201ac53b020e0c2c1ce4031828a14d429187570bfd00be001803b031211240a581450a6a30fc22f8207236200bc21b80dc804f087c01e808519fe0d3c12b84c703c21d0c01385fc8037000c37a876f0d72016c61a84b11232180c5a78dd4802b002c095801480331a940644013800610fc3388bcb066d004607780408017000c23f80190022002c1b880130e3e011c7ad835903720b4c537867114aa25bc0188513087e006c2758af10a82226444b8b150dc2224445d8257007200d200dc0030e3e011c7ad81b914de19c421f835b08fe00cc0058153097229544b78aa3009222dc45d88bd113e21c44488cf11dfa3e34300801b03461aec243803e8093000c0dc8671087e0d6c0a984b90e3e01244808601007200d41e883f104ae17ec02b821b018a012c02985ed1d0211ec26480750169012e09881da807306240254035800619c425c89010c020d6c01a86ef0e6616e42f68eeb0ae616040fb8a84806b000c480885b11ba0d6c32986590e461d1c1c986bb076900c6169847f0032004400580130e3e011c7ad8a6f06e229544b78ab100a2000c078857d09d60d640dc84b90ce200d445b88c3117222f442a884515f2224460e8031024e093c12482e10f9a1f24026872c806b000c0c484b90e3e00d42f683ef007101460288aa280a715cc2c08a8480a3000c0c48449156217a42fb85311ebe407c06d91b10bb206b447381f9018208fc3b087a3022a0aac12089cd0a0e05a40f28711187d012e2438be71c1101260018671087e0d6c25c8875114e3bf47c68cf10036068c2c08ae11c1207dc02887e70fd21f845448333056e1bdc300827f0632240a00cc00305a6004c53783710022112456d80490032012c8d740198006012456d8a6f089200647ad8cd90097246448f892112462c1c43888971122) (q (ReplayFast.packedGroup 3 0x10c3d34001800600140038021001a02b4052899b14de2d5c042803d01a20d3c24b870b052a0004005800901c9002e001800701a200141a784970e160a5401081dd00561c2426f81d6800b00140568a16800b002c00780ad000a2b6a007c003000e004c0ec8f5b0022003c49788911e1e1a9400a81890f49005600580ad15b5004e0568a6e8023002c05781830109002e005800700222bdc00a801f0a390046001800d0ede001c00881d9015a3d6c5378a1712de29541af800f0ce224cc495892f10ba2c4444880eb17a640d4551806b0d720af422883f88023002c0038085004200f40ee80d1069e046c00880590046) (ReplayFast.packedGroup 0 0x1c08c80ad000243140034001800a083c0008005015a2b6c0c481830f4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443280 : (runProg 6 (evenMask 217) (s2443280,get4 s2443280 0) p2443280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h84 h92 h94 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443280 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3410,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z776,Z4036,Z776,Z776⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z938 u20 20),Z4120,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u37 Z1909 37),Z2684⟩,⟨⟨Z476,Z3831,Z476,Z476⟩,(R Z1126 u94 94),Z2154,Z2832⟩,⟨⟨Z602,Z3943,Z602,Z602⟩,(R u28 Z1302 28),Z2344,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3479,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z804 96),Z4055,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨Z360,Z3718,Z360,Z360⟩,⟨(R u84 Z1006 84),Z4136,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R u71 Z1165 71),Z2205,Z2862⟩,⟨⟨(R Z647 u69 69),Z3961,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1381,Z2370,Z3192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z4087,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1787,Z2586⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1051,Z4152,Z1051,Z1051⟩,Z2033,Z2772⟩,⟨⟨Z526,Z3904,Z526,Z526⟩,(R u96 Z1217 96),(R Z2270 u100 100),(R Z2909 u128 128)⟩,⟨⟨(R Z702 u94 94),Z3979,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1484,Z2389,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z267,Z3620,Z267,Z267⟩,⟨Z897,(R Z4104 u100 100),Z897,Z897⟩,(R u37 Z1879 37),(R Z2641 u123 123)⟩,⟨⟨Z450,Z3801,Z450,Z450⟩,Z1083,(R u121 Z2100 121),Z2799⟩,⟨⟨(R u28 Z563 28),Z3926,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z739 71),Z4017,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1580 96),Z2430,Z3338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z787 96),Z4040,(R u96 Z787 96),(R u96 Z787 96)⟩,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z947 84),Z4124,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 Z1913 37),(R Z2694 u100 100)⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z2839⟩,⟨⟨(R Z621 u5 5),(R Z3948 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2348,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z821 1),Z4059,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1729,Z2541⟩,⟨⟨(R u71 Z365 71),Z3724,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1015 84),Z4140,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u101 (R u71 Z1988 71) 101),Z2755⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,(R u71 Z1172 71),(R Z2221 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z657,Z3966,Z657,Z657⟩,(R (R Z1390 u92 92) u123 123),Z2374,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨Z869,Z4091,Z869,Z869⟩,(R Z1814 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3775,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1060,Z4156,Z1060,Z1060⟩,(R Z2058 u100 100),Z2783⟩,⟨⟨Z538,Z3913,Z538,Z538⟩,(R u96 Z1222 96),(R Z2275 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z707 7),Z4004,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1496 u94 94),Z2404,Z3319⟩⟩,⟨⟨⟨Z289,Z3645,Z289,Z289⟩,⟨(R u84 Z903 84),(R Z4108 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1890 101),(R Z2646 u123 123)⟩,⟨⟨Z454,Z3816,Z454,Z454⟩,(R Z1101 u30 30),Z2112,Z2803⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z746 71),(R Z4022 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1584 96),Z2439,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,Z4044,Z795,Z795⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3706,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z958,Z4128,Z958,Z958⟩,(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,(R u7 Z1145 7),(R Z2169 u122 122),Z2847⟩,⟨⟨Z631,Z3952,Z631,Z631⟩,Z1341,Z2359,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z833,Z4063,Z833,Z833⟩,Z1755,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3754,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4144 u60 60),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2011,Z2764⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,Z1182,Z2253,Z2889⟩,⟨⟨(R Z678 u30 30),Z3971,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R u28 (R Z1420 u20 20) 28) u32 32) u60 60),Z2378,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3583,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,Z4095,Z882,Z882⟩,Z1825,Z2607⟩,⟨⟨(R u65 Z431 65),Z3782,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1070 u69 69),Z4160,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 Z2067 57),Z2790⟩,⟨⟨Z545,Z3918,Z545,Z545⟩,(R u84 Z1227 84),(R u37 Z2285 37),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z719 7),Z4009,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1553,Z2411,Z3324⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3654,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z907,(R Z4112 u100 100),Z907,Z907⟩,(R u101 Z1896 101),Z2653⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,Z1109,(R (R Z2138 u44 44) u58 58),Z2807⟩,⟨⟨Z585,(R Z3934 u60 60),Z585,Z585⟩,(R u121 Z1276 121),Z2332,(R u57 Z3110 57)⟩,⟨⟨Z754,Z4027,Z754,Z754⟩,(R u96 Z1589 96),(R (R Z2458 u44 44) u64 64),Z3386⟩⟩⟩,⟨⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨(R u96 Z800 96),Z4048,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u101 (R u65 Z1703 65) 101),Z2511⟩,⟨⟨(R u7 Z339 7),Z3712,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z999 84),Z4132,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1939 101),(R u101 Z2732 101)⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,Z1151,(R (R Z2194 u44 44) u59 59),Z2856⟩,⟨⟨Z638,Z3956,Z638,Z638⟩,Z1355,Z2366,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z4082,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1761 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1028,Z4148,Z1028,Z1028⟩,Z2028,Z2768⟩,⟨⟨Z520,Z3897,Z520,Z520⟩,(R u84 Z1209 84),Z2261,Z2901⟩,⟨⟨Z693,Z3975,Z693,Z693⟩,(R Z1470 u30 30),Z2382,Z3257⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3593,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z891 84),Z4099,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1842 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z443,Z3787,Z443,Z443⟩,⟨Z1076,Z4164,Z1076,Z1076⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨(R u28 Z552 28),Z3922,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u57 Z1242 57),Z2299,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z725 7),Z4013,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1568,Z2420,Z3331⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3661,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z917,Z4116,Z917,Z917⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2677 84)⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,Z1121,(R (R Z2143 u44 44) u58 58),Z2815⟩,⟨⟨(R Z596 u92 92),Z3938,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1282,Z2340,(R u57 Z3117 57)⟩,⟨⟨Z765,(R Z4031 u60 60),Z765,Z765⟩,Z1597,Z2465,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z779 u32 32),Z4037,(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z2483⟩,⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z940 u20 20),Z4121,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 Z1910 37),(R u84 Z2686 84)⟩,⟨⟨Z477,Z3832,Z477,Z477⟩,(R Z1127 u94 94),Z2156,Z2833⟩,⟨⟨Z605,Z3944,Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2345,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3483,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z4056,Z806,Z806⟩,Z1726,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z361 71),Z3719,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1008 84),(R Z4137 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 (R u7 Z1971 7) 37),Z2748⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,(R u71 Z1167 71),(R Z2217 u123 123),(R Z2880 u64 64)⟩,⟨⟨(R Z651 u69 69),Z3962,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1384,Z2371,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z4088,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1788,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1054,Z4153,Z1054,Z1054⟩,Z2034,Z2776⟩,⟨⟨Z529,Z3906,Z529,Z529⟩,(R u96 (R u84 Z1219 84) 96),(R Z2271 u100 100),(R Z2910 u128 128)⟩,⟨⟨(R Z703 u94 94),Z3999,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1490,Z2392,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z284,Z3632,Z284,Z284⟩,⟨Z899,(R Z4105 u100 100),Z899,Z899⟩,(R u37 Z1880 37),(R Z2642 u123 123)⟩,⟨⟨Z451,Z3803,Z451,Z451⟩,Z1095,(R u121 Z2102 121),Z2800⟩,⟨⟨(R Z568 u44 44),Z3927,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1253 57),(R u101 Z2313 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4018,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u96 Z1581 96),Z2432,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),Z4041,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1659,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z948 84),Z4125,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1931,Z2700⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R u7 Z1137 7),(R Z2166 u122 122),Z2841⟩,⟨⟨(R Z625 u5 5),Z3949,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1338 u92 92) u122 122),Z2349,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z4060,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1732,Z2544⟩,⟨⟨(R u71 Z366 71),Z3733,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4141,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 (R u71 Z1997 71) 101),Z2757⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,(R u71 Z1174 71),(R Z2222 u123 123),(R Z2884 u64 64)⟩,⟨⟨(R Z675 u30 30),Z3967,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1391 u92 92) u123 123),Z2375,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z154,Z3575,Z154,Z154⟩,⟨Z871,Z4092,Z871,Z871⟩,Z1819,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z427 65),Z3776,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1062,Z4157,Z1062,Z1062⟩,(R Z2059 u100 100),Z2784⟩,⟨⟨Z540,Z3914,Z540,Z540⟩,(R u96 Z1223 96),Z2276,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z713 7),(R Z4005 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1497 u94 94),Z2406,Z3321⟩⟩,⟨⟨⟨Z290,Z3651,Z290,Z290⟩,⟨(R u84 Z904 84),(R Z4109 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1891 101),Z2647⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,(R Z1102 u30 30),Z2117,Z2804⟩,⟨⟨Z579,Z3931,Z579,Z579⟩,(R u121 Z1270 121),Z2325,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4024,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1585 96),Z2444,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3449,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z796 96),Z4045,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57)⟩,⟨⟨Z334,Z3707,Z334,Z334⟩,⟨Z961,Z4129,Z961,Z961⟩,(R u101 Z1936 101),(R u37 Z2719 37)⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,(R u7 Z1146 7),Z2170,Z2850⟩,⟨⟨Z632,Z3953,Z632,Z632⟩,(R u28 Z1346 28),Z2361,Z3155⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3534,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4064,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1757,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3756,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4145,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2022,Z2765⟩,⟨⟨Z514,Z3886,Z514,Z514⟩,Z1186,Z2255,Z2892⟩,⟨⟨Z682,Z3972,Z682,Z682⟩,Z1447,Z2379,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3585,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z883,Z4096,Z883,Z883⟩,Z1830,(R Z2615 u59 59)⟩,⟨⟨Z436,Z3783,Z436,Z436⟩,⟨(R Z1072 u69 69),Z4161,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2070 57),Z2791⟩,⟨⟨Z546,Z3919,Z546,Z546⟩,(R u96 Z1228 96),(R u37 Z2287 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z720 7),Z4010,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1564,Z2414,Z3325⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3656,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z908,(R Z4113 u100 100),Z908,Z908⟩,(R u101 Z1898 101),Z2659⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,Z1112,(R (R Z2140 u44 44) u58 58),Z2808⟩,⟨⟨Z590,Z3935,Z590,Z590⟩,(R u121 Z1277 121),Z2333,(R u57 Z3111 57)⟩,⟨⟨Z758,Z4028,Z758,Z758⟩,Z1590,(R (R Z2460 u44 44) u64 64),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z801 96),Z4049,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z341 7),Z3713,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1000 84),Z4133,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 Z1940 101),(R u101 Z2734 101)⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,(R u71 Z1158 71),(R (R Z2195 u44 44) u59 59),Z2857⟩,⟨⟨Z641,(R Z3957 u60 60),Z641,Z641⟩,(R Z1367 u59 59),Z2367,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z4084,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1762 u100 100),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z392 1),Z3760,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1030,Z4149,Z1030,Z1030⟩,Z2029,Z2769⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,(R u96 Z1210 96),Z2262,(R Z2906 u128 128)⟩,⟨⟨(R Z699 u94 94),Z3976,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1471 u30 30),Z2383,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z247,Z3595,Z247,Z247⟩,⟨(R u84 Z892 84),Z4100,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1843 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z444,Z3789,Z444,Z444⟩,⟨Z1077,(R Z4165 u60 60),Z1077,Z1077⟩,Z2086,Z2796⟩,⟨⟨(R u28 Z554 28),Z3923,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u57 Z1244 57),(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨⟨Z728,(R Z4014 u60 60),Z728,Z728⟩,Z1569,Z2421,Z3333⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3663,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z928,Z4117,Z928,Z928⟩,Z1905,Z2678⟩,⟨⟨Z470,Z3828,Z470,Z470⟩,(R Z1123 u94 94),Z2144,Z2817⟩,⟨⟨(R Z597 u92 92),Z3939,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1288,Z2341,(R u57 Z3118 57)⟩,⟨⟨Z769,Z4032,Z769,Z769⟩,Z1598,Z2468,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u32 32),(R Z4038 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z322 71),Z3674,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z944 84),Z4122,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 Z1911 37),(R u84 Z2688 84)⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,(R Z1128 u94 94),Z2158,Z2834⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1322,Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z4057,Z811,Z811⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z362 71),Z3721,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1009 84),Z4138,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨Z497,Z3879,Z497,Z497⟩,(R u71 Z1169 71),(R Z2219 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z652,Z3963,Z652,Z652⟩,(R Z1388 u92 92),Z2372,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z4089,Z859,Z859⟩,Z1791,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z421 65),Z3769,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1056,Z4154,Z1056,Z1056⟩,Z2035,Z2780⟩,⟨⟨Z531,Z3908,Z531,Z531⟩,(R u84 Z1220 84),(R Z2273 u100 100),(R Z2911 u128 128)⟩,⟨⟨(R Z704 u94 94),Z4000,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1494 u94 94),Z2394,Z3317⟩⟩,⟨⟨⟨Z285,Z3635,Z285,Z285⟩,⟨(R u84 Z901 84),(R Z4106 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2644 u123 123)⟩,⟨⟨Z452,Z3805,Z452,Z452⟩,(R Z1098 u30 30),(R u121 Z2106 121),Z2801⟩,⟨⟨Z573,Z3928,Z573,Z573⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4020,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1582 96),Z2435,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4042,Z791,Z791⟩,(R u37 (R u1 Z1666 1) 37),Z2488⟩,⟨⟨(R u71 Z331 71),Z3701,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z950 84),(R Z4126 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨Z482,Z3840,Z482,Z482⟩,(R u7 Z1139 7),(R Z2167 u122 122),Z2843⟩,⟨⟨Z628,Z3950,Z628,Z628⟩,(R (R Z1339 u94 94) u122 122),Z2356,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z825 1),Z4061,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1734,Z2548⟩,⟨⟨(R u71 Z367 71),Z3735,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4142,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u101 (R u71 Z1999 71) 101),Z2758⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,(R u71 Z1175 71),Z2250,(R Z2885 u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z3968 u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1392 u92 92) u123 123),Z2376,Z3211⟩⟩,⟨⟨⟨Z156,Z3578,Z156,Z156⟩,⟨Z873,Z4093,Z873,Z873⟩,Z1821,Z2594⟩,⟨⟨(R u65 Z428 65),Z3778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1064,Z4158,Z1064,Z1064⟩,(R Z2060 u100 100),Z2786⟩,⟨⟨Z541,(R Z3915 u100 100),Z541,Z541⟩,(R u96 (R u84 Z1225 84) 96),(R u37 Z2278 37),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z714 7),Z4007,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1498 u94 94),Z2408,Z3322⟩⟩,⟨⟨⟨Z291,Z3652,Z291,Z291⟩,⟨(R u84 Z905 84),(R Z4110 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1892 101),Z2648⟩,⟨⟨Z456,Z3821,Z456,Z456⟩,Z1103,Z2124,Z2805⟩,⟨⟨Z581,Z3932,Z581,Z581⟩,(R u121 Z1271 121),Z2329,Z3105⟩,⟨⟨(R u71 Z749 71),Z4025,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1586 96),(R (R Z2456 u44 44) u64 64),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,Z4046,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z969,Z4130,Z969,Z969⟩,(R u101 Z1937 101),Z2722⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,(R u7 Z1148 7),(R (R Z2191 u44 44) u59 59),Z2853⟩,⟨⟨Z635,Z3954,Z635,Z635⟩,(R u28 Z1347 28),Z2362,Z3158⟩⟩,⟨⟨⟨Z87,Z3543,Z87,Z87⟩,⟨(R u65 Z843 65),(R Z4079 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1758,Z2564⟩,⟨⟨Z386,Z3757,Z386,Z386⟩,⟨Z1023,Z4146,Z1023,Z1023⟩,Z2023,Z2766⟩,⟨⟨Z515,Z3895,Z515,Z515⟩,Z1198,Z2256,Z2897⟩,⟨⟨Z685,Z3973,Z685,Z685⟩,(R Z1468 u30 30),Z2380,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3589,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z884,(R Z4097 u60 60),Z884,Z884⟩,(R Z1839 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z440,Z3784,Z440,Z440⟩,⟨(R Z1074 u69 69),(R Z4162 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2074 57),Z2792⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,Z1235,(R u37 Z2290 37),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z722 7),Z4011,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1565,Z2415,Z3327⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3658,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z910,Z4114,Z910,Z910⟩,(R u101 Z1899 101),Z2674⟩,⟨⟨Z462,Z3825,Z462,Z462⟩,Z1115,(R (R Z2141 u44 44) u58 58),Z2811⟩,⟨⟨(R Z593 u92 92),Z3936,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1279 121),Z2335,(R u57 Z3112 57)⟩,⟨⟨Z759,Z4029,Z759,Z759⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3469,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z802,Z4052,Z802,Z802⟩,Z1712,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z343 7),Z3715,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1002 84),Z4134,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,(R u71 Z1161 71),Z2200,Z2858⟩,⟨⟨Z644,Z3958,Z644,Z644⟩,Z1378,Z2368,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z4085,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1765,Z2579⟩,⟨⟨(R u1 Z398 1),Z3761,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1032,(R Z4150 u60 60),Z1032,Z1032⟩,Z2030,Z2770⟩,⟨⟨Z523,Z3902,Z523,Z523⟩,(R u96 (R u84 Z1213 84) 96),Z2265,(R Z2907 u128 128)⟩,⟨⟨Z700,(R Z3977 u60 60),Z700,Z700⟩,(R Z1472 u30 30),Z2385,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z261,Z3596,Z261,Z261⟩,⟨(R u84 Z894 84),Z4102,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1844 u44 44),Z2624⟩,⟨⟨Z446,Z3791,Z446,Z446⟩,⟨Z1080,(R Z4166 u60 60),Z1080,Z1080⟩,(R u121 Z2093 121),Z2797⟩,⟨⟨(R u28 Z558 28),Z3924,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u57 Z1245 57),(R u101 Z2307 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z733 71),Z4015,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1571,Z2424,Z3335⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3665,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z932,Z4118,Z932,Z932⟩,(R u37 Z1906 37),(R u84 Z2680 84)⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,(R Z1124 u94 94),Z2145,Z2824⟩,⟨⟨(R Z598 u92 92),Z3941,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1291 28),Z2342,(R u57 Z3123 57)⟩,⟨⟨Z771,Z4033,Z771,Z771⟩,Z1605,Z2474,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4039,Z785,Z785⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z327 71),Z3675,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z945 84),Z4123,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u37 Z1912 37),(R u84 Z2691 84)⟩,⟨⟨Z479,Z3835,Z479,Z479⟩,Z1129,Z2161,Z2837⟩,⟨⟨Z611,Z3947,Z611,Z611⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2347,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z4058,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1728,Z2537⟩,⟨⟨(R u71 Z364 71),Z3722,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1012 84),Z4139,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u37 (R u7 Z1974 7) 37),Z2754⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,(R u71 Z1171 71),(R Z2220 u123 123),Z2882⟩,⟨⟨Z656,Z3964,Z656,Z656⟩,(R (R Z1389 u92 92) u123 123),Z2373,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z4090,Z864,Z864⟩,(R Z1813 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1058,(R Z4155 u60 60),Z1058,Z1058⟩,Z2057,Z2781⟩,⟨⟨Z535,Z3912,Z535,Z535⟩,(R u84 Z1221 84),(R Z2274 u100 100),(R u57 Z2923 57)⟩,⟨⟨Z705,Z4001,Z705,Z705⟩,(R Z1495 u94 94),Z2401,Z3318⟩⟩,⟨⟨⟨Z287,Z3644,Z287,Z287⟩,⟨(R u84 Z902 84),(R Z4107 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1889 101),(R Z2645 u123 123)⟩,⟨⟨Z453,Z3806,Z453,Z453⟩,(R Z1100 u30 30),(R u121 Z2109 121),Z2802⟩,⟨⟨Z574,Z3929,Z574,Z574⟩,(R u121 Z1265 121),(R u101 Z2320 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4021,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1583 96),Z2437,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z794 96),Z4043,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z332 71),Z3703,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z952 84),(R Z4127 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1933 101),(R u37 Z2710 37)⟩,⟨⟨Z483,Z3841,Z483,Z483⟩,(R u7 Z1141 7),(R Z2168 u122 122),Z2845⟩,⟨⟨Z629,Z3951,Z629,Z629⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2358,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z830 1),(R Z4062 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1737,Z2560⟩,⟨⟨(R u71 Z368 71),Z3752,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4143,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2760⟩,⟨⟨Z509,Z3884,Z509,Z509⟩,Z1177,Z2252,Z2886⟩,⟨⟨(R Z677 u30 30),Z3970,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u28 Z1397 28),Z2377,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z159,Z3579,Z159,Z159⟩,⟨Z881,Z4094,Z881,Z881⟩,Z1822,Z2601⟩,⟨⟨(R u65 Z430 65),Z3780,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1067,(R Z4159 u60 60),Z1067,Z1067⟩,Z2064,Z2788⟩,⟨⟨Z543,(R Z3916 u100 100),Z543,Z543⟩,(R u96 (R u84 Z1226 84) 96),(R u37 Z2281 37),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z716 7),Z4008,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1499,Z2409,Z3323⟩⟩,⟨⟨⟨Z293,Z3653,Z293,Z293⟩,⟨(R u84 Z906 84),(R (R Z4111 u60 60) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1895 101),Z2650⟩,⟨⟨Z457,Z3822,Z457,Z457⟩,Z1106,Z2135,Z2806⟩,⟨⟨Z583,(R Z3933 u60 60),Z583,Z583⟩,(R u121 Z1274 121),Z2330,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z751 71),Z4026,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1588 96),(R Z2457 u44 44),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3456,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u96 Z798 96),(R Z4047 u60 60),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z338 7),Z3710,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z997 84),Z4131,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1938 101),(R u101 Z2729 101)⟩,⟨⟨Z487,Z3868,Z487,Z487⟩,(R u7 Z1149 7),(R (R Z2193 u44 44) u59 59),Z2855⟩,⟨⟨Z637,Z3955,Z637,Z637⟩,(R u28 Z1349 28),Z2365,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R u65 Z845 65),(R Z4080 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1760 u100 100),(R Z2565 u58 58)⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨Z1025,Z4147,Z1025,Z1025⟩,Z2025,Z2767⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,(R (R Z1203 u20 20) u32 32),Z2259,Z2898⟩,⟨⟨Z691,Z3974,Z691,Z691⟩,(R Z1469 u30 30),Z2381,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3591,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z885 u20 20),(R Z4098 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1840 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z441,Z3786,Z441,Z441⟩,⟨(R Z1075 u69 69),Z4163,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2076 57),Z2793⟩,⟨⟨(R u28 Z549 28),Z3921,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z723 7),Z4012,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1566,Z2418,Z3328⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3660,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z4115,Z915,Z915⟩,(R u101 Z1901 101),Z2675⟩,⟨⟨Z467,Z3826,Z467,Z467⟩,Z1118,(R Z2142 u58 58),Z2813⟩,⟨⟨(R Z595 u92 92),Z3937,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1280 121),Z2336,(R u57 Z3116 57)⟩,⟨⟨Z762,Z4030,Z762,Z762⟩,Z1594,Z2462,Z3394⟩⟩⟩,⟨⟨⟨⟨Z61,Z3472,Z61,Z61⟩,⟨(R u96 Z803 96),(R Z4053 u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,Z1723,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z344 7),Z3716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1003 84),Z4135,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1958,(R u101 Z2740 101)⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,(R u71 Z1163 71),Z2203,Z2859⟩,⟨⟨(R Z646 u69 69),Z3959,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1379,Z2369,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z4086,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1773,Z2580⟩,⟨⟨Z410,Z3762,Z410,Z410⟩,⟨(R Z1046 u5 5),Z4151,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2031,Z2771⟩,⟨⟨Z525,Z3903,Z525,Z525⟩,(R u84 Z1215 84),Z2268,Z2908⟩,⟨⟨(R Z701 u94 94),Z3978,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1473,Z2388,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z895,(R Z4103 u100 100),Z895,Z895⟩,(R u37 Z1873 37),Z2630⟩,⟨⟨Z447,Z3792,Z447,Z447⟩,⟨Z1082,Z4167,Z1082,Z1082⟩,(R u121 Z2096 121),Z2798⟩,⟨⟨(R u28 Z560 28),Z3925,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u57 Z1248 57),(R u101 Z2310 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z736 71),Z4016,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1572,Z2427,Z3337⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z935,Z4119,Z935,Z935⟩,(R u37 Z1908 37),(R u84 Z2682 84)⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,Z1125,Z2147,Z2829⟩,⟨⟨Z599,Z3942,Z599,Z599⟩,Z1296,Z2343,(R u57 Z3124 57)⟩,⟨⟨Z773,Z4034,Z773,Z773⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2476,Z3405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443280 ok2443280)
