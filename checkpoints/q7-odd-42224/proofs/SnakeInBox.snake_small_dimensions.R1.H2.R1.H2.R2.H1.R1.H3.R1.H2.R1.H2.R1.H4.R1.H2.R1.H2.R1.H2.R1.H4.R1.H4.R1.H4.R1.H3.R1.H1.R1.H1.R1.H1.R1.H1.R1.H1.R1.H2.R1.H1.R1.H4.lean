import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (lf 55528357404707) (lf 98531217785703672605851654) (lf 131407143526599)) (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (lf 59926672416811) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 1966138) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 123709622509769) (lf 1144050110474928310)) (node (node (lf 3468267126628559306774) (lf 138553498501216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823350956087) (lf 123710025195679) (lf 3162383))) (node (node (node (lf 1089541) (lf 548871) (lf 1089541) (lf 1089541)) (lf 15369347237) (lf 128107132035271) (lf 15638257893)) (node (node (lf 5435957261) (lf 109962706092076) (lf 5435957261) (lf 5435957261)) (lf 8707709976289488486564) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058227) (lf 6107586587) (lf 2072701)) (node (lf 18143888220177) (lf 140200686117039) (lf 53332488618016) (lf 3211559))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 12282355879) (lf 745551) (lf 4501501009324950700074)) (node (node (lf 7674638256168252833928) (lf 13893009460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 1728659) (lf 132507057856721)) (node (node (lf 972865490711134344) (lf 17046683715) (lf 972865490711134344) (lf 972865490711134344)) (lf 855784546461073558) (lf 12839366271999406604316) (lf 69827243663423)) (node (lf 123705863954585) (lf 106115557105825) (lf 6913040483) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 10201194520) (lf 110511187370117) (lf 110511187370117)) (lf 127554490237064) (lf 6241787981) (lf 59930162339885)) (node (node (lf 1286291) (lf 123157516910646) (lf 1286291) (lf 1286291)) (lf 132504104607919) (lf 51682885550102) (lf 2023651)) (node (node (lf 50579682598924) (lf 15436734566) (lf 50579682598924) (lf 50579682598924)) (lf 139101174472877) (lf 9298167940976811278492) (lf 1148553160883421374)) (node (lf 3422855203) (lf 1613893) (lf 486445941139456068) (lf 3244381)))) (node (node (node (node (lf 548899) (lf 10469212167) (lf 548899) (lf 548899)) (lf 55528357404677) (lf 8486430125394151096454) (lf 9076870068535266394278)) (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 59926672416805) (lf 778319) (lf 9298240007368016167084)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 15101272217) (lf 8389615707)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 123709085524113) (lf 140203907735727)) (node (node (lf 17593863946248) (lf 14362001475) (lf 17593863946248) (lf 17593863946248)) (lf 1499191) (lf 16846151899) (lf 8389607516)) (node (lf 53328528777233) (lf 864796144030826654) (lf 123710025179345) (lf 3195179))) (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1695949) (lf 15906726059)) (node (node (lf 5570256915) (lf 126455917625396) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 14832787653) (lf 8892402629997261095088)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974220062870) (lf 16980353243) (lf 69827176415294)) (node (lf 106113677893777) (lf 869299194305052832) (lf 6913024035) (lf 3260747))) (node (node (node (lf 13490135177) (lf 125354526933016) (lf 13490135177) (lf 13490135177)) (lf 58827026571307) (lf 7315628109) (lf 132507057873125)) (node (node (lf 1286297) (lf 138550679928886) (lf 1286297) (lf 1286297)) (lf 106114751766673) (lf 119311441649815) (lf 2056403)) (node (node (lf 103914654638221) (lf 16913129596) (lf 103914654638221) (lf 103914654638221)) (lf 139100905971869) (lf 53332690034719) (lf 3195139)) (node (lf 3615787041520735256611) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (lf 11611185315) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 486415151055323172) (lf 1827023) (lf 9298240007367613317292)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 1794139) (lf 8523833403)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3326231))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 7969930299079227113608) (lf 1080992019110461640)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 8855378520966094717072) (lf 8855513644349823500462)) (node (node (lf 2147688456) (lf 15301640259) (lf 2147688456) (lf 2147688456)) (lf 34088551858214) (lf 1810525) (lf 139105067180221)) (node (lf 53330676293657) (lf 35738356162593) (lf 123709890961569) (lf 3277119))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 15637733541) (lf 1794255) (lf 16846250155)) (node (node (lf 1466515) (lf 12214288438) (lf 1466515) (lf 1466515)) (lf 35737416622125) (lf 1777861) (lf 1007715)) (node (node (lf 86871888846994) (lf 138551887888456) (lf 86871888846994) (lf 86871888846994)) (lf 549473243359494170) (lf 16980386013) (lf 140204578693311)) (node (lf 123705863905425) (lf 565315) (lf 15772475619) (lf 3211601))) (node (node (node (lf 42334217805837) (lf 139648178307096) (lf 42334217805837) (lf 42334217805837)) (lf 96218878664867) (lf 15906513101) (lf 130307900350637)) (node (node (lf 12147990661) (lf 1597498) (lf 12147990661) (lf 12147990661)) (lf 16174817457) (lf 8191327264458147414166) (lf 1728691)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (lf 1135011022027194524) (lf 69825364451415) (lf 3326211)) (node (lf 15235063971) (lf 13490495621) (lf 1892455) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 475143) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 468418346611163144) (lf 7047274569)) (node (node (lf 927837191354318982) (lf 11543199788) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915728511117) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 16107700288) (lf 118209782145171) (lf 118209782145171)) (lf 3557179428) (lf 6241869851) (lf 16980599019)) (node (lf 35736342749213) (lf 96114251522628260181950494) (lf 53332622934096) (lf 3178785))) (node (node (node (lf 1351813) (lf 15033491552) (lf 1351813) (lf 1351813)) (lf 10847144907794593103878) (lf 8560262142083443753096) (lf 7315742763)) (node (node (lf 14026940553) (lf 12080144436) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 5839151123) (lf 132507192107217)) (node (node (lf 88520954929289) (lf 1966147) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 68725987057741) (lf 139104999932092)) (node (lf 88521357631641) (lf 35738289045536) (lf 1013431976714698912) (lf 3195205))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15637815461) (lf 1925339) (lf 59930565189677)) (node (node (lf 10537345171) (lf 109963377180726) (lf 10537345171) (lf 10537345171)) (lf 106114751783085) (lf 52232641470487) (lf 811059)) (node (node (lf 17594132414476) (lf 15033172047) (lf 17594132414476) (lf 17594132414476)) (lf 106115557138605) (lf 16980353229) (lf 1148555360443678942)) (node (lf 8264866511433774596240) (lf 1614019) (lf 1876069) (lf 3293523))) (node (node (node (lf 918828892453707908) (lf 10469457948) (lf 918828892453707908) (lf 918828892453707908)) (lf 128654538801323) (lf 13758931085) (lf 132507057823917)) (node (node (lf 810733705035399300) (lf 14362001466) (lf 810733705035399300) (lf 810733705035399300)) (lf 3691421747) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 6375596059) (lf 139652339056726) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 3227913)) (node (lf 12013887651) (lf 8412634141899923931268) (lf 495453140528414758) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 98531217821735768159698950) (lf 135805726941383)) (node (node (lf 647215) (lf 10469629980) (lf 647215) (lf 647215)) (lf 24741897609229) (lf 1695823) (lf 139104127590573)) (node (node (lf 47830836387863) (lf 16912449594) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 123709622509721) (lf 2056315)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 140202833862871) (lf 3211535))) (node (node (node (lf 2483101701) (lf 1597447) (lf 2483101701) (lf 2483101701)) (lf 12148056197) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 2214731785) (lf 13892943916) (lf 2214731785) (lf 2214731785)) (lf 8707655931444491223180) (lf 132506252353741) (lf 132507192090799)) (node (node (lf 1253401) (lf 1695811) (lf 1253401) (lf 1253401)) (lf 12148170917) (lf 14967087323) (lf 68727732019293)) (node (lf 35736342732825) (lf 140200686117023) (lf 123710025212121) (lf 3227943))) (node (node (node (lf 188423) (lf 1966087) (lf 188423) (lf 188423)) (lf 15503581351) (lf 876623) (lf 16040960235)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 14698602707) (lf 132507057660081)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 1107989974220161190) (lf 12839492372788972978204) (lf 69826438225983)) (node (lf 123708011454623) (lf 869299194305052832) (lf 7181475939) (lf 3162443))) (node (node (node (lf 13490004101) (lf 13892780056) (lf 13490004101) (lf 13490004101)) (lf 127555161342088) (lf 7315529805) (lf 68726792233005)) (node (node (lf 1482899) (lf 125356540198966) (lf 1482899) (lf 1482899)) (lf 12953460909) (lf 122610110881991) (lf 2023635)) (node (node (lf 103914654638235) (lf 1966159) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472861) (lf 1826911) (lf 9408965512754617893054)) (node (lf 2886000675) (lf 55530505183301) (lf 486445941139456036) (lf 3277149)))) (node (node (node (node (lf 9518817198302440767492) (lf 10470088732) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 8486466157489704943750) (lf 8781695141208057757862)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 59926672416781) (lf 909391) (lf 8855504637150434525356)) (node (node (lf 84022336846697872777953286) (lf 109964048269376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405043) (lf 14564270233) (lf 8389615675)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 306264566675865605) (lf 13422878792) (lf 306264566675865605) (lf 306264566675865605)) (lf 125905692565637) (lf 128106595131529) (lf 16175145189)) (node (node (lf 5436088337) (lf 126455380754476) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 2147688470) (lf 14362894422) (lf 2147688470) (lf 2147688470)) (lf 34638307680279) (lf 14698569883) (lf 68727664902236)) (node (lf 53330676293661) (lf 1144019871287591070) (lf 123710025179297) (lf 3178801))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 1679555) (lf 16040943843)) (node (node (lf 369322658980085779) (lf 16107601972) (lf 369322658980085779) (lf 369322658980085779)) (lf 16040452263) (lf 1810643) (lf 1085498367919390896)) (node (node (lf 50031738707987) (lf 125357748158536) (lf 50031738707987) (lf 50031738707987)) (lf 9076653868811560468630) (lf 14832853149) (lf 69826371108926)) (node (lf 123705863938193) (lf 106115624206496) (lf 15504023779) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 126454038577176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438613270563) (lf 3984911095072614285324) (lf 139104396091627)) (node (node (lf 12147957893) (lf 139650191573046) (lf 12147957893) (lf 12147957893)) (lf 132504104607917) (lf 122609976631447) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 17046683727) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 69825498701911) (lf 3227907)) (node (lf 11208532131) (lf 13758963909) (lf 1044961022799544484) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (lf 12148056227) (lf 468418346611163204) (lf 1908841)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 486415151055323148) (lf 1958095) (lf 1957999)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 6376104027) (lf 8255266875)) (node (node (lf 14966841503) (lf 16913399932) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 1843297) (lf 3195163))) (node (node (node (lf 1155205) (lf 14362001415) (lf 1155205) (lf 1155205)) (lf 56628540137507) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 14026940557) (lf 100067638165556) (lf 14026940557) (lf 14026940557)) (lf 7449468971) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 10805780631) (lf 15302418532) (lf 10805780631) (lf 10805780631)) (lf 34088551858198) (lf 68725987057755) (lf 139104127525053)) (node (lf 53330676293649) (lf 4362584112) (lf 1013431976714764496) (lf 3326271))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 11879637129) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 1810629) (lf 1007699)) (node (node (lf 119857371898002) (lf 139651399532616) (lf 119857371898002) (lf 119857371898002)) (lf 549473243359428634) (lf 15101304989) (lf 140204310388927)) (node (lf 123708011454617) (lf 581699) (lf 15504007331) (lf 3195219))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204361715875) (lf 14027432077) (lf 139104127639725)) (node (node (lf 1286277) (lf 13422362682) (lf 1286277) (lf 1286277)) (lf 16174686353) (lf 9076798002144061571222) (lf 1126035161941164210)) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 52232909938719) (lf 3350935)) (node (lf 11476983971) (lf 125907571875973) (lf 61029942616103) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 1105978) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 468418346611146760) (lf 7047258185)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 130304812884133) (lf 53331750363153) (lf 13503516619794991923246)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 434226) (lf 6376087635) (lf 16980599003)) (node (lf 35736342749209) (lf 106115691372719) (lf 436900847076114464) (lf 3178789))) (node (node (node (lf 1613957) (lf 15301640199) (lf 1613957) (lf 1613957)) (lf 11745419427) (lf 647245) (lf 7449960547)) (node (node (lf 11879587985) (lf 13087703092) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 12470404365078690807826) (lf 132507192107185)) (node (node (lf 119307280507017) (lf 1966275) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 53332555702301) (lf 1139548160517701820)) (node (lf 106113677910173) (lf 4362469408) (lf 1013431976446263456) (lf 3227973))) (node (node (node (lf 9740205138888510980100) (lf 10201096216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96768164659336) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 12147957907) (lf 12214460470) (lf 12147957907) (lf 12147957907)) (lf 132503030849709) (lf 51682885648454) (lf 679987)) (node (node (lf 50579682598938) (lf 15301640271) (lf 50579682598938) (lf 50579682598938)) (lf 106115557138589) (lf 14832738461) (lf 1148555360443678910)) (node (lf 8265006124671624773776) (lf 1630403) (lf 59930162520101) (lf 3342675))) (node (node (node (lf 139271) (lf 105563585773596) (lf 139271) (lf 139271)) (lf 128654538793122) (lf 15906611405) (lf 139104396091597)) (node (node (lf 1237015) (lf 15033172026) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 15101272279) (lf 16577781975)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 3293449)) (node (lf 8338730055520019054755) (lf 1630279) (lf 468430992672604198) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 10200743943) (lf 548869) (lf 548869)) (lf 29140078338053) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 9961593105864873607174) (lf 13892812828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403964965) (lf 663631) (lf 130307497500845)) (node (node (lf 47832447000599) (lf 17046683706) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 119311441666201) (lf 8523849851)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 123710025162911) (lf 3244303))) (node (node (node (lf 4630585349) (lf 1105987) (lf 4630585349) (lf 4630585349)) (lf 15369412773) (lf 119310502125705) (lf 16175145191)) (node (node (lf 3288473609) (lf 117659287601196) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 1597519) (lf 18143619768329) (lf 18143619768329)) (lf 12685058213) (lf 16846135515) (lf 68727664902236)) (node (lf 53328528777241) (lf 140200551833775) (lf 123710025212113) (lf 3309863))) (node (node (node (lf 319495) (lf 1966215) (lf 319495) (lf 319495)) (lf 15503646887) (lf 876635) (lf 15906726115)) (node (node (lf 3422740499) (lf 123157382692916) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 14430134419) (lf 1085498367919587536)) (node (node (lf 32437673631771) (lf 13422420040) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161174) (lf 15101305051) (lf 69827176546398)) (node (lf 88521223381137) (lf 106115624304816) (lf 6778806307) (lf 3195211))) (node (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (lf 127555161325704) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 10537345157) (lf 126456051843126) (lf 10537345157) (lf 10537345157)) (lf 11879686289) (lf 135804653084887) (lf 2023603)) (node (node (lf 12684861595) (lf 1966287) (lf 12684861595) (lf 12684861595)) (lf 103915996946589) (lf 53332690034775) (lf 3162371)) (node (lf 3422871587) (lf 55530236715013) (lf 468429893160960036) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 11543085063) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 1646665) (lf 9076843046387410583718)) (node (node (lf 1695889) (lf 126454307012636) (lf 1695889) (lf 1695889)) (lf 59926403915789) (lf 1712335) (lf 9298240007368015970476)) (node (node (lf 84023517546408279781031942) (lf 12885549120) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170915) (lf 123709622395033) (lf 8523833451)) (node (node (lf 12819095707) (lf 16108011622) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 1122437) (lf 1695751) (lf 1122437) (lf 1122437)) (lf 125906229436549) (lf 128107132035209) (lf 15638241481)) (node (node (lf 5436219409) (lf 16107536428) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 1677901832) (lf 15033172035) (lf 1677901832) (lf 1677901832)) (lf 30239992635415) (lf 16846119067) (lf 8389492828)) (node (lf 35736342700049) (lf 1144019320927797406) (lf 123710025113761) (lf 3244337))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 11879637157) (lf 1794253) (lf 16846282987)) (node (node (lf 1237139) (lf 138550545711156) (lf 1237139) (lf 1237139)) (lf 16040583343) (lf 1728709) (lf 1085498367650955440)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279255615845777434) (lf 139103053766813) (lf 140204578824415)) (node (lf 123708011454621) (lf 106115489988768) (lf 15772459235) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 16107372568) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 14027432133) (lf 132507057873069)) (node (node (lf 1253509) (lf 12885426234) (lf 1253509) (lf 1253509)) (lf 132503030833297) (lf 122609976533143) (lf 1859795)) (node (node (lf 2214846491) (lf 17047347326) (lf 2214846491) (lf 2214846491)) (lf 864795044384964764) (lf 53332690001951) (lf 3252619)) (node (lf 11476967587) (lf 125907840344261) (lf 1062975421309026468) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 15369281699) (lf 360328107062231048) (lf 7047274597)) (node (node (lf 1695903) (lf 98967589650476) (lf 1695903) (lf 1695903)) (lf 486415151055273996) (lf 1712209) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 125357211287616) (lf 118209782161559) (lf 118209782161559)) (lf 819754100241744018) (lf 6241869907) (lf 8255135803)) (node (node (lf 1318945) (lf 17047617662) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3244315))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 10805715081) (lf 12080070708) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 10268893321) (lf 15435874371) (lf 10268893321) (lf 10268893321)) (lf 30239925518358) (lf 53332555816989) (lf 139105000063196)) (node (lf 87046200935750735069642768) (lf 4362584096) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 15637815463) (lf 1794243) (lf 1941613)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 1369121227842879504) (lf 120960776290500) (lf 1007667)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 549471593488007194) (lf 139103322218701) (lf 140204310257855)) (node (lf 123708011454609) (lf 680003) (lf 15772442787) (lf 3227987))) (node (node (node (lf 774704907479523460) (lf 98966515908636) (lf 774704907479523460) (lf 774704907479523460)) (lf 95669055742114) (lf 14832738501) (lf 139104396091621)) (node (node (lf 1482909) (lf 647226) (lf 1482909) (lf 1482909)) (lf 132504104607889) (lf 9076770979996205891734) (lf 17114783975)) (node (node (lf 2080595991) (lf 16107880534) (lf 2080595991) (lf 2080595991)) (lf 35738356244535) (lf 69825364418591) (lf 3178761)) (node (lf 12013854883) (lf 15369609413) (lf 61029808136231) (lf 3244399)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 12148121765) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 2214731789) (lf 11543273516) (lf 2214731789) (lf 2214731789)) (lf 130304812884109) (lf 12396644407632502292496) (lf 13503584176538449985582)) (node (node (lf 6715326495144419672198) (lf 139650862661696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557179428) (lf 8255168603) (lf 17114816747)) (node (lf 53328528793625) (lf 106115691372703) (lf 53332622934048) (lf 3227941))) (node (node (node (lf 13221798021) (lf 15301927012) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 745549) (lf 8255299691)) (node (node (lf 14027071633) (lf 109963242962996) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 1761491) (lf 132507192074417)) (node (node (lf 10805780617) (lf 16912449603) (lf 10805780617) (lf 10805780617)) (lf 135802505322663) (lf 68725987057693) (lf 139104060407996)) (node (lf 123705863954589) (lf 106115691421873) (lf 1013430876934635680) (lf 3211591))) (node (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (lf 127555161342116) (lf 1679437) (lf 68726792429645)) (node (node (lf 1253523) (lf 13893025846) (lf 1253523) (lf 1253523)) (lf 12953460911) (lf 51682885648406) (lf 67076786634802)) (node (node (lf 414348759850500108) (lf 15302516836) (lf 414348759850500108) (lf 414348759850500108)) (lf 139101174472885) (lf 16980353181) (lf 1148555360443547838)) (node (lf 1335331) (lf 1728707) (lf 59930430971941) (lf 3178845))) (node (node (node (lf 253969) (lf 10469531676) (lf 253969) (lf 253969)) (lf 1417261) (lf 14832738445) (lf 139104396091565)) (node (node (lf 30238247673875) (lf 15301640250) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 14564384969) (lf 16577781943)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 123710025195735) (lf 3178765)) (node (lf 1351717) (lf 56630687899719) (lf 495453140528185382) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (lf 55528894341157) (lf 7896134315035445444742) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (lf 26941055082509) (lf 647239) (lf 139104127393965)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 15101272265) (lf 8389615723)) (node (node (lf 12819112095) (lf 16107995236) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 15369281669) (lf 128107132035269) (lf 15638257865)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 17593863946248) (lf 1695939) (lf 17593863946248) (lf 17593863946248)) (lf 103366241173668) (lf 14967070931) (lf 8389607532)) (node (lf 35736342732817) (lf 140200551833759) (lf 123710025212065) (lf 3326247))) (node (node (node (lf 581639) (lf 16912449543) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 5570224147) (lf 125356405981236) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 14698569875) (lf 1085498367919587504)) (node (node (lf 32437539397651) (lf 13893173320) (lf 32437539397651) (lf 32437539397651)) (lf 1107986125593821334) (lf 139103322218715) (lf 69827176546366)) (node (lf 106113677893785) (lf 106115624304800) (lf 7181492323) (lf 3244363))) (node (node (node (lf 13490069641) (lf 123155503644696) (lf 13490069641) (lf 13490069641)) (lf 1400875) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 12147990681) (lf 16107618358) (lf 12147990681) (lf 12147990681)) (lf 16174686381) (lf 122610110881943) (lf 2056419)) (node (node (lf 12684894365) (lf 16912449615) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 69825498701915) (lf 3187075)) (node (lf 3422904355) (lf 11953832472922519257092) (lf 1062977070778040516) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 44535120453701) (lf 9076870068535266164902)) (node (node (lf 1302663) (lf 16107405340) (lf 1302663) (lf 1302663)) (lf 216197523944275980) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 100615582834835) (lf 13893107776) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 1008925627905540248) (lf 8523833435)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 11074084997) (lf 1105999) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 16175145161)) (node (node (lf 2951695242168969035784) (lf 138550008840236) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 17593863946248) (lf 15033983072) (lf 17593863946248) (lf 17593863946248)) (lf 34638307581975) (lf 9224371956933029675162) (lf 139105067180253)) (node (lf 53328528744465) (lf 1581121) (lf 123709890961617) (lf 3326257))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 11208532105) (lf 1925325) (lf 16040943787)) (node (node (lf 1269907) (lf 139650057355316) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 1810649) (lf 1085497268139327664)) (node (node (lf 10404369013426501148690) (lf 16107765832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 549473243359494186) (lf 15101305037) (lf 140204578824383)) (node (lf 106113677861009) (lf 1597507) (lf 15369789603) (lf 3178833))) (node (node (node (lf 24740957888517) (lf 138548666662936) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318601250) (lf 14832771277) (lf 139104127639781)) (node (node (lf 1482905) (lf 548922) (lf 1482905) (lf 1482905)) (lf 12953460881) (lf 9076798002144061571270) (lf 1859763)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (lf 1135012671898615964) (lf 69825498701855) (lf 3285391)) (node (lf 12013838499) (lf 15369576645) (lf 1062977070777794724) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 468414498119122952) (lf 57731273498697)) (node (node (lf 1695919) (lf 100067101294636) (lf 1695919) (lf 1695919)) (lf 103915728511147) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 8255152219) (lf 17114833147)) (node (node (lf 18144022470681) (lf 139654889193596) (lf 18144022470681) (lf 18144022470681)) (lf 96114251527134608856825886) (lf 53332555735073) (lf 3326235))) (node (node (node (lf 13221601413) (lf 15033171975) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 8560262142083443769480) (lf 7315742819)) (node (node (lf 11879456905) (lf 105565196386356) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 6107619411) (lf 132507192107241)) (node (node (lf 14563877015) (lf 15436636262) (lf 14563877015) (lf 14563877015)) (lf 34088551759894) (lf 68725718605853) (lf 139105000063164)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 1013431976714764448) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 10201022488) (lf 40133852274697) (lf 40133852274697)) (lf 11879620745) (lf 1925315) (lf 68726792478821)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 1761367) (lf 811091)) (node (node (lf 51129505521691) (lf 14362992726) (lf 51129505521691) (lf 51129505521691)) (lf 4501284809600976371738) (lf 139103322218653) (lf 140203773386943)) (node (lf 7084274890716363292816) (lf 811075) (lf 8634112179769926238370) (lf 3277139))) (node (node (node (lf 918820095555379332) (lf 100066027552796) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053937981860438178) (lf 15906480325) (lf 132507057823949)) (node (node (lf 1482885) (lf 1695802) (lf 1482885) (lf 1482885)) (lf 1466419) (lf 9076798002144061472918) (lf 17114783959)) (node (node (lf 4228112411) (lf 138552827412566) (lf 4228112411) (lf 4228112411)) (lf 35738356244527) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 15235080355) (lf 15369543813) (lf 495453140528414790) (lf 3260783)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 3288473613) (lf 13087637548) (lf 3288473613) (lf 3288473613)) (lf 6936768500368374268044) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 7895918115861830975622) (lf 13422362691) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 434212) (lf 6376087579) (lf 17114816731)) (node (lf 53330676293663) (lf 140200686117047) (lf 53332622835744) (lf 3326245))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 15503515811) (lf 876621) (lf 7449960491)) (node (node (lf 14027202705) (lf 12080242740) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 1794259) (lf 132507191877809)) (node (node (lf 14563942553) (lf 16913031292) (lf 14563942553) (lf 14563942553)) (lf 135801968320663) (lf 68725718491165) (lf 2089087)) (node (lf 106113677910169) (lf 106115691421857) (lf 1859683) (lf 3227975))) (node (node (node (lf 10268778629) (lf 109961363914776) (lf 10268778629) (lf 10268778629)) (lf 1044931881714614408) (lf 5436448837) (lf 68726792429613)) (node (node (lf 12147990675) (lf 117659958689846) (lf 12147990675) (lf 12147990675)) (lf 16174686383) (lf 47834259308566) (lf 2056439)) (node (node (lf 50579481247756) (lf 15435874383) (lf 50579481247756) (lf 50579481247756)) (lf 106115557073053) (lf 139103053652125) (lf 1148555359906676926)) (node (lf 2617548835) (lf 1859779) (lf 59930162274341) (lf 3195229))) (node (node (node (lf 647185) (lf 13087506460) (lf 647185) (lf 647185)) (lf 26941055131685) (lf 15906480269) (lf 132507057627309)) (node (node (lf 47830433718291) (lf 15435874362) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 14564384921) (lf 16577650871)) (node (node (lf 6375858207) (lf 16107962464) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 140202833862875) (lf 3195149)) (node (lf 29140078338083) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98a5a1c0fb09bd1de63ff877896831bd43528606967f1bd42e986f2967b1b7c59dc67b0e692ce627a84f70986163a59bc2e3078904f605a802d027a01aa59ac27d06d92cce32786ca96631c2c597c53d0e511f363e68446965b19543964b2986022ca2595c2f906692ca61ba8b00964f1b8c26a4b258a9214ba590c49b0831291e1a383450592291a58fc373069510ae1da8375120900c6018842b00d52c0e36f83428edb040407e876c960304141994a9787fa17ea174c23d14310b6617482d9013128de0d285a0935b2c0446747838f0602120a9c7171606233c4a1884d135a1c5c42689431606233c07b80e3003e054c482835d123a2c7c59083b4938f17042fb41538e2e054c4388b03134b03bc46741538e2e054c48e81a311262c0c07a88ce82d70f8420b41538e2e1c6438d894312da2a5c4e38153130624140b58a3706ba276c467416b8e2e250c4b68a970e32271c0ca8b2309f61c6c3988471078e16e40c9859082a706544b68943034a06c4449891d134a0d8c1e3847f02d60634067815296471ba42de846d09a92c8637586df06e60dd41a188ea963f08c411e88eb06020dd41984b1d84620cc258dc2bb04f12c660d583ba93630d9c4d84b178dd62c561128326962718742f447c78f8e111a588c1a307692c3e2e085e0961b045427a4b0b86ea0ed22cdc5630b3526964d283630e792c261b98342960f08842f44b05840e272a581c7171603276c4824aff82320d1a57ec62b0bd12bee17886ce95f304e412d4af7847a0d0a3e4c7e30edf111c3b787c895eb0b0c0f9827a95e70fcc2f54af186160d1a4fec1c113f92bbe08a834695db010c022833495d71c1414a4a958bc61b443934475952a1cdc23a8a9695d30f2c2c38ac695cf073c17783ca873302141cc87b18f0e1fe43d84ae5831202ec04c4ae387ea135250ac35d14292b861ae873895bf172c1f7861f0bd52b7611383f70bd529ce0e181d514e52b6e34f85d10c0d2b662be84c309dd2b5e089809895ab12fc26a4ad385be0262568c669159f17342f3406180c20fc421a4acd8d4a09143044acb8dce1d6a538c71714e12b2631786ce958f0bd417080988f8712ac04c47678ece1f0c2234ac58b82178a561c8030ed12b062058627080d2afe3828726957b06340a84a958e7a1ce4335867b15292aee31a863b0bc12ae620b80a708252ade2e085f8956b1c441a74ab38daa1d22558c6a905be1b32557c38b06652ab634a874495571b543944aa987de179a553c5cf0bd12a963e2844695471be41a24aa1922a2a7e33a8918953b160c37b875c95370e2c48e47738f22111c3b987cc852b15ac3a4426f851e0a5431c826e9533127c2de4a978e322a5638d845a952715741b1873895230e841d18098951f098c0f58264951b090404c4a8b85be098a544c2e704420992543c21504c12a162e585e695071a0c2f44a818b9617aa53fc6750bd129f605283ba94f716cc2de818903ad29e6173826494ef11dc23a873494eb09141304a738d520262538c6a50eb529be38b873494db101437d84f494d71c14534c65f0e4d299e385872894cb1b842f44a6394aa2452530c3ef0bd5297e317891894bb08f4188834694b708ec12d4a59847a096a52bc39f0df21d6a52ac5c10c2a1792529c01f07b20f6c21a4a5186160c9a527c241148b29141cd8a4d8dca0d22525c23d06220d02524c2bf148f061c04c4a4587360d02521c2dd0482098a520c2dd013128fe132826303d608ba51ec213064d28ee1868326947319f439b4a378e6e1cf438c89c6944f173c5134a358dee13ca3c9c8030f2528ce31788ca946328c417182e7123128c644d82f1115928be171821d04b51ea640187a8945b08744544a2b844a17ba514c6ed09a9289e06e801e91e323c440d801e935b1bac4d64a258a1a074c0a04a2385e21b1a510c2f10d99287e1c58748943b021422387831437200c3e24a1986860d1c0c7811e942f157439c4a158e2e1cda509c3810765284625e84f4935b0c9c07189ac941f172c3108608941b062c069811c9417068c1dd4a098ac61d12503c4bd09e528162ae873a940719e417682a701661b3a500c4bd09dd27fe32a872693fb074404c49bb873e26ea4fdc2f1037e0f2a4fcc051025d27de042805b0f0220043ba49f58caa27ce298872c93e314c439247c18f821e2e04287730f1527be29e859c93db07f418c49eb840e0c624f4c1f30495279e173825c93cb070c0ea809893c70bc412e49e1869e1c9c14083b293770e8c178809900ca26ea4efc679045217a24eec65f0bc5276e17d831a93b30a9c15281ed04f5275e0d883b493ab12b42dc49d386ea273a4e8c35d0789273e0d583b4939b18ac179826501721b3a0a2c16102b601bc0a381450edb002c042876910061e0a3b5c00b0eda1daa4e5c2fb0631272617c831a938f15242ac845a938b0be418e49c38112022c1d449c18016111c3b587ff0f8d26fe2a88734937b0d7439b49bb84c609940f5824a93730b3c1d9477180161dcc3b849b78e161c9a4dac2e70d8d26ce04282d50f0220043d549b1843a0c9a4d7c1cb037a02624d6c2130446007a4d5c625048a098a22bc457003d26a636c8330934f041426f49a58a9a157c22d49a3821215b41bf89a189ba1b6c199499f8a7616824cec5350aca16724cdc3ef09a926664c386151319) (ReplayFast.packedGroup 6 0x27a2602c043008204b2601c383070a1e12600c71106f60a525f0c8c117c12ffe066811e97fb06c40d1888897f7237400e8013003622ea5fcc71105292fde1168af297eb126c24b8be897e71e143df840097e317042fd4aa580262a925f7c18d032614ba5f6c36117d719f439e4be98ace15bc50e41e984d617240f44be7914622b433d8bdb80262f6a5f2c01b10012f8e460873d0e7219ac33d871b17c3007400d801310fd2f7600e801b0026227a492c7390e361cf43438673121e2f7400e8924958323dc5604217861a085c1934bdf861a235a560cac117bb1ce439e87190e361a1c0094bdb803600743fc4b25803a006c42e4ac18e721cf438c871b0d0e2a9600e801b11e127a600e801b100526ee13687c492871f9c2bb47c1890e1f04201493f895a16f249dc2e505ae2d5a49bc4f109e61bec20449338b9a1bca497c2fd05fe1daa495c5670ad61f343b787cb0ee2171436e492785f20cca3cdc2f90661182e30586e10c1d00de01b8076841f1d943b5879b0f8e197410749258036227a490c3a11375007e422801e921320e449048d79092242242ec80710b922ee40b88d6913f207c45d487f9026227a411c83510fd202e42088229007202c4014801907a20023ffc84d0ffd1fe640787f88fef20ac3fb48318e362c923f4c48f1581116e418845a8f6b20bc3f4403f807e1ed21edc04f07b50f3e41283ce904f01344f4440b891e102a203c48f080d102624784088fe320c43f84403890e100a200c48708010ffe24383fe88070f4c201440187a610021ffc3d307fd116e413845a803b007422d40138026116a00dc01b08b5007e49d801e924324bc00f4909927e007a42ec85d003d235e46b801e9177242400f489f9176007a43fc92b003d208e49b801e900721fc00f48019266007a3ffc943003d1fe644f801e8fef248400f47f1924e007a3f4c925003d1ed6411801e88ab115400f43db87b6007a1e7c3cf003d0f761ee801e8897112c00f43d987b2007a1efc3df003d1ece3da87b28f5f1ed43d747a78f6a1e9a3cfc7b50f3d1e5e3da87968f231ed43c844bb8fd212ea223c7e9088d02163f480848ef71fa43bd47df8ff21fda3eac7ff0fa91e8e3ff87a28f3b1ffc3ce478f8ffe1e3a3dfc7ff0f7d1e2640187888fb7200c552476990061da23ecc8030fbd1ee640187b88eff200c3bf478190021e023ebc8010fe112ee3ec84ba8fab1f5425d47d38fb612ea3e5c7d709751e263e984ba888f1f2c22340858f1202123c0c78101091e163c2808496eb2d945ba476d80861db23e2c48b0f8911d61ec8474944f0f7c51349f7808227da591c54f16452d363178b4c964b12fc59240618a1601825ecc61515892b061ed8ac0955f0c045574a898c562a2211bc045046d042e021810a8473011411c44bb87aa12ea34ec48b0d391a6e245869a8af712242bd4577891215da2bcc4890af10fa61e883e887cf0f441f3405b8082016a02cc04100b1100e02384028803011c20043ff808e0ffa24ec48509390436021810c96a3124c5a84031809200c2572c49115c901ae024806a8963123425844af891a12ba259c48d0965047e025811e8243012c090411d809604724f4c2c313d11ac624986b084970134125458f8922163a1fcc3d907f11ace24986b28baf0f7c2eb4591892216422c6c4910b19102e1ed840a880f0f6c20346b589261ad2204c3db081109de1638276827b012409e4a0d809628325ebc4a901312f5647f861911e52b0e2c185b68f630e7c1e5478d8df6101430347878f0e0212005c00b15861e321cac7b107292f4e2e585e89437111c50d87e497a3041447c47698ed2002a5e7c05d04b52f364db88fa9797276c4804a49817629225e4c5cf03f52f1e3738608978b1b642f14bc382320d125e0c9db11d92efe2c18bbd894e14042d94bbb8d7e1d7a5dcc2ed05b602623e2c4470d361f1440187f2976f017c0a04bb596ba22c25d9c76108fa00cc03c4bb18dfe046c1a245258a4a148c3ae4baf88f611f41524bad8dd60d0a5d5c6a90d952ea6010876a96af23dc5ab4ba78d421d6a5d2c7050e552e8e237847b0d952e8633c85ee973f0bd425686ca83eb07d43794b9d8c561b3a5cdc62b111d2e662ba857114391e66042878110021e625cbc1fd13892e5633c82210bdd2e4e045808907592e46355875a89ef124424685ba89e313c437184f6971f0e5c3d8c7b101091e1e3fc878696830cbc26f4acb8d4a2b2c5a04b8d91f624142b588f896ff19fc3654b7596ea2dfa10fc21f04c92e2e31186a50d992e260288436970f299c4764a8184422a025c2c53116b92e0e5338904951b0d141a1811315192e06120834296ff1b34367847b0c86116a5bec3730d261d1a5bdc0fb09b92de63498a08944b012c0248a2496ef0e741cd809896eb0f641ed842e94830bbc5204b738df21d7c3ae84930dd619341a182450d612dc61d283a701312dbe1fe84de96db24ec22d476180ca03023afc7610dbe1d7a5b5c62b16d319a45b3c5cd0bd12d96249848d0d992d8e396865f11f92d8632f898696bf18a42f34b5d8e0a1ca25adc5cb16812d6617883ca96af206c04c4b5595560c6a5a9c0fb0ac613ca5a8c5cb0b9a1ad25a7c6ff0de509de3278276969b0bcc5a5c06704c52d2625b856509b52d1e38287488ecb20043b2800a8f771ffc3dd4b4580d2)) (q (ReplayFast.packedGroup 6 0x1f618f82071132082c10181fd013e10346a5881911de23d430a8c3911f624ec40d885703460c6c1dd82ff125e353c3b487950eee01f402d8d0302f6049a49dcd510765206e034850711ee206c4e488d1199a096c16b893b13fa3262666c23d199930e618f820b03fa027c40c88ef11ea06ac1da83bb1872215c03481ab07760b3c480862f04c930e615781ab187204c40528d029933044c0a04b1f855e16842ce80ad02fe1e1204fc31f11e6186c6a5881b04062c7c2f88409013e2c6447d881911ea0eec1d981990346069c42b85091392234464c88f907fa17dc2fd82b9046e354e3d18784813f186c6a5881911de353c105831b05fe24bc3ca87ad1a7e01f603e81a7013e05640b08519029d35461da8199034e340c6a7c2b1055a17e258fc20b03fa23fc6a882cf103223bc18d82f705f224bc46882450dfa353c42b81a302560ed407d8b1e9a9f0be446886fd048a0bdc40c88f51a9e0dcc1a3825b076a044c0328199034e2d5c15487849aa30ecc1b98d4f0635305e1f08c170bc1353e17b82f911a2353612286fd0685352e36c831a9a9301a41324a718dea29c26a3c069086d35161058d009a870c6436c85e49a83080c3b54d3f840e0b5269ec7390e6a19f41b64d3b8c3a2a1269cc55f0cf61cea13dc2a7053e19b413d478d8d3e17443c64d378d3e17443044b078b9619e458347c3971634cc3e143e9804a0fa25adc61d16b5341668287269a6b160c3ac4d338d4a1bd43ac81930eb534c605380a30b3d34be63b84da97570f2c539ca7313ca16b45d54d2d8c5e1b32695c067086529ce1e58a730ebd349e1be837f0f161e043d58d270a6614e43e682d51a531c1c32d87269a4f1e043d587290e5a1c1c3848a1d0cc60b52692c1b107752f465e8812e9a47022c0354d218d2a287268fc3fd09c134763f285789a3714cc29c87da9a33064408e4d17866a17ec07d83fb09e9345608283fd09be1b6c19a4d138db6137a688c5cb0b9e092a687c5331a1b1c243944d0b8e521c9c23485330f8d34261d983bb195e0df40d98a1c9a0f15b42b28a1c9a0b1b442f04d038f0a3406497831a99ff2f1418c4cfd8cae1f1a574c39f0eba16ac5744c418d26310267dc1fd063d33e61c18cf7870a287267ac02d00720982679c1a513dd33c61fe84188f1f1e3c0854cef86b22942676c4f509de0644675c0cd02392ce627884f516721bc40c98bb08efb1e043be807299cb1c346724ce987ca24ba673c4bd09a933963878a1c99c70144167825a99c3136c66fc6d70bed33762e886f299b71c3c3a24cd9820a2c0436d84dc85831b3c36282c10d69335e1fe85f6998b1c6c2a4873895832b0444c4cc38ad6166265ac8f7198619ac33d8cb5198a2a9266ac2ef0799334e103831e99a31c643454ccf83121642666c0ed01ba23c2665c3f7007217ba664c0e301ee23c2663ccc3158219cc65a4cc58e361ce2661c7370e7a1c6465a4cc186ba2c5265fc4bd0de532f618682e8996b23dc2a48cb49977069409544758cea1cdc23a86e70bcd32e62e5860c996f03ec2b18936996b15645524cb38c5629fa658c8d10e1623a2657c37f195b067c1da4cab85920b2c3ad4ad385e62b4a654c30b0685329e0958b530b3932960c2811c99471354650c03b07f12f5e2db85bd0b0e2f5a64fc5450afe16da64ec6d50e8d2b5e5bb8343068a092456b4c9b896e12e44e04c998dfe04545084c97892a1b2264ac31106260f62649c7c70ae61e12648c303060a1da23dcc3e70f721dda5bfc105066d0bb617684a516fd323e2c18a00991b0d6c43c4c8b87021d22644c56b0e891e5e1758359079918e62e789de829b0d44061834f06a218e40a687970f99321e43a835f1129321643b80f11175320e44080f10fed18ee31d86dc87130e241c387849903131c18786f298ff1a4c3a24c7d860a1b7263dc6a30d9505b61bc816d07691f7e2bb869b0fbe1f9a0b6c16d06a131e615887c498a70c040808c5298ef1b5c2fd4c758d421c743ac4c738f8e17143b54c71901221f450e4c6f8c461bf42e982470c1131b61c5874686af0e2c1ab4c6b8cca31a622387ee8f931f242a04aa3873e2a8a633c35b06b221ca632c17506a1318e18788ba98c3256c498883b1439317e02b813098270f3460983c698bb0c041994c5b835a1e1262cc5cf0bd9315e0cd83b498ab0c041a84c5387120cca628c969003a004c00d88d6989f158c3a44b258e361c6443180131649313633a873498971c6438d8be5988a2f92624cbdd0cf62462623c67d0d0e2db2622c6750d022db64b28b6c97cb261c4ae867b003a004c5f24c43919619d44634c298cfa30a2620c2310bf130fe4568675115130f638c871b17c12496492889a98770e4c1c887829873067461bc17b02552c9643187190e362c9261ac2fb06a130ce06f80f110b930c660d830111a930be0218041025d30b61ae836910f530ae1b3836910e530a63418986984f0f741ef86f2984b1214244859e9847066c1bc83b498431f942bb400b8016043260fc17102e61d220dbc799036d307624584890e89306e1ea83d70db92d7e388856f16bd30663498608982f195439a4c1586f61d22609c39d158d304607d812a96bf0e3c3a443ed87da2d7a607c1430ac614ba606c0510261302e1bd8b1098130da439c4c07879a0f1c1ce82d897bb243c5ee49e98026) (ReplayFast.packedGroup 6 0x228c4b2869108a6112434789691c2a243c31586551c3f387c5b24e258c5608944f14e218fb60b4416987829c3f0b3c248849307662afc1b98d618ebe25b2348c9650d22258432a845108a62f946b08e1f1c36237270fce210d22258432a8e251c3e38726bbc7171aed387e1858a3d064e0d1c01c8e1e9c4b1b945ec81fd040e0c9c4604e219ac21a444b08655012e02543988e191182185470d88dd0616388c4b683ab1c420d0c1a089470dfe18bc71281fd15893896130806917fd388e37c8d769c4318542e0882d0906025c04a873f07560d0c1a086ff01f6255c1fe8cdf09be2fc434a8bd90bc212dc25c81df1a0d386e47b890f012e0254248849306520c041ba83a90ebe25b4388834f076609fc5ec4d618d2225842e08655091a124c51082f10c2635841ae8e1a9ac3170470286eb0dbe1c5c6b08e1b9c3623026b0ca3d13a20c9c6b08223068e387e06687f09c0b170470f88c113a23814372830b1aee358270fc5c11c35381670283269c3b38644604e1b840e178a70cc20717b1385e1b983b29c2b18ac1788b649c270c1407e83349c23036c07587f09c1f03c43f846918c4a1a426fdc3011bf5383647b8e0b8e1627fa704c21504221a2a703c6fd048e0d0a5a9cb530e9138160fe85e288431084304840a9bff19c46ff4e0385f22c02700c6870ce600726ffc685003937f639b847b0e7137ee1c583309bf315242ac8bfa9bef23444ed88b29beb1bac6be4df391a2276c64288b29be31b3423886c6850b0bec1aa8319050a1c9a6f7c56306e62d1a6f6c6690d421b2a6f5c66b0e7937a6350875e98c70c346314de78e920ae43a24de5810a1fea6f1c3cd078e0bd45484ba78e3a2e9a642c1551909378633485ec9bbf19ac5fd4ddd8702376e1bd88d09bb3197429c872c9b631c146ad8abf0e5219742998a1c8f3319dc3348c50836b1e640da4c19846230626d3c67f0cda31426cbc1531b1f152439a492b983624aa574c6f915d132f600b8cbc8d23123c249860a8d131a242278690925712244954d759aee35d258fcc25163d341e1e88da697eb12245fa4c938912341a5ebc48919252e662448b9889ef13dc5eb4be989122fa208bc015022d2c1e30e8b068ecb0f443b24cbd803232f264dc3d5193531c64418c70948f366c52349e98c4227a2174c01705d136263168d8895971bd456541e9860e07a269dc62d1b1d34d637c8d96990f1bdc69a4b0d8dfe2c32589c5cb16250fb633b83ec8f83011c3e04be7987e2f9a526c6ff1499319e37f8db08f1b188c3c64c478cea34ea622cc67190d30ce0738c32987f19cc6234c298cde31125edcc29187d2a964518bda88f323dc5524425809e109201bc479006d1fa602787e88817013c2054409809e10226ebc3b307760ddc0d987849b970d6c6e54dd58ce61cda6e9c105197510ae0d5842a9ba3022403281210281373e2a2854f003937361f2820b0bc9372e06f8a3d01e21ffa6e4c5c10c2e178a66fccdf09bd371e12286fd19712f3e1778bce9b8b0c44189887e959f0fbc3168ace9b8703cc070887e9973188465c4dc18e3219bc39b402f9486090416e8dc1005e097250ccd9b1431101e02784069b83022c0358a429b7f2ddc5d880989b7b02dc03582609b770d8c2af873c9b731bc42774b3786c22cda02ec2ef00ba09926dbc5d3047e18225f8c61717e10ba600c82e89b6b09b43204db38e0a1d1a6d8c4c5023213e26d7c49b036616826d6c49b0b3d36ae30b8a978b822a5a6d4cd5b1a15369e1f183e5138136962b582950da6136a6d1c347031e0d0a6d0c7050e89367e2e082330bf53676189811e9b37012c02683469b3314f43964d9784820e941a14d9584ba00bc1314d938c961bca174c31105d12bde1888af698ef31dc26f4d6f848a0d1a069c0d31add36461c186990e8d363e0318d8d844e09926c5c655157d36261128a609b0f084c11187fe947b0c3451e4c8581be361c1868c849b0f21dc06f83270426321253fc22514fd36161888313113d360e3d787cc9b03135407183d89aff12542cc4d7d87421aa43ad4d7b98761e0c6bcc56f0e91045e1898b77022e02626bbc49309221d626bac09915220f2c0c4875c9ae7190c35a4117822e0d126b8c06704c935be0c5811e9adb01540984d6b8622091c1a34d6986220f6a05bc25d016e098257fc705165d29361898afe93d3172c113821507b61832212c425080d221644289e8868329341a04d6787fa15ac2fb86d10e89359625e84fb0aa2328a307c6fb0c4e10143074d63858a0b240fd4d61812a025c1d64d5d843628ea263c01d1ab9033e26380cf0a5d357e00d801301f1357600d801308b60c546134d5b8e0e195c3934d598cbe355e1038cfe9aab0be44f54d518a6a159c2ce4d0d83e6096a639c5c318e50d2617782dd16ee0264089834899fb045437f84ff1421333629e8b54813f1bd404f407d903223bc47a807d120630e618f820b18720c6a663c5371a1930e636a8aab125e1c9c29b853f19f92b5e103865f13fb0c6436a872680fb01f4476831f040e22641b08cc692771bf456b481b8d42295a3cac4d507c2350a3b2c7650f6e0f9a04fc6af07421d6a03ec09f063e07f403e88ff0c4e1e5442b806914ea2724468479586360c7c03e88ff03460ed41dd82cf06e6027c31381fd05ee0be446882450dfa0d2c12f80fb13f1))) (q (q (ReplayFast.packedGroup 6 0x231441c8b0909fe101c741897e9b5b36b446788b51d423a6660088c29b5b36b458484071d32213474e4ea380fa23f2750c245022a29346b5887f1c9618944654e9f980222d274ece8313293a6e1b58de29d3336b47488e979d263a5636a831a9d2715ac12286fd052a1d141b9869306861bbc3f44e9193b623e2584c2450dfa01a43138a7504c607f4167831907660bdc5844dad848a1bf408a834705ee0c6a0d4c1a91b593a3e17f831a9d1b0e14656410b8216031418d4bf3890e2fca745c887180221e2744c9771802240a743c9db11e135ae37e8d6a9d0b067c2ce4e83848a1bf4312860d0dde0d1c6d1813b1ca931966f387c50e890536632814c9ca3174c7284e8181c603dc6134d618e2e358273fc7791cfb105c55c80589cf733f4724c0ed07b538de3778e491c6d39e62ac8e589cef22bc1af88909ceb045427f8cfd176e35a272cc013003a3962739c0b90d9139c61f086c91cdf12542094e6d9cc609245224cb9848a392c65c8d69068d39ae122834897231c745c84e6985ea1b3a115c3f7045617b2733c2450681399603281409cc7073c0df80989cc3125420d49b58c4a26d272fc71f0b121d6272ec2430131396e1b983b4950708845414e59803621720fcc1f90ca5395e009801b003a200272acac713551abe35787e89ca71b1405fc0bf0d8d3946123860c9c9f366c52389ae950f08f454341db8116076a499c9331c3d39361b986930ac61d7a725c24519e939263108adc9c8f017c5db8a491c8b00e412d4c798c6a31e25e3c6a50c4a2f1a3f4c6110fd21822717c5451c5d321e31286a50c152f1e5e38c869c871aac2e886109c8319bc2f64d598c3635626cac6ef048a18346ca8d689c7f18842e58add1c6e1bca71ec5591c4538ee4c3861b129d38e623284129c6f09146b48cb88a971fc42a54e3584820262719ce1f0bd538c626286f29ad30c4c6b44e2f8a9e13ec5d5801300360f6c5004e2d8a9e141c54c4b2389f62c8a715c013003600744114e238036004c00e89089c3f0fdc1fa8e1d88b6386e00d801d07b1385e00d801d0026202a70ac5cf0de51a161fa86850bdd384638b8583097a13ec2a88a3512461ce42db80cd02ce03e2707c0cd01f1383600e87f6989324643358c489c0b19ec25086c49c03012c02784f492af255c27b4dff809601341a04de382a6285a6e7c2af1a0536fe11883730681035e06b852e9aef15645ee4d618aa2243a6afc1b1025d34661ec84d49a1b1bb426485ec98db1fac2bd4c139a3213ba4d3c9a70af529062d085130af5194632881fa914712f4451408d811a2902603c08d1c012f6e0468dfe977302346f14bab811a373a1a4c08d06912dde0468d5e898f02342634117811a045a5b8c08d1b7d2d960468baa95d302345744a73811a29ca3e1c08d0f852ce60468b3895a702346034475811a11d249dc08d12752b1e0468ad2952302346094013811a004a00dc08d00350b6604682d8803b023400e4a8d811a2dda524c08d1491291e0468b7093cb023454849af811a2a324b6c08d177125a60468a4692cb0234563495d811a2792490c08d12410266046809892af02344d748dd8c422372491c03b09a9243e26a8a77194123762e589e915ba36f2460c0b9017e098a294c5290de5228e27e899a905b2f6c45786791325156e2ce84610b3d152e448855b0a9631423f8c55d0a921564442449386f60ed2248c30b198112363888c6c89070f84219445387fa136a228c53f0e59112607d84e081e308946594095821e0d1a046c08d012a259424684930d890236487808d01e225a20f9c6e103f503c624680950926259436582cf08a2114c22480f103e625b4708847881e3123404a849312ca1b2c16788dd01e20eca151c0ad143907ce37c8d76811b0234460845108a6112404bc9db08f10236487808d012e2372078c49109260dcc1c08d60812f248c416848316ca25b4382838114261d243a38abf16ba0ed431a82b108d2144c60f80a91439023648789650e420ebc04a808d089218ac317895d012e25b44ab8a6b1146087407880ef01ee038c03580770fe2096c0f982a281e3087404680e701be03c41b2806b0fe234341504097861602544b2809708a6123424986f90d96388c12c82e704aa1b9c13c8347064e07ec0668e0f06dd2d9604a8965091a124424986cb0ebe0b3c70b4a9783661e2a4abc62b05ce255c4ae490f812a25942468493121e258617886ca92af29ac451494789fe280247bc35d0e79218e07d84f88d230dec4e7448f83fa2f6204ac965012a114461f8e0d1b4d0946393870b08f109361698a1c812b1a44451865512ca114c24684490926025448782f11c2a1b344ae868f0c26189412889611c3a0d7419386eb1c0902564b286910caa1144229809512ba2f943cc862b1c3d02561d788a30caa114c22485d90d1e0254126848f1181025604b80950922124c4b681530ebe388c1d4448f840e2f644b08625048a2d9446e82cf1425093612683af04621954247845108a6124422486130c4a18bc1288961128e386c47b88dd061608f4193873106d2388c442896d10c61fc46338a9712ad218e0758c0b10c509365b282cf049a35dc4b688f71c230dec1d9424d849a0b3c228845308921b94193836911ee221470888dd1c530dd41d94e11847a282c70888629c4f0be41c083308d23) (ReplayFast.packedGroup 6 0x374076831f0ffe07f452c42a38dfe2b920dcc99101de233c0d58953081233f44bc83fd076a0dcc06e80ed06361ffc36d8b43149506a61038d42826f34a43948d1b0f05042e16783ba81b303bc06c40e58626007a06cceb1026e06a4072881f0892246c06c8aff10f5036648b881f026e036420589110ad606e4761810f02260a8c48540d98dfe0362072c1a9026e042c76480e501d23b3c19f85c8821706a409b877301d21e3c2b5879500d2042a3cac78f0ad617243ca80fb1d511e560a080ed01ba065418d8b0d05ee0dcc2ce8dff068a292c29886e31a311e3e55689768ee704dc37f81151672297406e8e488b9321d40edcaff119906a609b81a9103e076c224c0e51b59076e40f8137122e076c20589110ad63b0c48580ed089201a440f814101ba227c525818705451126087811305470a8c48c41c581ba03b444f41b98ad63b0c4858069028207140dc8e3506e61dca0edc917026e1bfc59c80d908121bfc08a813700d205040ed823116720fec4d28da512290fce12286fd0c4227a453a433f826e3b240728e96835304dc0d48ec901ca3a6412286fd1d2215ac7498c010da6137407d8e6714ba0d1c723831311e1039612286fd022a2ce45268e6714ba391c1ed40d981b20392151c0690b9106a60d480e907e61bfc20586df026e0a8c2b5833f119221d467b85c10c2a06ac034859f0b3a12542988c1708610cfe2b5840b1d062bc419f895f111a06ac2cf8e8d07760ed405683830f020c7c3d58d3e867f15ac57886150892121c1fe899d110201a419f804b021e044c44785c98c5e2b1c0308ea4867f0374076880314960dcc75542a3835203a41f986ff0dc604dc4618973110e06ac1da83bb06e60b3c15180690b920cfc73d82628b9303b476842a3910e06ac30a83b506e60eec2e089291d163a3c3a185f904620d0408781350b8217e411882cf1066096c2e481fd163e14c43ca41a981d20fcc37f840b026e06a40348a8707de18b421a41a98dfe06a467b88c283531bfc19481231c9620fc4af8973129a22342b581a903560a8c7478e8d0f1e0ed2725c6ff1d063b4c2b58af11d822204725861908913b4e37f8e909da3292c06e88229d8306ac612899c9cf718bc4ba4bd593b623fa1f9c13717aa01a40748ae508160fcc46188750ad606ac2cf8495146610da1f9c3f301d22b9473d4ebd8c5e3af273dce7b111a3ade4ed807c9cf718547418e910ad611245788e7a9d4b2a3c5294e7b890e267475a4da58b8218542fd41db83b60d025eac3f3026e102459c8bd5119222f4461861507fa15ac2244bd59d2215ac6008ea511e62f5476043f39d9204dc0748da515ca102c1f98a87930a256c41d8931111626744b843f380d218b45438437086a0fcc5298c95021e050405e896895cb045452e80dd1cf52696034811502823b240ed8069022a05041a283410de2269412084f315ca34ea6d2c13708122ce46d28ece99ef15ac67b88c89b4b369418983111d6e03b41bd88f09b4b15ac15180fb068a0dcc6d289cf1c953b3e74888c29d9b231c765c9db11f9039608a8b3914ba03941ed4ec9811e0244763c3ab1bfd3b162b58ec38c323b061fe84489a43173432944498892348275fc4b509b53af625584369673045459c4d778a9235da75dc26703f53ae60bd84dc9d6f273c75ac8751ad3276c43c4b8d87de18a42174aad95fe221a233c4670ec926760d5856b07763a341da859f0ab626745564b0d968e0ed40d5889093db12542d049a58de235a45864137971a04dc4d2413b8fe61a7209bcb8d123a260c09b84ff12f204ec07480ed01ba224c3ff81ab1cb6292a09dc9910a16254c1fe861901f6044c09d84df0db61b5c2fd823113da213475a825a85cb084412d82d705ca026275acac71329076e0c381db07553ace120825a971b03bc5c68eb19b7e2312757c3b5076602a416881b49d5b27b412d4e898ed21e8411b4dbf93b623ea697c2130446227a5d4c2130446208a5c6c0ef171a2ea42b584ff12212ea65c68137122e2ea407d81151222142c68f890a9a43136c36986d70e9236fc2fd4ba9971a04dc48b84ff0a16244448588ed0c320ff45fc8373068208c4697477397f223b2085c329024634847528e991d063a247468abf16ba1c146d0810b08d214cc60e86950ee517264948833063e07f412d8231047a17e441185c917510a8e15188c912e63aa626e86db06350a8e7418e8b15e2137427086d3096e121c72587490e8a36440d583850d2a0eec2cf855b05453a2e4a48887035606a474683b507063aa2690cea51a421d241bd88f31a3e23e2690c6d30e22137447c4b8d8a162e32556c383015a33945568a1c971b34842b584ff1186276c5c64d21826e3a9409b80e909fe3a0c74589cf1d1a06ac6a8837b070630942cf855b11e623e440c8bd5093634846b34eab95660c6a754c55b184a20cc4438ce50f1635443a286950f9933de40888b9117e22f443a88c307fa18640d58d670d2a1a646d28b490352156c67b4e999d3222d2753c3fd082d38d66ff8e3506813a9647f8ea18e22305274ec2310bf51e3e3c78c029d070f4c1ea89290ad6136a725c88d16130ff44404af18086011c27048398cf62f8209bc6fd1072091409b8af0907320e4489891d161236b648888ed0e223a4a584c245022a29346b5889f1c96189448c48399b5a)) (q (ReplayFast.packedGroup 6 0x2f0a7b4c58910613d9e27d8ac292af18bc25385070aa6255a76dc62f04420fbc5d040b7816e3b6c12e4f6581f6158c2704f0f9c3e3c3a643c245190d3d8e05e81d69ec311bc5ba4f5f842a09727aec7c70e12342a7adc75713a93d6638b8c4c9d2b3a543934dc98cbe35061038dc8991f13ec6474d03938a081468149579562255a61fc20b1a812f9e61f8be70cd622b27abc5270b213d561d283a713b62d5a7a9c4ab15913b2633d8ec89ea30be417d88d09e37130c2c48f1a88e311c42584e239c4619ac4bf4c2998522f9433589869e9f015c02a8f249e9b15543438a6e9e9729dc3408a849e9319ec4424f47939223a27a2c2090bc53d0e1ba88b49e77116c79d4f4187fa254279fc8e91e7b0dd44814f3b8036307a75cc17f1d7130de0b88c3680e72554039429183623092039c92910662872013c2930522009c0394f398cc61cb24a0c92d12822a744944f318cba1cb26c1cf31026120864d982d51042360a79bcc1d0e0a259a79acc730bc909ae183826b15693cce33a87369e6302944d94f2f83fa2952796c9cb10ad3cae102831e94eb29d43b54f298cc21782778cef10e793c9e00a800d10b9308660e87db18423192792c331066608d4119876c9e470c947684f2187de18b411285eb0dc21b9c2e78e8099b315ac66c4e1d924613541f58e1c9e3f1bb42e98d809deb1ba438c871b1de93c7638c87729e3713e4506852e98f32afc5ae84690a2631e278cc5331e293c5e55f8b5d1a5211a43e44f158cc6196c3e64f1397fe292a788c7810f9e1272787c6770bcd3c3607b80e312113c2e31a85c70bed1e262bb87890fc9344e0828d129e13011c02084189e0f0384079890894b31c4452c8aae9e0b038c07b88d69a27344c5804d8192463602781c0f710053c0626a892301c20f6277fc0f71dfb038c4054efb81ee038c00f4c9d8a2612dc26d41b9820a32740dc833694f301a43178a789a3718b468d8a609df318bc5638a8e9def00f41ec4ef59c3e13526efc67b1bbd3bce436867d10a13bc633d8b249ddf03dc071885c9ddb186430a894a9d57088c7554eeb808e01142fd4ee98dfa09141a54d6f8dfa35ba64ecc9d1601307e009801d184d05be0b78c1f0daa0cca0bac17902ea2acc19941b5876a0ecc05481b4850b1c2c1424cb98dfa32e2727c6f91c9d3b9e38b8a9280570f94015449989161262742cd9b1d091e56242879498e70f5c6394e3f8dfa38fa65cc62119710b9600b82e49cd71bf47354d958dca36525e3c6f7178d108621084068e770dac39d4bf3808e2fca75ec0671d793b9638b87389c6f1b9471b4a818c422a02703c3111c0d32161ad8c84975f1bfc5d747738aa21dca72fc6f71cbd2e4637a8b909c871bd47214e518dfa3942416c5d910593b8e1ae8a3c9b4f19f46d347998cea1e62631c30b18c53b8673388529dbf012c08d80989dbb32441994edb85ae02625e9c62117a52bbe37f8aee9db30c045804ed78c8a175a706c01b0026383276ac7190e3622120dac1730369316e0cd8c5a9da7078c11c406f87a20f5c2f0402b80de082402a802a9da318bc5638d71048209726b8c62f158e35c404c4ecf847a097267accf51b793b262aa87349d8319545ec4eab8426235a4a6c1a712993aa61e983d70bed120e24185e09d4b1d0c66f4e999d8618641fe87430bf93a5e481836711313a4e10e821304461fe2126c2d1049930666fd8c190e8d2a9e10d8aa69d1719e43674baf898a04642794ba386f6240a4ecc9ed0d950b1e5d7847d17460b1c4ec4e859b462b1c12d4e7b892621e220ac415083618642014e67861626c2725cc0d04bd39260d88e47876a0dec45a4e418cf61cf271ec37b10ad3886109822310b930ce1b48a3d186536e615a85f88abf157c2a68bdc849b34a41264d399a6204ba684c23100a2097a671c06d02b12e0e69c87390e6e15343358e588e77157c343873a877304c467183b8961b02940118d02950f276c42b484b925e0c62215c70f0ace1d221b2ccaf1c42342206ccb0d13062474215899701b223ac54388cf170614f429c8533112625ac4a0884b1b720d9448288b11c7a38a25c1cb0d08562e0c4cb4e3d85a237fe6578d29049a3422215cb0d150e233c06c88eb123a260c6dc83690856224a6dcca3d01b603ac3ff4d1b81da289a586cb0d1a3636b607788c49b4b084411f825e9a372c3406c89c911c134662e68e40961b03bc5868d19116d2aee30d8aba9a33036467bc9c911a51f4e3b887d2961b03bc06c8a8711660e040748b0c94ff189453f4ca19942339a543c9c9150d32de3c28d45063d32ce0d58ddd07692a1e06c8a8698d3186c6ab4c1787020ed253fc5cb14fd300634a8640938f18544e34beb8ade3a125a9c1b307722d0e05685a0967332cc48c4b0d939e21d2572c48b09121d2a556c9db11312a5e1108a64950f276c4684a75925e07fc18c492796a6249a52cccb70e91126634d87c50ffa12643c549a58a92387a3cac4630f2926760ca83b692a70dac5f5494d85a60ee23d5c2b706611e5663486668f1f1b946dc47738a9238f22e4c19f152d11260218045066d0cfe5fa841283731a4c118860a81b3036407788cf123a260c0748893035606e437e824507760b3c1da83731cce2bdc1a1810f0ffe0bdc02f8eac8373036448e80ef119e03a44498983035606e403483bb059e) (ReplayFast.packedGroup 6 0x13163128d951a990446262811109e919ce4b283ca89ef073c1e6449f93ca3d6c5cf44318c562a0a214c71d1b261d6a213c133019a3292210cf51063108be1f883eb1c3504861178153193e13dc0908994871b0fbc67d85ec8243154428389bf0e72109c1c680e906da154428389bf03a638b422d86430a0e074c2a88ac30b6e161c06e8a57024216f42548a25028227942148f770eb50e362a8850708423b9c1c684310ce6116a218cee71c22154439c850714ee2a6424f8f7709aa0f040ea84c101f200340168d750862027c2054673937e190c52b88cb17ce17fe7a889eb1d95108628389bf084e154439c8421112a17fc18d82f9112d109e2a88f4d0ce6116a210c27d1c22154439c89bf0caa141c2ff836d02ce03cc07085bd0b6e38b42c3845b0cde10845c889991196261c1038a7a8843190c32486450caa1d541d480911956115c2108e431332109c26a86f103f607f453dc8cb19fe261a213ca7b084e10a40f7826094f70fac266845b0c8a1bca2ffc36d0df2141c0b385bd1c5a12a422d86430eb6291c7aa881289ef327c117855102a603bc07a80f701c63a6c4df873915c20d9c19283211e46007c2838551178e26fc32a8f9503f617fc22d866f0c863e5c1f084cd167e1bcc37c8a7b095213dc2d681d7030e1d7a53dc2310b7a29ec05a80bb04ca184c5bf8917161e24525bfc86d11ce24044ba837516fd3e5e2838f7719561d6c3ac8193047a0ea22ffca771532127c53d80b5087210c42ff840a9f2b1bb42ea8e1c9e471544283864904f2116c045849f14f513de00b85510a0e13dc716823b08b63b262ea864903f53a6e1178994993f154428384bf1336248c22c844d045e054c4df87390d160d9c74d89950afe327c41880cf01f207040a8422f8aa2141c0a989bf1d9219ac117845b88b60074009801b07b20f7426a422f8a0e054c2a884a7137e19f42d98c4d0afe262c458822f11d63c8c6aa88ce9e47141c2a884a70b6615fc0a9884d0e7216f40b3818901de0d741928a7b011635c2117c50702a6154425385b30afe21342de81890e723c8c2838551097e054c4df867d094e16cc2bf8c4d109a248c39c85bd02ce141c2a884a70b7a16cc0c4862f158e28fc7688069045e006407c4a59871629627c9c70b0db93e462b18d1e89c7138c20344758c5211d22afc87b0cd6157a726c1051a26337c72684e09f1f3de41934f8d8e0e195c3924f8b89561b327c4c37b18f13e1e13c81fa98f31c145a3874718f20eca7c2c6fb097a1bcc1868d809eaf06247ab4a87950e214a785c7270e5211a47858c6a9d770c04198834f04623aea0bcc38f06a205e43a44e798a9239e27bfc85306ba3dfa7c1cd291f031cb429c87c69eff214c51e8eee96ef03d4427438d8aa2141c4df899b0cde1a0425f8b7685670e341a782b30e8d3de67bc8cfb116d3a9675284e0980f1cf439c871b180d3df627d8ce69ef7113422c868e9ef3038c6974f778dc6154426a4bf389ba136c0848bf29eeb34a46854e8b847a0b92679c62b1d152eb637c8bad0eb52b3637c86251599269e0d8853d16ba34941578c2f1662331c396872919e6168461284630da61c1c0bf80ad143a1e1c1cc83d30fce269a7b9cb6714a13dc64348df710ad3dbe32f8a948d5f090c3574f6d845a086c1ee4f679ab634a44544b638e521c2c5b188989e83197c3964e5d830a047a6fbc65f136d379652a88fc99bb1c7466e42ab8e3e14ba140c70b0e4e0d3c0b683b305560a044d94c57844a18ac1324a9d87fa18642fd4a3588ca178219bc48b1bca1a7209bc337026e23a44c0883383623cf41da4137866e20cc44b88e11a4a0b4416988db102a23544688cb1026d27861bf8c5690670cdc41988a713ae0dd444c4833906606c44f088fa906730bc1da837511f623bc47a8d26866f20cc474833712af27244664337906623a445783af024628d44bb8105108e259c4ab8195034622442a98f3d0766344c580833713420b44181856318b616dc3d185071e8208e24abcbbf12ed20ce54e89571066225c681c9c9112920ce4198df69a033cac68048338b261cfc72e819b035a20cc0828f6d1ec63d9c40882f915d920ce41989551252230c7b18d029cbb164c39f8e5d020a0eec16982d1076a30bc1bf8f6d1ecf3d9c243848909c13db61e983d509bd397641989551252230c1dd82d305a20ed41bf8d0292af2a744ab88ad11ce2784480495792ae225c4528b291131255e2c98e5d0e163db40d189e1102e235446d88df10ee255c20388d91a521ca4393865f0cc6238c3e48b5b193a0ff447249e18e160c041ba89e09edb1c2c58588d5102a236c1dd82d305a2308c393878b0caa197c78a88e30a2208943158b691c3e17ba72ece5d033606b446885930e7e3d8c47c88ef103223d40828f678f0e1e2c3f38f670e521c9c78a84b70a2613727b3c6d30e1215e426e4f6386fa0b441d94e5d91a223e45dfc10502552a765df8a9d1c5f240458588e6953b06540d18f670aa6223a51ac4fb0b0612f451a86f71c0203d45e38e2f0e3a2a743ac89c3031e0b3404c4bc789f6160c25e8a351ece16cc0c28f62977f13ec2c184bd146a1bdc7008c8f18ea38bc7b38bbf0b66061420484ad1cba2f1a09bcc23026d3a4e33b86ce9a4f06c41dd82d31a4e275a5b3c0e31d2519c63388b669ed71bac3b14bc38626)))) (q (q (q (ReplayFast.packedGroup 6 0x482355c6ab02411a7e34f81208c03180409045d38ba60482122c24502411a9637a81208c631bec09046278be22482312c6250241188631081208c47189c090461f8dfa048230ec61f0241184631181208c1b17c4413460b8be21ac2125c5f10495182630881208c0f182c09046038c1204822ebc60d0241174630381208b9717c44cc44918d4a0482205c603024110262f885d6872f174409040918b960482047c5f10815021e2f886b4809f17c4318404d8be21022025c9ab0241012630e8120802f17c4380401585e22e72006c491102600340778806801b1244006804b106a021c048808f16522d5a006c04b106a20ac2488017001a005440f80ef1e4e04140248849178e25cc0a94049903e211402588350922005c41580ef1e4e04142c9804f00921b54382851d16020cd40bf82b50af20e5c3d987ea8093005c024804d001a00543938a1f009a20f2027c4911056164c00b80ef1e4e012c41a8105108a013c2488825105e005c006801506b20d6c478880f10062abc3858c531a52331c39485790a7e286a422c04b106a124400b80ef1e4e041402684dd0da621341ac8727101e20f632f88451c4a20f2426c49112be013e180804b106a124400b804f01de0f1c79383731601013e415804b106a124400b819503a62efc793404b810e0244047882b0922013c02584bd09f6380427886f70ac621324b9caaf11e120ae248881301de1244048808f010e263c41589729323195474a482b9056005c00a800d113e29a42488091011e021c4df83b492fb1bdc78d482b811e021c41580f503b120ae00b800d002a24242488f27132228ac41a897d09fa20ac534804d009220944178131108a0bc41e1826306e618947a7812094d3005c79384911026003400a8017121206944ea4a2b8922005c793800d002a24246e9880301ea204a50fca2f0ff128160d78d38931b2f6401485e092fb005c4be8f27001a0054484804f009625cc502898d106928162488017001a00546e989d581ea200a4dfc37516ad264600b800d002a0d741ad88f110922cc4401498f86022d5a4c6c4f10ac61244048808f010e284437b884d909a1f7c5ab49858dd21ce24bec0ef12e71244409c9c91025205e33a8a2a8923205c04889730df2023c7638817009a25cc37c884d009225f44098a2f101e124442488451c4a29ac41e4491902e25cc372835d09220c9c41e81fd102e25cc37e81210dbe3b0439b497d92be013417d884500920bc4756497392be25cc4ed881292e7205c0068c631b35257e047808701222d5a49fc7330d9524d616686b4922f1be438b839f0eb923fe051841891cb0d846ea48c986d62812455cc3f0f8d22362a48be690d712ac045862f0d9a35cc7a947b185e21ec437c8ae71cc637d4727484180be363241fc23d1ebd127e6808f74824304845ea88c887730c7c0d8812b02620ed41dd817b014a008c6e7416d88d21682090c8ff107e25f424f8917077223940b6898f0aa20dd418080f501de22344358b0112e613ec090483f893e245c1dc88e511fe0dd44e7895e90171c2429987248fbf1c4450f4673820204ac61b81731341065e08081970255127e4c6883f11fe0d744c783b911ca0c041ac88ab06b62234420849f10d6202c4be81d3126a25cc281867313220e2c3858ab502f20acc1a88b470e8e09b40a487de8ce7160c3394935901625f424f886b126a26442848841107e0d6c1ac849f10d6202c4be81d30ce6161c4b283cb13ca12b45d9893e926b0ee4472883f11fe0d6c446835d131e0d64455838b060224d45a385710e161d1c55a82b304da1f1429f8b5c901720fc1ae898f06b6223459888fe893f20fc47f835d131e1c2c1ad888d165e20fc1ac88ab06ba263c1ad888d11fe0ee44728935093e26441c5870b06022d7429f85371602314c6948c20893f25f44df849f130919ce2dd84ad13ca2eec1e5449f907e19cc19280f701c6202c2e7849f09a637845d5449f9082127c4ea857f0b0e25945b286770cd2385a4eac5b70b661d7c1e086b914e519ce4208a69093e19cc3af86a912ba0f2c35f85b88ce716ac2c38672893f21041df89e5093e275433b86690afe385a534c54f0a8a168c2d78e171bd20ef46f649bf907e23fc1ae898f0e160d6453488aa907f038c51e89be877323fc5cf83b9131e0d74185883f064d2f1e2a88ae0977b0f341e3839d01192e7e3858b9f043a08944558a6913092e7e3858eff077233bc45587270cbe19544c2898d164718ac55349bf81ee202a4d3c65f1a090ee648b80f5111a20fc07b80ef01c6202c435823d034621ac09580fb06820dcc1dc495f81ea223247bc9a7139d20fe10982231df905b64af883f0e160dd41808e29076a0cc41a7816d055a02a46a98ed2824304844c28ef5189a2632090c5d901de21ac7be84bd108204844df890f0812359436f8b2309ea0654608412181de21ac42084bd1b023df40908d651ac211dc4c88c0b11ee245a090c12107d6302c48b835d15c21cf46038cd0937f2ef42be822f0e3219ac4df4b9197b631625bfc7291e321c9a586c1a316220eec1c28383063e2c340984a7d94fa04c259fcc3f063d2b6630c83fd1c992b0e37a8cdc953301a4313826095071c2c17d8a671ab61c9c23487c90bb629ee28a86dc94ef130c2778ad90b120362512c2fb0e221b7202ec22700b9) (ReplayFast.packedGroup 6 0x2a02005ce8f1976276c0d2831b02620c7c4e486d505fa008c57c800b0ad60a546988de707292be661b8d78944b124c48143b991de0ee24bfcb5d0a6614e4746824c92f7289447743b98362309461783b8915722ac635495987163aea496c019002203e2489cae904822be452748fb9826012a13dc0b104f52316171835907891dce3b98eb0914f09f41ac8f728ee7229c3b989131e1a0d6410b48678c62101467648378c5e35223b9c8fb0ee6219c41b82fb1b5920de3b98867063636b204ac31301291dce41b80f5118a25fc4bd81550ee6256449688fb15072a0c4e5497f906e25fc45382210c5619e42f485cf1e0d139e273852e906f2ff441b89590256229c13e83bb076a0abc0bd8d82994b2bdc1b98b10979b0e0463c48a7979a1dcc453865f12f619544bf8dbf118a18ac5538ca49a37084c11f862513c53416277875f009a124266ec3011f251f0e4ae87c299a314fc79c4cb99596257c0348406979b2f343b94b4d848a0bc45a68a27098932de15c869c9717071c1e5422780d22e2c10a822701ba291a655c5cf07bd327e35284910eb5325604886f298330da46f14983983206fe0df895c8223101408849818cea204a4b7c4910eb11dce6df88c501de1dca470c6250c0d222627e86b08ee7327c4898867130236fc4628ca5147a0da447d88890ee6260a078c5cf01e11dce4c08dbf118a329451e8369193e1dcc47086f91979238648988fb12de23823b9c9810e2e36fc462830d003225fc25e86f70de617543b987350cf6388c7b48589192925be4338b2912dd32966df8f0d1189260e6058982993f26046df88c51dc63c3264acabd0eb9323e27e8ce6990f1dcc70e4c6f8dc207dc1a14c638e320e5c34f8652959f19bc5674c4b8c4a0bc4335869f0d8d311e5748140834304c409681a10ed930fe2e9861f06221bca613c3610cfa2fb478e87369843170460f8cb706ee353c1d94c1f86f206641da43c9892218943ad87590d8e394c0c982bf13aa0ea208ec11d031e06141e44c1994920f141cd8ae8982713140328a26980f289c1e547b1873e1ec25edc11306812a661228a9897ab04145574bd384ba090c04c4b2180ae2c8215ec3c7057a061405d8098978f0bbc3b04bbd84fa1a225ddc4bd0c621bca006c00d17791ec600687b0977300347b64adb801a2b6a117c00d045d29660068a589757003477b40b7801a02da5cfc00d1e412e760068f0094ff003453f4b8b801a346a5b8c00d1df12d960068d7096b700346c04b57801a3b424dac00d13692ba60068e6292bf00344af493b801a24ea569c00d1d010d260068348958f00345b847c3801a1f0a548c00d19292a360068ad28dfb003437e4a53801a2b1a524c00d15210b6600682d887b300341ec43df801a0f7a22ac00d08a9291e0068a5288af003422b43dd801a0f72225c00d089524de0068936944f003454649e5801a29224eac00d148d26be00689e492db00344d74965801a25b24aec00d12c924260068a268c4f00343134099801a0262478c53d16590236006808c8fcf0d8c2ae8a9318961cf23c9c70b0e4e299c14285191e29002e021800a8f0f37cc43b451f89fa13ba0a7c00d08aa112c22b80c310ba2e2c484814f01b21ffc38b8e8710fe147c4e984788a3f003445d8c630df2309a0a7c0e91005036600683af0186217439f80d90896115422b8b8a8187053c06188d6829f2d5c3ff8e8710fe048c07a8803034623dc1da812b12120dcc07d895d11e22ba41ba83451175030e00687b508ae2d5c5b28773036214c42ce87ff076a05fc01f83bb055e168405687870fce1e0c3c987f102b604ac061851f0af6053c5ad89d496cb2d943ff4b5796ae0034225845508ae03d44018c0b08f127560068b5711e22ca46318c270e2e1ffc60589d495d32d6c42e495d8ffe257444f82f715d203d418d887e95d30f6c372885d191e208c40180f903462efc631495d801a1bac37287ff003e35f44ae8ae901f20c845dc4ae9801a1bac1ee855301ea3c0457483149717164c284877308b52d9600688f10e2e112c22a845716ae2b8444f80f510062d6c60f8c6306ea2c425adc6f90dee22ec594882296af3a1c43f4b138c5e12ac6954b078c4a187c12285d689eb304c27a493586ba0f3224fc705093d21ae35483a10ebd17c62f889348d5f17c443541218d5e048256fcbd302412b6e7c2812095872b0c0904a9995320482262c4c502412b3656681209597321c0904a859e960482540cc19024129fe78f812094e72b6c09041b983720482538cee9024129b66db812094d317c476b4a2b9ade048250fcd4d0241286e6e38120941f369409049e994fe04821f9c3f3024126fe6b58120936b39ac09049ab941e04824ccce370241263e6ca812092e726d4090495f9caa048249dce6d02412486721812091bb38fc090484d95020482424ce510241211665c81208fd31fa4090483d9c0e048241ac8dd0241183e3078120905f27a4090409f813e0482160c5f1058120ae58381208f871f0c090482795960482412ca8502411e363c68120903f34dc090481396260482407ca710241201e62381208f6734cc090470196b6048237ec93b02411bee63781208deb2e2c09046b595be0482358ca6d0241092612481208487090c09046058c0a048211fc23f0241091e1238120880b101409046a78d4e)) (q (ReplayFast.packedGroup 6 0x18ac46545298436038c22540d997ba006c00e801301b1149e38c871b1c3e1b9c29685e70bd62b7434086751c12089400d85290a4d17f60aa80f88a5b1c6438d8e1f0dce18ac29685ed0d021cc400d801d002614a458b852781f20554293452d8c560894295ccfb119514a606e801e8a4f1c6438d8e1f0dce17645f285ed0bce00e43158215111e2db4070844a8917260c524432d8db20cb42fd44898db20cb454e44878a4e14a2242c52b0a5a1bca221c62b0c71107e17883c487db0894516418583860262041c4a903aa16ea03fc30b0c42089458a8a1f048a0ef412e4073909206144b38073091212142cc853d01ea220a039c84900e6020c4ad818500fe184c30d861512c6251425383ed0d3e1b345298587178d0fb61f684a70a0e01cc22186cd14a60b7c2c0841f045e10e2221c3ed094e141c03986a7083e10e411785230a4e16045b88b5a883f141c0398067083e026421d81891a72153c2de43ed894e141c0398ebd085e10dc1f583ed0d4e1a7c04c85811a710fb636682530c0d020625385070afa10143c6822f085d01fe039807f0b0634da03fc96300e6020c4ad81850912121c4aa807f0a12141c271886111b6251203fc9550106256c03f89450102243203fc96300e6020c4ad84a711ea25ac2c3807f14a61bd2041c96300e60fb4041894487db141c1f7862915a210ec69c854f14520fb221dc5230a4e1352041c62b17fa22fc112840d0916121c07b80ef01c633d43da8231047e18642fe407392c62b94638807301062ff445f843b1a7212fc2a285b70b662d6c09e862b18ae1b0c553443b80e6258c0c2843b178d11061128b68887717343348bfd117e1a8438e875f0ca618ac3638aa713be0afc13a408380e6258c5728c71094e0fbc31485b315a2151469c407380e6256c040c61500ff170457c4073830a258c5728c7100e6184425385b30b76151469c8b750d3e27943af8bc680e725144ad8ae512c631c422184410876020c040807f18c201cc3188ca112c62b9463881850a8a34e463a8bc698e3128c2a785b298c32b9430d890c984b12b44d7490d97fa22fc0c28489090e121426d8f37082612d4486896a95cb258c0c28489090e13ec284850712aa21844a2840715ca256c46dcc2509c23cdc082896b1596236a612c61b18e12b9657281850e022f1e79b896a921b0f844864ac3844a1ad2554c61d01222aa2486c4d501ee038c2a785450f6a34e41868ac2902f101428f42918b6e02f42d94185852215440c2480f8dee160c63a41858522205c0c2857d12c6243440784bd19ce0f843b989450c3234aa3b9cbc70ee619ac39a41858522258c4868d61102e203c5fe88bf0b6e16cc05e84a7009a13c40c280f501de075a486c29109f6205a148c2911ad62182148cbfd117e0a444868ee301b603ac3da429197fa22fc6128291035621840738882902f203c5fe88bf0886110421d8083010201fc65d86130c3218544a2896318c20fbc40b4cbb997625526a9c5510b66129c33a86b9121e1b8c3ac4cbb901e31c624484871975304e25386ce95cb18642448c1308a5203e5fe88bf101e03bc430480f92c6203c5fe88bf15ca0d7409188f512d61a9438b849113d20f243ac87330cf619ac69c84bf0b1215fc287890e95cb23d44b587171bfa1cdc39c85491aa634e2407c80f10932ff445f480f9092188c40748499ac22434352861f12d62b9446d480f909225544078d61121a122424380f701c603bc06c8861061a174c14887731d7e1bca424cd61121a359420284bd01de218407b80e310ce212406145d78ba608fc2eb4435886e10d42368012901f03bc4b58443088210ec041808100fe218460c8c711ac22434588896306e6203a6b5cd61052224326b2c50b0a0e0a444304d61891235842428bfd117e0d746b287390a6216626b2c489090a1c6438d8d390b3214c46b54d6197fa22fc1ae8d611aca1c6c69c85551ad71cf433d89629acb1ce46fe85471a7135865fe88bf06ba1c6439b8d538cd6258a6a6c5510e71352604c895d0d4e1b32159c50d03a616f20bcc711056505c6388817882df05c40b74d33808a3a22643c44d1e1d2f1e2838c86968b18bc5a241118a0a04425cac1cf178d1dce2838d328b2718ac5ca41d98b2607622b0c5930ac1143e2c9850e895f164c25744b38b2612ca2c7c5930b1d16362c9858c8b7716ec3b945b58b6a1dca2dcc5b90ee516de2db87728b6716cc3b945bd8b7a1dca0e8c1d10ee507560ea8772837b06f43b941c183821dca0e1c1c30ee515f62be87728a8f151c3b945458a8a1dca2d8c5b10ee5074e0e987728b5716ac3b944fb89f61dca281c5030ee5140628087728a1b14343b945a98b521dca2d7c5af0ee512b625687728b5b16b43b944a989521dca253c4a70ee5169e2d387728b4b16943b945858b0a1dca2c3c5870ee516062c087728aff15fc3b945838b061dca251c4a30ee5153e2a787728aab15543b945538aa61dca0e5c1cb0ee5155e2ab87728b47168c3b945098a121dca2a8c5510ee507360e687728a0f141c3b94d39803a006c00987b49a6f23d44b54d338dd21c6438d8c868baf18c420285d6983b088456f48f5983a1c4447a4d2b890e12142094cbb89b6304e36b8af8844f142c1134b4585e22d12572c38115c92ff64ed88f495f3121c24585f69503356c7c043958716) (ReplayFast.packedGroup 6 0x1f164e4800380061f1220fc40f0b31000e502841f00060e2c57f8902940b000c1c580f510f1277e64688ec8f8b000c1c588b489330b7457444498a6219545d2441f80060e041c588ed00060dcc1c0838b0892126442b8901083e18943e2840103fa271445a47c585e227ec5738bd2883f23b420f89008eeb150c2ce44998ad6041427083fb00060cac19a8231089213743698c890d26181c1c8839315e2281404287fb0f4a1b5c11c81df0c261a6c31a85e30c4218944c34449800615ac22481050656137427083350da617d4644432b8db60cac26e444980060e2c1c08373089215ac42b88ed12020bc45c583cb10f2065403e859d11fa14c46b0444980060e2c45a80ef10ad10061ae88ec814303bc07b885d1dc62162001ccd90ad6135c2248e8313420a543a58ab302121b4c387870d0d260cc426d8231056e0fec2fa86070932184c2cc80a10f0202145f989df0eea1e94232841b00b2000c11c40a18ad60a54387844909ae3a0c3a5870d134204245598331056e1b4c26d85f509321664118869307f6181c30984011a62106c23287c4813b0274050859e880315ac14a874b0da61c3426d84010f7e33e26c3c1d30795112e07180f7089533a610b8cbe814704ac051812c92871dbc4a14cbf81c63c0a642c8b3190a21da360c6c10e6930ee4fe86570632350c6748c3a97030c3c7184b518122180a27ac6f1061e13d2455c65d0cae331c74788aa966709ec46749978c5a29824c5c7070e4e18de31b863519ad24763498cd682d70ff4028816a84f7262c13d80ef10e203dc07180c301ea224c0d18b1106e63044525427b923a372c599827b132d2cce5a8891c84f7247444989051662262c185899505e209ec59989790dfe361c56381d5095a0f2c36786cb0c4a17c4325864d197d2b1e37f8a2717022b1a6c3cdf313160c2c0778d87095a1b040178ac69b0f37cc178898b01de361c315844100fe00bc04386cc9b0f262c37f8721061637fc27d80e31b0e03dc3ff8af7047a0efc2de854f1d921a3a599c905132a2cc46f982f109ae37fc192898b061603bc07b80e30ffe0ba411e86e104b607ec035808b095a09e43248b329be70bc44c5862f169a129c60986cd0c8617c404383c501260c945ab4b5186ba37fa4c5cdf31bfe262c1ae8996931737cc6ff8359116226541788e090caa197c4c582251c4a18ac5a84e09936e2412703c4a71c0315146be4dff81c628f407b87fe9be737cc48e4b6583ae022c5b24df391d624140778df301ea224a6f9c375162221c2431c863025537a631784a708712a2e1218a8a9bc70c2c1228da312bd373e33086591b9d37863128245103d375e14682011b0205726eac2b7066d373e10089c082771f6c09d4dc780520c7a6dfc20514e936de2a887349b63195456f43f3908a043c1f94dad94a61b2a66bc61919ad308630a8c208397072c04c4da98a9a30226d2c5e708da1b12041c5010105366e3828729165e14c42568c4f0b712d462f486c705962d426cac57f12dd364e1128d8b15bd1f0e3d9809f0f8506160e185850b75020e2538583010621ac0c285ba9b1b061c0ec46af85e61aba558c62f156135f631782f116e929263e986dc8c73292431c8d7c9b0708241f285e4820f041c26f4d81828e05244e04d7d878a0f1c0e1808c9af71a9c24883aa93cf0874122862513cd35e63548098995b0de46564ac985ce2b226bac58309dd35ce24889729ae30a9c15080b11a17061c6854a3b8bc62f642df8c6a84f70b9c10e83591492231451d8a27073609ea6b7c13d079925964b286ca9ad7070c0ea80989acb15f42d94d618a4e31326a4c62f0d8d34e632f8bd89a6f129c21b4d2b895a16ea693c35d0a4e3cca140c30106ea38a41da80a90501342e1628098982718bc6094d078dee160c3ae4cfb94a61b3237ac61f0de933e63fa869a99cb11a431a88829977151c2aa80d89937129c63ac1d503863522639cb691c65147e25f85451335020625e8631080a147c308808082b7051c0ad4c6b8616187c379496f8d4a25ba40bc631097a205a630c3e718b71eec3e347b98e2e2b8202dc7b900b52b6e53f8ada836f1dac3c240a3814606da540c08b010e1b2a039c073150130ee0398f5c801701cc005497f80e625fa455c07311552a0e0398a82987301cc61c41a180e60682610c07318412dfe0398b7e961b01cc586479380e61e4a24fc073093d300e0398f8297fb01cc785428180e60a025e3c0731a4d2e3e0398f14938301cc4e0482180e620825b8c0731e2d2be60398f1095cb01cc79a4a4d80e63c92516c07319f128a60398c5a836b01cc0da424d80e609324d9c07313650d960398364943b01cc6ff49f780e63aba4efc07319c926ae0398c728b9301cc2e4498380e6375a4b5c0731b61259e0398da892c701cc683495b80e635ea4aac0731a151df6039877c829b01cc0a6494580e6326a486c073171d0e260398388836f01cc0db48f580e6300a46dc073187522fe0398a1c910701cc63547c980e61f22223c073088d1d9e03987668edf01cc3b747db80e61f6a3e6c0730f991e2e039878a8f0701cc3c1408580e602123c0c0730f011f1e03987c68f0b01cc3c2420f80e6083a3b6c0730ed90e66039839890c301cc4fb414580e60512424c4a30b791ed650d8245149a101a37ac245135518e60ea8a268a5b))) (q (q (ReplayFast.packedGroup 6 0xdec57b86f91161290e44a890501ea0dba482ca3d120928ce25385071586023c5c6498581de22524b4c31b1129243e5568894920b038c07b87f8908b2e4c6c648418a921c6c25f890e907b152456a47ff818e04143ea451986a2146439547e9887213f404747b19ad60f2a357c6af144d046608c84fb14211bf62d883ca8daf248c70746518baa1944379418b831614ba2b6c5510b7114b62c085b8895313ec56d4499873a289c0468b4a890b1214297431d8c5e0c7221bc5d312423e1a1b6c88f13a6240219cce29163221e215fc57f0a8e16e215dcc2b11210a8e20386088383129c2da410f87c239ba027c339021e03b406e80e910fe14b40e0811302663a2c15182bb057e013c28486d71765013e254804e857f0a8c29680ed01ba21fc11e87b0857714b40e08113086d0a8e0e0811301da037443f823d04ae135c04c82a30c3e174c41e82cd0fd10a8e0878339118e14b407680dd10fe07040898e8b112a03a41888e4f119e026453588cd0aa208f4284801f054625b41b682bf04b607f424c83e1130a1352151c10f0672231c29680ed01ba21fc0e081131d1622541888e4f119e026453588cd0aa208f428486e1164e0f84797825b057607ea0e0c52d01da037443f831101d2043c2848339118e007c151814112d2393c0e086df119e3a2c44a8a6b06da3534466452d81da037443f831103ba0ce446388b904ae0ca4028806900ca04d445e8e4f137e233c2e0861707fa3b0c2b88bf10bee105c34c869507c608dc295c7a70f99143653588cc86771f6c68e43398672003c2ec810f11961bf42958113038214245db43398bb2232c37e80e506750c76034850d1a6d043e19c810f02260c7429688cb0a57294c072884110fd10de4af88ca863b095c18e8339021e1be421b89d515ee14aa21bc56d04ae0ce408984d7086e32e4465443780ca231c12b8339021e135c0478437117a36ac11887b184c61b5e17988ca886f01942858061086e21fc11e88c08adb28cc12b86130e7e231c19c811301f6204426b88bd119632e45298dab07fa08c466f84e10d26158c2b686d701360194422825b0c6a123a36bc6f913aa3dac72746bd9b8621d2295c0ed10fd0f0e36c86d106a10d361a686d506a50ce607683390677037443f433994ba1be412b831d9d3e233a151c06503a2050212bc2a304ad0b5e130825b0df20bcc74286bd13aa1bac3ad42579d2203bc461425380ca0262127c2b71a65087e388837b186907c616b8eb283d7045407788bc827308f41098260822b276c479405f80be087a072c311047a08545e4883f05760b9c5b48278803f007c12780e504ae04e40f8404f895a013a00fc33b022a039401c801e822b03940f58a8f011a0e745ed401f81ba0454178801e822b045429580dd04a614245218ae901ca07f41318231067202241ce83c3064a21fc36b8e4f05ee0c7219cc0dd022a0a8c411845508ae1fdc2c6833901f61b5c3d8839f0df22a8c3058f6a84a714ac06e81150546290c5748253193203ec0468a8f04c61fdc4118231067114ae08a82a3011e03745218ae90a16018464c8a47011a2a3a19dc33b0c5e03bc29580e4893329546f289cb118d0cee06e833b093224143ff87b1003d241608a80e503fa0854109804f0f62233c4e5890489330cec06e8115009a33f424c80e503fa301c5d488c3139623e2603c73f01ba04540268cfd01ca096460381d30a1232640748c4708aa164400f81d31b0e34ac5134c4783a6039412c8115042208540278d87144e12b45d9cbb30b79301e762811495df09b41a749b5856e1a7249dc3e31e51244e25b84de908b31dc6ea8cde8933039406e88450fee088c24c484581ca084c24cc8bd01ca07f44e588f2867700e40724253949e311a127c0e5049e0194513834081cb126419d82530282039428446fd919618ac46342538dfa12640328253180d039619d849901ca01a4285814081cb039437e433b8dfa090419d46fd89320034422808d077a2f6a072c0e5022a08f437e433b82260cec57380988933126448940e581ca393c1cf8ae691f70ff463b46fd81da1b5e0268cfd01ba208c3fb8ec50ffd0ce61fe8a9d0dae137a072c6fd01ca096c489833907950d2607688d6807700ec54840e58dca0d2412a86ef01ca00ec2f5830b05e2232c17882f7075e28c44f5898681cb0bc418880e48dfb1b9437e8253069104564da88fb0229211612d86fd922607c60328c06822b187c12289b5120204544228a1f0dfa0d1c1b9839f00ca043c4ca825b0e221d1c34987e903e200e41ef4845936a09141898311003e017c7224115848a2bbc08a893b1ce90fce50d83f30dea21144cc8a1f080e01941668ede9aeb30dc1cc4cf98aa21cf261dc7290c3614e43938657187635144aa4cd982fe27ba656c4fb097a1bdc6ba4c8d863e34a410289c097e707440e08098915722ac18f43dd89820f724c1c9cb195a07fc3b58b5113052f4e25480989717059c0eb4b5185a60b443c248ab91563a52156c2ad136517ce11886130d2617cc3188b50956716442dc48038a0e129c2de40eb889a128c2dc81930b21036e06d884f020a2abc43c40db8f8a036c43d83810246202443c8dfb0fbe123415b81b481b735a443a8ab301b63b8c075880295672244382887d16ba2afc234887907160c0455787df0ae20532502c4a70d89) (ReplayFast.packedGroup 6 0x27e4c28897155a22540c280ef10a2228404f84fb0b46138c4528105114a158c4c288971342138419583fd066a08c40968985112e24842f988b0813f261444b8aad112a061407788511142033c04f85bd0a6215442a78545115e2a945ae88b10ade1c744528ad903ef1f0464f409f81de214445084e51136070c6b585a7025a139444d895d130a225c450844f08b21a8c65086cb114a16443238ad9013d033e272889b030a22840fb85bd019e070c6b5866912ba31ea0fbc4e511362ab444a8d27115e14c42a7854516ba2a94458858712ba37b20c2caad112a07dc4568873094e139444d87f9030a38044568985112e2294082880307d706540954185915a21cc25384e511361fe425e856f030a22c44ae889d1006339c2d98d6b07d615f455287730d4622bc6c586ca913b22b43fc887309ca381c44d488d894e0604451862916e921ce5568895120a2254272889b188a0d744578b3111311fe6556889509ca226c4c288970a0e13f445287c511621fe4457835d11191fe62838aad10e62d8c29e87f890e7141c28588511a1e2ab444e85d90ff2069429e8b2f1b321684383846311051f064c287c1112d1fe63fc887297a735ac2db85bd0b0e2f4a5b7ca311a9129ee2a88c9b100525a622c8be6924f1c1455f86570cba0c645ae8d450bb629ec3e3463b8c62249a2b7c583101e31c467f85b28a3f33f464f41818a0e147a0bac63d0c75040608081750ade0602487c3e7004a04c2272c4e5113120364f285ba89cb13944578985112e203414048a9894e16ea272c985112e13944e9887313921fe2272c551115222c41d784e491531c5c4568a6f17ce19ac2bf81b71aa6141c45047f981ea2252339c70b18750d5e30d87c517d20e442b387470f8e0adc34c87bf1c260cc420183030ed6258c02a8416832f3e34392865d0f9904b60968899036e25a4457412d9a0621440cb8985112e2294082812d032e22940db88af019e22a41ab88ad0cba195c4878d030ce621423e0c3731db22262339c055130a225c082880d01ea03dc071812b10e61fe40d181dd113625145b78d1a832f06dc45780cf11520d5c32e8657121e261444b8d0310a2103444e880d097a13ec5d48b5b194211b40ee80f510e6065c339889b16220df40d18cc718be22fa339c5bd032a35ac0958131055215e602a80570ed90d5e0db88af130a225c6818851019e22a430d889d1ece2afc39386d50da21b4c38485e107c20f8c5d487db114a1f940828b0109ba05fc2bc41b79132261444b8d0310a2033c454840d113a20341808c53155a22540db88a5097a0d5c45887111bf62abc24687df14b203f427d84e50ce60f941f1892b01ee038c34a87f91a3622b2339c2b70c362aec5fa841b0826015c33944e59a0621444c28897155a22541c584e5113519ce2fa87c086af26143398896836f261444b810516522abc45887b91135033e4c288971a062144067889906020d5c458838b036e22945d48ced1ac222b2676c8af13b622544b4cb3107d90d5e44c835713b622521abc985112e2264681885106ae19ce3dc889b06ea139658883ed81ea21ca1abc0f5113222bc38580cf1a0621444398b2f1752229438585d9130a225c4ff8ad907d9033e70f80cf06ae13922f9c38b113113964588899115a22bc4c28897101a276c6fd8281112a08c4712889a86af0d5c06788b11132340c4288985112e0c041c581b7114a1c4425f840d06a2050c41884e514b10d5e06788b1097e0f846818851130a225c2f988af0a4e226418083568be712fc06788b11132261444b8d0310a21c14206830107162abc3ef81b701f6158c45284f9009a0244310839486af261444b838b036e2294388889d066637ec3a3874901f617cc15b85630a5e13e40a183fb06ae2ae420b81e300aa1db20dbc9851602225a067c4bf07ee0f8468188510e3e13440db80cf0de60bdc06887f9061a25a2067c4bf130a225c6818851081a02442e7804d0ff233b406788a50ac6041468f41b7930a225c44e880d0d4a1bdc30c88a5020a0ff468a8233046a19cc26f812d157212e402a81b69a07261444b80ef1a0503060e782f5018134762a78cff8a8a2a92413c4910c4a1d7c4138583080d33f656c88a49973261444b84fb0a12229456c8850992b1c1c38487c698ef158c2da46278c4e0bc457389fb1af21b1a1f6c3ed15bd311e293873896d3149c64a42bd857a0f124c2c985075e28c44c28aad112a24141ae88af113203d44398b3106162da400f87b10116024c5278ac717fd2da64c28aad112a03d4439839f144e22c444c8b6906e61c443a4856306ba0efc4578729166214c42dc84ad11592da65568b68986b18943664499848a188c24c49998c3e09144cc8342980f0c4470a4bdb811a1ec25dbc86b1ad616e2566c6e71599206e38e881a9767156439a4ab784622adc1224b9397261a725d4c4fb19cd2e4e15c82b1076517ee2fb85fb056e08da233c3191a8633fc17e82ff1b8e119a127cdab049e335a4c2caad13092da6482889495471ba4521c4bd0dc60c2c07782e915a528662ac8aa483ef03bc428401986161be43798ad3061600640fb8a18930b226c44a89851546290a446c7171dca223439b4b4b8ac615ac2a8850715b7129c2d945d78c46175a551c85101c603dc061890511322a8c5888c2a95ab173c4cb4aa386e6)) (q (ReplayFast.packedGroup 6 0xdd447c42938a061bdc2c184ef0dd2341a147c26f1bb623aa137cd5507022cca0f3c37310aa21940f2886d070212f443886f70b063412064c3730652032412b886503ca1bfc500858303ce21c442988f5040e212a0f3caf71ddd079627d88648193235412b885a818b196433087da80e7186c6c14027804e01cc4e740af8b82186c77587850f461e2c3f588bf0cb22f6410082371b5617e434a857a80e7031416880270356186c2cb83e307a2170403980c91d1a05fc0bb859f081e17dc0578bd90cb21f6c3f98cb6815f0a1c0ac40738c3617041db80af00e503262e0861b1dd6165c1e883e5018a0b4416987850f461e0c01381ab03ca09bc3c587eb07c622fc32c8bd904020a1c11b876b112a0e042bd859f081e17dc0ba80c902b107962e0861b1dd6031416982d10f161fac01381ab0b2e2fc46d585f9081e15a42cf87430af5031658c802680e7103c2fb40278c36009c16885c110e5009e2cb83e307a2170430d8eeb004e17dc2fc840f00e61e8404e85a1076e03142a187e30ede19645ec8201046e02741dd8caf05a61e0a062c65f152a2874100823680e7186c2cb85c1004e17dc208840f0bf201cc1f283e307a23bac0f382930f4a1e8c3d3828f0dba07943b482ff018a0ce43e683b7033e06cc3c243b7876e168219cc5c10cb20ce4320428f8b820a3c25d87db018e19643208cd306732f6413f8d291abe0ce2149c61b0b823bac2cb83d107c601cc01385f7081e079c2fc83e504de1b7414787db0cb219046a08bd904fe34a4692833883cf1f640f387db0e0e1c342a185a10b32067c2e48c6c851f146c28a859884df0794648823683cf147428b859883c7159c66d40278c36165c1e883e3052601cc1f285c11dd6009c2228569033e06cc0d8809d066e1df43d485670e1e1d241d8837b03c6081c19c41e38b8209bc14781e703c61b745f88515083d15a62cb83b5015f186c3ba84450b823bac3bf87a3015e0cdc3a18741070216742cf8515081e1b745f881e50bf502be30d85c10ad202bc2ce859f0a2e145420786dd03ca2fc23bfc7f511ea1a723bacdaf09360ede289859e815f05fc1bf859f081e17ea04ec19f03661e0a013c61b0b2e0f441f182930b823bac1db86590c361704775859707a20f8c14983b70c7e1a5403983e517b2080404e877f0fb2150c6d78027015e067c3ba859c815f36bc77583d10ed21a543c587850fd61e8c2bd859d0b320ec420785fb19223b740638174813b3bac3d087e5101615ec3c1809d05a606cc24d8d31015d202e0cf8caf0bf6103c2cf877582fe0ed21dbc7db0ede0edc3f987e305a61a742a18beb117d0a4e13e85d90cbe29ac4058f67027501ce2cb83e307a2170430d8eeb07fa36ac2fb8b49056e0a4c32f8a1d17b201cc10087a30bf50a4e30d8dab0b820ff42fb82b71692165c1f283e307a23bac14982d3112a077c5ec86590ede1f3464987e30b921dd244ac3fd0bee0adc5a48eeb10a2268c1b287830ed2324425c817490a30ff42fb82b71dd617ec69987a5097202143e0c4df02fa114a149c61b1b5617041fe85f7056e2d242cb83e507c60f4477583b70cb218fc5ec829304021f0469984b902ea031426f47c193460eec0d9877c876f1f6c3b787cd0fe61f8c2e4869d0a860edc6d78a2c8b2f170430d85e50bc2081c144865f0cb219842cb87c1035606c444a87db06720ff45a4433990a20ce442a8a130ff10ce6074833910ed22560d9819f1dd61e0c439c2b90765214612b880f96ee214a3fcc86f10a6306442742b9857236e23e0c5c10c3617842f287b385120eea15ac2b5046d1dee2fd8e7d0ef61e922cbc65f0caa186c2e083d307a224f42f28413040e0a2445c87b30a62165c53783b704f60dec47747b38c3617041e885e5040e22e43d980f510f91ece30d8daf0cb2170477581ab0b4216743d983d307a23aa45f885e5056e0a241db817f0e860cda3d9c6610cb2170430d87b3081e179414681608f6717047758bf10bee0adc5f4869d066e1fcc2b487da8be71be437b88de87931ecc35284910c4a0f242b7c08d0d8d13e627d8a5888f31c441a8826b1b01072e601872714ea1b541028318837b06f40e542a3953e0a8c0fe89c5044a22da05fc0bf095d0a8e29387351aee173459c42478ba6091c30f86fb05450e4e23c836306d20e4a23cc55d09f2285c623873d0e321c6c345847901ea276c5f1451f842a2b5227cc55d0e7a19ec272c0f509c72f2c46540039166000c46143ed8e2225621caca0d09f10e4e5e088b6865724540fbcb0511d906de3888394830b2c1404f4101833a0e4c080414d829a2aba096c30107161c441a88c0f0fbd027e5568895030a228404f88af09ca226c1ae81b708b2152409641b797ce1cdc39e87191431027e44c870b013e2ab444a8b2f07d9033e29e8a36813f22b40c288a1155a2254195809f095a06146818851019e261444b8d0310a222c40db88a5097a13ec52c8898836f261444b88b1020a06da067c4e5113622844c28897101e1c744d7851e813f2ab444a81851142139444d80cf115e027c19581f70b7616cc6b5853110d62ed2195cd1d025907de0c288a1155a2254077885109f6229406788af130a225c082809f065614c45ae88b10e3a32e40fb432b89ca226c4c28897176e22c40dbcaaf1131033e272889b06ba154439c8719036d) (q (ReplayFast.packedGroup 6 0xf242928859004e027c33e87170df21d743ad86930d42271c1fe88650b12190472c42d7843a21bc06483c90a4a2164013809f0cfa1c5c402885b13aa026c464884f18423b8210ec0c9100a216c42b8b31109e03d433988528193032443788571c161be41e4821d10961c7438f8e5909461c0c064886f0e521c9c32f809f09f214c42d9875f0d26271c1fe81e4843b032443783c90c32215c38587270caa20e442989d5095a0e9c39487270a62197c04f89650d261d5c10e8ab70b7202d416b484b8eb6341c34987eb10c920e6064886f1037201442d8ad711562a0c42b40c98e2e36dc29288590e2e0f2437c867d0cd619ec04f8e590afe151c3ac86930d7216e40ca80c90fd70ff44e345258e2e0f2437c839f122e206c52b86930fd639642c4852510ca3d641fe89c710d11fae33d864087932b341e44677809219dc6d243c990ae1fac437870b13fe0f223f5c40d0fd6101c56547eb8922397c41c866b0fd520e638b83c88fd719ec72c42ed85da027a114c229013d1876116861d15e5172642b89db10a62ddc42b837b139e00a22bbc66b0cf6036228ec3830e0a25fc5bf85c9077500a6014886f0e0a201442d83830a3a38f40da874887071c146c8838318f1147628e8e3d07691476014886f0e0a1ca429b8abf08d2195428e809f100a216c0cc81a70f1622fc43687eb0cae18d443487450aee3b6c60e898b10bd147642b802910de29ac434886d0c5626dc4ed865510a62a9c777402980522c9428e867b10d91476014885706f61c0c3a386930e92158c592855110da128c36585b9059e2672014c551005221a4626886c805315441d785d9005221b46db866b0cf6036425f88570e220dec3128839108213ec203812d0e8e147442a48398aa221b46db867d013e334c42988570e220ebc335867b01b212fc0148507094e2d6c2d98c3f0ac6322c42a48358a0e217a014c86d0c2a17042a883af10b636dc32a866b0cfa19ec5ec85e1013e0364014820107c2386425f883d10a603d428381e5109e217c42b8a9d06f604b44a6885090171bfc1474807897a13041ee8407105e2b523f3c53113b11f8e16789ed0d9d19e633c809e8fb3280c04f47d78a8a2f8234bc04f116519062ac8a6e84d31a5c13486408b6b328425181330b69104e3158a96829b053429c8b5c829b0e2c180870b136e343c0a643e988320fa420947cf81a20c523e0c807134a3582159c4a70565086610c809e8f6b0074009801b07b51ea62e983de8443088404f47a58d9a37c43bfc4af1182022c05c877d951e092a228c3b305a634a44fb878b198e2e3c22887cc815702ac47f477787fa1b443698b4115391dd60ca8c768e9b204445b86db850222d22f9c8c70c3622f22cbc30107162ad22bdc4a71aca1dca20ec55119ce1bdc2c18a01083a16ca2b9cba1013d15a63da82451069147634982450c0d146e2c38bda8a070bac04f44f98b0e1d344b244d993aa1d7225dc66b107112de2ac8b3a858709dc13a82c30c05122651e8cbe883f0d8404f4185985a0d840c28874881f12f427c43e593b63a8a13dc27b135905d648a89890fce222a084c057083202ac09740598b8201cc2e0861b0bca0ff430d8ab91b560ff430d85c10bee0adc100802707fa170430d8eeb0bee17842098abb0cc225143e08af88083009c2e0861b05a20f941048201051217842e0861b1dd636ac1fe83d107c62144020841915f2042424e817f02fa3b743e840418c3617041e88dab10a20ff42fb804100b2042420781750912137a207c6db097213643b5833306fe1e12084c3fd08a6138425c876b02121e1202cc04107c60f441fe894500b22f5c229405980821de43b5805901fe137a1f2c41f081e0f941f183d105a20ff42e0861b1dd617dc5ec84190cb212ec02c810317322e4c19b87f30ae60312081c3fd08a6138425b8103117d12ee32c83e307a21ddc3bc80c517ae12dc229441f8b82186c2f2440f804e0f8c24e87cf0fae1f441e882d107fa170430d8eeb0bee2f6457c8659018a1a742b9870f070a1d22149c5c1019201cc6d5861b07760b4c1498201051201bc42842938c360eec16982cf076a0a4c09b80c91b5608c42e0807307fa17dc01383af17b234e452a865507a221440ee840f05263bec09b440f86e61a4c36584a3067223a45d6827b0e863b0a19ccdb70e321c6c06c81528527170406480731b56186c10389c5063229541dd82fd07a20b4c42841378192186c1fe85c10bee1a4c0398dab004e22e414988cb07760b3c169885104022f6469c8655026e154439a86cb094630f2149c3b504de032430d83fd0b8217dc34980731b56009c14981370aa21c5c53786551a822f642f0806f04020f8419c8ad9076a214c1b98509164e1d6a19cc3fd0bee1a4c11888b310a22eb404d89d485273724127c65f03cf26dc45a41378b8224f44668207138a0c6417f82fd049d032601385c10c361034775807307760ed416980c903ce25d409b897906f623e209bc373004e186c1498137067217ca09bc5c10eba1d6c2bf86930d4238ac2fc8231026e19ec6db413784fa25dc6e481371952230a149c71711f237dc4bb41e7804e10340268cad03cd0a3e27d8a0083cf009c206826f051e09ec4678b0503cd0a3e013840d06f6079e02684fb11a21bfc6088a108193013406481e706e60a3c14988df0673) (ReplayFast.packedGroup 6 0x6c00988a78186217223bc0ef1ddd104e58588d8858711dc23d84d4813f104c04f405f80be027a13ec27d05850e4e13e839283e307c404f48a194f2027a163c2c7013d22664b2809e912f33a404f484d9592027a115c22b013d210e4f3809e905735cc04f47d19ae2027a221c443013d1ef6464809e8f23229c04f473b984e027a348c8c5013d1a3e426809e842f085c04f468d941e027a345c8e5013d1a264b9809e8d0f09f47bd44318862027a342ce8b013d1a0e679809e8cff28e404f40b7816e027a338c671013d164e2c9809e8cfb3b6c04f466d92a6027a31dc73b013d146e733809e85cb0b9404f44e58d0a027a258c82b013d12766d3809e88e333bc04f4437966e027a216c9b1013d1056546809e85b30b6404f43ed97da027a13bc27d04ed0f0613e8b1a86e32a2404f436f945e027a1b6c27d147d09c6138809e85330a6404f4297852e027a16dc2db013d01e613e807886d709f4346429d853a027a1b3c27d0d1d0d7e1b5809e85c70b8c04f407584fa01d213ac27d04e909e613e8278854b0a9404f43598d0e027a150c2a1013d0a9e153809e86ab09f41b7432184fa0dc2173c66d013d0b7633f809e853719f404f42738d06027a11dc29b013d0846108809e83730b9c04f415786be027a094c359013d048668983fb037104363318a75192901fe5ae831b1d1e14dc29f82fd191900ee25e84ff0c7500c60188367120213944478b3113262f2c44b88ca80630d9c01888e7003e21b448084e5111e24e4421803b129e146c1b689950e222f2c4658897114e1a2c77d83251326027c0ee823d0e5214dc29f8abf1a522d845c7807f17921e443d38267024205c40bc8ab506aa22fc11b8e99028e055c02b810d0251048601888e700760d9c4a7851b06da2f2c4658efb0d160c9444b8993132a240400f886d047a33d43098abf0caa229c04f8b6118b20f84272888f0e221ca429f89390a6e34a43ed87d10f7a2e3c3d3807f03ba210c36c83090bf61dc41fe805512ea1054563809b093900ee01888e71202141c09086f100761354298855114ce264a090c3670062239c1b6899502423bec271412186ce007c272892d1dc6084c4538ad51326226404f403186ce240434888cb112e1a2c4c983590e16027c1f6898716c21a2407b8efb01de0c841928a6b132a048428389f109ca2f4c04582dd047609cc03a825b04ba10b401885b3090215fc5b6412192021a444658367112e264c3458359013e0fb44c380ef10da29ac4ca832506423bec07180f716c21c2c4a783c10e5614c444d8975080e2b643d4823f0d4a048421b43ed8d22232c112890106ce225c4c9870b0d163bec1908ad50b9e0fb44ca83c108e20dcc75d43c1878235ac09e8a5a88e30f2c04682ef0b0e11c42db85bb0a9e12c2238c4cf09a216e423885ec8d232404180831a8c170b34305451b92020c2c450436d873e34d428d8b7286cf2464272836712021a441b688e68d23139444781ab115621b447b89930d222f2c465830b0df21c5c52186f3115a3bea348c69113290d9e5e588cb06ce1a2e51e8efa86cf24645e588cb09ca223c4808843115621b4345836713260a044738efb16220dcc1bd8af70df22652456cbcb11960c2c72d8c6e91572f2c07788ca8d172464272888f034638bc272836f02462f2c46588ab061615444ca87170df229bc52186f30c8a22b434584771df62ea417448ad9486301c77d48ab923213944478c0b120122965b089b68933126471d48a193b6232a44ecf510635226e27d85830b6d22665b08abe81970c240a384b90195225e7718efa84e7175411d827303f5089e3168226853f0a7c04f40618c62044420280690c46175c0308a46912b095c469487392361c5c6248db682771c2c66387270e5218d429f813a90e312f427d86f70b0613ca428c84f020a221a425c3751535050606681408f2f1e5c04f48458a8e15fc56d48399722027a2bdca410b3d13ae2a884bd0af50d8637c80a085d708c430341e585d6027c436836103ca28e2175c0a110aa0c0443682eb13d6214a175c1e509d61cfc050835d00520bc449a88450789079643682eb013e028438c8e7903ca214c293886910aa215c18089ea85d72c9438c886d0d0e0d8417582c717d916362e4885889d70d8c5c1442986ce027a050c429150e038c050442990ae10a44ed88528853172443880291866213c0d58e5b06160d1438b875d03222ffc38b875b00520c2c69a8a1f068a1d740c884290d42026457b8589178613ac72c8e210de619ec4e6840888531c5c3ae875b0c16116421484bd0b1920d651383c4901b0e2c62a47f986021b723f3c57d0b6d1e3e24c8998805300a443640c9894e184463a4029819221c401488590aa207944298bed013e358443486af960a215a292c6af093114063c78ac683cb2b841ae8ef08193154438b873914de19ec3358e590afe14045db88590b661c5c626886903ca215406488348a0319ec3358e590afe1c5c25686b90eb21d7c37c89af10aa079442c44f98b06341c280880c87930eec16787e683cb1724438886d03ca19d4434867d013e1c846aa87f913a6215a0f2c66b0cf6396433a88690cfa027c38b857f12de354c41885c11aaa141c0f2885310be335c1b480e30d262af43af42d78c2a009c10ec20708cd032606482d710ad032610e886f0192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223c32a8125112605cc43a8b23197d05ce43e8809093d0496092888702e614a475a41738dee12f46b48875197e04e61868e14824b34a4687887d09ae0494440840702722afc393872d11261b4429c84470ff6223c3808a9d136a335a09cc4d7024a101c4408d291a1e21f432a8663111e1f1c3dd813910ee05cc382856b1d8631920b9c88f09ae101c44085d900b2224c380861916120fa424a80148273016406d88930e022b64427862b0c4d04961f78d0f10fa20240928875021b3a3c795810c824b01641d78cbf0436357462c8e0b13bd02be43a8c45112d016e02c8b470e922244381835d1a99016602d88930a2e01643a4871110f10166092805b1126167434c83c908be065443d813911160d2c5358891111e1544401888110fa158c0b985b709f61424443884f01b601642b881ad07c602ba2cec3c908be065409c888b00b6224c1a58a6b1122049444785511006220428b85c10e96335c2b1888709f616da28bc87b00b6245c449445f90f6016c73d8892879321ec02d8893069604e444581250b82185401383c9109e06c422f898d0a2e0b441698e8d0a872184098451790f60f24692884e88bf21ec1e4884f03620d2c09c888b024a009c330845f121e1ecc52a445f8272222c1a586590cc221ec02d889310fa1edc3b3870f0ace305443c43c98272222c092887b069620241e4405b869604e4445812510f6202428b85431e82016c32a889b111e152c35080a7109e0f2616b80ef10e9029e0d883c880b721ec09c888b0696145c2a18f41024a009c44085c10c2a21f470c85e30bc221d4104805b0a9618cc2ce845f110e13f4053459d8362254a22fc5a10b3a117c2b28c60814f12f437b80ef109e06c4653405b8272222c09285c10c2a21ec2a185e107c20d2c0138881191e21ec1a581391116049470c887500b6255443b405b8a8621ec1a581391116049401388810b8218542f182090bc2145c2fd850b109e21440d8812f0b42117c053805a8bf70d2c09c888b024a170430a85e107c2145c7a08891107a221444745438a2e0d2c09c888b024a21ec7a088910aa2107444d88871c3221d44aa887901de21dc594884e8a2f14c428b889b12b214c41a58139111604942e0861510fa20242f185e1131a08041f084650a862ea43e48541081a221c3f08b0919ae1e8c3b585fb0c7a12e463e4959869604e444581250b82185443d887d004e178c2f082090a8711941f38c610f761f84694854292ab1be4077892f997a0aea28bc517111d107665684fb083a013228bc5170a2214c444d88850e4e224244dc34b0272222c32a865f14de2242444c5e30bc208241008764910b29bc3358f48869704e444581250b82185443d887d10123ad449789551122356c43c89b705021c2c32a865d10ee1ca4447830b0a621f2428985150a22305444986f9111206541da83bb06e60b3c5d3888509461b2c34989c70bf20fec1188cad0695222644d88031112221a1a5c88716f60d2a4aac9550536223a4aac92f1d6a30ac67c492f9d6a24bc4a9c0ef109d24be09c888b10f604942e08615101206c44eb8d2502560ae40bd89b312430294098488d9a8a119a2f6c4650f91110e5148a7c827304e42218679111d110e09c887b0bda21d415d8443111d1fbe55f87050e8e2d1c2898ce48bdb17b418f81fd15fa223a2f6c87b0b9e0aec75a44f9833626ca09cc13910ee21ec6b4887509f221f440480ef0576213c5e3889101e2223a09cc87b1ad221d427c80ef0576213c0d8813100a22e6c09c44f98fde22446b48875024a223c49084df912614a426f8cad09f6013425384f91119137e694887d110e28cc4408b090c321184394872d0da61c24331890102fb05f426f4461993a1f242308e388a531b9c381871f0e3a1c9c70f88850caa17b41168528924321ec3f7889110fa2d745b88513168e245e1bd88789203221c519888988a622023f7c5270aa23134447448996d607f4244469b9a021e12274c5511ac112264e5887886ab187c1aa44258cf2204a092c1251d690216382838316ba0e1451680850a261fec34d874486ab1fbc43b42bb81de038c07b80c31ddd049643d84890576223c312887906aa1c8409288770c3e0c2c50f8245145637846f1818f1af6152c301860714fe13a4212412593d2222c1ba8301066603ec092861b110203bc42885d7897a2222092c7210c4a1fbc1ba8301066208c440f854b01de0dd4180833301f6213c42884bd111222041da8195024a06c448042bb911e202415d884310ee0a0443c41118c4601a42eb8111148d24263d485d08fdf1a94318889301b6221a19dc9b710f105f60be833a8ccf199c22387ee920b0a6c21488398e6e1bac2164219843220e2480c4fb175216f41f08e60839703fc095410d839634a453a810d12a923fe2518e9291d70bc4315802f0f6123961da88cf855e04c461b80571365232617388c58372304a3d6c61f1bc10bae34982ea8efb1df426a47a189a217aa3bec92307f211342518c71199e16f2320c9671bb232522b9c6790ae6179c01c890885ff1cfc6cb86411155098e38b829b1b6d080e3be82628153080c10585c10c2a3bac17f892f0ed21eb43fa87a1118a0ecc1da8d4f015234fa462ccb7056a17e2455c01d11551a06340855514dd22c62a38bdc915f0fc4283855109a922b64b48d769157) (ReplayFast.packedGroup 6 0x21c0de86cb01d60b3c12a83b3068637720b4c01904f619b433d873d0946024c16f85910d9615b434981690e8e12041bd83e1116a06a447e43c1809a025c00c827b05fe036465d8b3d0cf61cf46db86e904b204cc2518b3503721b2c043808b01260f02099c4fb142221240b381330dad096604b801904f60bfc06c867b1b6e1ba437384a3058232ec131873d120a0da412c86cb010e022c04983c101de13ec1ed43c1812e00643be850903ae2aca12cc25904aa0f040fd844a87b7128c33d801904f632ec42485b30312294c54081d685ff113c335833882cb155c3364097812e15446b081650c32185461481d1129505962a8873b075e0e4c17880970c26312c53d82ff0d9e1cf4251835d0026006c0b280f885ff19ec5f2861b1c19025e04b866b0e3236da15fc1d3079907461788c12831b170c32c85e2812f063404b835d19f1025e0c6801904f6025c22e8555094636ec59e8d6107da00dc0e888c7116a0bc460986cf0d9622f431285f1010e0b2c6c380290056098c1a18811117222cc1c583010b2e09b423c42638dd61cd20e8c0970aaa06346dd80371ac20f9204bc09717c1063633d829b17ca004c0c681d104c6377c15f8d5509750afe31282f1126a03246b581d500d62a2a131c67b0026007400d83db07be2c1a0e8c67b17ca0a6c32a8ac503fa081c5f0835d064e1bac6a6418d8cf605962a8850908b5006638b845f0032059432a829b0aa22b840e8857f17ca12ec0c68d5683a3154400c8bb7184a07420c6c67b0e2e2f9430d86150f8638320b2c7171b6d006638b8db70032117c38b867b031a05945ee418d8cf619d400c845f031a210400e80130036053a0c6c45f108a0074009801b11560f6c18e41658afe354a00cc45f003215fc0b2867b1892142445541658032168c53740198e2e0064256818d0a1205920e8c75f0d7229ba0c6c6f909b1059638b80190b5e128c22f8721031a1a4c3ac875f0dc6098c0b2852f115621ca0b2c1651a99063638b80190b5e31344b784a7009a128c22f818d122a2f7448585c119ae25f4488418d8032128c22f88ab0e2e16bc6a68db704c620c435c875f02cb06340e881651669074660482aa8033117c38b80191a0e1d743af86e30d52074415f80990ada16c45f98183167a14bc45542bf8ada1c5c00c875d0ebe1aa437c896f0b6202ec05a8a6f0d6e080a155c0e302a1074635486930dc61c5c4b7808f08be11c42448915122216e459e8a6f0b8218545ee86550d6e0aac0c18cd70132242c05a848280331c5c4b7845f0e4212a404582bf091216e40e881bd04c60064439405580aa293215fc50908be0bfc254808b0e2e25bc22f867b053622ac15f81bd00331c5c4e18d4d083a12fc00c8b348953117c38b8d4d0aa236dc28482630b7219ec0c381d702c60e4c41888aa8913151c2aa8bdc88e3117c38b8c4d0d0222c222fc7170cd636da223c8b30e9a233207ac0f5006d10d66638d290cbe3d047b787270a7e08243688c610bc10fa61f4837f0776331c668824c84330fbc0c0821887d33d8c1da8b11033211421e4cd9504f5044628280690c5e1e343188405022229dc21a438f8b7e17045834355960a2b5c481414180ca05046e8434b85c6107c1e6433b8a7a0732142c03707ba2e72124c9691155055e0ab803683ff151c3f341118c6204420e6c0e9006d06161b984c482e7286c20384d704ae15a20a5ca1b0c420914048861f11ba2b7440340af8aa600da02dc1cd006d016643789771db2240a01bc88f10f200dc4458059075e016c4488185112202bc39b87390cd6152a057c8910e323b542a58e4080b7202443e80371116016c44980a310ea29ac5b3880910fa00dc445805b1126028c43a871100b21c9c53586550a06311423882a110ee099c2cb40a385f6249a02dc037111621f4404805b015e028c43a40af862e02bc43c40a390f2028c092c9cb01b7351432040af806e222c0518df7015e0162051c0371116016444880a30a961ee41f68b0510e9028e38b8059006e222c345866b160a285443a40838c5e3e2a02dc059010621dc02d8373074226bc43c8d6b06020ccc07d80a310e22142051c5091cc9016e02c82f1010621dc6c3805b0ac615fc2c1888710a213840518b09104d028e28384a7156235f45e9405b80b200dc445886b0ebe35ac3498491138e016c4438b090a0e22a2041c05901061be41cf87b11bea34d2041c2f100b1016e6568083009900de01b889100b61fc46b0888e80b7223c01b889100b2349c2448874806f016402d80a3111e19e4110803681470cec092887d1012198c32d80a310ea21e44e58a670f260a1410281ff0f92052c3b840a380b60fa458a405b81b6049402c83af10fa202475a812913be34a438589b70e520fa4447866309be1f24289851500b6379c3ef890106e60e3c43b80ef0dfe0d1442780fb0145036e0b9834b1126036c55f865516ba1c141aa812500b20ebc43e812913be2dc4289888f00b61d143ef804910260dcc3498877104a394c5538bab1952092408b40db8696224c0488355079205cc1f48bbb0de6221c2608bb901b6294443b43e9861a32fa1e4cb1702e705cc43a434b824a05cc43a8ac310f21c2c39485290a6212a42038701111d05ce43c89cb136e07f46d8403785c60a9c2c9862b0fb200da092c12500b235a405741258676)) (q (ReplayFast.packedGroup 6 0x106169804084f31c4c13c43c387a23182134c5c704d10f06048867687730e7c29242f38dca13d214ccb670531020e17980828727024430e40e58c5603921c6c62b08810e0e3128a8a86df27943e8436183721a0a1a2c2f31ea500be00f802e822b1c6408a41bd8bb206f204fc679013d0ba63358c6285b71bfc5e142c18616287a0d4c41f1ced066e183891a822b19bc69040a58a9e22aa04bc11502ca2f2c05283af012e066c6b081b10a6215741dd803702c20a1c18f419b8246149c1244115868a0b6c05285d9022a2f2c602831b13b60c7c4e486d50db207f40d4861905820eec1d981ad03360ae4174839885830454052831b0daa2f2c18f81fd0352186439386d9180a0a246a782c1035a13e2160c31b0daa1c9c18f8289180a239408ac2c102290d662bf827a85830b04052850713361bb44c8838c858314c45aa411b960a240a052c0a519a63b2a054c6ff0236161427940a59d9602a4052836102cb276c48140a593b63b2c0548903014a3b2c05482c1006e05945e542c184f600dc0d88493120615741af8ac0814b0b041ac883b03460eec58882af063e04c44678c3700460294430436182461c5c1244359858220ec1ac81a307762c4418d89db05a60b4417c8d7486b30b04498883b16190b060d183bb03462c441578cd3026230dc60282c086a71514455424984920d4c14d8bca849309242a48ef30b9229bc13d4249849222ac1ac8bb286a70d146db4249849200dc1a9827b0b92276c477881916190d4e4b48db7179629bc35080a706c2272442a434586360bec1dc42498f7a18ec12442bd861632a415e83448673113c6434043808601145958814861300dc1af82fd8cfe00c202fc1b90c4a017a174c7050e4e1ca42348309070a23d43c082e91a021f743f683bb05fa068c2a043098e0a1ca41da87ef03361a6a183c01700610bfe19889a91e8a324217ec43d088a1992174c69b136506060c0850707de129c3148b8d15a21ed464386ed01910b7e38582fb18350b6e4ed88ee841f13f425e8611102e1014358856301f6167c0978495171102a6054820f05f623ba160c0a51365083e0548c1b0e1623ba054c31b063e1b543938aab05fa356c56b8e8f0416301459f820f0a2602a413d8383168e110c47a40a98daa1c9c32a831709c60be46ad8ad70e7e02a441542bf8b0609ea159c70b11f90186285806085570bc415f429f8dd62c0a14cc12905c60a7a05fc0bf0d8909fe17083c50d4e0b2430342798cb236d2137ca27077a12b43674259895639a212ac7e90865086e2e7821b14c1087e2a48d6083ff121c2688bae837b30a43cc8992835327fc40941838a9a00da0b3c7051911058e00b895082870dbc1718af5053d03e611e8cf481a7236417b8ac68193153c57140758d4e1b1a00bc09700ea151c6b0801705661424420401991fa25c45ea88e2802f01d42a38d610e36025c57080191a9a2a4c25f845901a6129c28384eb100622bc2d986d7038607541df80c9125a03e420480d1090e38d400b40d380ea151c6b0871b012e2b8400c827b152600dc6db8655097e0fb442084fb01a60f9446388b5117a186c408812d017622cc1b9809705e2293c3d840eb86120c1c015876a81771c44288826b0e92158c418814306a20f0c1a983090bc209b44b1409780ea151c38d801904f6025c05d84bf01d622cc09688b481d701d42268339053602ec2a38d610bfd02ee07580750a8e358404b844d0672141c32a829b0176245445b8c69121502ee00c827b01d601d438d844d06720a6c32a8507097e151c6b0809701763bb40b1837b0e223a841d985630a5e050c1a9821f06a209fc5e288c6817701d405d80eb01a6060c0d48a7081a7142406981670b0220c20d4c0eb00ea151c05d8507080e113419c8373076a065431282450c0e1ae42968d7a830702ec0758507080e1bbc58341678a122ffa0b1c8b51c3223f209bc8bd026e231a075c0750a8e358404b871b089a0ce46a688410536200c0b38b3481d31c6c39a40bb817613ec03a85470afa1c6c261852f0b6e058c39c40bb80ea151c38d8d3d012f01d404b85470afa1c6c261852f1b5202ec27d81fe8177060c15540978176048c03a85470e361ce439a86551b5200dc48280970032358407180e9094e200c28385b30b020c945b240e984f603a448a8c0b11f903a613d80e903460ed4605826f06e63774479830b0526287a074c123097e1c6c20089111216186c0d488d314760c2c22c81fd01ee1154174823d0dc207ec12d8d2304f102ee0778028812f01d42a3871b012e1cd436185b90b02294a04bc0750a8e1c6c04b8a53031216cc3618734812f16ac03a8a53030620c203ac01904f6025c2bb855106721cf425181bd059e03ac0ca80bb01d2095403a866d07760e4a03ac0bb0e7a13442408299006601d212ac5b303122e2a074c0eb037a006413d80970aee154439e80e917e60b6c0778b3481d7006413d80970aee36dc38185510672128c07585b90ac6095431286c484ab31fc13d41bd803209ec04b85770672128c07586250d9d06a6082884b18b905a6318840681d713a400c80eb094e154440185070ee616cc2758f568267207448385c10c2a298c2f082091b9d03ae00c827b012e013477682ff01b232ec33d84a3167a1cf413182c11b6e1ba4381825902660f04336839302d2) (ReplayFast.packedGroup 6 0x2f6401586330402240c2f0871107c63604007880d007d003e0fe8531001e0dcc0af828306990d3e1a7827e8177038c05d8d1b01ee115a05dc47b0a8a0074009801b07be0d3c32a8531002e02ec3128038869f190c00b847b069e0d9c35b85450026006c655822518e50d3e35d86430d6e11ec00b80ef069e0b2c1c1854503c90ef61408856869f0d3c12e43839ad61e5a1b6c2cd010e080c03282e0853b0aac00b82e1064212b414e8b94869f08941b38b6685d3016c1ad83cc85c30e8c1d0809884ff18bc2538a2084fb189422284eb09be16940c98cfa807300ec1e48445007109663668265095a01aa121c625048a0972007c2f105f61bf41e587b103aa070c2d38241148a2d5c12d804d00d6003c280811e83eb121c26c41e591562f720c8c09118d50476513839b077a12b404386cc81d310cc1cf84e881772e94628403f974a23a201dc4450dce110c22080398f6a1742008c011000611c4222815309d600e429187388073000c238844502a6137c1d1895d0742026401c8c4b00261ed400d87a90a3100463128010807319ec25286ca8023000c222815308e2137c1ae841f074625741d08099025a15a436680b906da00e413240038076184401f841f06ba0044702800301d202ec51140e98c22187c37d80e900261ed400d890881d30e5c13e82e88177005c398866b1bbe131c009801b003a1f1431888228007004401d86110006257409686cd01321844121860708460e0a001c4bf0e3602ec5f789fb0005004605d80110d7200ec250869f023a03a4009418b8322062a08ec0bb00221ae401d84a10d3e00fc1ae83630e6a1c6c00d845b0a1617f2008c03f098a1cc433d835d06c600ec30880110006142c6a3400380762d3400180d189fa1532001c03b169a00fc1ae889d0006005a008cb4d0d3e1ed420586050c0212fc5a286f301a217f40088314817700fc01d86110e6601d405d84c480eb0b8403a40bb892a005c01d8549023a156401f8531083e02ec13a82e91c562d2c2cc40bb8a921564625801c80c3174c0fa403f8076005c66280bb0ab2144403087370cd6006c009801d07ba1ea401f83cf023a38ac3e28df9091631ac13f8e78823b175c2a3881680c300ec05d85110ab2331423a8611002e1b7c38c872f196a395c00d8013003a096401f83cf03ca37e43e282f11046175c030811c83cb005c2458a2703ca0af413fc00b02e902ee66280171bd61cf439c822f0cf61b9c37484d50f6a13f471587c5160e2fea01dc0bb198a00ec05d8175069e19ec33587b50036004c3d4862505e22c1c13f893509f20f121a7c03b017605d400b8569137a1cf436f8719196a14c42ac851101de395c0f281a513da13120bacbe30ab2152461e84bb0e6d02ee01d835d116a02ec25d817480e3198429d807107c611aa0bac7110c4a0bc43638693091a1d1c1a788b2807700ec20f89db196900ee2b085690e420ebc01d81748ad3005c29387c10cea0124542869f017d00ee00b8c4b0f8220ec498800b10d2007c47e88e30e221f141c5803b12e1158675b8721075e0d8c2888c47196a2c140ba455d838e0f3227cc187075913163128afa816702cc257412d8c223e2a05dc5490e3622d425f812d11660fb439a86551ac2231c40888bd0be602ec1a7c37305f70bc42624271802e138a044c9191ef2044c0dc8089062208f4008825b0686368c035808b075502260dc823d1ef20c4400881130dc21bfc0fd827104b601ac04483ab1e25044e7bc832901de225407681c5116e361411e834f0aba044c4858347137e10cc76282fb03350d3e0e2823d1ef20d3c485806914be09821a7c1c5047a03b46c28329112a135c06e8f79081a101c2b0834f0c3e287c3d4860903f62c1c6b1864f09f115860e2823d01da36147bc843314ba04d47428918869f0ca444a8ec51232005c072891b14d6245217dc1c5047a03b46c28f7911da1c2c17d811306820d1c1b986e103f6099c1a74113822604d4342455d847a142c03482e504b6044c64c89e50681155e25e84fb087a0afc20e89368aab1844502455381c203cc44f42c3897a0b0c650454d897a219a2a5c925115a1cda0fbc1f7006d151e0c885048a831a4c26c452f89d6182c274452d96022442294ca531a59149617388988a3318942e845178d261fac2384515890e02620aac155166907660aa81d886bf05542b041d782aa075a190c155064101e60aa807880ef055403b415182aa054201bc35f006d06ee0dd803681e703cc01b41c9839200da0e3c1c7006d14462ae803686d30da401b436386c600da1adc35b006d0386070803681bf037c01b40e781ce00da1d5c73f07550eb639f83ac8a0b1cfc2c740878e7e021a27cc73f0d6513d639f859084f71d8c13d44eb8eb209ea274c75d04f5137e3ad827a89b31d7c13d44d18b0e09ea261c6ab04f51306356827a87470e8c13d43a1874209ea1d2c3a504f50e9e1d3827a8953162413d44a38b1609ea1cfc39f04f512463aa827a89131d4413d44878d5209ea241c6a104f511c6248827a88bf1d4c13d444f8eae09ea226c74f04f51116352827a88871c7c13d44418e3a09ea21ec6f704f510ce37c827a883b13f4503410395e2040a204c5090b69029e0538016880b1c2428c43db8b8226320ffc31303fd0b1e22782c68017025c00540ff803e23aa065c0ff0195))) (q (q (ReplayFast.packedGroup 6 0x26240b785490ab2395c13188e301ea06ac14bcb0b11f9098e0a98aa308661bcc325826283e706c44eb89b71a1e0eec15783790cb6198c16988be824f088c109880082170e941a140a781ea2d9c1568721107623f4053830b01de0aec434823d0346042c12d805103e60d1c07d812683e7124c21940b796ce0c2c7b982bb047a09f405b829703e6368a156c9890852085c15d422b8f360ab41d940c9814623b201ec017119a158c2c2857d094a1a4c5a383730c6212f427d8705019201240488be118e617443348ad109da00f42b788b7191608ac53888b2894b158c00b8da111990a963498017119a1c1450488c30d260a9426284a51ad6074c35188530fae2b6c25044a5802e129446644c58d4e1a7c6b587d70b6d0a9646186930a0e142442984a10d4e1a7c6b587d70b721afc15244a1917a005c466861907fa337c4e38db3020a231c1b980ff11650a9600b88cd095a0a943828b7d07950a9617083ca806b0a94150803500ed122e4598853020a138220cc37305c20e7c25688b5116616e42de8301057e14244618b0110a50a5630c885300ae106424a896081570a5401888cd102222e424588bd0c320ff45758db30e921a4c34a86990ac615d425088c70b82065c0558509076a22dc0e984a5970a16da250c123102222e4315849d116e11442c981b90cf239c224ecd8b14450a5614a8306832f15d42b88b990f16197451a81968917135c0478295063a00c223ac39f0866137a235c4c907ee2a4449943af888a11c4170803b08150c3e3778bf7061d0dde4a8837310de025c4668f3f06ee1b842198d8902dd09ee2ec816f06e609ec4378097119a0dee79f843306ef2bdc15d427b8bb205bc1b983771b560ff411889c70d263cfc219829f06823d9413d437784ae3cfa187c30f17bd01c624b8070858b27046c0871506a105161c3814484ef1344046400f801e2ef20a7c14f0ca5098e72d84de829f0c3437586e504ea09dc16284de814f029c4c4402180420c3415d40a78502238a010c4e30042053c14d8097116a0ebc091817504c600dc05385590a92302c188c48303c9053e04b8021075e138c00b81b1076a11244598313062205d40a7815501e5008604b88cd004208ae45a81cb1b8a22ca0e5c8110501008604b88cd116a008459880f280431bc404b88cd116a1c2c3948531124626dc234865508d60dec611837706e6008440888b90dd61b94377850709f622f446180f30346331c50581cb09c604ec126822b09be231c23889ab19ad11ae58880f288b7244404b88c28893025c7a1442380b2240c1ba891a881711c426f43df873e0f2a0e0ca3d1e0905be0b781c10763240c4ed88cc8707073472485c8858713ec16140d98e6e1cf466287190ab203620e0c16f04e205bc0e0834d8b92025c72441c182de3b340e08257009e15ac750807d0399070665981cc82df03d40b781c105ff273c18341c1838205bc6ee837b06e6146c1858a1f11e623f40138306838305bc18381c101de17240d883bb00620b3c317827d057507060b78307075e0704179c0ef0b1907066ee89d682df05bc5d183b282df07044a8898905e60e041bd816f07620a4c4748e971ee50bce07783b510de068c07a41fb857604c409581dd0af107060e081fb14490b9e52a8bd90cc2243a13ec2131d9d0706077886f12060dec75083b513ae158c4c981950a0e02bc0e041fb83460686077886e82df0dcc1c08169858223a2083c00f0b761b2c29184f5089d010600b854f0a8a314434f8041088209f2020c0170a9e1514628869f001e010448d86251445010600b854f0a8a314434f86250f5a23a41c089b90d8e003e29880170caa11ec0838545050606f4628849d1312010448d80af001e16340d181690f5a305c474416997b20eec0afc28702c1003e0078283002e19542a2849d037a26243178507094e11ec628806908720f840af8615161d057e00b80ef0f5a23346aa88e88083003c00b847b0a8a0a0c0af8c50801f005c23d85450506314432486450c86191c0de8989093a041c32a89510c3602bc020800f1aae2332020c01712a2186c49e884712360104118816f11d21eb46a08bd907b62334100816882df0e0417f83b3076a2534168816f0f0505a630d893d0b8236ac5f885f90bc225dc2088699097a00fc07788e903421632020c01712a2186c319884702d201342e08bd907b617840fe820107c601046a0897703f62332020c5c1008225142298cd70e860eca0fdc4fb097a00fc07782bb05e607ea0b4c62511c205a440f42838892041e2a281070d761adc00984a70a0e2dd2083c1070026129c36684a70a52134426c89e50a0e16ea083c62f002502ee21983a509bd00766b583a10175004e00989f50a8a06f200dc2bf087a13aa009c54508f61954298810705ce127472b87b50026007400d8e0d03ea0f3c411861b0e561c0c36886d30e0e1c242f0828308e209f2083c0170caa14c4083872d1311041e00b847b06ce18cc323864313ea041a141c3fd07c605f60be8452820f195400b8847127a254413e804d0b8207d44bb8dab07fa335c5ec81df056e1a7410487f50f461dac11b84b9020d07d615f843d051d057e321827e8177169c0fa8d6a807f0c2c5a7400f81de19542988ba5002e14c405d8545015e11ec32a886f108e24f40de898912a2314424e8eed0b82) (ReplayFast.packedGroup 6 0x1bcc2ea8e5908ba27741048aef13810de61258bcf10b90bb60468761006611fc03c429d8daa1c2c6588b0111f102961ba800f05c20a5c2278359057e0e8c1cf837302520a7401884ad014a0bb42928e2b1c062f8214ec00f05c20a5c09480310746023417084ad0d960bb4292829d1cb10dd600782e1052e0e8c046801905d2055c057865f05c2075401882331c321062141c2831ad5084e0e981d7879605ee17880308277184c30a82c0814b12b41ac844f05da14945fd406f8a9e2122033c4fb057e155c21385b6801f0c1c1098067012e01bc00788cd11d203d40d18123056630442ab400f814a019c0918019042601bc09d80310316075c0bd840d0a0e003c30a8435056623520bdc65f0346008420383bb136e0b3c16882d3162230bc39383990e061b4c0bf817b07921374149894883af04ec32f80970246204450582d105a600c40c58b111bee1c9c46183990da63ae209dc123027600c40c584f702460acc0d183bb16220abc61788d511be2364468861b136e0de432a8057015a33c4240413b8346025c09188b316220eec1b982af0062062c27b88c3006210cc45c88bd080e145c1c784df116a1b9c09d8cd7160d029607a80a50426019c04b801903ae185401885f30a0e003a052c21300ce025c00c80f51172079c32a86570062231424088bd0be601340fa88c307fa118453388b480df019c091806f014a00c40c5812308450296109806700de025c07a88cc80df084c03381230032029432f83750062062c19b840d0a0e003c30a806f0869003e25384710aaa14a400784d10b650cde01881a30042101c1dd82cf05a20b4c58889e1185e34a4393837307d20cdc38186d1123e250466b83c886eb084c04b80f50e99075e32f87270e123d04694806f0bda269a052c12306ea141c172803103720cd4052849903ad0dd609182e503462c444f083bb185e0df41ba88f3006226cc0c5805717a10b9604b80f509f1019e28083bd10aa21bc10980191ee210cc40d88530616042c15d823d14ba32f46d182bf09f63b7c1728067027a02e42dd43bd8a02201443783bd0425140610980ef0a021a5c00c8eb70399142e30a85c11dd630e41e9800500120f443bd891e8a03255c10989c909f3204436d43c987921114238862514e637c479d44f791920292279c47118690cd62538335182513b61de885484270c1c1094283890e00c2120c3a71761042e219810a84270064109891b0cbe26dc4764213833613b4120801901de216448c818b0992234c109890b0a0e129c462828303ae16ca264c0f7086632f4071889e8427103420389110a2e041447683011602132410944ed81ea090600c881d120e22dc61c84ec8217090408544ed916e131400c44c986e608c426c8f9111c113164838a8311d91206238868886f31c2c14883b50e4e0de432b8cc7117d0d4e22184411155029628384a7014a31c41a985b2814b0d6405281d685bb23bc40c88be852314fc79841d79006129c0c481d706b202c4262848303ca08bc16e848083170afc2ab84bd09f631c400d81e5088615140c585b70522075a00dc4410906006a262c52505da0792260c2dd03c9126624184d10b4a149205dc4c1017500a6014886e89270da439c44158c2204b46f883ae862734a43e38dbf063d0a7e1cf801f0866070c6b58241149e0d0c14f831301d20afc08f4335850616ca193c10516020ff465b8cde84670bc431282c083d308cc0f4401980323b32093c71b1b1d029e4ae84f680330cd400c8989014e24541ae832701c6049a19ac0191312029c48a835d0dd61cdc57085491851093617882e8803300641264107820e16f2154c44f0b7108de2dc82830d95084e08283348033029c48a849311fa04a44528237082a029c48a82f1042618941548019058311c43668df1095a0eba00cc32911fa103c00c42a98652029c48a827f010200642384213814e24541788237082a124c09482c104fe18bc0e882a90c862a3c109806704ba0b2c3d8808705c10b0647e83010652252c776804d058225c400c810516020ff41dcc37309c2337c161c5630a810b0627d84bd14b207d2154c0a7122a1c8413f81d10c861a1c2258e56846f238c26284150926029c48a82370c260aa416085cb1dda0bc4609850704fa2a8c1a78b5a8553184c05389150552172c24c42a9814e24541ce8a27077e04a439083b904de12b400786870b720b0c27a423791c6029c48a88fd06b604a44988b5d0a6e2afc4c38655171e0bc460987a7129608dc1b983bf1b36289a11bc0a7122a0bc4471830b05820f2c3d881d50552293c56380fb12e223ec1fe8ec3046e337c3a1826a898b10540538915073e10cc65482411ad60f7c1788986882b124c053891506b62cc447e42bd873e10cc15e42d9882a06ec0e482d9106912960e480988927038c51e80f710010a5e0ea8cd484c70bbc17040a781ea03bc43481a3014e0a5c47140a784c603bc05382b3886624ba131c0ef10d2029c13180f505660afc25488f71312054c61487348567029c21e84bd01ea03bc43481a300420aec15984fb09fa23dc4c481530de6174c0268862856710f425e81a3182213ca053c0a7049b03bc43440a782de029c07a89311076282c5ae853f0a6e2c441c2824c855b02a45ab426384c615444c4853105661ca2131c0f5035603bc434802111ee)) (q (ReplayFast.packedGroup 6 0x18942388161026e1954330865f0cb2211c49e88e907760b3c3648365092a0eda0b0c4450616378c50f810b074e094a09bc019001e001402f80a10186273c6cc8f3e81b7009c4a880c58cbe3662061c153018611143128471035213ac0c98a5309e637c4257806501b6270a061c02703d502860078019008e017c00281ab0142030c09b865f0189057e6cc8169139d04de0d58d99018b10340d940c381de011a050c0310c5e10340d5815301de028404a83bb0caa0b3c09387350d8e156418840a18c5e11142388a6d057502560d585c10c2a2f641dd83b504120a1c16882d3012a14ec77585e107ce1edc3c0817702b102560d5815f17b1011e002800f003200c40508095008e21bc04b88cc8143006402f80050062030c050815502e9028604b8d550142082a061c03102a6003c00c805f000a06ac06180c51cb606a2062c69711722044018800f0032017c00281ab004e170430a8137076a0eec034862f06fa0dfc16782d316a21e0c3c587bb0ffa03140fe82090512097c2f0823107ce17e421f869c818b06ac5ec828b018a14d40b040c382a60bfc4f583730db206a430a8eeb05ad017e02f819f0456030c45b422b833e0cac002419f839a017c0cf803106d2054c2498dfd0e6e060c33581e4833f003c0e6801900be0014018851102a61cd432a819f10a622d40d88c2307760ed416882d306e611240d4861507b60a4c2a1419f812e1aba06dc1a9074e257a02fc005001e0064018823701b6017c43781b1033e06ce1bb83b4833f025c46681b1004e0ed40b4c3731e7a05a202fc0f5008f197c0cf81b3081a082c02f85c10c2a34e4393872d04121c243838539008d082e42a80971165017e02f8ad710a506ce0cf81b3012e06c422388bd0526017a0d9c8531ab2217a0cfcd550e99036e11b80050032039c04ac355009f013c2234005801e0064002815301b600c4482829b0902170404a81ab0c2a1cd403e8531076a0eec7758c1f055e2d0c4d9407b801e013403d843d09520e5441840db800a00c448288b707ca054c01b854a812b054c184407b8a1e328a002c00f046e001404b807b119a03d441988e90866329415d407b846e001400781b1012e006401888f701ea204445c82e51166017c2e08615116a34946ad8d0f1846353c6ec8921117d017e21988f70c4a11c453680a4800b08dc0078019000a211c437803100f623a412b80ef119a017c30a809512a2119c0fe88a0812b1704423827b19ae0ed41d982b10366067c4d9405f84ae135c2198471048e091402f809511ad01ee03d89d3120501ee43780e712ad001611b800f00320014309807b0416036c429420b900a02dc27640db80f6036c2ee8f2c81b726dc42b407b8c2a184c0e681ab0a7a00c423881b904ee3662002c031000a082c32b865d00f6216c402885f0c5e036c15f8c3910aa02dc42940db901e201442d80db08cd01ee01880050416197432b822b00f60afc16ac0ef0d2d0afe0d583bb139e0abc29e8caf1a1e2d0c410407b83560eec4e782af0a7a00c46878aab063207f403d88a1123d01ee3e68c390f5e01ec16a422b867608aa14ec641063e07f42ed8d45008620a47758a988457039c14e8a6715560c640fe88a111e5082e105822b10a6366407a422b8416366415f420b93fa1cb4393820b0a7214cc3688707008f0f0c2f0400585da195c32e8047000a203c402885b0ce6215a002c2ed0cae197402380e70009011e29e81ab1632273c4f78daf1a1e0abc004c17f10410016176803103720a74115830d00020f4c002800907a20f5c46a84170ef6014402540018c820a0c3bc8047000239f42ef831e861b1c8c17c8aed18360a0a115cdaf0cba195c0188a670e522aac36883191b9a07f42ef822b061a23bc320430d83721de473e88d104ae0ff4121422b9a1e32bc576822b06fa22fc3c283d31cfd0bb64db885706761cb215fc0e7053b204436d8696846f003c00c891b046e092407a42838e4630ea13bc5a10caa325a124c53d170d08de09288b684272a3c5d541259236241c40e812511d9075e39b8cc5189106a6222840a814310cc050413b8492214a061cc2d02a62464249855f0e6d029607080f30185003e183800e806703a413b83de803b0d0c6ce8340801f003c052800f003a23a4019821310de04ec4bb82bf035104ee082813b0353136414181d68277134404683eb079500ce00c800f003a23a41b98903060206a4019833301f6155a019c2e1052e04a409d88e912060c040ea837312ee2c040148141046e00cc2568030806707545ca85b9006611f403c423782520e8c04682e103aa113c2d482ed0d9600c20d4c019001e007409d817b87ca233209dc2e1052e0e8c04688e905d206a46aa88cc814b0a7c0bd83de803b0294007801900620bc4119813b0f620f2c243801d09b216ac2d686cb0caa00642e085e107c22c9c26a86e909bd029600c800f05c2075405282370cbe00c425689f30b7108de052800f05c207541d1808d073e00c425682370b72113422f84830f2e0a7203ec07d11690a762a2854f098d029600782e103aa0e8c04683a1073e0dcc00c8563057e0d64248844f09120a5c1ba80a50cbe0c840188233027612b413f86cb05da038c186829d0e4d0c362e0865f10b6201442a885710ca217c385830107fa38842028d9f09b612d425c8379061a) (ReplayFast.packedGroup 6 0x8c42fa8147168a22f44b1833e81b72bfc002400b908e24f4005886e81b3241c40e800b0b1902d600e8019040e272c03e401d80320074058c65f00f72afc002401d803a00140b788b7119623341b18174803b00740028a6b0031007600e8031000a006403d8003023501ee002816f0655007600c8207003a2f6432a816506c6144439e401d800a00640b7891b17b219540fb80d8801f10f422184a909d1001600e80050162003c00c807b165e1c2c03e40b1803a036c002c00516ce0b8c0948691079a0b841b780b1016a0a64324814281b7036c0bd807a81b700740028153083e0bf2053c5230a5d01ee00e805f000901b60ab82e30ab9017e0ab82e300bd0076036803100f6001400e84451a3611c431282f1082a1b1c6f886cd06ce0ebc01d80b914e60e5c132840704462e0422b40a181f604142eb88c2812b06ec252407b80f60254466824f0031025603d801d000a0044465407b80da0d5400c406588e2111420584750746257420a806480db001400e8027802200c200ec01900da00740138005001e00c403c80c5012a23a403d8902812b0314219839f15ee3c12046c0e311ad01ee03c808d018a0bc449e8847034a0ca405086550cc2196403d89510056025429a80a714aa08041468d8102b1029e42380e301ee04ac46b80fd03ba258a04ac02b0cb219840d28dd7005629540f4809481430bc4062893d108e06945ec81fd040208240618951025604c407e8057014d026617889e318821e9204ac1a502b602543b586930132026c24d82e10141030e31780c1981a0992046c079018a21ba03cc35b00f20bbc04682e103760f1a053c76b013102862cd84d881330c041c48a4c812b185c18085c104f217e42fb82c508220cbc097407b8c5e1b1c2438c0d040501e61ad805f878a017c1e6406d800a007400c803102a626f41ae82bd0caa3b8c1788935078a0b841d080b50496123c12d405f83920b8200ec019003a0d5402f401d8062001400c802719a60bc40a9861500da10cc1cf847501d20f2c349848303122adc00e84a9096e2f82036c00f004e0064002807919a6214c459807b116a198432a82f1034a054c25b80830c5e22f4015806d040207a203dc01919a622d400c8cd302ea00140a98019001e009c03c8cd310a618542e085e117b2080410488b3096e0f8417881a5012a22f4038806d0e6612ec25f807a80db0c0445c8811024e1cd45f085310c66056c6c082c502ba01b40a240958c5e020c25d883d09fa374c46140838d8e049c041407999a600c41b1815300f1020e2418be080f32f8c39b8183097501964e488d8804f03bc013403f81060f140df83c6804f001400c8027007e017e12788cc807f007c6aa88d11bee23a2013c0050062009c050817500be00140a984b705e200fc00780ed00f20fe403289fb15ce0f2c04a84af013204fc5938487127d0196178801f02a60b841d083bf00ca05040608203099e1b0202fc00502a612dc0ba803f009a10f427f894719420254420844f0e660b8402f8be0814300640078005007e00c46aa8153003e0bc425b80a10caa049c39a8bfb09061b2c257805f81ba03b426784cb08ae017c2ea843d03f21bca050ce19003102560a989fb15ce145426f40838746029c170403f807e00c202fc01f039e050201fc019000a01a400f82f10c5e20dc10181fd090e3b043634027838e0d8c1e382630ab9001600780270106006402f800519a622dc01f80a1006211c4312844502a606a4275819314a613cc6f884af0172022c6f183a8807f009c00c800500be020c485809519a622dc42c800f120e207401580c51236054c0eb8401007e198432c80c312220ff406580e301ee132444f88d303ba041448989c0818700c40138019001e001402f80c5123600fc32a8cd3116e054c39a8d770906030c21e84bd0de61754569403f804e0064002805f0106242c04a8cd3116e003c062891b02a621640eb84010056069401f89110a1e21040658c490e6a35dc319861b0b82244449d881d17b217841008963128a1594229403f99a622dc42c84bd087a054c0eb85c10c3617841f080db11a60c2c120803f15a617540718a5d1aee054439a8ce709ce312206dc61b0b822f6410084010056241c18081310256015c3b682b91499030e377814e81070064013805f000a003c04a8859018602840188471088a054c0d4808309d60dcc0c98099074a0b2446988ed0c1e0c0429640c3804e003c00c805f000a02840138019000a20742068095018622dc018810b01b61322085c0270032001402f881d081a025442c800f018622dc018815303ae100430a85c1034a234c1808dd3122210f425e84fd1a2e08c47bc843d0c5e098412e805114a604bc25180fb0839036e185810b0866054c31780270482294c5ab809904fa34bc1a28a691701030e30a821c8143031448d409581de009c0028019116e3554023c11311a5009e050800f008e017c00281ab003200c4061809501b6009c3128471026e1954330865f0cb2211c49e8b19059e0b4416986c9139e12542cf83b702fe22fa09bc02702bd036e4a888f710bd025601880c30142003c00c805f000a06ac0a980db004e0254414885f07760ed432a82890e6a0b9c29887bb163d036e018815300be06a41b982fe812b009c04a40c38142003c00c804700be00140d580c301b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1445a81070eea3a82038c019000a241c40e80c9116d00ae00280770b1a030c01580a901ea01c4062cddd162101c6469807111d902a60858089916a22cc0e588b680df3e2445a402b800a01dc061801d006206e401587ad048a0224037840711c21a4c0c28db280df13ec03781e50a8a1f9a044c031018601dc002802b003a210c0ca810b020d00ae0028705009a031401580190c2a00142e0858d1dd61c1408580a901ea1ca46638d5b0a7e02246c881a318162c441c282dd0262015c4794089803a038c07b80050112227a054c0190c2a1704002870508b622d408388b7117206b46c88ea11ab6065a015c005003a13ec25e86ff00de02a427785630afa1d140f286930a4a169401540c5800a013400e81b90e0a03140ca8005003a042c0838b670196061c09e81f10755042e002858d0032025c1f284c4820f391c45b40cb81ee038c72e8a4b018f0aec44f40c5803a001427d84bd0dfe02a427785630b5a15f43a286930d96149426040778062030c03b801d000a06e40e983cb06e6142438287290a62313c2db40b58dba05c41a88749028e05243c44077806200740dc800501861c1403b850704fe2de419a4077818600c400e80b500ee214c0028019003a01dc45e88b9102206e438280cb0c7203140ab82910e4e356c32a80c711860ff46d584a11d861a4c15b82951731031e026800509f612f437f84ef0152158c3a287490d260dcc06340cb803a01dc06588b280ef04a45b3824d0f2e0a5c10b80f701c6112c09e845700ee050a065c0050196230c5ea88b48197001420788b4816b030c05a8030818f36b42d683ca818b18e40dc862505f6090c11d826e816b00744e480b50147001400c88d5102a028c46840c3806200140b7819b002e030c474801d0162255a061c017003a02c446680b58c720f940ab40b182520702046c005003201f617c892680db0b6c6f78c66806b1a4c6d9400d8a0600d2001c005003a006420f829b07da000c29889050b8218544088853117a2dbc4268693092a271c2fc8cc30b420ffc0ca81af033a1efc0068785046a22ca01ac41f05360fb4163806d086e0d2c0e78d0b006901ce02788b680b3240c1c5840f00b101c65ea840f1221010677180e301ee22ea015cce708da3282012c8db168d007600c80b10062009400b800502de066c00e82f1005601044748639064a090a020c01d004a00140b7819b0056346c00b8903027e0c041c58041160225dc27d84bd16b500ae0128017000a05bc0cd801d00e2254409f82f105d2240c091893d108e00642e0804d005601cc474807d011a070c6b58a4f01c6047a046c02505e2005c00283cb144e0e741cd84ad020e023427a84cf0b71023600284590d0e021c6d6407d954603dc185801709f61bfc1478ac701c615f40ea8eab11ae01bc11e865118a101ce388830107162c040a08aaf04d60d4429080fd0fa501c60128017003a0014253827f03a20d3c28386870c86200c2d9822f03862ea427a40258062042c01280c50031009609f801d0216001401280710006346c78240718186069400280190b8218547758d5100e224f4474890316be01cc03e895080e703dc178862f04fa0232038c005034a006430a8d510b823bac178812306ba3b8c06580b514a2274407b80e3199207f41b987f7079e2d7c0c68bf900e201ca061c2f1034a048c002801906521f146178d51016a24f448187111bf6165c118826d01c63aac061825d12a2189403880c6816b0bc41ae80b4819718bc178835d023624d41e284ab030e0762012c13f003a00140b7810b12360094469830b1f1e1004065861f048a368c5298f790485032e40e8907034a001400c85c116be3544065807d1215032e00280190c2a1704388881d034a10343178133122215ac644859f0ab61a4c24a86c50caa032c44441338dfe0c2c7c780f701c60c9444f8b5715ee063c52e4025800a05bc483810b027e069400e80190f8a2444012820f121601c409b88ec804b00140d280191aa21f14488881d120e038c07b812b0262227c07e805103ba04cc0128769028a242c4b180570cb21c34134895a828b0f84206862f09fa10e43b28495133d050638887f8827f007409f81a11dc611da09fc00505e6007209bc7df0602165c246856702f226ea08dc2f114421b3c1e28643059a021a085c0f5003902d649a83c5030e0eb404581d8803b001400c801d016a232c00b850c81d70c8415540c18556005c190401d800a0064535801c80fb3b14038811b00e7001438880190f8e03ac36e81790faa22fc0a38ce2803b02d4465801d0216214c03988b3003200140b788b7119a00440d28d510b8222e4408807d0e2203040388ec5018e046e34a8278818f17043e3876f01d61b743e580c702550306002816f116e0bc445e811b0c5e07f40604073803202d4002816f116e232c46680110c2a00740858853034a35442e088b9102204dc5ec818d02361984039807d07160c0423c4137800a1f1400c80b502de22dc46588cd002200740858853034a35442e088b910220804104807d0e222abc18080fd1491046e00c800502de22dc46680110c2a22e45ec818d05ce198462d410b816a00140b788b70216007c459410b816a001400c816f116e232c46680110c2a22e4408801d116a1c441c583010b2e05e46fd87df091a10ac1a8826b0c7e) (ReplayFast.packedGroup 6 0x22d2002c4b10001000e2ec80018002000c00e8907000e22e41eb83d512f60012003c12901c603dc10b83ce800300140b7800115fe00aa001c0071782001c001801d003200340184019805600140008aff02c9001e0018071000600740778007006e2332001c00307ca0002001c003003222dc00e80070a36246a00cc01d0006006420f87910049006600180050056000400e879103b5000e00280030b1a008c00e88b708522d9c02180190c2a170445b801d16ce00144698429123228c4020829b17b20f6c2f082a104ce183402a890b07c6014c3868c0080a7006430a85c1005600040d280051aa200743e3879d00a608340f081df0dba17e43a0833080ab00745b3802b000206943178e4a8087001401588d30f8a2444068802b003a2464518829b0c4a0a9c02184730165010e00e829b000a1b2434980428083001439080410c6a010e24688ec808300ac00081a5000a354400e86670f2a05b2001c0231efe008c0218041004e000c0158001034a007420f8005147a10b417b8cc902620e2c02b8054808700740118037883e00960ba8030800700ac001803080470074003891b01622332003c00101b600aa000c1cd000a001c00089070b92025c07a88b88003001c00e8005004a01dc003808d0046001400c80370086025c2c680010c2a01ea000c0190056025c00280070b1a2d74000829c80f7006400285dd1f12206430f80190cba195c0028c7906e6021418c809b05ee25b2021c037000e00ac0928018806f01ec011832905aa001c0468019006e18542e0807b000a1c142e48eeb1b220064015800503623494746892112d500de0188023003a210c03d8005000e01bc0464023800e00740028023004b1c8401b851102de2492011c077000e023400c80430c2a00140128005000e008c2c6808d0032197432b80430e0a00ac03d80e7116620441c0842b1b221f6c04e83b480470064003808d0cae010c30a85c1000a1c14015801d01023bac03d8d9101ea22cc1c0802302020ecc5a989b280f7001c07a88b68087010c03bc00700f60232021c007011a001432a803100ee163405180a9004b010c0128b5c8153006401886550c361774046800500560074344869302ce271446c811111bd028e003808d000a007434480e70d2622dc45983811b650236002816f123501de32a80070032195c32e808100ee006430d80050e0a00ac00e81b90c4a1a243678693092a36cc0b3874503c63c243e387bf08062c841ab8a2d11a5020604b8043011a234a03bc655000a00ac00e86890d26059c6d0856301ea01da003c01d0102001c49e800701ea22e416f88ee814303d435e4007800e0074040c0310a220fb203bc8c3102e22f2012c02b0a7214cc00c8657050622343e340078146001c1d8801d0161001e0548025000e3212012c0f51021001e0408007004a008c03b40259ab60062011c02b0a7214cc00c85c1000a1c143e387db0f761efc01280530dba0c0c182876b1ada006430a800500561f141ff890f065a2954011812e800f020405480050056006438280770a6614e4003861b00f6195c632859501ea04ac05088bc80a71ffc0954025805600140d785950049001e01580770a6614e400280190f8a1c1403d865718ca1f1c2ca87bb0f7e100c003890f16420d5a003c7cd0f4e1e7c00287050032319400380530db21794011813080a7001402983910f5636ca029c00500560064080896b00a604c2003c00500560064382801d016a083400381e1125502d600280190bca2b9436c85c501fa384c11c8391066502a600e8157008602343c340a3803a055c16c408181ea0734543407d81e6038442e407796ba0012034c307119901660b1894e80970164474404596ba282c230402b8062007400c81b900561424022862f00d20c746f483fb07c20fc4025868d01ba0f62025c5c10c2a29540fe8e9d04bd0116022802b0062030c02580ef000a01dc20380810c4a01f405183811c4e0bac6d94081800a1c1404089c90145020634b88c3070202aa03ec0050d2e22e45e64077800a2e1403b85631bba2d1a03bc4bd0a12102449b407181de22da025c077008a234c01580c301de20744838005003201f445b40458056142400e8031037201143178069114203741098de8808b00ac12b84d7003a03bc1948077006206e40618019080e0e3c0898697008a189430f804b048a263c09a8346808b095c1948123000a00640f58ec30a1636ac66b8045056e1d0c0da402b8186001403b801d006206e42c6802b081a129c3178071010202a405a80b70b1a116c1058381024102d605a80048153001448888d317aa23b2040c62f094e1034002858d003a06e404080a9016b02d405bc0c501e902d600280190c2a1704382820b19160e046d986930d2a1b2432a87250bc20f6c2898465078502a600280190102170426b88d3015222dc07a88ed0e0a0e2c18080b48153234c48380190c2a00142e08eeb00f901c6018802b0c5e141c253800500ee163400e81b901860ca403880c9012e02dc46188b9015201ba064c031018601dc0158071065218bc28384a7003a06e448389110152210c08588b68153001438280190b821854047842f07c229542f086550cae197436486931b6617e43a281df0ae214ac15a40718a0e007425e807116ce0ab2038c507094e00142c68071012e)) (q (ReplayFast.packedGroup 6 0xf427e80db000e0bc457f843d0056003c25483a319d61072015cf6106bd009e21e8ca6804b06040184023846237ec4814019888604e2008c6e1001b1b9c37780551e75001e0ae80f3014203847434005800e03bc00280070282064c27140058032004400280310c4a0032002c011000e001418b8023132605040124023800a0c5c01184e3004b1114003809108e218940c485d10c0600ec20384bd1776018406e83148047001c0ac833b1659006600c8006800b001c07780048023001c008801983060504003400591720012008c13f127a235400380ef117200ac49c400d83020062003c007001a05242388030800f0034011801110b600340128097000e241a012c011127a22e455f8655127201040944011801a0044011c151029500460068011000a003404b80270c3e09140a48135004a04cc0a580c30c9a362c30f809102b201c40118406804f001c48d402383fe039a008c0070b1900360068023127a0194011800d127a0c1c011885b11aa003449e815101221f144948bbb0042241c00889388047008c0138065888a00340328193006101960ac812f030a12fc0ad81ef06461f3a013c023001a21bc00280971236009c1198992804f00340028023004e1114048899308e218940b3803b017e13ac2e881850952101a013c40d02b221bc04b891b1326061422180648047008c183802301020354013858c81ab01040fe80d5063e22ca06ac1fd0f8a2714020809102a2230c5dd8021004e22da040c023026e00c201cc15311a5003600688d507ae0f5466e88ee801b1c8400280810019006e0248030803302440c48471003200e400d8406801b058409f800d025e11140488135013a36f4044823f00ee0f741ec80d7080e18142ab803b01aa1bca06bc135088a024400c81310ba100360b0813f025e11140488135013a36f40af823f088612fc006854506b2035c22a4161800a058440a810d02de05da086cd0f021905de0bb88e682c32724002413f800a04fc7a34131826a024409880890c8601dc1b5415f8112046c073402b972e00aa011c13f132604fc47480230302012a011c62501221f144bb8631004504fe0028025010307f4210402b9b1604a2012cabf0caa04c2002c0050056009404040c781ee031a040c081027d031e07180c6827f04fc0ac812f0c4605ec0af8b6707ba0634225864706d502060778081027f187c0b04081812218940408189007e05ec09f81e501c61152040c07501020222000cd11000106562358000832715a40004191995600020c7c30f000106360c8800083130ce40004187843e00020c0c181000106160de8000822b0454000418387e600020bdc21b0001005600a800082f32dac0004177884a00020a5c14b000105d62b9800082e723fc00041718432000207fc0ff000104e609c800082df0884000416d959e00020b4c2730001027e04f800082cf0f04000416389ca00020b0c1730001057e1c9800081cb0394000415d8a3e00020adcb6900010566554800082af37040004153854600020a8c5270001053e693800082931bd40004147932e00020a2cc730001050e1c680008283089c000413f95a20002078c0f1000104de4c08000826b1884000413394360002098cadf000102460488000825f1ad4000412d907e0002094c8130001049621880008007000c5fe412398ae0002090c3610001017602e8000823f24cc000411b8ce20002089c5930001044633e800082172e7c0004107954e0002080cd19000103f6686800081cf387c00040db91460002068c82d0001032e712800081931e6400040c594ca0002061c82f0001030669d8000816f332c00040b599820002059c003154102c66b080008153000c44140a38006310a04ecadd0001026e1b88000811b19a400040898bd60002042c21500010206116800080f718a4000407787ea000203ac3f7000101c62f3800080df17a400040678bde000202bc5cf000101562e6800080a719e400040498c560002021c675000101061128000807f0fbc000403d8c5a000201bc9cd000100ae00288cd004a00ac271800108e21bd2015c06f116d009600280078002187c3c78172800b001400381a11199008e0db8902800f001c00280ef00022b0c00080910c422b741128dbd047e11da003c00510a6111c0038023039a232c190803e8047001c01181cd0182232a011caff03990076221844117c1001e00084b11195001600288cd0246001a006c44306b2151425f8484800f0004048862115ba08942f586b51b7a1e8411f84cd09a62d6a002c0050112001c07a801d0046000456180910c42089400685eb080e134c0334023800214f41128b2d15bd0076091800104521114048862115ba1a3c272867103ca110c25f8c8102720f6200cc001088a0244024833908e229cc01c400d800211140488621044a2b7c2f585d107ea11c4261836a800f00140448d930001001600080310122188419c8007000a11c41d782f51ca623c41604005800200c400280910c420ce43828aff0e5214c429f8537157e34a432a8c65102601d42b18d6b0b6e13ec11282a51445001e00080310122188419c8c85000e111423883af0076174417a8e53025a13ac20386550cd212a41284007800200c404886210672001c02d800d049a0a9424e400d800202bc27d85b701ea00f2003c14d01ea) (ReplayFast.packedGroup 6 0x16340168181000e1864382800f006600d404b8b851b2222e44088d290e4e198c024845b07fa01141698b9902050126002801b0302013437f84bd101613ec08c89230afa229c0c8805c806b00040028181000e00cc00d8907103a22dc55f8b5d0cc614c401a845b07fa32740124035800a00040c0804d0dfe12f440584fb0232248c2be8f7903220512019c001000a006c0c080070c3201340298113013e05bc0dc806d07c201d403783d90b7e046422d8ea71a122a72016c0010b1a008c01380971172204428e40278002241c40e810d116d008e002801b00a60484089816f0372044403b81790d8e12bc0458086801f00042c6800f003a005c000858d001e007400f820b0702025c4e78382803f000401c401d8002233404b891a80330014009c11302d6026a007c0010b1a1c84223809719ed001e00088bd012e242a000c00100260e7c018800f000e0bc40118122802700cc018800f000e01040bc80cb05e201240918027005a1b3405c806a800300cc00f800f003a0004474815106ba053c57081571bfa2fec02a80628003007c000801300610006002801d003e003c00380350062053c43780410036032c17882310f4a345424389770002092c21e806f011203242668018803b007c018801d00250146002861907fa3b6408283b8806f041468a8d1309c2042411a817f1219004e007800700360bc40918013004704f41e5401385e2003c0918023077e004a011c0071add00760028031003a1864002801f001e001c0208079003602643688b2e803b0074598800711e5007e00f8023001e239c0a788e88047007c0114035801e001c4a8814f129d008e0078031029e008c065401f8066007c00780070062010400d817901960bc40918027005a0962013c027000900ce077800e803f2bfc07a800e803b003c1ad8007147a037c641401599c20012008c977002e25d2007c011002a003c0e9801b0062004c5ac40158062003c0088015000e0e7c07f4015913a0072009c2f1000e0b8425680150d9a004c154401d800a00c4008800f000e22f4429861900360bc40b9801d006622cc00f88c307fa0414689848b19be0dcc161401f800a001c02681f4801f004400780370062005c028803500360bc400f8d8711d23d441b9831903fa2c7412e40358062006c1788d8706e62afc32a80350d8d01460028017119a0bc43828d8706e602aa01bc00f006200140088017000e006c178805b006e2334014805911d2041430c83fd05f23a945804037800e014455f86550d8e1a4c4e4803680a3001400388bd10a622cc1fe8d1309161d0c2504037800a23646a58cd6801f01440088031002e003c494897700360bc402f400f80a200c401b80570022006c178805b0022005c7a3801109f6003a02dc00701fe019431c400f800a1c14003805b0c32017c39483d307a214c4737800e80b7247c414807e80af0044018805b0036015a032c005023a0234137405f8e0a1ca455f8d2908d2195436386930e8a1d1c289817f1285014600280370062001c02f80511291017e00280110062017c028c619022604841f084950836014404d405f800e04844e4831b095a034a01bc01111860014003804d0062006c00b88cd0e0a00dc02f80eb0e5214c427d84bd157e248c2fe8655019a288c5bc84f080bf016c02bc4fb097a02bc49185b7050a15f402b805d810a051201bc0050062005c00d8007009a014c04f8a230d26233438287450ac60a3a015c20513950046015801100e200aa017c0e700cd00ae015801f005601740188005000e006c178802f0f4a121c574402f800a001c00d82f107961e94241836c8057017401b802f006200ac0b2853d165e1cb4381865501d200542b18d7e805f00dc018805d073e001c00d82f1079600bc04a4037913a00dc02e88cd116600144658007117a18644298811117222d40f3830118a6343c69486550cc61f6c00a87e50fe61254193857b035e22fc1c38235066100de02f802b006e33344c9403780a6001c00d816f024200dc0b184ae805700ac466405f80be017602e80650023054400380310036010c05882f1030e12dc00886cf032a12bc05e88c1067a0f2a036c057042201ba02ec065000e007c02e803100360bc4017806d00f6276c40c407b93b623bc24f890280db00140b781130136014c0bc807500d6021c739405d800a006c01882f1025a001c02688cd117a3b14461806d10fe017404e86ef158d01960328071800a001c018801b008602c417886cf08de1dfa032c89d119a1c1459788b31172053445a4063800a1164053406182d220e202ac6e50169001e01f8007007a00c4008c151008612dc0388127002100ce14f8032804f0b2c04340259d1e0c4a007c5b30b7a158c0e1895d18fe1b32003c0070049002e01f807b02e9001e0a0803b076200f4003800b001e00c4002808f199a2bfc1cf843302ba00fc1788b1301820f2c43f81d90126045a007c03f0a7a003c42a885305f20c6439681fd0caa019a007c005007e069466680cf118622cc24a810513f20952005c00f001600f40c7810a8017036c29884fd097a001c43788cd034a002c013400f801e00ee07b80e3032201040a3402b966222d2007c00f000e001427e80db007e00f401585fd016e018c060805d08f6095417884b280570b6c5d7839d073e10ec282400f8062))) (q (q (ReplayFast.packedGroup 5 0x2c2012c00f002a009400e880510b606ac29e802710be2cbc68783bb0b42273c38382d105a6125c66c88be804f004c00a804111e200e2012c01d002600cc43780151662215a00ec013000e00c4020801b028600740218d97005d00760078015003a004c47b801b004a06ac49e895116320b3c16882bb03f609f447440258076004a00ec00f002600cc00a88f70356001c1da837306f5005607a8013802600dc013801510b620144298cc716aa14fc01240158002001401b8027001e1c8400e8007012e282c22382cf0866138c00d8181162222f40c5817306e61864461835309be13a41fe86930ac6005201bc01d001e00a404b8068804f001400e8013001e001c013809710b6138c0c0804d10be07d430c886507fa34a42308b54804f0014009801d000e22e427181811a52013445e81f50c32230c1fe84610e521cb436987090cc605f200ec027003a00dc01e800709c6006c02180b10ab239e4241816d017d00f60078007012e282c16784e30146006c0588559010500de013801d0a2202c42714027804e216c0098805021a214a013c013001e025c45c881103e622d2009c001000a00f40138037000e138c0c0885f031618640098864807b00040078027012e00dc00384e3030222f40c58019118500de01b803d003900e601f8038807b003c0a8813b004205a400384e30162365c0b78113013e03f408f4039807a019a01bc027001e23dc6668852806b044c08781208033001430c8018803b0074437402789c6009c029801b00da01f2013c4e300a6003c00d806d0149008e0008171018d003e002800112322164003800f0302013448581f51222008c4698027116e000400384c8804f00045e04023800200141fe8619103a014401b400f801e008c013402d800224640a880430162049c01c8d770866065424180bb020204540f682748047000448c802312360544016815503ad009e000800f006a009c48d40358002246428880b0804f03d4013400f8002001448c81b902de006c0078053000e04440b1811b00de013448581e50b7e00d448d802303ea1b1c48e8910806b00040c3891880470004124400f80022464029801b00da154a003c0310002003c0c08017000e010400d8023006a012a011c0070036008a01ac0f9018d008e0008abf0caa041c063400f8002001c2c6800f006a000400d8023008a03c40634045800206c449e80c701ea05ec4a8812b163203ec16889cf03f60dcc52588e8806b00040078007005a246a019c42900c100b600081431aee02c2007c00715fe03d2003c0010b1a001c00e8017069a00042c68007003a005c45b80b101b21442003c001000a) (ReplayFast.packedGroup 4 0x5bc0378077001a00644bb84ff14ed002600180ef0011003e4e480468013000400184e3039a1c84004800f1392004c46980e50389003e000807300050026004800e802b000400181411215004e5978b190daa0c641448d98802300040278002801314f40d58d0f165e273c1dd85a10e0e02b41578d9913de118c004400f80020924003c1cd000700140078003003a00a4402885b000e00444368181009a217c0fa8865002a005c42a8013001e001c1594017800a331c69483e91ec606640d38451117e1ddc29f87288023001400e80030026008c42f8619000a004c011885f000e01340fa886507fa00d44364003800a003c00a8003004200740098007021601340fa82b3034600c40088017177e23a2001c001000a007400a800f0346000c0188181185e001c0c5802516220dcc1dd82cf00260104159801b028605cc1a981e506b213a426c80c50d26195439383370da2335c46f4025801e004c003891f07d20acc46c4003800a004c019801d0046000c003804d03ea25dc00782b30049000e002800f002a0074003801300462c4466381a3185e01340fa82b3004e000c3858a6718620a044db853f11be18dc0544003800a186466388ef11f223441fe87770005009e20988f2804b240c4748f3f1db1007600e802510de004c43681431cf2)) (q (ReplayFast.packedGroup 2 0x138c0028009008602c429881ab00361f8c1dd40098016001400488cd108e24f474789030056260a002c0010006001400584e30012005448d80b10282006c30c802d0166007c2ac80bf04ae1a4c6b3400b8016138c04f8113024a01dc0c3800c80170014001800109c6002c026800901a2254400d809f0226) (q (ReplayFast.packedGroup 1 0xc27180dd000e0d240728f46800f000c00d80dd01da064418d86d50e4e0c7c32a81fd00dd001600282708003000c000800f116d001600180ef000e) (ReplayFast.packedGroup 0 0x80ef0005000600280010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,Z871,Z1788,Z2632⟩,⟨⟨(R u7 Z315 7),Z3968,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1080,Z1957,Z2796⟩,⟨⟨Z499,(R (R Z4061 u56 56) u93 93),Z499,Z499⟩,(R u57 Z1248 57),Z2254,(R Z3050 u124 124)⟩,⟨⟨(R Z728 u143 143),Z4151,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1560,Z2412,Z3382⟩⟩,⟨⟨⟨Z35,Z3911,Z35,Z35⟩,(R u84 Z903 84),Z1850,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z338 7),Z4005,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1124,Z2049,Z2834⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,(R u74 Z1320 74),(R u37 Z2294 37),Z3158⟩,⟨Z769,Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z948 84),(R u37 Z1879 37),(R Z2722 u181 181)⟩,⟨⟨Z386,Z4024,Z386,Z386⟩,(R u71 Z1165 71),(R u121 (R u106 Z2100 106) 121),Z2897⟩,⟨⟨(R Z597 u92 92),Z4101,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1388 u92 92),(R Z2351 u42 42),Z3226⟩,⟨Z791,Z1646,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨Z182,Z3949,Z182,Z182⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1907 37),Z2772⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4043,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,Z1217,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z4123,(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,Z1541,Z2379,(R Z3262 u128 128)⟩,⟨(R u1 Z819 1),Z1712,(R (R Z2562 u58 58) u178 178),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3897,(R u1 Z17 1),(R u1 Z17 1)⟩,Z883,Z1814,Z2642⟩,⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1089,(R u37 (R u7 Z1973 7) 37),Z2801⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u57 Z1254 57),(R u106 Z2262 106),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z740 71),Z4156,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1565,Z2420,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,Z1857,Z2685⟩,⟨⟨(R u7 Z342 7),Z4011,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2055,Z2841⟩,⟨⟨(R (R (R Z568 u10 10) u44 44) u140 140),Z4087,(R (R (R Z568 u10 10) u44 44) u140 140),(R (R (R Z568 u10 10) u44 44) u140 140)⟩,Z1341,(R u101 Z2316 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z773,(R Z1600 u93 93),Z2466,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z405 1),Z4029,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1172 71),(R u106 Z2148 106),Z2908⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,(R Z1392 u92 92),(R u106 Z2361 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z798,(R Z1656 u128 128),(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3954,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1027,(R u37 Z1913 37),Z2780⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4048,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,Z1222,Z2205,(R u121 Z2940 121)⟩,⟨⟨Z692,Z4129,Z692,Z692⟩,Z1545,Z2386,Z3319⟩,⟨(R Z833 u145 145),(R Z1737 u42 42),(R Z2589 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z891 84),Z1822,Z2646⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),Z2805⟩,⟨⟨Z523,Z4071,Z523,Z523⟩,(R u121 Z1276 121),Z2276,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2434,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1866,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z362 71),Z4016,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),Z2060,Z2855⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4091,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3193⟩,⟨Z777,Z1614,Z2474,Z3610⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R u84 Z1000 84),(R u101 Z1895 101),(R u101 Z2746 101)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4034 u93 93),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1184,(R u106 (R u74 Z2158 74) 106),(R u57 Z2923 57)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4112,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R Z1470 u30 30) u157 157),(R u106 Z2367 106),Z3253⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3690⟩⟩,⟨⟨⟨Z267,Z3959,Z267,Z267⟩,Z1050,(R u101 Z1934 101),Z2786⟩,⟨⟨(R u74 Z483 74),(R Z4052 u93 93),(R u74 Z483 74),(R u74 Z483 74)⟩,(R u84 Z1226 84),Z2218,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z713 7),Z4141,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1551 u93 93),Z2394,Z3327⟩,⟨(R u65 Z847 65),(R u106 Z1753 106),Z2594,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3907 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R (R Z1843 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4001 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1116,Z2026,Z2824⟩,⟨⟨Z535,(R Z4075 u56 56),Z535,Z535⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨Z761,Z1579,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3926,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z940 u20 20),Z1870,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z367 71),Z4020,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z2888⟩,⟨⟨Z577,(R Z4095 u56 56),Z577,Z577⟩,Z1378,Z2343,(R (R Z3207 u122 122) u128 128)⟩,⟨Z785,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2485 u128 128),Z3633⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3945,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1009 84),(R u101 Z1901 101),Z2760⟩,⟨⟨(R u74 Z467 74),Z4038,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1210,Z2183,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4118,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,Z1537,(R u106 Z2372 106),(R Z3258 u128 128)⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),Z2541,Z3704⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3964 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1938 101),Z2792⟩,⟨⟨(R u74 Z487 74),(R Z4057 u93 93),(R u74 Z487 74),(R u74 Z487 74)⟩,(R u57 Z1239 57),Z2222,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z720 7),Z4146,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1556,Z2406,Z3353⟩,⟨(R u65 Z854 65),Z1761,(R (R Z2616 u59 59) u179 179),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,Z1791,Z2637⟩,⟨⟨(R u7 Z316 7),Z3969,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1082,Z1958,Z2797⟩,⟨⟨Z500,(R Z4063 u93 93),Z500,Z500⟩,(R u57 Z1250 57),Z2256,Z3105⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1562,Z2414,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3912,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z904 84),Z1851,Z2679⟩,⟨⟨(R u7 Z339 7),Z4007,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1125,Z2051,Z2836⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,(R u74 Z1322 74),(R u101 Z2304 101),Z3166⟩,⟨Z770,Z1589,Z2462,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3931 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z950 84),(R u37 Z1880 37),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z398 1),Z4026,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2901⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,(R Z1389 u92 92),(R Z2354 u42 42),Z3231⟩,⟨Z794,(R Z1653 u92 92),(R u57 Z2493 57),Z3661⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3950,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1908 37),Z2773⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4044,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,(R u84 Z1219 84),Z2201,(R u121 Z2937 121)⟩,⟨⟨Z681,(R Z4124 u56 56),Z681,Z681⟩,Z1542,Z2382,Z3263⟩,⟨(R u1 Z823 1),Z1724,(R (R Z2563 u58 58) u178 178),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,Z1817,Z2643⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1092,(R u37 (R u7 Z1974 7) 37),Z2802⟩,⟨⟨Z514,Z4067,Z514,Z514⟩,(R u121 Z1265 121),(R u106 Z2264 106),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z742 71),Z4157,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,Z2427,Z3390⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3916,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z909,Z1860,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z343 7),Z4012,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),Z2056,Z2843⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4088,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1353,(R u101 Z2320 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z774,(R Z1603 u93 93),Z2468,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u101 Z1890 101),(R u101 Z2738 101)⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z4030 u56 56),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1174 71),(R u106 (R u74 Z2150 74) 106),(R Z2909 u128 128)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1393,(R u106 Z2362 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z799,(R (R Z1657 u92 92) u128 128),(R u121 Z2516 121),Z3668⟩⟩,⟨⟨⟨Z189,Z3955,Z189,Z189⟩,Z1028,(R Z1931 u166 166),Z2781⟩,⟨⟨(R u74 Z480 74),Z4049,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1223,Z2209,(R u121 Z2941 121)⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,Z1546,Z2388,Z3321⟩,⟨(R u65 Z840 65),(R u106 Z1749 106),(R Z2591 u122 122),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z892 84),(R (R Z1839 u44 44) u164 164),Z2647⟩,⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1100 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z751 71),(R Z4163 u56 56),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2435,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3923,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z932,Z1867,Z2700⟩,⟨⟨(R u71 Z364 71),Z4017,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1145 7),Z2061,Z2856⟩,⟨⟨(R u74 Z573 74),Z4092,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3204⟩,⟨Z778,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2482 u128 128),Z3612⟩⟩,⟨⟨⟨Z152,Z3942,Z152,Z152⟩,(R u84 Z1002 84),(R u101 Z1896 101),Z2748⟩,⟨⟨(R u65 Z424 65),Z4035,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R u106 (R u74 Z2161 74) 106),(R u57 Z2924 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4113,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1471 u30 30) u157 157),(R u106 Z2368 106),Z3255⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3699⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1062,(R u101 Z1935 101),Z2788⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4053 u93 93),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R u84 Z1227 84),Z2219,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z714 7),Z4142,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,Z2395,Z3328⟩,⟨(R u65 Z849 65),Z1754,Z2601,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3908 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,(R (R Z1844 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,Z1120,Z2029,(R Z2829 u56 56)⟩,⟨⟨Z538,Z4077,Z538,Z538⟩,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨Z764,Z1584,(R (R Z2457 u44 44) u176 176),Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3927,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u84 Z944 84),(R u37 Z1873 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z368 71),Z4021,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R Z2086 u42 42),Z2889⟩,⟨⟨Z581,(R Z4096 u56 56),Z581,Z581⟩,Z1384,Z2344,(R Z3209 u122 122)⟩,⟨Z787,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2486 u128 128),Z3635⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3946,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨(R u74 Z469 74),Z4039,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1212,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4120,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,Z1538,(R u106 Z2373 106),(R Z3259 u128 128)⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),Z2548,Z3706⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3965,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1939 101),Z2793⟩,⟨⟨Z493,(R Z4058 u93 93),Z493,Z493⟩,(R u57 Z1242 57),(R u106 Z2250 106),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,Z2408,Z3357⟩,⟨Z859,Z1765,(R (R Z2618 u59 59) u179 179),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3895,(R u1 Z7 1),(R u1 Z7 1)⟩,Z881,Z1799,Z2639⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3970,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1083,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨Z503,(R Z4064 u93 93),Z503,Z503⟩,(R u57 Z1251 57),Z2258,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2415,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z905 84),Z1853,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z340 7),Z4009,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,Z2053,Z2837⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,(R u74 Z1331 74),(R u101 Z2310 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z771,Z1597,Z2463,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3932 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z952 84),(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z401 1),Z4027,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R Z2906 u128 128)⟩,⟨⟨Z602,Z4103,Z602,Z602⟩,(R Z1390 u92 92),(R u106 Z2356 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z795,(R (R Z1654 u92 92) u128 128),(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3952,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1910 37),(R Z2776 u56 56)⟩,⟨⟨(R u74 Z477 74),Z4045,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u84 Z1220 84),Z2202,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z684 74),(R Z4125 u56 56),(R u74 Z684 74),(R u74 Z684 74)⟩,Z1543,Z2383,Z3317⟩,⟨(R u1 Z825 1),Z1728,(R (R Z2565 u58 58) u178 178),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z885 u20 20),Z1818,Z2644⟩,⟨⟨(R u71 Z322 71),Z3975,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1095,(R u101 (R u71 Z1988 71) 101),Z2803⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R u121 Z1270 121),Z2267,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z745 71),(R Z4158 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,Z2430,Z3424⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3918,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z910,Z1863,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z344 7),(R Z4013 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2057,Z2847⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4089,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1355,(R u101 Z2322 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z775,(R Z1605 u93 93),Z2470,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z997 84),(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4032,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u71 Z1175 71),(R u106 (R u74 Z2152 74) 106),(R Z2910 u128 128)⟩,⟨⟨(R Z621 u5 5),Z4109,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1468 u30 30) u157 157),Z2365,Z3251⟩,⟨Z800,(R (R Z1658 u92 92) u128 128),(R u121 Z2519 121),Z3670⟩⟩,⟨⟨⟨Z261,(R Z3956 u56 56),Z261,Z261⟩,Z1032,(R u101 Z1932 101),Z2783⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4050 u93 93),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,Z1224,Z2214,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z707 7),Z4131,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1547 u93 93),Z2389,Z3322⟩,⟨(R u65 Z843 65),Z1750,(R Z2592 u122 122),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z894 84),(R (R Z1840 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z331 71),Z3999,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1102 u30 30) u150 150),Z2011,Z2817⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,(R Z1282 u93 93),(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨⟨Z758,(R Z4164 u56 56),Z758,Z758⟩,Z1574,Z2439,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z1868,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),(R Z4018 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),Z2064,Z2858⟩,⟨⟨(R u74 Z574 74),Z4093,(R u74 Z574 74),(R u74 Z574 74)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,(R (R Z3205 u122 122) u128 128)⟩,⟨Z780,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2483,Z3613⟩⟩,⟨⟨⟨Z156,Z3943,Z156,Z156⟩,(R u84 Z1003 84),(R u101 Z1898 101),Z2753⟩,⟨⟨(R u65 Z427 65),Z4036,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1205 u20 20) u56 56),(R (R u106 Z2164 106) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,(R (R Z1472 u30 30) u157 157),Z2369,Z3256⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3701⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3962,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1070 u69 69) u93 93),(R u101 Z1936 101),Z2790⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4054 u93 93),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,Z1228,Z2220,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z716 7),(R Z4143 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1554,Z2401,Z3351⟩,⟨(R u65 Z851 65),(R u106 Z1755 106),Z2613,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3909,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z901 84),Z1845,Z2674⟩,⟨⟨(R u7 Z336 7),Z4003,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1122,(R Z2035 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z540,Z4078,Z540,Z540⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2290 37),(R u121 Z3142 121)⟩,⟨Z765,Z1585,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R u37 Z1875 37),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z369 71),Z4022,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R u121 (R u106 Z2093 106) 121),Z2892⟩,⟨⟨(R u74 Z583 74),Z4099,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1385,Z2345,(R (R Z3210 u122 122) u128 128)⟩,⟨Z788,Z1634,(R Z2487 u128 128),Z3644⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3947,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1018 84) u92 92),Z1905,Z2770⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4040,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R u84 Z1213 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4121,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1539,(R u106 Z2374 106),(R Z3260 u128 128)⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),Z2554,Z3742⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3966,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,(R u101 Z1940 101),Z2794⟩,⟨⟨Z496,(R Z4059 u93 93),Z496,Z496⟩,(R u57 Z1244 57),(R u106 Z2251 106),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1558,Z2409,Z3372⟩,⟨Z864,Z1773,(R (R Z2619 u59 59) u179 179),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,Z882,Z1813,Z2641⟩,⟨⟨(R u71 Z319 71),Z3972,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1088,(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,(R u57 Z1253 57),(R u106 Z2260 106),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z739 71),(R Z4154 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,Z2418,Z3386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z906 84),Z1856,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,Z2054,Z2839⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4084,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z772,Z1598,Z2465,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z402 1),Z4028,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R Z2907 u128 128)⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,(R Z1391 u92 92),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z796,(R (R Z1655 u92 92) u128 128),(R u57 Z2499 57),Z3665⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3953,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1023,(R u37 Z1911 37),(R Z2777 u56 56)⟩,⟨⟨(R u74 Z478 74),(R Z4046 u56 56),(R u74 Z478 74),(R u74 Z478 74)⟩,(R u84 Z1221 84),Z2203,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z690 74),Z4128,(R u74 Z690 74),(R u74 Z690 74)⟩,Z1544,Z2385,Z3318⟩,⟨(R u1 Z828 1),(R Z1734 u42 42),(R Z2588 u122 122),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u20 20),Z1819,Z2645⟩,⟨⟨(R u71 Z327 71),(R Z3976 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,(R u121 Z1271 121),(R Z2274 u124 124),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2432,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,Z1865,(R u84 Z2692 84)⟩,⟨⟨(R Z360 u136 136),Z4015,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1137 7),Z2059,Z2850⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4090,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1358,Z2325,Z3192⟩,⟨Z776,Z1606,Z2472,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z999 84),(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4033,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1182,(R u106 (R u74 Z2156 74) 106),(R Z2911 u128 128)⟩,⟨⟨(R Z625 u5 5),(R Z4110 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1469 u30 30) u157 157),(R u106 Z2366 106),Z3252⟩,⟨Z801,Z1659,(R u121 Z2523 121),Z3689⟩⟩,⟨⟨⟨Z264,Z3958,Z264,Z264⟩,(R Z1049 u5 5),(R u101 Z1933 101),Z2784⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4051 u93 93),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,(R u84 Z1225 84),Z2217,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z710 7),Z4140,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1550 u93 93),Z2392,Z3324⟩,⟨(R u65 Z845 65),(R u106 Z1752 106),(R Z2593 u122 122),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,(R (R Z1842 u44 44) u164 164),Z2650⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1104,Z2022,Z2819⟩,⟨⟨Z531,Z4074,Z531,Z531⟩,Z1288,(R u37 Z2284 37),(R u121 Z3132 121)⟩,⟨⟨Z759,Z4167,Z759,Z759⟩,Z1577,Z2450,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u20 20),Z1869,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z366 71),Z4019,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z2886⟩,⟨⟨(R u74 Z576 74),Z4094,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2339,(R (R Z3206 u122 122) u128 128)⟩,⟨Z782,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2484 u128 128),Z3632⟩⟩,⟨⟨⟨Z159,(R Z3944 u93 93),Z159,Z159⟩,(R u84 Z1008 84),(R u101 Z1899 101),Z2758⟩,⟨⟨(R u65 Z430 65),Z4037,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1209 84),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z656,Z4117,Z656,Z656⟩,(R Z1473 u157 157),Z2371,Z3257⟩,⟨Z805,(R u37 (R u1 Z1678 1) 37),Z2537,Z3703⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3963,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z2791⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z4055 u93 93),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,Z1235,Z2221,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z719 7),Z4145,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1555,Z2404,Z3352⟩,⟨(R u65 Z853 65),(R u106 Z1758 106),(R (R Z2615 u59 59) u179 179),Z3822⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z902 84),Z1848,Z2676⟩,⟨⟨(R u7 Z337 7),Z4004,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1123,Z2048,Z2833⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨Z768,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,(R u84 Z947 84),(R u37 Z1876 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z370 71),Z4023,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2096 106) 121),Z2895⟩,⟨⟨(R u74 Z585 74),Z4100,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1387,Z2349,Z3211⟩,⟨Z790,Z1635,Z2488,Z3645⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3948,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1019 84),(R u37 Z1906 37),Z2771⟩,⟨⟨(R u74 Z472 74),Z4042,(R u74 Z472 74),(R u74 Z472 74)⟩,(R u84 Z1215 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z4122,(R (R (R Z677 u10 10) u30 30) u142 142),(R (R (R Z677 u10 10) u30 30) u142 142)⟩,Z1540,Z2375,(R Z3261 u128 128)⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1704 65) 101),Z2560,Z3743⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3967,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1077,(R u101 Z1941 101),Z2795⟩,⟨⟨Z497,(R Z4060 u93 93),Z497,Z497⟩,(R u57 Z1245 57),(R u106 Z2253 106),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z725 7),(R Z4149 u56 56),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1559,Z2411,Z3373⟩,⟨Z869,Z1787,Z2630,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
