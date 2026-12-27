import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 286727) (lf 132503030849709) (lf 12839492372788973043788) (lf 3309933)) (node (lf 3422724115) (lf 67074169061402) (lf 57181517430822) (lf 100066832859176)) (node (lf 8191210140627843104918) (lf 125358017413317) (lf 69826572574767) (lf 13893058618)) (node (lf 127005875364007) (lf 132505178579145) (lf 17114710206) (lf 15436906598))) (node (node (lf 1237127) (lf 3691405347) (lf 16980353229) (lf 12080701492)) (node (lf 12147957909) (lf 12953559221) (lf 132506789404873) (lf 100067101294636)) (node (lf 12953329817) (lf 7969930299079227113608) (lf 62129856946225) (lf 131954281152576)) (node (lf 102816082665643) (lf 50583239802900) (lf 3162383) (lf 102816082665643))) (node (node (lf 13758734477) (lf 30239925518358) (lf 53332690051105) (lf 15033491552)) (node (lf 18143619751945) (lf 140200686117039) (lf 7315742763) (lf 102266661453876)) (node (lf 24741763391523) (lf 7315529805) (lf 8187953202) (lf 15302459464)) (node (lf 8707655931444491223180) (lf 123709622493337) (lf 3244321) (lf 8707655931444491223180))) (node (node (lf 3288473609) (lf 16711688373) (lf 1013430876934635680) (lf 100065759117336)) (node (lf 14832378011) (lf 4362469408) (lf 139104127639781) (lf 12214362166)) (node (lf 125905692598437) (lf 647239) (lf 8389607532) (lf 16912449615)) (node (lf 1450033) (lf 8255168603) (lf 3227975) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 132503030833321) (lf 139103053766869) (lf 3342703)) (node (lf 3025491222364862709779) (lf 104466222637226) (lf 62129454243913) (lf 109962437656616)) (node (lf 35736342700049) (lf 113263121064070) (lf 110620845065368920025317422) (lf 126456320278586)) (node (lf 26940786663461) (lf 132505178546321) (lf 3187075) (lf 17047519358))) (node (node (lf 22541666164741) (lf 1482805) (lf 8523620447) (lf 12483354682)) (node (lf 1237015) (lf 16980123837) (lf 132506789388489) (lf 109962706092076)) (node (lf 15101075617) (lf 630851) (lf 508966138500743216) (lf 13422362691)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 3293455) (lf 1053937981860438178))) (node (node (lf 385041) (lf 12953510069) (lf 53332622835744) (lf 15436144742)) (node (lf 17593863929864) (lf 140200551866551) (lf 16040943787) (lf 12080242740)) (node (lf 24741763391493) (lf 7315496973) (lf 8523849851) (lf 138551887888456)) (node (lf 1433647) (lf 136904298930377) (lf 3227941) (lf 1433647))) (node (node (lf 10805715085) (lf 12953395353) (lf 1925351) (lf 109961363914776)) (node (lf 990895282853200020) (lf 869299194305052832) (lf 132507057823949) (lf 116560447045686)) (node (lf 1368103) (lf 1695943) (lf 16980476092) (lf 15302557780)) (node (lf 62126769446959) (lf 14967070875) (lf 3244363) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 132503030800529) (lf 139103322218709) (lf 3219847)) (node (lf 46732801122323) (lf 106115557187757) (lf 57731273269289) (lf 123156577386536)) (node (lf 10625612834976808763408) (lf 44535120453701) (lf 132507192058031) (lf 12885450816)) (node (lf 468396903785332744) (lf 696403) (lf 3260675) (lf 139653412798566))) (node (node (lf 79791760533807327459983364) (lf 29140413874196) (lf 105785658228184424664121374) (lf 1105987)) (node (lf 3691192343) (lf 16980091053) (lf 128108474212521) (lf 123156845821996)) (node (lf 2617548835) (lf 876635) (lf 1085498367919587536) (lf 15435874371)) (node (lf 59926403964965) (lf 6376022039) (lf 3211543) (lf 59926403964965))) (node (node (lf 1187975) (lf 12953510057) (lf 123710025179345) (lf 16644104312)) (node (lf 7969714099905612644488) (lf 140200551833759) (lf 68727060930637) (lf 15302295604)) (node (lf 10773132750418740527108) (lf 14027432077) (lf 8523833451) (lf 15033172047)) (node (lf 7449468967) (lf 1117015867454554312) (lf 3309863) (lf 7449468967))) (node (node (lf 11879456905) (lf 864791196094234776) (lf 15638241477) (lf 15302066200)) (node (lf 2214846491) (lf 1613893) (lf 132507057627309) (lf 131953610063926)) (node (lf 56628003282983) (lf 62128917192781) (lf 139104060407996) (lf 138552693194836)) (node (lf 35737416605713) (lf 68725987057755) (lf 3178833) (lf 35737416605713)))) (node (node (node (lf 188423) (lf 3959857203) (lf 16980386013) (lf 11275395112)) (node (lf 46732801122309) (lf 139100906021045) (lf 66527500509225) (lf 136350717116456)) (node (lf 15100813471) (lf 119311039013063) (lf 8855513644349823500462) (lf 116561118134336)) (node (lf 32438613270563) (lf 679955) (lf 3178761) (lf 139654620758136))) (node (node (lf 756688309946753158) (lf 103366241058964) (lf 140202699612319) (lf 1695879)) (node (lf 100065759912070) (lf 140200686117051) (lf 9150634525732254580904) (lf 136350985551916)) (node (lf 1351843) (lf 1925339) (lf 1085497268139327664) (lf 17046683715)) (node (lf 95119232770189) (lf 5503500310) (lf 3277083) (lf 95119232770189))) (node (node (lf 1433735) (lf 16711606441) (lf 8302034753247350751392) (lf 17046757502)) (node (lf 14698143899) (lf 1581121) (lf 13429788191944845393964) (lf 138550545711156)) (node (lf 99517413499043) (lf 15906611405) (lf 8255135803) (lf 15436734566)) (node (lf 16040452267) (lf 1794139) (lf 3260721) (lf 16040452267))) (node (node (lf 14027202705) (lf 1116998272785121432) (lf 1892455) (lf 138548666662936)) (node (lf 12819112095) (lf 125907840344261) (lf 139104127393965) (lf 105565599039546)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 8523825246) (lf 131956428636256)) (node (lf 62125695639569) (lf 68725987057741) (lf 3342685) (lf 62125695639569))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 123709890978005) (lf 3211631)) (node (lf 5570207763) (lf 549471593488007194) (lf 1071984270166769830) (lf 102265856147496)) (node (lf 1318945) (lf 125358554316997) (lf 69826438324327) (lf 116560715481146)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 17114579134) (lf 16107995248))) (node (node (lf 1368199) (lf 3691405331) (lf 1826911) (lf 12214255623)) (node (lf 14295441557) (lf 139101174472885) (lf 136904835915977) (lf 102266124582956)) (node (lf 15100813465) (lf 8560226109437932765320) (lf 508967238281003088) (lf 136352327729216)) (node (lf 102815948431523) (lf 46734747664404) (lf 3211535) (lf 102815948431523))) (node (node (lf 112161729937549) (lf 3691298838) (lf 53332689952801) (lf 1867783)) (node (lf 17593863946260) (lf 140200686117023) (lf 8255299691) (lf 105565196386356)) (node (lf 29139809902627) (lf 6241755205) (lf 2039929) (lf 126457259802696)) (node (lf 8707709976289488486540) (lf 136903762026697) (lf 3277089) (lf 8707709976289488486540))) (node (node (lf 5435957257) (lf 12148088985) (lf 1892581) (lf 102264782405656)) (node (lf 10403094669) (lf 4362469408) (lf 130307900350637) (lf 109963377180726)) (node (lf 125906229469349) (lf 778319) (lf 8389607516) (lf 16913129596)) (node (lf 26941189365801) (lf 6376087579) (lf 3342663) (lf 26941189365801)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 14832853205) (lf 3252619)) (node (lf 1220629) (lf 104466222637210) (lf 62129454243881) (lf 11274936360)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 132507192090855) (lf 131953878499386)) (node (lf 26940786663433) (lf 132506252353681) (lf 3195139) (lf 131956831289446))) (node (node (lf 22541666230281) (lf 29140480991253) (lf 6510338079) (lf 12885426183)) (node (lf 30238247673875) (lf 12685058221) (lf 132506789388457) (lf 11543371820)) (node (lf 123705863905425) (lf 876623) (lf 132507192107217) (lf 14227767363)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 3326223) (lf 1053944579064422562))) (node (node (lf 647185) (lf 12282405033) (lf 53332488618016) (lf 16107044871)) (node (lf 14563877013) (lf 140200551866543) (lf 1941613) (lf 13893009460)) (node (lf 29139809902597) (lf 14027432133) (lf 8389615723) (lf 139651399532616)) (node (lf 3288719403) (lf 123709622395033) (lf 3309861) (lf 3288719403))) (node (node (lf 11879456909) (lf 16711688361) (lf 1892515) (lf 10201194520)) (node (lf 990895282853200012) (lf 565315) (lf 132507057823917) (lf 123157516910646)) (node (lf 25841275035683) (lf 1827023) (lf 16980345020) (lf 126458065109076)) (node (lf 35737416605737) (lf 122060556427418) (lf 3260747) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 132504104607889) (lf 15101305045) (lf 10200743943)) (node (lf 29138736029701) (lf 12953559227) (lf 66528037642313) (lf 15302197288)) (node (lf 10625756950164884619280) (lf 57729796874309) (lf 140203907735727) (lf 109964048269376)) (node (lf 468400752277372936) (lf 6107603027) (lf 3285391) (lf 136355548954736))) (node (node (lf 110511187435657) (lf 3557064724) (lf 140202833862875) (lf 13422362631)) (node (lf 3691241495) (lf 106115691405495) (lf 136905372803273) (lf 15302230060)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 1085498367919587504) (lf 16107044931)) (node (lf 59926672416805) (lf 6375923735) (lf 3227927) (lf 59926672416805))) (node (node (lf 1302673) (lf 12953510041) (lf 123709890961617) (lf 16912449543)) (node (lf 1269787) (lf 7084410014100092207262) (lf 68727060930605) (lf 126455917625396)) (node (lf 95119098552483) (lf 14832738501) (lf 8523833435) (lf 1867855)) (node (lf 12819243183) (lf 1008925627771322520) (lf 3309867) (lf 12819243183))) (node (node (lf 14026940553) (lf 1116998272919437480) (lf 15369543845) (lf 126454038577176)) (node (lf 2214846487) (lf 46734412161093) (lf 139104127590605) (lf 136351656640566)) (node (lf 56628540153895) (lf 53331750395921) (lf 2089087) (lf 139652204838996)) (node (lf 62126769446957) (lf 68725718605909) (lf 3178845) (lf 62126769446957)))) (node (node (node (lf 319495) (lf 3557187619) (lf 139103053717709) (lf 11543085063)) (node (lf 10182836929063844724740) (lf 12685107373) (lf 132506789404901) (lf 138549740404776)) (node (lf 123705863954585) (lf 119311039013061) (lf 9372026984762365821102) (lf 123158187999296)) (node (lf 58827831861283) (lf 1744981) (lf 3211529) (lf 139654889193596))) (node (node (lf 1207006482650996740) (lf 1499191) (lf 1008928926708908190) (lf 14227767303)) (node (lf 1253401) (lf 106115691372719) (lf 9150666052579047833768) (lf 138550008840236)) (node (lf 1368227) (lf 128657491869900) (lf 1007699) (lf 13422420040)) (node (lf 130303739076749) (lf 6308806678) (lf 3326235) (lf 130303739076749))) (node (node (lf 1433759) (lf 16711606425) (lf 1013431976714764448) (lf 92369177608216)) (node (lf 14698373275) (lf 4362469408) (lf 132507057873125) (lf 139650057355316)) (node (lf 125905692565667) (lf 15906480269) (lf 114248139091603012690067514) (lf 16107044943)) (node (lf 12819226791) (lf 6376104027) (lf 3350935) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 1531963) (lf 61029808136231) (lf 139648178307096)) (node (lf 12819095707) (lf 125908377215173) (lf 1957999) (lf 12482797626)) (node (lf 88859811120685952352403462) (lf 101553901283135817486237712) (lf 8523726942) (lf 136354475212896)) (node (lf 62126769446929) (lf 68725718556749) (lf 3318163) (lf 62126769446929))))) (node (node (node (node (lf 1335431) (lf 132504104607919) (lf 139103322218715) (lf 3285391)) (node (lf 1812127763) (lf 549471593488007194) (lf 1908841) (lf 105564391079976)) (node (lf 35736342749209) (lf 6912811079) (lf 69826438324271) (lf 123157785346106)) (node (lf 8486285992611741450374) (lf 132505178579089) (lf 140203706269886) (lf 16644866168))) (node (node (lf 1630343) (lf 3959840803) (lf 6510338139) (lf 12214919222)) (node (lf 117110136316053) (lf 12953559213) (lf 136904835915945) (lf 105564659515436)) (node (lf 12953329809) (lf 8560262138234951729288) (lf 508967238281003056) (lf 138551351017536)) (node (lf 129204227498147) (lf 50583239688212) (lf 3244303) (lf 129204227498147))) (node (node (lf 139271) (lf 12819292327) (lf 53332622934096) (lf 1867911)) (node (lf 13745371906056) (lf 105015911309487) (lf 16040960235) (lf 12080144436)) (node (lf 29140078338083) (lf 7315497029) (lf 16712016089) (lf 131954818023496)) (node (lf 8707709974640019669132) (lf 119311307448473) (lf 3326241) (lf 8707709974640019669132))) (node (node (lf 3288604689) (lf 16711590057) (lf 1925349) (lf 105563317338136)) (node (lf 10805747853) (lf 12953575613) (lf 139104127639725) (lf 12214460470)) (node (lf 125906229502117) (lf 909391) (lf 8389492828) (lf 17046683727)) (node (lf 35737416622125) (lf 14967087323) (lf 3162443) (lf 35737416622125)))) (node (node (node (lf 4630585349) (lf 132504104607917) (lf 16980353243) (lf 3187075)) (node (lf 29138736029715) (lf 855787295844155546) (lf 66527500755017) (lf 13892911144)) (node (lf 53330676293657) (lf 126457663250566) (lf 140203907735787) (lf 138550948364346)) (node (lf 216195324652584968) (lf 8855378520966094717072) (lf 3227907) (lf 136354877866086))) (node (node (lf 40134926016521) (lf 3557179428) (lf 8523604059) (lf 12886007872)) (node (lf 1677910035) (lf 139100905971885) (lf 136904835899593) (lf 13892943916)) (node (lf 123708011454609) (lf 745539) (lf 132507192074449) (lf 15033172035)) (node (lf 1417261) (lf 120960776315028) (lf 3178773) (lf 1417261))) (node (node (lf 253959) (lf 12282405017) (lf 123710025212121) (lf 16107233392)) (node (lf 10805780617) (lf 140200551866527) (lf 68727060930667) (lf 116560312827956)) (node (lf 29140078338053) (lf 14832771277) (lf 8389615707) (lf 14227767375)) (node (lf 3288719399) (lf 136904298930329) (lf 3326245) (lf 3288719399))) (node (node (lf 14026940557) (lf 16711688345) (lf 1925283) (lf 116558433779736)) (node (lf 990895282450497676) (lf 581699) (lf 139104396091597) (lf 15302311990)) (node (lf 30239321546787) (lf 1958095) (lf 139104060407996) (lf 131955623329876)) (node (lf 26941055115281) (lf 1810525) (lf 3293515) (lf 26941055115281)))) (node (node (node (lf 1105927) (lf 8855301943827497287824) (lf 139103322218701) (lf 10201653272)) (node (lf 46730922074117) (lf 103916399665325) (lf 66528037642281) (lf 126455112319016)) (node (lf 10625756967207516225552) (lf 468414498119122952) (lf 140203773485231) (lf 12885549120)) (node (lf 468400752277356552) (lf 5704933395) (lf 3326211) (lf 138554572243056))) (node (node (lf 110512261177481) (lf 12685058197) (lf 123710025195679) (lf 13422878792)) (node (lf 84022336846697872777953286) (lf 106115691405487) (lf 136905372803241) (lf 126455380754476)) (node (lf 3422855203) (lf 1794253) (lf 1085498367919390896) (lf 16643981379)) (node (lf 216197523944275980) (lf 6308905030) (lf 3277079) (lf 216197523944275980))) (node (node (lf 1433745) (lf 16711688375) (lf 123709622460577) (lf 16912539772)) (node (lf 1270064574955216914) (lf 9371810785588751483038) (lf 68726792233005) (lf 131953475846196)) (node (lf 99517145063587) (lf 15906480325) (lf 8523833403) (lf 1867983)) (node (lf 16040468655) (lf 1117015867454554264) (lf 3326251) (lf 16040468655))) (node (node (lf 11879587985) (lf 1116992775226982552) (lf 130307766132933) (lf 131951596797976)) (node (lf 6375612447) (lf 46734143692805) (lf 139104127590573) (lf 138550679928886)) (node (lf 56628540137507) (lf 62128917192777) (lf 69827176546398) (lf 15302656096)) (node (lf 35737416572945) (lf 53332555767885) (lf 3195229) (lf 35737416572945)))) (node (node (node (lf 581639) (lf 3557187603) (lf 14832804045) (lf 11543830572)) (node (lf 10182981044251920580612) (lf 139100906021037) (lf 136904835916005) (lf 139649252048936)) (node (lf 123708011454623) (lf 128107668971721) (lf 9372022478413690945710) (lf 15302393920)) (node (lf 10994736874783114616866) (lf 51132995624981) (lf 3178765) (lf 10994736874783114616866))) (node (node (lf 11611021453) (lf 3691397158) (lf 1144037465621381278) (lf 14228185172)) (node (lf 18143619768341) (lf 106115691372703) (lf 1925227) (lf 139649520484396)) (node (lf 1400995) (lf 5436448837) (lf 1007667) (lf 116561655005256)) (node (lf 6936768500368374268044) (lf 123709622493385) (lf 3178785) (lf 6936768500368374268044))) (node (node (lf 927837191354318982) (lf 12953493673) (lf 1013431976714698912) (lf 94568200896536)) (node (lf 119859250970779) (lf 532528) (lf 139104396091627) (lf 102266795671606)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 2072701) (lf 16643981391)) (node (lf 16040452263) (lf 6241869907) (lf 3178821) (lf 16040452263))) (node (node (lf 1543675923) (lf 67074169126954) (lf 60480119693382) (lf 94569274638376)) (node (lf 14966579355) (lf 125908377247941) (lf 69826572574827) (lf 109963645616186)) (node (lf 127004935774371) (lf 101553901350691461298487312) (lf 140203773386943) (lf 138553498501216)) (node (lf 91882494582086001678942224) (lf 12839366271999406669900) (lf 3342687) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1327238) (lf 97318390276241) (lf 15101305051) (lf 3309935)) (node (lf 3422740499) (lf 855787295844155546) (lf 66528037642343) (lf 11274838056)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 69826438291503) (lf 15302344762)) (node (lf 1384489) (lf 132506252353737) (lf 3162371) (lf 16913301628))) (node (node (lf 1122313) (lf 3959840787) (lf 69825498701915) (lf 12482723847)) (node (lf 14295670933) (lf 139101174472877) (lf 136905372803301) (lf 11543273516)) (node (lf 15100813457) (lf 8560262142083443769480) (lf 508967238012370992) (lf 139650862661696)) (node (lf 129205167038635) (lf 121510599237829) (lf 3260687) (lf 129205167038635))) (node (node (lf 253969) (lf 104465886920854) (lf 53332622934048) (lf 15435874311)) (node (lf 17593863946248) (lf 105015911309471) (lf 1941739) (lf 109963242962996)) (node (lf 29140078370853) (lf 7315628109) (lf 16712007896) (lf 136352864600136)) (node (lf 8707709976289488437388) (lf 136903762026649) (lf 3178789) (lf 8707709976289488437388))) (node (node (lf 5436088337) (lf 16711590041) (lf 1876131) (lf 10201096216)) (node (lf 14832607393) (lf 12953575585) (lf 139104396091621) (lf 13893025846)) (node (lf 1026915284316102818) (lf 1712335) (lf 16980476124) (lf 123159530176596)) (node (lf 35737416622121) (lf 14832853147) (lf 3195211) (lf 35737416622121)))) (node (node (node (lf 2483200005) (lf 132503030833297) (lf 123709890928845) (lf 3195259)) (node (lf 46730922074131) (lf 103366643761306) (lf 66527500754985) (lf 116559507521576)) (node (lf 53330676293649) (lf 1646665) (lf 140203907735783) (lf 139650460008506)) (node (lf 468400752277372964) (lf 8855446076609906966672) (lf 3252619) (lf 138553901154406))) (node (node (lf 40134926082057) (lf 3557179412) (lf 8523603999) (lf 548871)) (node (lf 30238650343447) (lf 16980091061) (lf 136904835899561) (lf 116559775957036)) (node (lf 1335331) (lf 876611) (lf 132507191877809) (lf 1867843)) (node (lf 59926672416811) (lf 120960574849172) (lf 3277077) (lf 59926672416811))) (node (node (lf 9961593105864873607174) (lf 16711606453) (lf 123710025212113) (lf 16643981319)) (node (lf 14563942553) (lf 140200551833775) (lf 68726792478765) (lf 123157382692916)) (node (lf 10773096719422698307588) (lf 15906513101) (lf 8389615675) (lf 14228774996)) (node (lf 7449485359) (lf 136903761928345) (lf 3211559) (lf 7449485359))) (node (node (lf 10805715081) (lf 16711491737) (lf 128658297356450) (lf 123155503644696)) (node (lf 990895282853150860) (lf 680003) (lf 139104396091565) (lf 126456051843126)) (node (lf 30239724216359) (lf 1712209) (lf 139104060407996) (lf 136353669906516)) (node (lf 62125695672361) (lf 53332555817045) (lf 3342667) (lf 62125695672361)))) (node (node (node (lf 73735) (lf 3691421747) (lf 15101305037) (lf 11274616839)) (node (lf 46732801155093) (lf 12685107381) (lf 62129453998121) (lf 131952670539816)) (node (lf 12953329823) (lf 468418346611163144) (lf 140203773452463) (lf 13893107776)) (node (lf 8560081976655523119240) (lf 745555) (lf 3350935) (lf 138555109113976))) (node (node (lf 110512261243017) (lf 12148056213) (lf 140202833862815) (lf 1105999)) (node (lf 86871620378758) (lf 106115691405471) (lf 136904835670185) (lf 131952938975276)) (node (lf 11476967587) (lf 1925325) (lf 1085498367650955440) (lf 16912449603)) (node (lf 486415151055323172) (lf 6308904982) (lf 3195163) (lf 486415151055323172))) (node (node (lf 1302663) (lf 12282306713) (lf 1013431976714764496) (lf 17046683655)) (node (lf 12550660251) (lf 9371810785588483047582) (lf 13429734148749316948012) (lf 136351522422836)) (node (lf 125905424130211) (lf 13758931085) (lf 8255266875) (lf 15435874383)) (node (lf 12819226795) (lf 1117012018828214424) (lf 3178801) (lf 12819226795))) (node (node (lf 14027071633) (lf 1116998272919339160) (lf 1062977070777794724) (lf 136349643374616)) (node (lf 6375596055) (lf 11953832472922519257092) (lf 130307497500845) (lf 139650191573046)) (node (lf 56628540203047) (lf 53331750363153) (lf 8523825262) (lf 126458870415456)) (node (lf 62126769446953) (lf 68725987057749) (lf 3277149) (lf 62126769446953)))) (node (node (node (lf 1122439) (lf 3959873587) (lf 16980353237) (lf 12080021511)) (node (lf 10182981059645083369476) (lf 16980091067) (lf 136905372803303) (lf 98967589650476)) (node (lf 10805780625) (lf 8560262142083443769540) (lf 1974385) (lf 126456722931776)) (node (lf 96218878664867) (lf 50583239802948) (lf 3326221) (lf 96218878664867))) (node (node (lf 13758505101) (lf 3691397142) (lf 1843297) (lf 15033171975)) (node (lf 18143619768329) (lf 140200686117047) (lf 7449976939) (lf 100067638165556)) (node (lf 1351717) (lf 6241787981) (lf 679987) (lf 123158724870216)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 3211553) (lf 8707709976289488486564))) (node (node (lf 2214731785) (lf 12953493657) (lf 1013431976446263456) (lf 98966247473176)) (node (lf 10805797005) (lf 532512) (lf 132507057873069) (lf 105565330604086)) (node (lf 99517413531813) (lf 663631) (lf 68727664902236) (lf 16644694136)) (node (lf 16040583343) (lf 6241869851) (lf 3211591) (lf 16040583343))) (node (node (lf 1812111379) (lf 67074169126938) (lf 60480119693350) (lf 98967321215016)) (node (lf 14966841503) (lf 116561924391109) (lf 69826572574823) (lf 12482895930)) (node (lf 127005338443943) (lf 123709085556937) (lf 17114710238) (lf 139653010145376)) (node (lf 106114751783085) (lf 12839492374438441861196) (lf 3195245) (lf 106114751783085))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c01c436786ce0e321c7c367071d02de01080b6830b008c0c2451986da14620c1c023030510ee1b6851a86d70dac21d443d86d610f2264c36d0a3902e601080b883b30764264491f907610dc2c2891f08b9250e45a856292830e4405883b68b4f169c027493f87ee158a49ec21d0436052c2c6493b812e1f2240ac097045d162e2c58002886b05cc0c84101886a04023edc7db01d101d603a8814927310cc2c145878006053c2c3860d0b8d24de40e8219045e0e7449ac54f04321502499c217114d14be21b845d0a5e1612100c20f04020172498c0d50505180e048858e8bcf04e400344f787ee2072271c4f709c60cea2ecc3330a12179c30886028b87176430285c283530cdc0d4492f8042008c12346298e0218a2496c50d0b01219614d8864925713ac23b492985720a2225dc4bb08ed16f62de804e924f111418883b4916f025c1c888b6924b225417f84769247118c32445bd8b4218342de492189d6058423b491f86de247627d8526922b2454384491b812e2322013c02701a1246623186b4922f118c35945a78c0a169a240c3b3090124562318706922705a427d84828f97085c44543e78a92085c3e5428b87ce0a2a387c70508521c3a488c29105720ba2487c021003e0f2c30a490d8942143c29b490b8a1a137c29a4909907601740ff82e891d30e1c474490787220e7a482c29b1207069c144490188c61a4a47fc3ed119d23f6324800691f714dc29c8359098a0cea47cc78b11ef118c3c147d788c619c21a6c353069a0c7a15ec4fb0fad0aee15e82bb00b923d647987bf0dd923ce0a3869291e3008c012848291df0ae4149828b05d2035c10948ed91da1264246869491db1a24247874291d7186424c863491d3121424785310a1e1c7a473c2cf05a20172465c8cb0e392396232871c91c70db41b3853691c309a434948df8ac614ec1cf48dd87220ee246dc8670f9d23660a387be91af123c46ac4630eed234e3bb88d188c61dd2467c5490ac52336231878a8c5318a402e48b1916208ba465c4630e3d2326433822e918f118c232851c899313240d4415382a6068c0de48c58a9215e2461c03d023e03ba460c60d0b0e000a2f7c5ef066522fe14a8238904b12cc41248bd842e090245dc6590f861e221d5c413077a0eaa1bbc377062d22e604b80c8916f0fdc1d048b58a760e82459c0af0156163a118c231116314fc1d0428781ae0a1a457c305090122b610581ff00b9168e2d1804e91570c1423e48a981fa0372453c0b1047d128e2518546914b0e441d048a382ca08e2450c375089517a62f48332913f0434061489d895a151a44dc02f0191226604b83a2912f05240ca45eb8bee164e19985930bd5225602081c6912705bc11e489182e61202447c02f0189223610c87ce911705cc11e488989a61ed2443c01900360902442c097046516b6159828a813b000c04e85870c1a16b2441c50f0a6e084c16184370b09220628684dd0a6121fe219857e90fb040c16f487b827e08b2101c20300b921e623580068427084c102805c8bcb0b042c045898b121794199487789fe10a42bd48758a92158202fc06100be0b82439c391076d21c604b886f845e14fc1d1486d8aaa09f2435c53d0af10f2e1e5885490d3068c14448678a7a158a432c85b00ba218e06b82c70515216e0d0885a90c3132c2b7485f8bce0cca42ec1630471216e1628288859b0b2c166805c90b3068c1474857814620da42ac12301a10ade15a82b690a710a42bc41d785160a3c07c81d690a3107c427c29f0ad5213616582889097028c06848498966151a423c4190ad5211620c8843855e15aa420c37f08c120fe20f883d855215aa41dc2c10586017241cc29f051520de20f83ac906b11b419d41d783ae0172419c6931063118c34a482f86a60c0a416c2ad1057056411c457189de15c2414c8090ce11eee2b384650f75209e1aa83530acd20961e485469047139c2b3482189ea159a40fc50f0b0120762a78562903718b43e1871c9033085c1184817857e160215bc2b700b920560e980f900b9204e30e87c30d65204636886210f85203e10f823c86970c9c192834b0605201627a8804901b0e441d1480b89de15a2404c4630ce5201e23186d2900b0a9c2b445b78c2216da401c64d000d200632880068fff188400347fd8d2618643e147fb89ea15a2258c1610962065a3fcc61d000d1fde33886150f851fd627a856e8fe70f3c1e2876e8fe318f43a7805c8fdf18b400347ed8c52001a3f5c2a30ad51fa613382630d311f9e24e85468fcb013c19985a30c22179a3f1c41307591f8625385468fbf107c2b547dd89ce15a225dc46309751f6e069827e8fb3036c1f547d7884615d23eac0a704711f4e14b82388fa3068c00345ab807a071a2cbc04f0b2e16aa3e7c14704591f3613586888f970e442a047c9843208ba3e3c10d05bd1f161c5845c8f87119c003458f8006013c2c586110b451636001858f0b191f0610c822c8f7f085c11647bd842e08ba3ddc405082a0cea3dcc0030666163430585e88f6f10442b347b58a9e15823d9c38b042214da2cac0030b2e16523d8c0650baf013c0fe85a10c1a175a3d7c127023201723d6c2a502520ba23d5c5130b011ea60b9847e8f4f1034210833a8f4b02cc21587a3876e14fc11f47a18dde121c378479f85f60ea23cec1f305b9) (ReplayFast.packedGroup 6 0x210c33f452f857615e421187c4869300a444b41b785d214bc10941b5923e24220a0c1090b2100ee0a08199036e06d41a4803a935b10dc219805d007a25aa4afc53b0aae15641a185ee8ec716343a7c1950262064a1aec04106b91996042828282f705ec4dd42158ec60cea0bdc17b0e0615ac15786cd111a0ac4357405b85461d3c02080eb01ba183c02d8053042a2802151c74f067505ee0bd86630ad619c42b384f50cba223432f82a312ca19920bdc95f02f626b43858a0590461c1a4d6c7010ad60abc36089ad110a1be40a389e50e0e1a8c3828a050f75282e40386d0934b0e0c22e417b82f6282c04b89a4941705ec42185670f92282a4f6c4ef13d9282e36a84e70da1173e1c3845c83df1adc27386b282f707bc0bd8097108615ac15482b112ce1b0a0bdc5551396271c0bd89b113a2173c2d149d583c20ba22e7c9e7139615e42bb89d509fa0e442e741ef892a210c2b5893b141e1b6c2b3893b0d9e132c50586c3054e1a7c0f785290a4a0dbc27d845d102e2832507c9e5055224ec3614a0d8846250435f4a0b899607dc49d85290d9e0dbc22e843312ca1a7c27c84e5133d26b615389ac941325142f44a0790c21492502c4f50e0d2636294898d06f2168a501c21904fd28060ac8895067527fe4ea83a10b530d0c2d449fd843e0a124fdc1cf0aed27264e4821f0dc127e61f7844693ef006400b80c693eb06ec07749f386be0d9429349f1820a278a4f7c9df0b4d27b627a8782938723044e149eb8bde165411285409387177417b45f38052004c0ca45cf868617b21b8c37107ea11121a1c3a106860e8a2d4c5930bee0ffa26cc9d50b4217cc1c8880d07420d0c1ff417b8056032403380650092279c4d884950a52064c2938195097e13fc09884d90a7e087c11383a302f6004c2c585ce89b304c44f38555138627a42d4858b002605241d2834709b127a62e788a702f5279e17782eb0745279608689e383ee0b824f0c10505bd277e0f382dc93a315544e789d10185277609787fe93b707d44ecc10905c1275e08280f7018527561c983db0741274e11389c293a3155407b8578939f03d42bc49cd8b7a04524e5c36506c615d24e4c2ef0a812636294852506e226324e3c555138b14042bb49c3872a15024dec7f50e39257e4af869b0d3226f44e1856b055e0b64138468d8d1a0cea4e1c6830d1e26f4340821f0cb61a143f588150cfd01ce192831f00e600e24dec683137a093c33f49c182ca11da4dfc547094e1a4a4dec65b12761a3a4afc95f13771e1c233885e93730f2444e495f92be26ca4dbc4ff0ae926d61c983ef074126ce4b78784935f13842b7496f88ce20024afc95f108625bc41e871892df19b44b7876d10461da24b7c6cd0ed207dc4b786af028e26bc44e89850e7926be0fb896f0d5e051c4c2873d079225843b3497b8ed625a6231876892bf25a44af89af12f51c5e38b833a9363006400b80c4935f24ec4b789ad8d4626ae0a3888493530ac42b749a7828e08ca4afc95f134b210c4d286d486f70dec2c485f0934b208c368495f92d226844af89a504aa1b0a4d2c9a1049e257e4af86be934713cc270899e934307dc16e499f8d960cea4cec6e70675266e0ae87ee9333155442949978aaa26024bdc6610ce225ec12a866492f7159c27a897a8c07043c0a1814b0c0526564c088289327093c32f498d89fa17b24c0c4ff0aed25a64b489810ee219e43868797127626324c8c4630f1d263e2c885e1060d263639282610db1262e3c6898988c61e124c3c02b021603224c2c02f092e06524c0c969130220f4114823b04e1260e1ca83a0930320f442186c287c70f8c06a497f833209f24b4c96912fe1dc433c893b0e1925fe10b896f12f620543e786ae92f7259432e496992d225ec386497d92ca1aea4bdc21f111625e63c7897788c61e1a303c04f0c0e10c24bac9710b1925ce253878692e304bc42f496992d225be158856a92db0dc43f2496b81ba03aa4b4c56b055e259e34f896583d60b720b6c21f0a1205b411e4963843e229a0b6c16f02d9258608682da92bf1fac36f416d82da14724aec5550af1256e097860492b3127c2a34957843e224a4aac68b0d0e163a4a9c72d0ea218fc2c74951871611824a7c1e9099a1f924a6c38b0a71252e14d85aa9293165c2fe436986d217d42c74947841a0ba24a2c21b043a163247dc2c905110a1e14881ff04160adc143805c91c7085c11f48c7842e08f226fc1c309be0cea459c641000d217e32a80068c7b185400346118c4a001a307c63d000d183632280068c17196400346058c32001a2ffc635000d17ee31c833a8beb18dc00345db802a001a1b4c631000d0c361b4830c86130da4184430b86d20c2a183c36105da0c1a2eac5db0ba917362ed85cc8b8b176c2e245bb8bb616ea2cfc5db0b3d0cce2fd8332809f17ec02740038c0a000a2e4c60b0b9116ce30585b28bc3182c2f0455b8c22156a2f6c61110bd162e308858a8b5318442ff45a58c2217d22d0c60d0b41156e307855a866717b4199404f8b52013a2d0c5a1009d16462d2804e8007164400145d991c623ea28ec0191165146e1b285d88a13087c11f417b803605ea05ac019016905e600d817886f70d7c1bd42f785d60bda218c3650a110e361b184308063005c0184307803a0c1a1bec35f06f90db61b688c68073)) (q (ReplayFast.packedGroup 6 0x153c022863b0e561d343668219144a012c2b04045912e000407882d90a9e24ec2b186c50d920fdc367805b0daa011434f82a5015901162a7856307f60fcc1fb8561099e03140478095008902b636586210a86251c13a82bf0a5e1b6a02dc93b0a9e158c1fb86cf07f60fcc36586210ac2150c26684d30d3e0a9405686db00b609d2056c6c90d8a17bc30f82d90159016e15f805b0f5903c6078863b0e561d344f486cc81e3153c49d85630ac2187c36286c90d860fcc1fd89db13be27842d187e50b6e1304519808f012a035451a858a800300043fb40bf81e603dc223405b83c2082c0da403b81e20b7a000c897000200ec15082490dd2087c02d808b0a9e1f6a02dc7b500b6153c12486e90ac6087c3a6872b0a9e0d1c0258a230bd5016e4c387b50a9e0924374821f1136255c02d8562811308dc0e3405b8e9a1cac31d834707e21f94025c54f008f130413e403b8002225c38c805b0e32278431d874d13b6277c2d0859d0a9e15842b183470b461cac02384cf03d61f9417183dd07be0d2401d822701120a0c060804a807700ec2c54089844e022414180bf009706c40ca40478ed21c644f0863b0e9a276c4ef804f0c020d1c35784d7066212fc023808b0556228a023c63b0e9a276c4f089df0b4e17dc1fe810d05c203240c5846308fe1daa000c8970a9e16543da80010096158c04a808f01160b642a783f707e60fec1ce8151099e0a142c480458bd2011c022802b03da1d8a023c5ed0b7e011c14081e282a30a841248541043e27c4376404b8a9e012c2b141498dda119c308404b8f6a0b642a783f707e60fec02584cf018a04562fa8752818b279c4d885e90e420bdc032802b0e9e065406281b1029219942c6404b85420454025832b1396203208ac15113ce26c450f84c113a6045401580c900ca1bda08ac2a113620b640b68029019204544e685bf039228742db86e701aa27f20b6c2a102da066a0a8c2a113a21722026c1d1039e063a023c04d022a27da000c81d0a9e011c2698095011e134426683f3073a162414282290666172c0ce8017003600040a88190833b0a144f540478a9e158c4f384d109a6133416c82290a9e0fdc1f985890666164c17b85d30b9616e40248047005607e43a78195033a054449885f3074516262ea875285ef279c2f6872105ee16fc1d181150a7e03c6078827e85ef279c2f685bf0e420bdc014811501e6031217bc9e70bda162439085bf0bba045438a82f69127073c28d480d93ce26c42e4880d043e224c50085d51211203612486e50dce07243f2416d839228740b686e68def06543a782290dee17cc40646f7865e05442e389d311811b9e12486f70de21a8437586250dce26b44a387c5107505b6197832b02d9172638a85c91137087c057823e8e2b223c079889a8b93092437886a10dee1bac31286e70dc6251c16089ad0b9d0a1612489c883370cbc2d185b70b160354112819b0509165644b854f0b2a158a2cfc50d0afd165644b8a2f0a9e0fdc1f983fb0b92133c4b287150e2218ac2f7828103c600ac0f6874f032a06c40a48595044e023c141808501890a062f48281011e02542c6822512fd0a062f7872101e603c4062828104fe00a40cc82270b29078e2f785c50b3e17a42cb811503c61c84047809500761632390c0c9113628422eac36506c2118c23e87568b93225c51785c91036276c4ef89e114760aac2a7872113b6277c4f08a3b146e1752390c3650aee1d922eac9e113be276c1fd83f30a9e2804045839d01d20b7c06980bd0baa18bc50d45c9912e0fdc51785c914721c8438d86a50556239251cc9db13be278451d82ab147128ee1fd83f30a9e1aac30d86a7123e16442d384c10b7228cc04780950b1a035451a4a3993b6277c4f083fb07e628dc51c808b114624222eac7e50bde00042ea819d050128e650089090beb119c2fa4a3787e6153c195832f098228cc045808f012a228c32180e90b2216340698a35844a0a0a519c9b10b4e16e44988541044e035414049318a7e0e5449845c98452172440d4a2f8f6a225a472c8e50a8628bc518c45d08b60e1c1eb4a2f886610dc38b804112d528b605780c2945707ac4b04a298e0e119c3f64a2787ee233a512c2190a9e1f24116881d0ac202340498143068e16342f48a2387be09fa4f4c7190b9b08644ef89e113b61f2411685a3011a024c2e649dd8b4617360a1858a815b02b4047809513b902b64e385ef0b9a17b44f480ac93bb1b1430f89dd0b29288625f8576943f135c19986009427284c3ba4665844e1992056c5ef0b8a274408a80c3019200a41c880ad13d52876282857694371f9417683b89433192c39987e4942f119c3054a1588ce200a509c467116517ae2f583fc942300a44f385890bba0bdc40649e9805607e4064874f032a064c03381510a4e17cc27f83a30a7e27a22afc3fb09a2157a507c15d0ff128361af8363088927ce17782eb073d27c610f823902ca1a821ecc8870c45016e11485c90e9a1cac31d81f705b2147c2a789f105c21da408489df0ac2168c26584d309a213342f686af07b20aac232805a8b9307dc2a789f105c204244ef85610ac6134c26884cd07e627cc50080950182064c0ca801b026216442e48150940326c44f387e4923f1aac30d86a70fc924263a9872f0c861f9244bc17b0d061a3c32d869b1276) (q (ReplayFast.packedGroup 6 0x288e09c81668eab140c50f46398c721f0c3aa493d927a221250ec6010b4522fe0b288be8fa7029c3e94859821e165a41ac1730485138e09d8184850f07c43f242758bda07940f885a2840f0f2418442018d3a1a5434b84ff0a4907163b686d50cea22dc3bc41bd93421e0a015c1730055068e4f980910b15056e09c829b10b2068c41a815b038a09d43c34153853621a441a829b034606f40a9829b000a21640d1883502b60784143820109c5054e41a829b000a054c10381d3143a288a271c78309c60b7434244e393421c7222cc41308b1137e3e586f082b7056c27181c4851f1b540fb867e8403068c14d8289051e03ec41a800510b2080426f4a2f8a92214a512c9330de1288e0d1829b051d06f609c81bc906b216441a4a1d81f6017213ac4f904e920d6020883489bf070c27884de943705642f249ff8d1227fc34a4a198daa26043694a118da20dde37687cb0f010cae1958568805b00b41bb48af82e622ba4ffc69709121a7242cc29b01b621623cfc3c30f3d27f604b83a0856b26bc2b784f313390a3615a828c81c714dc1a785328113038c04449f782ca17924f8c9ed047103ae06d80ea8adb13742b649ed8dda057430849eb881a15aa28bc14b028616320c1c48308d6205c28b81828b7b16f408949e98dee25e24eec9b90f0d274e435888a92e725cc2a341dd83ba091a4e8c4090acd176e4f385da89fb10a427e45cb83f6172a26cc36309b1176e1b189fe8053005c01444a386be128a1b4c5db06d127263ad8a1882f7061c0bd49558c2e25523acc4f10eb101be259806e83db00940f64045854a01124d6c0a70c1d1d7e050863c83df27b40f746ad8d5a0cea2ecc75f06750c36012830c8057122c0fb818e805300ac01485d88ab315642a041a7834e0a3a4c6c00901391bde0b986f6930f1224363447188e20ea24c2c4e10ad10c26012830892ff0aa44bdc4210ad925b623186d089131224455c4ff1155253e0aa88fc928f10a4498c8530a760ed22bac5490ae9131629c84c50a6d245620383ea91d316042bf80ff06d523962838576912b05543fc489182aa1842441c155116520a638f81f30d691eae16087aa898b1314264482783e619722dcc10f04fa04cc0e5858e8aaf169c2dc87e501aa155c13f480d843e222a3f1c5fb000d179615587d48a2f145c2f247ad839e073423f4763884213b42b7474f824a1d3a380c7010f4d1d6610488948e9f045c02e47218a1e15fc07f858081b303641f547158a96133c2b044d183f613444a746f781620c141dc853f04811b9e24f81da8bb306742d1406f87920e1c193803900de01c40a8845f07ca17620edc50f103e120c23581db03051b2e29f83b88ccb02c418288dc8c03023c04a858a8bfb0efc13885f7814e1f8a0c4c21703120b722fac3f10a9a158a2f9c4d10ac9178e2b18561068e0fc42f44189847a062411645e1888223122eec10f0fc9135e0fa84d68bab08cc11680931289174e1e188488b93168c2c8858b128a023411744cd899a17222e5c1e9129e1f942e4c54b0ac116ae119893d045d129625284828b3b01f405a44c3898615022cac3750891110e221852689fb0b842bd8853020e043c28084fd0aa61f944c684a3068e11122c4c1fb05c513062a884c08a5f0e441da451590d608f227bc1e905c1135e08782e28983154c3f244a386f225b21eec0b1114e14fc1db439d83d60b6a0eac5390a620754264436d8a7214c40ea836c8693085c40a43338afe108c22443318786128a195c3590ad50c2e45282f787da15aa15ec3c30a8d0a161df85468503077c28c427589ca0cea0cdc305033508de1a98476844f07dc4c2420b904e0c02102c6dd0a9e1bd2101c10705bd07760ed81dd0b0107e6108820283db151c24f84b30615078e0a589dc836f17842f441b581460eb20d8c53d0aed067611082230b15066e248889083230b24496418b8a2a16020b6c4290ae905461c383c908c1031613e827f098203542dd85ee80970bbc17588990d890006000848f122a00042478897009625ec2478829091e125447c854f091e126424280c509ee24ec2b086210d961b1c36986cf09960e1c298845d110613ec21185750db503162a7848f093213dc49d85610ac6187c36286c90d860d1c1f989db13be27843f285970b4612fc26085e30bfa16dc2bb8931060e0e341da404b8002123c4bd8001091e20a406282a1112e0004062804b091e02b2025c499091e125447c84f70a9e1c742b0856309960d1c1f982ab00960542062c001091e25ec44b8001091e0314414854f092a123c24c848511f213dc0b6818b0ac2132c231846511da1ddc1c385390a620814264418b8a9e12142b084cb08c623b43bb86490eb20e1c2e781b70afa14c20b6c7410eea09242e786ed01e3108c4a040c58002123c41488970002153c0628563091e125447c83f707e60fec3da84cb0a9e126424280f102a21c4c393871b070e173c15e853082a3153c4ed89df13c2259448f8a210d7903c6265848f0932012c07889db13be278423186b50eae191c39884cf0fc903c624c871311d21c6a062c499091e12542a781ad0ac615841fb83f307f6132c47c80ad0ea61cbc0258a1f14421e22056c46300b7119c47e404b890a1d043c08775070e143c2984045841616aa000ca29112e0004022866d126e197a022c001112e) (ReplayFast.packedGroup 6 0x8ec05d8aaa8ecb119419d4427884e27e2271c4e3048d1d2e27f847c8e73261c36a402d84ae00b2391c2df05ba01940f285bc8db7231436d874880ff003c10c855504fe0b7c03f82dc8db70c144a3402d849a00b2088c44105bd00b6016811104b61c8a088c02d0222096c3bd46278562202a088c02d0222189c39c86db078e1a3c4b286af151a18aa36dc62b0d32200436d473984b61c42393ca270f1d1c465138796822300b4088862784b61e62088c02d0222096c34c4111805a0444313862b933228a2313c7f30c562594313462b853e1f7c1e84111805a0e6c08883cf15060f3c31586db92ca1ae2315c7fb0f09189e1e38a8d0d5d04461cd825b07a100b653880bb022200b436187110c561c9c342871b0e3e1c945138719078a189c389402d805a1dfa32bc2dd05be07d42de402d822200b436d816d945e1b62016c11114e208ec05d802d0d3a1a5434586870d36080c2a48a270d1e0f14344842902da0c1428183bb0bbb178c2d98086805b0444538823b017617744de86570e721d943c88773091e0e641e2874b060a0ed41dc802d0856021c4f785b4937b26f4214801c937b044405d823b14e2177435283c5153226f43c7842910ea233c4ef8a930ae926f605d89310bc3178446747558a9215d44db875492632a6431387488f37259435a46278852189a352c76b0ee21d343958549119e10a41cc820302da0fe41f883b70a0617b42d880868bbb2a5c2ee87390eca1e6c49f83f7119214f42a5854d120e1594048822d068a28ca2eeca97073608ec05d8a270f1e1d8455184291555170638a846f8bba0e72088c46f0e361c9c3618a710e3e02ec21480bf0e320f143898305126102fe38d872708521a1411d8873017e044435282b107da26f2088c3ed111a213c37c40bf914a111c22280bf0b3a019c2d985c102212956206842108ca1c5a237c46f0eff1dfc36786910c7e1d4405d8a550e0a2a2e54e86bd0d6129562aa821905be277c01d8aa08d7b2594348446f88de1a744b286bd0fc61e22313c30507320ed200ec019003a0eea283c36105da0e44214887710a615ec2a885530a0e2ab41bd446f94e208ec05d846f078a295431386950cfe1a2c30b8689060a10a455583ba8c4f21444b28a8a86f70d84170833f06f6079c182851a88df11bc3138aaf93321a0a313c54307a20c3c538823b01762a64214899910a615ec38486ff0c4e1c0c29d85510aa613fc283887306f62ab6083810f155911be2a183d1061e29c411d80bb08de054c55786950cfe1a2c30b868f08520e4455583b6955f2aa454b8a9910a6251c21483910aa2154c1b0887309fa0dec083810f13be2ab626085a7068616d42ce446f88de1812555c203010e16d4101857b05be141c08785a686f70b8419f844903ea0dea019c01f006511be538846f154d13f60fb849509f911be55584e509ea11ba555c29f0ad12aa64b286ae954f25943fc4aa5881a03a2551ca390ee125f6467897d0d35100604385b10b4a15e42a4855308010e6629f8399045e08b40a5814301392a8616e80650b792a7e14e87f4953b054c45943ef888e0cfc1f785ec816b154442940878b3a02d4043822e931f277c54b830f020e043c4c78a9b885214ba4c7c361131d2a661768946952f006454ac01d11b906de2148853128e241c22285510aa60c1c19e81b695270fc41fc84bf1342146a2f0c5e105bd2a464cc870c95132a243474a8f8146230c4328a2f0ca92a360a9860e951726643514a898e9a1cac31d87030432155416f87c10f9209fc16e814b00fd29663f886af14b2230a2dcc2df0f821f2416e814b0b71180e30187c890bf289c42f4a8794a21ac2542ca4d0d752a0e36b876f144e1e5c158829f0d72223451445b9812216e20c0c181058a091a03fc07f0b712a06234833a823f047c068490d8712243253fc8010d710d4e17f804106a603ba53ec9590f0529c62318a668a63119453840798a6201e42994a79853629e22dcc1070b7100ce019805c94f712fc4494a79918621924bdc15b0c7913e627c897a94ef12f43f24a75820a1722539c7d9133929c620684210bb129be27485d894db016c3c04a6b8592091a534c39b083e290a531c41514c5126624c874094cf11ac30642fd85fa0cea532c41b14c713cc2b34a618dda1fd43504a5f89ce1eea52cc421081a296252ec7d90d19296e289805c94b311a41514a57881a0cea4fec1f312c11f8e15887fa874f0fb44fe4139874e11dc09c84650fc5082e208820a88eb11d41d44245903e143c122848294ab0ac43ef4a5382a618423d3c1530c0918e631c87a682b718e40ad41538c72054a3a7c6390e9d07e631c81f8915b18e4456433b8c720cea15dc639057501d631c807491cf18e447342cd8c720b3241dc639107523be31c88ee842718e410947bb8c721eea0ebc63903ad219631c8864856f18e415b405d8c7201723d7c6390f5d294631c8153000d293e0f482dc949b18e40a9885e85170a2c3f1489f812e227a105c20b0751292e49d8a2894931f7437648018c72054c4004a4792e61e520f7c1ef0d7613ac3ca4a4583de15a219fc447067e1122521c771083a102c10a4a41910a14fc09a83a30026172451fc1fb13b116260878588947b0c141da458f8262163a51dc08b0f9128e62148872946f180426c4a35855e1f7a519c5170bd1)))) (q (q (ReplayFast.packedGroup 6 0x9c0b041e384ce1afa0b0c2670d7e1b94370862302c228a42aa82c482c325942da415d82ba1a1438e8719058e009c36f83ef0d860284157816082bb009c38d815d0d1e10a4283840107a2169c0db415d83c6009c05d815d061628bc3b8430b86161c420aec71b0142057438d81e309fa1e14157853089fb009c05d830b88520e6454c89d310d608f40b7857b06ca15e42a98551061613f438985748e37009c139471387ea146a387c4650d19078e01381e30e1e0abc01380a113e11c3e01386810dca1b8431186bf00fe2594355c5b50db91a9608388588733006400d82428197009c05d80cb0ea218fc37586910e361a943be88c512ca10bc3588a9d0e0a255c32b40cb81960f1401383990dbe1a14389819b11950e6606580270d4a0e64200ca2f0d350e661e383c5073210041bd87470336262a1bdc42915320d6c00e87a5145e214c4a3886b0af61d842a8855306f608f2200c9990dba0a5c4f687d487330e6c1cc84290312231436c437b89fa05bc235810f06f50e6605d86230dc21afc37a84290732233c1fc83b704061002352c0cb004e107c1e3884304e5191e53387808c071e9c33e45df94aa15aa2eec0030b5e026a185c30b036d14c6298856a8197009c06585dd04ce1b3c37586910f96234a2eec0cb0b83009c37586910ef60d6c46945b981b62a92240c0670b790d6e0b9848f13a6120441a40cb804e032c1e7826706b61b0c213c6850dbe0fbe3e588ca86b70d6c34789010d121e4434a435b86b61ba40c486cc86b729c41ad83ef0e82066c3c043ef8852274c393899914520a7c3ee87fb12ca00b21adc6ef0dc6289c24489990dea1bc40b6ca29053e2922065c0cb004e09cc1ad871902da0abc163435b884e0d6c34943d1855e289c34d435b88c60f42183c0ef0ade0d6c021415d8ed20fbc14b823902ba183a0dbca991536214c1b083070aa2154c0db85df07ea17b22daca530d41109e1e88479004e09cc2318427055e0aac26b897d13be0b7c16e8203088207dc235c57910d615ec2a883d906ca181a213c0cb0472109c0ac860c884f11ac0b343d1804e10a41e8830f084e1e3432387310eae1a5438f876b0dde15e40db84fd0a7a15442a983f50af608f40b7851a884f10a401384270dbe274c3424427804e109c283c4290d020cfc3474427804e02ec185433f8af214f411e8a9b08f615ea185c429003a214c4a3886b0a76222c1db85070dd1078e3748181944e1bd20b6c71d02c3266c11c409d801e04c404e40bf83e60b8205ac9df03c5009e45d8257004d021e0b084ab0eb20bfc49540338e721b4a016c02d0d69009e12d8026805b1aa424486b6804f009c05f88d2804f009c05f88ca804f009c05f898a804f009c05f8832804f009c0508027005a00cc21380a3067d00ce05180330e4a1b32019c0330c761cac3a687710c1e21d4467815313be080c1a383f102d900ce0458a2710be056c2dc402d805a009c05d877f0146021a016c0270146009c05f802d12d20a7c045830a805b23f40a9879a804f009c214802d118a1a6a016c02d106e009c55784290d0e1a2c05f8695005a1a3c54d8873053e02a443181810b6a1a2418380330bbe034408180b48b6b10a42d3c2f70aeb0e44493890687df26643814027849a009c3cc80270efe00b405d8857010f0cfc54b8a990476080c4ef84d7010e15544e582c4810f2a5c37f870f0b4e21cc2da8086816b02d41f74427944e1c343b087370ca6180c36c407f8f9201fc3e0433f95121b32013c24d004d05b62e086ae804f02fc013816d017608ec213833f053615d454788ff12ed15d62148575118a1dc22baca2712ed0cfe11d80bb0406259454c8429003a1aec3558549144e21d419f8574884f2a64214801d0eae1b4c393878f0a9221d42ba8203067f0e6425f85dd076d009e01386a512cd009e05f8851004e0a7c4318a99085200b40d6885b067e02a44398a58867f0a7c42d81ad10c60cfc14f8a58867f10a4528801f01a2040c19f842705c2278c429857b0aa2224a352c8510852007411d80bb15522a6c43983610406277c04385b509ae169a013c6d30ed628e405480270c9f1ad40a988fc804f00b41ce8027131e23b205fc0bf0e361a44545870501761d4431f855511ca15e4217865688df056c30740bf817e206a08fc41f135102fe315811f017e1e5c21485490aea26dc28186990c9e1cd43ae820313be1524467856107f20fc42378a1e817f047c05f88510edd047e08f824d0efe047c35287998bc22a42352c11f017e00b442b8a88823f093440887fd017e123c352811e8eab13d414e841f0add1a9605d80a30e56183c0a986a50d5d047e05f80bb023e02a454c8429003a0e641db46a583d6051c3e781950466086c10e80171319047e05f879908f200b411d80bb0eaa047c48286a505361f7c47f8a8e8d4b18ec35247df85361dc45218a8e823f178405d86550ca6047c4984755891e1d54013c1eb028e0e7401381948eab2a6435d86ab0a92233c2b08429068e0fc43aa40278206009a3ccc02d10ae2a34554477f93321b02392ca270db116e64d386ba817f1dfc12686c3058e02ec05f42c7944e1c92162c2190b71047e16382c500ba00cc08f460385be277c10186030f811e461828a9a8eff093421488731536007411d80bb0efe141c33f477f95360d842148873003a) (ReplayFast.packedGroup 6 0x18ac39c86d30cbe096c38c819b0e6a1b1a39cc00d061a093c38c826700de19cc0cd86688e6b003432f8123119e0fb40a847278da2099c338472581ea16f238cc1e30cc1050608281408c5718ac38c88f68e3f148416e471b8732188a38cc62b0e272684480471184ce1b42315c62b0e071a6c4d087948df324f440a462b8c561a5c35e86948d87004c4a246bd8a922602315c9a10c961d6c399878b0c561b543e586f104b619d4356c815110a086c0a582df13be276c53a462b8f16099c12786750de2181e05888348bc31efc47182df0f7a03cc00745db93be0b7c07a86568b83246c1fd809710e20bd4251c4cd094516a643a85579442287a282c4150acd05560aa860c88630bb423e43d1872228f21d8c3f30ac504de302813705110a5633182950cb905660ac83a582be22520acc1590cf90e8e0f2828686f7073c2eb430b8212168a006ca13001a15cc16c839b086100363e382d90ae6009c006813f144e19e415782390ebe119c33842f780260e920fac6f5031b092c34d416f89d6129c492415d8c2e2554112855682b30564302400d8ae60b641cd87c7001904be1e886b2801b003401383b080bf12ac3c2400d801a10c413285e10862003435e805e818310842e0405f8d221ac43138779049e017c375402982de00a202fc2c511a5003621882af0bc20bdc013863f0e5a1d44218855d00be03043758277001a0424082812f019615dc2bc84d903a2141411e853f0bb5032e29e853b06f608f41a180cb0af504be04a808f017a08fc121853d044215dc0e88952801b1bac31f872d0ea2157417081e503e2057404588b30192030c09780af0a3a136400685790a760e8a0aec88304710306125877b0c7e1cb43a8855d0d2207ac1708109020a05740c680c109b20dec47288d2831b1a443bd819511ae1dd20aec5790af614ec2a8855302ba03040bdc5a9116905760c6819503a21254247860680bf178417b80270c7e10c42ae86b102ba1bac54e87050aaa226c284880f0aee15e40e8827702be017c08480bd09b1017e31f82390116032402f84d882bb178421886b1153a1c14125869105ee009c2ae81f505c2040c0ae817a83eb15542bc824b0d2218fc2ae81f503ce0c2c04589d709b118264fd85d68bc31f1c17b443180fe204217bc02700fe197c17b8675055e10c22efc2c50ce50bde03f80270cbe178417b865f0bc2177c1d0853b1329177e04586711342197c32d81630bbd1786156882705b9177e11c865e80ff01fc40d45c189e615ba143c715050d16e60a38a1e8b1f1c54251451b89d61456432820f1295128e464822f07e62822151c29f054511be12c868e88d70e4c1ca80d48893103407544318fba19c203fc02700fe19b43e3876680ff01fc01384310cde1d44396863f0efa025c1178549123614fc1f983fb0466226443a8013128a28842f444318f8e0ec6513867880ff009c03f866f0ece025c49d870511620fb4427437b8a7615442ed407f804e0ec41fa837b0f8e0fb4013866b00fe213c331437b804e0dec3e3866c86f7009c458809707620fd4506807f0cc60dec213c65d0aba25ea1fac2ef05d61cac44c86668763006431d889f0c2509d6101827505b906de1018715050e0b72007c00f11c601f40db433f81061502013c02711750b1e0a2858b0b46043c0f882e0836f0b7416f88c700ca07342c741818a92060447183b11189060610b8540804f009c509415d881a108419d84650ee9032e0e884c0804f109c013881081671bbc37884890dc5027614f862a804f0fd4013839b0176085c443822f1532231c47187bf00fa0272013c0270e3202cc2f08770804f02cc01382c703022a640db40b38196098c1fa833f0e3210a43a6872b0c76157401386cd11c6057403f80b3021e1c0c46389470af611ec0e8846b0f3a11bc357433f867e10c414f89990df110c619f85df0e390cfe19f842784c6032a19fc3f5004e0cfc36281b7885206dc28a433f87ea009c4638a99036f0d941cc842902ba06dc3d28a9b0af6043c18281d10e2211aa0adc55d02b61ffa0dbc429067e06da1b2c36506c615ea200c29f0b710fd6013814886f7080c16e82df03ca07c42c885a306f60fd422084c10af10dee458809903460b5e4a281450459032e065877505ae032c013837b04ce1b3a1bdc6910dd61f2c46a430b8d6220b445942d78b82032e40d82d70196100216bc30b05ae25941bd82670efd0dee133853085af032c013818905ad0dce35689af0d650c2e01380cb08020c2c517879686170dec16bca2f0de9057621485790a7a14ec2a88553047a1e941da857b0892074423d84a30862146c30483730b2d032e0ae80cb10ad058602a82d682bb05740b0830b04ce1b0a185c027084e05862148161061620ca388c57b0af214041b884c0861705840ae80cb137e0c2c34b46858122260a2b8c2b10ae10b164c0853d111505862148161058a06240ae88c504ce1b622d3c7e70b4d0a8e2b5832b0ad2103426e82a28b4f099c36942c588520b122bac6b709fb054c40142c5858a257451443ef855e0ac434f42c582c2057414f82c504ce13f41f786d48a631a7c283c1530ffd13f63b1856b0ad2103426e899e87df282c185c4ff0af50b1616283d106150b1616289650f9624621e8c1530c190c2e4b286b2858b054c23187cb11f905860ae80270dd2)) (q (ReplayFast.packedGroup 6 0x22c0988818826f056c13181368093147c064800d087e06ec1b2855d05c20c1c11a80490a02044c2bb85250a4e16fc2e285510aa60d042d285ef07ff0ffc4f942358a3e003421f80c903760e6414f841910c208d20b0c39903e60b8443082350a02149209bc29f0832048c33f80a102c204dc11c4235860e08d4294453b90021e7435c437382a60dca0adc15b0d3d0c1e07989cf0a7a08fa0ddc51f019214740068419053e1e745304161853e02842b780ef047203a40dd80d702c20c1a162c4ff05890f9e1b286a30c360f9a28ec4c104ae0eca27cc0f310e50ece1d9800d087e0b744d081e90d16185c34183e787ce25721d9c51f07651306006843f06be198c2aa866b0c2612064e3857907cf0b7c16e80650e490d7e28f83e701910b1e0a682c682bb1a2c0ae41a38132068a0aec68702b905962a48164846b0d7c2404089846a0222000c18700010a8e42882a288ff0ac427c4449853e1122213c40d1041081e05087fe83db081c0f6435786ae0c021f3c79d084d0ece064800d05ba07dc0f9867d08320a7c3fa869286ef245c414435b86b61b421b9c7f50c190db61b980c10d650d6e4d1856e855b02440c9c21d045d005e00b801b0c2e07dc24a81928193003421f82ad0ca61cdc3b087950616032404b8a3f02f705942bc89d702f50d0e04b8a41045d0326156830b0f2a1b6406486f50ca61cdc3b080cb012a0b7c52780cd017a05d60ce823e819728fc006843f0196041451640cb819605ea057c4ff090e260423f853d0a7605dc0ba823f0a3a02bc04a83430981032612580c886170ab43ca86530ec225e4006843f09fe15ec16e82df01ea07ec0f485bc858b1d2c2bb857b0a7a0ecc11f42ad855a1ccc3ad864b0192061c143c8cf07e60fec2a488c50aee0b7416f842f039e0a1c3d842ad8a9215dc38f85608193032438141658aa2154c0b2417b8aee15e428084d882cb14ec0bd40c98192059434b864b0eb61ccc35681650eb61a5c3258549001a10fc0b841659342185c343868b0a92233c2af83f305ba0b7c4e785ca819303240b288f882e3176c2bc41658192268441940c98192059434d86530e6e1d843ca848b03ee13fc2938525068226042a8855308fe17b40b880cd05c505962a486bd0d2e1d6c39985568193032434d87950cf21b64162824d0de9032602d86bd0d2e1e4c36a867506b60934378405b8192016c156826f04b220240b284630cbd0596132880681930ab4006816514be032402d826f04b20c2c499805b019209bc12c830b0dea032402d82ad12360fb425785471496016c0068165055a0964257857308ca0ddc1b684cb10e90dde1c1845114e50c2e33c83e70cc1059600680c902ca016c137830b1276169a185c5df0ce905960b280c900b60c2c12c8a248617096449986bd0de9059602d826f0cea1af433c40c980b60034064826502ca0dda064c05b001a032413285df0da9032623c80c90db2152450c41658616016c0b282650cca1afa185c30b00b5197e49986ee86ef2094363430b84de099432f42ad80b609bc33880c90da205940dec9330dd9059612c805a819b041418540c984ca016e006805b019a297c06680c900b600340b2867f037a292c006831f00b506f634b865b079a1f9c2ef869482cb1a5c16e81f30cfa0ab43fd40cd8d26032600680c91372003406483c9073606f4066806e8193003402d80c902ca297c4d0874482cb1d04064c165001a016c1bb802f012e02ec2ae839b063e0324388c1030832225a1bbc00d00b60ddc4228a5f0c570a3c16e43778da2016c422800c82cb003402d81650e22297c31583cd04b625641bb47278f961bb2388c165001a18ac1e687e10e2118ae0b2800d00b6297c338451b853215a42b5832b09ba101419d416580b605940de84630a36096c31586f10f961e2a38cc419135118ae0c4800d0dde177e4cb85a7863e28a228dc00d08c619d4339899714521eec27984e106761014427416582ca1c9c23185df0a35078e0f183cd04ce169c16286d48bbf078c2ef82670da9177e00683cd058a169a28dc6750bbe198218fc419109d059612d899280b70034315816500de0c7c315805b02ca19e434d87490f0e146c37a84630dee1e3a28dc787012e19544d3834d8d7624ec28d8884863f0034315805b02ca19e434d86d900de1d2412789e90de90596006862b00b60f344b9405b8c56016c0b2831f001a1a4c253854712360fb42b988750996129c49d8a2908ca0db41c1845114b90c7e0b2805b063e0f9c340431f84b6196a066c1ed070e0f24259831f064e0334181834d02a1059602d871902c9146e514813f0a351c66114804b0a92272c04b89b10d59059602d862b02ca15244e5851f0e32062437047198a92155e43a88cf07f60fcc4b2855682cb096c3eb866b0cce152428f867310ea233c1fd83f312ca287c281857680b718ac006805b0cfe099c03782670cb61a2412786810cca20ca02dc71900b625b4127846312ca1bb4058812f0a1228a202dc71901760034315805b00df0f240f6806e80b71c6431587350ec6016c36986c70dee1afa02dc05b07361ce437b896505ba1a840f08165055605ba3b1c24f0d8e129c12786d3060a00bc248896505ba1a7c0f084eb0a721d5e1b783168e6b1c6439a87810e821d1e37b86ec8e73181c3714735849e1b4238cc72708c6) (q (ReplayFast.packedGroup 6 0x118c4ff402d87ce0ecc1cd831f005a1cfc4f282a30e8900b61cd82a3063e00b43bc8a2b0d6e0a74522402d863e0f6c0fb8497005e06540a384630eaa00b21f3c2990fba21141f3874513ca1cfa1f3c7dd108a093c23180b3058a1bdc3c5437d82de013c2008a2900b60f9c3478481087e0df21f3c3e70892122c16f810d0d9e189c44686b0892715cc03f86cc8917016c2aa848b0ed10f9e1f3805b0aaa124c347848b877e104424582de892706ec3c18411077e15540fb82e10917040c22d84230af1122642289990e7d112651a8448890326643484471855e08e2224c8450891116602d87668893016c4cc87668863016c3b64401837610041cd82a2880306ec10583e78f061a4c0fb89610ee90f6e1ed86ce858b15cc4ff82c507b704342148594876b0efc20884710a8d0ece02d857305b21b3418f807e86fb1a44105c3bf04150d7e43a88cf068e0f6c53d429587e20a521aec3470bd50a5626a84cf0bdd05be0b7896f02de1e120f1c5a10be20df20b7c16f03c60a543be899108521b6a0f1c16f052a078c12c86f5009e1d24231878f03f70c1411a41e382de1a6c0b782950e92016c3b883bf0fc21e544c88497115505be027816f03c6096451786eb1266099436741e382de0a5402781fb03c6118c1ae41fb83c6118c51781fb049e1b3a1aeca2f058b1cfc37586f70eed07ee51782c50a9218fc396877705be23941af8140831306242f584bf08f905be14a8463052a05bc1ae825903f6013c1d98933077e09643f086f08767013c35e865e86bb05bc14a804f06ba28a423183bf0fc20ecc34b878b0e8a1244182802f05be040c46284230eae11621d9c99713421a521aec16f052a07ec23183bf0fc2013c1ae86970f161d1401784910aea051c0f5819486bb1e7435e864e83f705bc14a81fb06b90e96514826512c61afa0fdc265100e0efc35e81fa846b02c411a435d82de013c05d82d906ba17f21cbc3bf0fc10d760b78295077e1f84127862a82df0a54027816f14520d7402d839706ee1a3a1cbc05b0e561d3431d85cc82df0d7402d816f06ef09641b9c9330dd105be02d868f00b626843b6872b0e9a18ec4b289df05be0b74357814103c20a6c2ea813f02dd0d7e2ea8517011a16aa1aec35d04ca0d6a1aec35d06be0db602d868e86bf118c02d873d0dd21bdc3b5435d849e0d6e02d86cc852b0a543c3434189e214e2162c54913950ad649986ea852b06ec1008413077e0b7c081845b0846231211ac6cb114d0806517877483c728bc34841b18f8e1b3a0cec4b50a8d06261ed8397076906061c184f106b9056e058817d1226090a027c15b009e25ba0adc04f0f0904de2778718809f06741378189033a013c41882d90ae606c43f089a11199013e0ad819d009e06240f1857305b2009c0d8818104b626e43f081370d12122434b413789be13fc0fb848b026e1eda0c0c19d031215cc16c81b103021a6c4d087e10f2906060ad819d0312078c100825b03021a02100c15b033a06240f1857305b206c412d89a10fc2137a0f1c57305b2009c33f81b104b61f840f141fb8fc21b520c4c19d04de056c0ce857305b206c434981890f02268453e41898d2611e412d8a10809f0674027805b04b61ba402d818904de1a3a0ddc05b0ed1013e0ad804f0d9906c61e68026833b06c432d819d0ce212bc2a341b1833a19c43f089a10ce9067602d866d077e19bc0ce867913322144331419d80b619b41df8a2f0cdd056e027815b0cee09343f487850ede029437989650d72118c45f878d02f72034514415b84ce19b412782670cc2099432d8671014e118c339817312ca1974451880f052903161a380c482b3183c2338768815f101c2ec404f80b626ca024c0af009e292c02440af815e013c36085551302282a027c0af009e0124006815b0116025c20c8531053e07cc170810308020d6a057c04f015e056c15782dd03e6022c1d28238815f02bc024800d1342013c2ae80bb07360abc20c889702b6040c04582e1047207cc0ac40af809e0a64057815b011608e412581630e5e1c6c057804f02b6012404a82df01160d9405e817b047e067429e89c5019905ee1258299112208e20adc0491362279c0ad40af8e2602ba0bcc10512b625520adc049147e0d94006843f009e15740bd40cb856a1bb2057c04f053205e4024800d134215741b28a3f0362092c0ad8399015e1cc4065808b129e08e2057c39906ca13fc05784870861056e14c851f0b6a1e8437781f309fe056a0d8c2990a3e15cc34a8487083215bc30184cb03e608020cbc2af0add05e602d898902f2016c37980490f1a13fc0bec1b1114d05e602d89a102c3092c34c415b8832281a09bc4cb0a49013e28f80c88093147c064800d087e01243ce813709820ecc131804f0832056c3fa8161138e1c1a0b0c00d009e10fc1b2839905ba0b7c0fd83070b79056e1b283990d4e178434f404f801a10fc28e80490c461b9402786dc826f0ac416e81e907cd013e2aa848080930d7c006805b0a3e03244d0853b0246106414f8049090a121c249879d0c060dcc14f86b50d661aa41b680c1006e11243fc815702fa010c03581968093147c064829f001a10641af8123037615cc28e89a1087e0b640b0804903f607a409b88c706e6238c02780f70af613fc1bb404f86ca0e6414f804f0ba20db4162840102f2) (ReplayFast.packedGroup 6 0x40c16e80650092016c04380c9073602ec2a488cf10ea15dc1f683f307f6132c27d81cf097e0004500808f012a2424030815d0d0501860f084ab0a65012602d8087001a10fc02482dd05be0194082815b0226194c36c873700c2025c0f381e502ca01ea089c15b05be041416e806500b6021c2a488cf10ea15dc1f983fb039e12fc50080970226187c36283a282b70b7402d815b02d21a6c0f58a8482d3016c16f815b0e6e194c08282dd00ca021c006843f030e293435d81e50376033404a80bd02ea07d20adc2df020a0b74032805b010e152446788750aee0fcc1fd81cf097e2804045808f012a056c0b4891f03d605e20b4c8bf1211056e14b885d1211018602d80870ca61b6439b8097110a2054437821b002604dc2e4814105c6018445c41378d862212089c0970a61021e4e585490ec1016e006843f0092157409b808702b6155449d89e106ca0b7416f85770c3e1b1402d8065039e044c0cc8a1c82b71c2c52f8706810f021c0ad83990496188a0adc137010e0b74024800d030e0b7c0328105087e056c0b481e506ca157406685a5037602f40f78329065a0ffa0f7c0950c0205d40cc824b0db90666112819910d906ee1b289e7022505a61b282af10161a8c30d85550c11056e03283650aba1ccc325870b0aaa15dc0e78113017a092c28486f0826f0c7c006411382ca13642bc4087801a0e6c043855d01761c4416f4087801a01240438113026e056c33f82010832221441188f282b7044c04389db13be0d9416e82df03d6041434f861b0d4e1be42c841378daa1adc4d586968227021c0068049035a016c04b88b107da2a7c09b8782810f003402480870a361adc4b28696810f0a64024880b09f901ee2bb80870af100d601a807a810f275c1bd405b84161b5201bc0f50092285401b830701e900de043836d0d76012407a81ef0caa00dc34d86530ec20c2c0ad805b087e07f42ed81710dea21ac2aa824d0e1a1b6443d8514810f044c0b48549119e272c0434169822606ea043c3fb07e61524024805b087e05c431785a8806f0c2c0ad804901ea061c1b683970ec2194c35d803705ba0b7c03280870e1a15542bb89cf06f500de104803704ae098c25886f50db205a4463439786da061c0ddc05b087e152402481ba86db044c32a87c301e9044e2a489cb00b610fc2a488cf07e60fec16e82df0e2a07c40f289cf022616f42df862f0bd90d6e236833a810f0a6c043415b82b603d40248675060f297c02d415b8cd6199c309805b087e056c33c42d7853a0ad604c814d04650a7616b858c850f136c19d40f581ea1da2105c1370d3d080609b867c83fb0e641b289df05be0c1c32b40f58092016c21f81fd0c861d4c3c184190ae21acc39182df01ea13e20fec05b087e190c397875302b61e1a0ddc57705ba0b7c0e78065139e07f42e1811282b715240248171050d016e2b982d9004e0034336402d805a016a039c3b112360fec037c2df05ba04141d1402d805a25ba02dc02d0f09013e23d82428067219c11f402d805a00cc0ad806e806701cc02d804f0dd200cc04e845880e70964037c1bb120206ec231802d00e6174c3c1804f13ca06ec03788d0837701bc01680730ba6013c05d830d00fe06ec348869510ee1a5a0ddc7750f062794027409d88520f7203fc3c3041501ce027807306da01bc04e845900b625840fb81eb053a10c2039c06f040206ec02780bb005a01fc03987868403013c05d802d037601bc03f820100e70f0c03942018d2606ec2a4802d00de01fc1e186d10eea19144cc8a290ac60fb41d680070116054c4d386b280e712b417d839700e506ee15a81bb08c608020ddc02d03760f0c15a804f01760c341058201809e0804162c7c70ef90ad615a846314ce0ad602780bb005a02cc0dd83c3061a0b14105c4ad05f601ca0ddc2b50a9206ec42984588377016c347804f005a02ec05983b282b70f0c0ad409d805a082c1e1889d07ce02740dd407f8ae60b6403f835a87cf00cc3ba41bb841606ec01683db878622721cbc46306190af643388a6841700cc16c805b0ece124c4cc8297145106ee01681bb0786082c523803304010ad602d8770841700cc01682d90092082c25682b5057a124a15ac265005a082c25682bd00922684347420b8066013c151820b04b21e1c51782b48417013c151803304ca06c20adc4b70a8d00ce01680330416056a1bbc08b0f79056e0378259009e06f40ad406f805a01bc105803280df00b402780bb00de0b163c182a393421a4a0adc02d0066056c368820b88261e7a0b7c2ab0cf9056e01683c90bed02ce132806e806700b44dc81ba805b00cc016896e80671e14016c2c506ee00b40b7804f04160f6c0198a2900660e5c12c87c70432229c375403387360a8c12c84af0066118c49980b280670c2435f815b00650f6e016820b095e0a141bb420b809e082c1dac7c70ee90e5e3bf86ce86fb1b8c49986c684170ddc105816e86ef0b14016804f00b60ddc36642c584ca00b214ec80b0d5d00b60b7804f06fa00b45148555058a016c347829d072e214c348429d853a0b1616c82c500b60ed424983db09ce107c2b343db93420f6a1daca5f076a0eca162c2c5055e1f72162c84507b60b1424443db93321de2162c845049e118c16243b3934210c2016c02d00b61a3c14e882308361024387429d8ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae54b81050eba07643c9407385be041416e873b0c661d140f480c880a7014c0438053073602ec1eb8a9712360b7c1f6810308b611844a8842308660e0c40a852f0a7a08641b0807301560cec18281910df902ae384864910ca1ad2043c2eb10e1014e28f86c90c3e1b1436b86c70da6123416f82dd0f5a014c017808680d7000416c80bb00d602cc05580bd05b203ac066893301e31b2430f86c503fa1b52075c1ed0dce12d428788f1103e12943d9817f059a1c8416940b385b202ec05980bd0155039649986ce817b0f242a384b704e102ce05980bd019b1afc37086230dca1b8c2e086f0817b24cc36386650da502ce05580b30d7e1b8c3778625060a24ec51480cd03dd02ce1a485430c421b1c36986f712c619fc51484b502a20b2c16687af02be02562be87b280d702ac04a80b300d5025616f8105012902ae3e380aa81670e1c16f82dd020604140f080b30d7e1b8431186e5012e246c43781cf07da0bc435085cf0302242c219899c81670b7c084810500920b7421f800d041102ae367834902b9025616e80950d7e1b8431186e50de207a41a1409587320d2436486c503b21b52035c43f001a01ac23182df05ba0124082810904121bb2035c39b01760f5c16f810300d60df41c883050a5e108c11a845b074e1afa035c65f0da50006000824f00d5021e0818391060a0f441dc8317084602f41b788a507da1172035c0950002021c03580ab0f8e258c320877914521e74543406b80d602263e386ea80d7061c1cd80bb0f8e258c3208a29052e02244ac849f0a1e1b9c39083d3063215fc2c0853706d60b3403a806b07ca03aa044c0b1106a1dda043c0950002021c055808712c628a44d089650ae9021e0c382d9017607b405986e7010e189437180e503de18942bf85830a1a144c04440e5830e07b437386ef060a0336211852e810f005c0588087106a1d0a043c2970dee193c32481ad010e0b2c16687af01e2057a055c9a10de10256000824f00020254514826512c61a0204ac09504ca1a5c3ce8602812b09943e38691027a099405d81ed01661b9c34486650d29014e16f82dd020a04240e785d68003000404a805305561aec4b28001012a0634029c0ab01760a5c06689db05be0b74081810503ce014a066c2ab052e2a5c16f82dd020a03342a7856307f60394125816e81cb0404084810500922a5c38a81e50746280417680bd11b9033637d86ff039e1a8a055c2ab0d7225940b04095812a194c3b087370dea0a5c055870c812b1f1c00682ab152e0b7c16e8049020a042410486e10dca073c350408985a61ebc07d81dd122a267200bc9631451000604480170f2e0b1405d823b03ea19541cd89a10f2a0b7c16e810303c207ac35d803505a20b24473820b00020e2c203890b0429005e04480bb13661f1c54b82df05ba040c0828109002e1cb43a88641041e073c0f386b114a2014a00bc2df0212041408182dd0176005c0f38053059224bc16480cc80a7012454b839b00020fb448385630aca27cc1a2854b0a9e1bfc3f2401785be041416e8053040a07a4125801680a7080416e81e105be040c02982d10592071c473820b086615f41c5833b098e14d2029c2df02060804066893901ca160402980950a1a092c346420f84961a42105c335012908161258696838f071c100c24b0c31071e16781c711cd033647d87d1010d022604486530ec21cdc37a80b110e6229c12182df05ba08840e681050212043451b80cc83df160c16582cd038f1ebc0afc7c5080e07ba044c00d073602ec1008a9705be0b740248103020a042408681e104121b8437286250dd607640e786f10d4216d410285610ac6132c1f680010d02175c0af81c9038e00f4044805d01fe28c2104ca97016208d44a0824306c20e340e6894884031bcc4b187c70ef628a432889410846160c16582cd0f5e29fc100853d114d080621185610ac6134c1f687c50f2507f616e89e103b102ae10f823f047a226c16f82dd015602f40e68109019a165c2db895f04fe035423583df074107ce02481f3011e1c540f289c883df15fc286833b03bb105c4d241d980b601242e541cf811e01241d141c589da0cea0ddc5190b0102a61bc844a807f13b42108566806b1e542a18655073602e402a8053024e0e2c2c185811272108c286850f042a105c01f895107ae00d443980a909c50696276850483330e14107834082f322dc31f872d0c821d4404b839b017608bc464853d04320fec382888510de158409f80130996163c25186b10a2a0712080c3630201054649c85830b02108c287850d0da6267c36b86210172105c093815082d3141c360416584b20a3a0a8c15107a21b1a0aec6bf116e1baa0adc1f9096a14e200bc0170d161a1c064413d84ca1a02089c7af082e1f12080c3610a5d03962c18423086e21cc02e80a903b902e62c18581086e296a044c2ab0c4a057c1048759047206fc0e380890c2202e40d2819f01ca00f419d810100b9032602484cd00b61f942e589d8806b07e401a4095882e00fc4b5408f87f601ea043c581051204f40ec407b89aa1592030c0490ac6159446f89f30a960d142c9405b87f617ca024c54d0761003603082df020a0b74032804900b6021c006843f0ca61c3439b85550aee15e40e781bb0282033404780950b1a16dc11283e304fd018601682df020a) (ReplayFast.packedGroup 6 0x144314815f0caa014402c8057000a0084011824705661fbc0ae863d000221443f8415d8042008c5358659000a091c15987ef003e009c0ae83c10246212a0afc021004629ac32c8005048e0acc3f78637002a15240af80bb004e095c21f81710c31057e010802314d61964002824705661fbc318863d01e200840118a6b0cb2091c2a4800505661fbc2bb85030af210b442980010c6218dc467835d10e9057600280370c1d0536117809901220532039c40310fe10cc03940dd867203720a8c1df0991053e04c886f002608ca0a6c29d011d037e06b883881b31d3c06c81a101be070a041c035010502d626b80b482830fdc2b2413d88321faa032c065139900de0008036818b080c00740858a9e087c11f827f007615842b1808507be031209cc563052a158209bc2fb075502560a38094811b02340c9409589a60254116408f8e2a023c02485e8826b0fa44544113893e143c0c141099006119c3c1404b809608b202fc4a700be1f82080c38103a903ee03880550712131207cc4a7125502be08680ae81ef0e2429b40f18a9223142bb82dd10ea14841af40eb88520eea072c2a1014e03ba06ec87f050224e206cc29b0e9e0684146409f805a1dcc000867a81071c542f140818186031c004809f010602042a040cd819a119c12480cd13ee001c1008aa70c59033607580e501f2286c2f282ab01ee03c405383af019a0d5c06c80dc81f31acc124871d049603b207bc3bd0bed03b64b2869281d70b243e9892f0bcd039612580eb01ca288c3e940e584920394075ca1b0c190396126824b0e3a1a4c07280ed01ee1df407586ba81ef1c5435940ed81da19c4515877481db197435886bb13c2276c1fc83f113be247a072c0ed0efa1aec072869a81e310742058765081610741ad860c81db158c2a7870681d708ec12681f501cb28ac33c40dd81ba03b206cc057000d033619a8473060103262a7856104fa00ec16e81cb035e175a05ec0f711c500d601a814d0ba902e617682ef077102260f282dc802f1ff44d98259002e02e449980888173005c4d980b9077e151c25781bc802f26cc12c89b3074a26cc00b82650a0d02e605c800108de26ca05cc9b300021a3c1b9800104ca1b32057c375123a0cca02fca6509ce208c4e88138802f000400b89b300be0964347867d083e1a4c2b380010d1e208c34b80bd077e11d4142405f9366005c02f82590cf9017e4d9801701721a6c34980010d1e185c343868b00be134c34b84a7049e0a1433f8691015e258205ec9fd0d21017e02f879d0d2d017e30b86870d16000434784a7049e0a1433f805f0d2102e64d98259002d02ce2f4854d0bc500d64a28034815f135426781b3045a175429e85e907e2158a02fc05f012b14f42b0405f845e024c2b0854d0e2a15842b2853d07f217a401ac22f011a0a7200bc7c700020b6405d8017017a00040598001006a1abc35883bf0a8e12bc359403584ca039401a82850f3a02ba01ac00112661b3200bc6f3002e1a6435c80350f3a1e4a01ac7850ef6017c32880350172025416640b98ca2160449c80b90a1a0844537894c817b1a3c2fe869081671ba43758285095e1bb2057c4b5095e1e0a055c43901b1021e20b84070bf501a6076806901d101ce2968456801b08e44518a0e8003003400087890002003450b406b839a0b7201ac6510b3e15fc2c18513059a19443d78113015e1f12000c035012e01ac01a8001109e292a035c3ed1161012e10b82190db900d601a81b1006a000442383ef00961e7436a404b8832159c310803f09ba267c219857f0a2614ac3d7845c806b00d4025405381f20b4a025c001076a210c20682af065615a4270833a806b2114000c00100960b1436c8053006a1e5c03589dd0e9101ae3c3846300d61e5401a879704b21a6c0fb82db0212041411381470d76052c0a187370ec2194c49d85c9145207241648905037501ae01a8797012e096434d89a70f0e19541a640358e6e1d8432980350f2a0b740f482df020a0d0a01ac0bb102a147c10c870d059200d2029c6d912661bd2025c00100d6012c029406f8872160a029c7c702f21b3a025c00100d6014c037807304b20e6c05d82df05ba040c082810900962a5c48d83ed07e60fec04383c91372210422d843307ea1e0c4d081e90d1629dc34640878e8a2684344404b809601ce0b282dc80df014c0f6808704b220940398097152e0b7c16e804b0e521cec34481e70b560502025c04b02020b7c084810505ba246c1fd83f3152e01bc43882ad110a205417a8135118217242e381e7029d01ce33f80730da5021e24f824480e720943638491005e187c364851f087e0b7c16e89db020a079c1828315062e0bcc0f14053873602ec02980f1012e205416e821b043a0b7c0828109110a26c443783f503e6004c09b88c10b8e053c0fb81e70eb60502029c05312da205416e853d043222142b0813f099606cc23186450d6614543834053873602ec029830f00e603c404b88151192086c10e83fb110a26c443783f5010d01ce029838700e6025c4f38097061e2a5c48d83fb102a086c10e888510de021e00989c280e71b2430f86c505be0b7408281e1039e01cc2b084cb0a7212a436840738d3e153c0b4405380a603c404382df05ba04140848073152e02ac40a821b10e2040444281d900261e2c2e4848d0f59)) (q (ReplayFast.packedGroup 6 0x8a4001803b0a86001409480330c7a02c44a083b90846009c015813d0caa116c22e83d7063a0c3c01d8941084618d42e7864d0162116c22e836f0636010429184fb11e2013c5364041800a132c26987f913821912015c03b000608a400280330c7a021c05880cc804f00ec0028229006618f44a08423000604a40128023090a097430c8011091e125404386490c9a142c24140118c3223ac24a85cf0c99000e00280270c1e000c0088033116600ac32a83f700761a1410b86310c6e005449f88df00921594116854b068a17a413485170c31004601d8005116600ac32a80270c1e0fdc00180bb0082031411f809b00c2004403e409b800a22cc0158655004e183c1fb88de80fb250c32a40618caa0fdc4a18655017618dc03e809b00c216ba062c03b0c62005429f822104460e841cf80110bb9010601d8005008100ae0028003007600ac04587bd040d00ae06780050fde21f401d823b0a8600ac062847104e50316001803b000a22cc3f786310c6e00541318621042e08bc062822c8057000c01d8543027e00ac13187bf0c4100ae00287ef007608ec028861904e60abc01581670182010c077840d130a17ea015c2af027e00ec405847f0c9a00ac32484690bf610344fa8196819f000c061c03304d21864322803b08c602be3e58a6c81030d4c27a84ba8067097c3104027804e00ec0198003078a18d41348619033601ca013c005116600ec013862100831fbc3d282170c6218dc00a822f001e08b2013c00304c602bc01d8081000a22cc3f78003004e029401983c50c6a016402b80510c3223ac0cd864908d2030c31480cf0c32027407780e901b617ec02089650c39030e3248469007608ec00287ef00b2015c318863704f60214169865514d2207c2b7864d017f132c1ba81f70a5102be01d8081000a1fbc3188637052e0abc3f680850ca90276205841d0bf5020612f8002801700bc21a400982c61912001c005007622cc31e854300660f54058800b076e000c063810d0c5a20fc32a8441057a00ea001c005116600ec31e80b10a8600cc1ea800b076e10ac1cd8631002a229c49982430a7a088411180290c32027400483690006042c2d78080813b00ec0bb8072805300ec31886370051002e01d853f114d002601d80090016030c40c810d0c4209743164063813a00ea019c033017e018c0458005114a26b2031c08b01ba00ea019c0bf00760014057863d116618c431b8015016200cc08687a50186031c225800900c6090c0ba82e1039a168a019c005015e18f401d862d006624cc310403380a2016402b80330fe20014057863d007602c41d6841d081617ec066c46914da00ec12e88350c3100ce00280af0c7a00ec05880bf0002229404b862d0c420a8406680330caa15a4210840d0bf613843224033806600ea066c03b114a025c31080010c5a1fac15e8654817f001445980af0c7a02fc04583ed075a183c04b83f70c42210c32a40bf807602c406184410f4502be01d801f0042033431080af06ee0342057c03b000a02bc30780cd0c42085c45985430476009400f86310c6e005408180bf088e112c1b781210fde09cc1c88907084a0bc419e83210c6a228418983110c8a19342558463124229b430e847d098609d205fc103000a02bc30788b307da0fdc32a81210fde191441188210c9a02fc30e40dd8f7a1882066c25f0452001400f8021019a081c06840cd800a1fbc08182630c3203340028229040e0aac4518644815f00ec02c805700a2007c0028021015e029413180d10c32097c08187ef075a1074073840b01c203342fd846914da20340d38628819b0e7430e40af8076188410b822f003e008404580d10206001409082df0fdd01ce324805f88c6191201dc15d00be0334310803b0c4a01cc12886190552107c002888d0ff21fd4322407382ba017c066862104321894002860f000a094c40a863c80bf057413d862500b2015c011802100be15cc0b0405f807600143f7815d0c4a01cc02f86410076001430587b70c8a118c5318a5f01b9017e01d80050fde0574312805f00e7183c0008615049a095c3108619111a01cc322405f800a1fbc312805f0c32095c3e3863c80bf061c322805f007605743128005049a188444680738fc61fe202fc05f0a8600ec51a827880bf00ec002860b0fde1894328825b04b218f403988b30c8a014402c8057000a18f400087f10c32017c1ed864d0c6a07dc24b80ae80e7014402c805700021fc4002860b077e1edc14280730c8a1f9c53180dd89c203742fd40738822159c1df81a500e613742fd403b82ba195401d862d019a188410c854f0c4a008c010824705ce0b9415f8659045e233c09bc08b07da1f6a066c2490c4900ee32a815d04f6189402c805700a2008c002802105b200ec31e80010fe2057c09b8621048e033416a413782ba153c32880050c7a158c2b08001043208bc04581370f8e22ca09bc34700a2016402b87f10c6218dc21f864508c604dc5368635060a12340c4415f800a150c016860b007618f40ae8625049e005c31086310c6e00542e6403b8caa1894126862102ba153c002815f11661f0401d82570c3100ee10c803b045e18c431b8015067e02d20b0c2d5048d057e028805900ae19540ae8625049a18840af87f10782086400f8021045e022c42a415f926e0576312805900ae) (q (ReplayFast.packedGroup 6 0xe8a034c09b010d0086034802101d1017618280ac804b1eac02e80248187055c00340af809a15fa037c02700de004203cc5810afe14cc03c80ff0056074c01d82d2813b05cc056400380060362041c00302b501fe0018a5080eb000c0574073800629e202ec0030e9d016600181f880af000c456405180060aea021c00300e900ee00188e68057000c1664027800620ea012c00311dd008e00182128043000c0eb401f80060ada00ac0030f850046001805c800f000c00340098a92020a002c51305821612001c015000a033401180030bfe0f0c06e4003800a008c30280111166002401d8057003e15cc21e80030c7a1bdc4cc8041145217ec04e87d880070014001802d01861fba00fc005003e200c0118605007608ec06680250c1601cc37b863d078e033a00fc005019a007c3f7826d0c7a00ac306401f800a181401181f705c6001400888b3019a007c0108103021a18f41e3884a80470044066800900a2009400f8005004e18f402185ff079e2274181802280870014013863d019a099c3ff803b042e09b43f7860500120c3c17f89a1100618343e787f901f204fc3df402380460d2a013c00500a2016402b87f100021fbc01d80cd04c20d243ff4023864212cc1c74011819a001400883cd0c7a0efc1e480230bfd00460668005004e061c00887ef008609bc31e40118022009e00280cd01a209b431e860500fe009c2ff407f800a183400280cd003e0344136863d00b2015c028802500fe12b43f8832504c20e4417888990ffd034600280d10c09037644e860c81a300143f780d11342200a068c005019a033e3f0860c819b000c32840c788f20542062c47901f502fe5408a6c8177044c53640af90f229b2052c90d14d9026e1228a6c810f076c5364081866229b203ec81f14d901ce3738a6c80cb256453640638a2229b2030c4790971017e2508a6c80b711e40c2404d8a1e29b2020c46914d900a623c830c801f127c5364009805218d400780030ca2001400483cd077e18f4011c0050c1e0004026862c8013003c004834f06b2001401187ef08c2016c020860e80b70024027c35506b20ea2020c00f0002048c30a40238046000c328800504da18f401480270c6900a60078009069e0d540018651004a007c1e48320801f00241a7835500061944012801f001e18d40208322801f003c00288b3009e00143f78043005e00a2027c00f009b1914015c03b08c629b437b802380221862007c005116618540268619004618d4061800e804700241a7835500061944012801f079e0c82007c00500061fbc016860b0056003c32680bf00130014011861900121fbc0218615009b000c137865080870014001802d002e182a004c0030ca2008c0044029807602c408680c6804700a43268005004626843f740238086000c328802300520cdc19a8059009a18d4322846313721464474404d8c8a00ec37b8922804f000c328803b0dee19243f386448047000c3288023004e192424e8644804f009c021c0c30c2901062568644804f000c328803b0c8a12b437b8634804700a402c8337087600ec0128023000a120c53680410c6a030c01340418c8a009432c80030ca2007c00282f906460c941bf83cf1166018c31e40158006001400880150fde00b432c402b892201ca014c0030ca200ac02f80410c6a000c32c802d0c5a194413680030cb200b431680110c3200a45364041866e12cc080402b80061944007826d000a00ac31a80150c3200ec01280030ca208ec373802714d900ae01280030ca2007c259838106460be4322400f8006194400287ef005618d42e98381001e183c1e780010c7900ae00280250006194401d823b002a1b9c5368619004e00ec001865104ce1f2c310402980760014013c6f70c7900560018651000a061c00887ef002e09bc30a4011800609ac328400f80061944012801f09660c9a004c26b0c31000e01d86310c6e005400486210bc218b4007803b0012188410b80030a8618c400a8005045e08b4045813f02520a4c008860f06920ab430a890f04d218643e785170c8a1fe41a980271256126c0574027800a183c31886370c9a020432a8049099a016c2f4401180060024310803b042e08bc002808b002218f4499803a80230f04008400f801e009c316400f800a1fb401d80090c4218c431b80150f821f2400788e301e60b7a013c005004e183c3f6803b001218841a4861504d2186444689370c8a1fe44028654804f00143f680090c4200a451d80268053001401d800307820ef431e863503f601ca013c003000a1fb401d801112c618f2008c01f00422152004c05100b2015c01387f10006002430a83c1014a007c01080d110fa0042004c03b00a2016402b89630c520a5c2a18027002202ec16c805100b2015c3f8803b04761f540048276802300ec002862d04be18f44b1800300a2016402b80270fe2104c3168129007610fc002825f0c7a02c402082a1084618dc00a86290fa600ac09f825d125218640088659085e229c0be8243009a00a406380650329010601d800504be0f7431e402b80b20144002841302521f4c07281b90352010a013c005004e1fbc0008615000600ac13188eb004e191400287ef0002185400182630c3200ec015863508c622bc536403386a20d9a015c0010c2a007c00280210ebe0f2a013c3910736) (ReplayFast.packedGroup 6 0x2dc02d82468087005c07280650fc2096c02687271021005e005881b0a86005c03b807d04de03943478547008624b42c085830106144c090811b02fe1a32021c0810106010c2bf81690a26046a021c1210afa1a34086804f02c2010c29a40838a5a044c2bf81210d190206236860480fb19b432d80e1033901de1cd800b1036150c00b806f00fa06b432d825900ee119404080830afe160c043851305a606bc08980ab0675020e3f0812102b6048c19d84e90105021e2bf85830a2600ac08080c4810303440af833a80ef01dc03ec26f01ca26fa03bc00b1036150c00b839b035a030c32d406f894e12d4349404d809a099c132800b1036150c127808900de084c03b854501b6066c04340778016099c3f081ac80df002c40d85430112020407087e100490136133800b103619a4000815901c21f843a04023819e2122005c00b00461f342e9809d04c22044136802304aa09ac34080278692196a011c2611022008c02687cb0419008e2c080270586008c03b800b0f9a160401382c3004601dc03780ad00f901de25980f680df205c130881100161f2c37140258e8e19c2005c0a5061e09b4005807d0fc2129c05d80ad092201bc19a84e901c614e427d811302e21ea4012406f8382143419d85130a1a002c03e80bb094e0b6403782150a7201dc03681d9040228a43e0813f08ce06aa10ac0bb001601f416c81ed03b3051c3df8214838309ac00581c10b0102ee135830f017609ac00581c10b06108c135826d0cb60954340830501620eea005c26b04da095418781df0176005434988f3001502ee18480ba80fb01f4052c261102101f61358693014a09b4338807d04aa0764376400b8dda002c33841d982e60762052c0a502f709ac34940a5804e061c05282bf0dda0ae40bd41c185b2085401380a50f960b6410a826d1266196a052c0bb014a0c2207fc33901fd06ae0d581c0842b206c106c2550291009607f8255094e0bf44ce84e908ee04fc3e08025145106060ae8716801b0984106815903020032109c6df0dd20004330400d84c2099c106800d035b06b43b4400d83520032108c1f9067508360d480a7000f0834003420f80fe28a20d6c1ad0e3907ae0f588128007000c409420d9056204a105c80b102508262b88812840f11fc409411f823e204a039c0731025054e0a98812840b21a44094045808a204a02bc05710250806488881283ff240c40941fd9186204a01ec03d1025067e0cf881283f707fc40941f989ca204a0fac2b1102507060e08812837f06fc40941f3854a204a0e8c29b102506a615588128043103401041a18342204a09cc1d1118d03c607888228253162410182dd03d20622031c16502c6014a02fc12900be018a085c1790acd011e1fc804681e305740858764813703c42a4809b027206a417140f18a92239407840c983e203220f7c7f5102507b6275881283d7083414882e880ff01fc40941e78f1200b438e41e3884e204a0d6c0010ce1022600b865a80f717d404481ad07f201ea0f0c4fb060a124423e41df841a204a0ccc19910250776153881283b7043c170820303e20642087c107021e06420d1c39f072a0e4c0d940ff8a1a03fc2cf4101823204020b7c6850b16068c17b88188153043c05440f5800203d207fc58101fe05ba0ecc0b11179075e01182e8818b04f40b34005800a03140b341d58836159a0d2c9db03490206007808100d1074e090815d02cd06d62aa8a02832f03cc08181b4823704ac08d8010811f065c047404987ee01220e7c7c10406072e0a2858d0393072416e4037873600da029c57f0b0600ec01581df00a507260f881e50311071e06c81c382520582033c44700ce11120dec0f3075906ee070809e832f0ab416b40498092158c46f856510ce152c1a2814d032d039e0738566835f160c029816682030404008418b89e6047209dc40d108504b60e9818a823b042c2b3405b8276016a062c11d025a004201cc129064e031401c409d813a0984366409d84aa1ba410b826b0d1e1da4136866d04aa1ba4058809d0481011e02381ae81b7033c184402181b60082031c12d023a018a0dcc12106750456070854681670454059409b822a026a0dbc1150bc1053608a814c8273045409c4085822a0212004c115001102d608a80b4811f045404740c9822a03220d9c1150f7106c608a82c6835f04542dc41ad822a06da0d4c1150d49069e08a85bc834b04542e44197822a287a0c9c1150bd9064608a85a2831b04542d04189822a16420c2c11509a1060e40782410162198a0c0c81b014200043fb417f821a05820bec13d004d058e0b2807702c505e6085817582ba0cea031c0110046018c29b400b8922002a0b8c43f07a505be21f836a82d3117c509416788ba284a0b2c45b1425058e22b8a1282c31184509412b8256284a096c12d1425046608c8a128237046c509411d823a284a0afc407142505762028a1282b71144509415788a6284a0a8c455142504f61c58a1282530e1c5094127889e284a091c437142504862198a1282270e0c509410d881e284a085c4151425040e2098a128203049c50940fb8832284a07cc44d142503ce1e08a1281cf104450940e5879a284a070c3bf142503760948a1281b30ef450940d186b208da067c3c9142502060408308819b206c01688ba8137233c1f883f90406)))) (q (q (ReplayFast.packedGroup 6 0x80c00987c1005600741f68421081a019c22286850462026412b803f0062042407f86388063000454b8375092a07dc0c781950062166c2cc858b02d6063201fc683007e1a3200ec0170039004e02081591022003400b81f5002607bc104804f0212013454b82ad029e04a4397858c802720440068041008a080c0ac801703ea00dc1f684450c7200fc07f810906e22a5c34289f300261a0c094804d029e1632009c4bd0d0a27cc0a1814b034612f4009833d03660e4c4da822b016a1564341404582b2000412b87f6803b1f04027401782b20074101802d055a0ad400b4043845a25140e4404182b2204402180010cf2194c39b8041056a0ab401d86f504ae259434d403b840600ea020c0430e6e194c0ac8811150a1c3402087c1055a053c02340418e6e194c38687c104060ab405a400d808600344dd403b83961efa006c043102201142118159006e003401d81090b3e160c1648701140900ee3ce8159102207d401b800d0086011402784210076054c16481ff051500ee38384650e0100ae4f389f30df6022c1f68072801b05644088037008601140008049007604243ce81f50d56085c1ec800d0cce279c4f986fb01160fb402081fd005500360ac80bd009e0fb4210840d015205bc0c8800d090e02fa027c1f503de1c1c0a9804e801b04e4006403b82b201140b688c7003600dc21180af02ee1efc1c88217017a15041f087bd006e15cc048803b0362076c197855a806f00dc45d404f83de1832024c21b008a08b40a286ab043608b4098823c808b056410c87c1055a053c0228049009e0f640948053039e16340fa8131047a015637681e3018211944ce4053822227ca027c14f055a080c3e480010476013454b81290b6616342ce80b8809b00043fb87c1028a050c0fa82570d26078c060870e809301140ac814f055a194c39b8975025101160ac814f055a080c3e08109008a194c39b80b5039e011e4b88586808b053c156803b008a208c1f689f3152e073a022c6430e5e073a015c0110056037a021c15907ee00042b185f50282237c29e854b12860bac1a282df05ba064c08385b10086167454a8107030a01244084043910e08f40e6810e80830684426403f859207fa01ac60704be19c2002c08d0466024c14e4003800a057441e800502ba208c00188bb0052000c45d800502ba208c01a803912ba108c1f580d3036a1b4201cc8510e0d00d609d800581e2001401a833b09da042a01ac0031176137407380298e3a03d43b44005800a03ec154856c800b0cec0e2897e8007000c01a84ed037200e4014800502fa160a01cc03509da000c0ba40358006042a014c035023a00a201ac4ed005300a4001833b024205740314029800600a409081c5005203e42b340298052055c2bf852b0acd00a601a80290e3900d601a8003007200043fb812b02f2059a01cc003007201340ac4039806a015400184ed067604040e94035800605e402981668053000c411818b0301000e286857f09ba039c2868003024600d44408535025a01640088071007203e4020802908ca01844178320807313742b3403589ba049c2b3402d85da14ba013c21f1112032416e402581b2017c0e140238f82052c0a189df13c2069200fc1a7006a0622006c1e9088613da005c2190f6a153c40e80470f81000e01f800b00061e2400f800d1332083a00fc25504c2204401287cf0045000e12a8149009e09541308811004a008c056817303061efc0a381ed052604fc0a3804503be007c00182e8804b085c0a44023801a09ac005869d02f6013c32d80230d12095434080b100ba03aa011c5d304d6098440882550d02013c013809c801b008c01284a7022a00e40068811005a009425380ad03be07b4299853900b6002c04e809708ca1f84063815103d61f24514402580861a4c02d8039001a20440168255004a027404b86ed0e8202c4447402580861a4c3a0804f005a09540128064805b002c2a1881b005a01a43c44039807201dc408805b00de0194005804f0a86027c40d809d04aa0d24376406581c2019203bc04f0016150c13080650376206a01cc06f0086002c2a18039102209840f34043809e002c2a184b504d6206c08a809e807301bc0058543007209540f3403980de23cc02780390966010c3df86808073013c03780290072010c349406f80d2206c130881100d2206c135825500b601bc499868080d3013c005854300d2027a01cc04f001600e2037c14700b601a4442809c80d3129c08a405b809e1fda01cc0cf0071013e00a826d0016150c0f3403f8a86002c066400f84a61bb2005c04f0016099c408400b802a002c03486928017003c005881b12ca01fa007c00f0016206c07f805b0f0e01a4349803f067627ac4b281f480d309bc027405b80b60e4449a8a2880b7056402783c700ca151c03787e104b61bb413387cb1021013e3fb800f00161f1c40d404d93a2075419d4043804a1d0201dc1f50415005e14e81c8801f008c005804d002e061c0218271001e013c01d82cf027a016c3f081ad020604040b0405b8016005c021800f103615140708069035a016c0f0857f00f204841434069802e003c00580430a8a0134408818704e2013c1648a29007622340cc400f802e061c007806501b601a202dc66900021cf2027c00b0086013400b85830b02144c091818704e2) (ReplayFast.packedGroup 5 0x4bc38380111332003a008c71d0036049408b801100ae000c3c380070da2004c383821903e608b409f87b5099606fc0cf860c8037000c3c380070da2004c383854f04321c740f98563026e08ba009c71d003607cc011400f800e1b4400780010ce2065c0094017814606f2009c0030f0e001c368800f02b2004c01580168027056400386d100061e1c0098017926e1c1a009c2d90052001c368872f0c86005c0db86ec801f001c368871d03e6037409787070432003c3b48103004e0ba40ef805703f608bc04580e901de03f40b3801d01b2004a013c71d01ba04bc383800f0ed2040c00386d1043207cc01386ed00a200f4077808b045d009e00386d10e3a03740978707001e1da40f98027005b24cc3384027820603cc051802702c9003e0018787000e24dc368400d84aa1bb41358693000e1b443e58646800700dc376800f0e3a001c0018033001a00b436880010ce2214438387c104ae23ca001c00f0e3a00b4001879d0f0500de007871d000e1b443978643036d00ce007871d005a001c36880010ce21e14137825b11e900b60fa802c801f003c41f8768801f003c01982510dd900ce0198671000e0d24368403384d2003e00386d1006623cc0078671110a1da411682190071003e3498033001e00d600388d90da100ce0ee802c800f001c38e80330dda00d412e8692806b001c38e803500e900ce00382490e3900c606b80dd03ad009e09a80e8804b123c0128498800f001c076824b030e0b6401880070c861bb40aa8239052e0abc38380270f0d001e16c81a9000e00c605080a7035900b62b4856b065607e452b402b83a2008e102860c80431e1c39780850dd9007e4b2871c803b05940b181190021006e15c88ba80330afc45d4017859222ea009c06d0065000600a87c700020b740f281f10e5e190c16f8105003d000600080130c861cbc3c387c7011a04bc383854f043227843e480230f8220743da80930b0e0d1c099828307be0ff406a85bb0bf1004e0008159002610240fa856a8027047c1038210801b056440880410026003400b89f30e5e0fb4411801a802f056400c82ad056a005c01d816d00371e7408440198032006c45e8622802f08641ec81ce801b005c0098159102201040068021003a00ac0fa80548057111c10b83d9118e04c40b7806b021d0076408800d0082004c00b802102b207d41f681ef0412042400e8219055a053c1ec81290b1a04c411e86ec804300b40ac4017802605644088041001a1f0400b87bf0d5500761f6804e802f0ad411987bf0096022c3708623053e00840218107088e0fb4065401382b220440208037001a00043fb801703ea)) (q (ReplayFast.packedGroup 3 0x1600980070da2000c3c3800b0e5e190c34988f3003619c446d83f9000a1c54059401b80361c7400ec253001d006e076800a8027003c00386d10026094400cc71d0002095c3384013801e002c0018787000e1b443498011003202543c1888d0e0e0a4c01885ac80231a4c00f800a801f1bb40078007005a1b42007c6ed00061e1c005872f0c86004438e807b032e003a008c00b006a2382007c769000e1b44376821700061e1c005872f0c860532005c12f0e0e001c3688011000219c400780030f0e1cbc00d801304ae1a4c2fa800a8037001c3688011000219c400d82570545006e09787070022004e00180208023) (q (ReplayFast.packedGroup 2 0x1b4438e80290002040c00b8670801b094438e4009800a002c00386d100061e1c3978643001a006c0048670801b002c00386d111e61a4c00780030f0e1cbc321801101ba00343c280950f060074338808f0ed2040c0e380250e822234017870705260acc4ea8194800b003c0028251000a003c00380190da1) (ReplayFast.packedGroup 1 0x15001e00240068001000a002c00187870e5e190c04d40018012003c1288005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h78 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1212,(R Z2354 u14 14),Z3816⟩,⟨(R u1 Z395 1),(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3982⟩,⟨Z754,(R (R Z1761 u66 66) u97 97),Z2815,Z4055⟩,⟨Z961,Z2049,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4153 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1250 57),(R u78 Z2375 78),Z3904⟩,⟨(R u78 Z478 78),(R u78 Z1538 78),Z2679,Z4000⟩,⟨(R u78 Z796 78),Z1866,Z2863,Z4075⟩,⟨Z1051,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3382,Z1051⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2439,Z3926⟩,⟨Z557,Z1588,(R u37 Z2710 37),Z4018⟩,⟨Z865,(R u37 Z1908 37),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R Z4108 u50 50)⟩,⟨Z1125,Z2262,Z3471,Z1125⟩⟩,⟨⟨(R u7 Z340 7),(R u92 Z1433 92),(R Z2487 u128 128),Z3943⟩,⟨(R u78 Z682 78),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2784,Z4036⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4128⟩,⟨Z1182,(R u37 Z2290 37),Z3645,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1221,Z2361,Z3825⟩,⟨(R Z410 u137 137),(R (R Z1495 u89 89) u125 125),Z2653,Z3987⟩,⟨Z775,(R (R Z1813 u97 97) u107 107),Z2829,Z4060⟩,⟨Z971,Z2056,Z3318,(R Z4157 u50 50)⟩⟩,⟨⟨Z155,Z1288,(R u43 Z2388 43),Z3908⟩,⟨Z493,(R u78 Z1542 78),Z2685,Z4005⟩,⟨(R u78 Z800 78),(R u37 Z1874 37),(R (R Z2885 u64 64) u184 184),Z4079⟩,⟨(R Z1072 u69 69),(R (R Z2164 u105 105) u122 122),Z3388,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1421 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1592,(R u101 Z2742 101),Z4023⟩,⟨Z876,(R u37 Z1915 37),(R u57 Z3106 57),Z4112⟩,⟨Z1129,Z2266,Z3491,Z1129⟩⟩,⟨⟨(R u71 Z362 71),(R u92 Z1437 92),(R u121 (R u113 Z2525 113) 121),Z3948⟩,⟨(R u78 Z701 78),(R Z1656 u128 128),Z2791,Z4041⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4134 u50 50)⟩,⟨Z1191,(R u101 Z2317 101),Z3665,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1227,Z2367,Z3868⟩,⟨Z450,Z1528,Z2657,Z3992⟩,⟨(R Z779 u14 14),Z1819,Z2839,Z4065⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 (R u43 Z2067 43) 57),Z3323,Z4161⟩⟩,⟨⟨Z163,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2406,Z3913⟩,⟨(R u43 Z503 43),(R u78 Z1546 78),Z2689,Z4010⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R Z2906 u128 128),Z4093⟩,⟨Z1083,(R u43 Z2183 43),Z3424,Z1083⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1425 92),Z2466,Z3934⟩,⟨Z594,Z1598,Z2767,(R Z4028 u50 50)⟩,⟨(R Z889 u50 50),(R u101 Z1935 101),(R u57 Z3116 57),Z4118⟩,⟨(R u7 Z1148 7),(R Z2270 u107 107),Z3505,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u92 Z1441 92),(R u113 Z2570 113),(R Z3954 u50 50)⟩,⟨(R u7 Z707 7),Z1712,Z2795,Z4046⟩,⟨Z924,Z2025,(R (R Z3210 u122 122) u128 128),Z4138⟩,⟨Z1196,Z2332,Z3689,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1242 57),(R u78 Z2371 78),Z3900⟩,⟨Z460,Z1533,Z2667,Z3996⟩,⟨(R u78 Z788 78),Z1849,Z2855,Z4070⟩,⟨Z1028,(R u57 (R u43 Z2080 43) 57),Z3351,Z4166⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1339 u89 89) u122 122),Z2424,Z3920⟩,⟨(R (R Z543 u73 73) u107 107),Z1583,Z2697,Z4014⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1901 101),(R Z2911 u128 128),Z4101⟩,⟨Z1108,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3446,Z1108⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1429 92),Z2483,Z3938⟩,⟨(R u78 Z629 78),Z1606,(R Z2778 u50 50),Z4032⟩,⟨Z895,(R u101 Z1939 101),(R u57 Z3124 57),Z4123⟩,⟨(R u71 Z1171 71),Z2276,Z3548,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u92 Z1446 92),Z2594,Z3958⟩,⟨(R u71 Z739 71),Z1750,Z2799,Z4050⟩,⟨Z940,Z2031,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z4149⟩,⟨Z1201,Z2343,Z3749,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,Z2356,Z3820⟩,⟨(R u1 Z396 1),(R (R Z1472 u30 30) u157 157),(R Z2645 u123 123),Z3983⟩,⟨Z758,(R (R Z1763 u66 66) u97 97),Z2817,Z4056⟩,⟨Z964,Z2051,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4154 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1251 57),Z2382,Z3905⟩,⟨(R u78 Z479 78),Z1539,Z2681,Z4001⟩,⟨(R u78 Z797 78),Z1867,(R (R Z2880 u64 64) u184 184),Z4076⟩,⟨Z1054,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3384,Z1054⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2444,(R Z3927 u50 50)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1589,(R u37 Z2714 37),Z4019⟩,⟨Z866,(R u37 Z1910 37),Z3052,Z4109⟩,⟨Z1126,Z2263,Z3472,Z1126⟩⟩,⟨⟨(R u7 Z341 7),(R u92 Z1434 92),(R u121 (R u113 Z2516 113) 121),Z3944⟩,⟨(R u78 Z683 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2786,Z4038⟩,⟨Z905,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4129⟩,⟨Z1183,(R u37 Z2291 37),Z3651,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,(R u78 Z2362 78),Z3854⟩,⟨Z440,(R (R Z1496 u89 89) u125 125),Z2654,Z3988⟩,⟨Z776,(R Z1814 u97 97),Z2833,Z4061⟩,⟨Z976,Z2057,Z3319,Z4158⟩⟩,⟨⟨Z158,Z1296,(R u43 Z2389 43),Z3909⟩,⟨Z496,(R u78 Z1543 78),Z2686,Z4006⟩,⟨Z802,(R u37 Z1880 37),Z2888,Z4085⟩,⟨(R Z1075 u69 69),(R Z2165 u105 105),Z3390,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z306 7),(R u92 Z1422 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3931⟩,⟨(R u92 Z588 92),Z1594,Z2753,Z4024⟩,⟨Z878,(R u101 Z1932 101),(R u57 Z3110 57),Z4113⟩,⟨(R u7 Z1132 7),Z2267,Z3495,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z363 71),(R u92 Z1438 92),(R u121 (R u113 Z2529 113) 121),Z3949⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1666 1) 37),Z2792,Z4043⟩,⟨Z918,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4135⟩,⟨Z1193,(R (R Z2325 u105 105) u125 125),Z3666,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1228,(R u78 Z2368 78),Z3895⟩,⟨Z454,(R u78 Z1529 78),Z2664,(R Z3993 u50 50)⟩,⟨(R Z780 u14 14),Z1830,Z2841,Z4067⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2070 57),Z3324,Z4162⟩⟩,⟨⟨Z185,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2411,Z3915⟩,⟨(R u43 Z512 43),Z1580,Z2690,(R Z4011 u50 50)⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),(R Z2907 u128 128),Z4095⟩,⟨Z1089,(R u43 Z2188 43),Z3425,Z1089⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1426 92),Z2472,Z3935⟩,⟨Z599,Z1600,Z2768,Z4029⟩,⟨Z891,(R u101 Z1936 101),(R u57 Z3117 57),(R Z4120 u50 50)⟩,⟨(R u71 Z1163 71),(R Z2271 u107 107),Z3524,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u92 Z1442 92),(R u113 Z2577 113),Z3955⟩,⟨(R u7 Z710 7),Z1723,Z2796,Z4047⟩,⟨Z926,Z2026,Z3211,Z4139⟩,⟨Z1197,Z2335,Z3742,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1244 57),Z2372,Z3901⟩,⟨(R Z461 u14 14),(R u78 Z1534 78),Z2674,Z3997⟩,⟨Z791,Z1855,Z2856,Z4072⟩,⟨Z1041,Z2117,Z3352,Z4167⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1341,(R Z2430 u107 107),Z3921⟩,⟨Z546,Z1584,Z2698,Z4015⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2924 57),Z4103⟩,⟨Z1121,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3449,Z1121⟩⟩,⟨⟨(R u71 Z330 71),(R u92 Z1430 92),(R Z2484 u128 128),Z3940⟩,⟨(R u78 Z635 78),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2780,Z4033⟩,⟨Z897,(R u101 Z1941 101),Z3129,Z4124⟩,⟨(R u71 Z1172 71),(R u37 Z2278 37),Z3613,(R u71 Z1172 71)⟩⟩,⟨⟨Z386,Z1447,Z2613,Z3959⟩,⟨(R u71 Z745 71),Z1752,Z2806,Z4051⟩,⟨Z943,Z2034,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z4150⟩,⟨Z1202,Z2346,Z3756,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1217,Z2358,Z3823⟩,⟨(R u1 Z398 1),(R (R Z1473 u31 31) u157 157),Z2647,Z3984⟩,⟨Z764,(R u43 Z1773 43),Z2821,Z4058⟩,⟨Z966,Z2053,(R (R Z3262 u123 123) u128 128),(R Z4155 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1253 57),(R u43 Z2383 43),Z3906⟩,⟨Z482,(R u78 Z1540 78),Z2682,Z4002⟩,⟨(R u78 Z798 78),Z1868,(R (R Z2881 u64 64) u184 184),Z4077⟩,⟨Z1056,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3385,Z1056⟩⟩,⟨⟨(R u7 Z303 7),(R u92 Z1372 92),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3928 u50 50)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1590,(R u101 Z2729 101),Z4020⟩,⟨Z869,(R u37 Z1911 37),(R u92 Z3098 92),Z4110⟩,⟨Z1127,Z2264,Z3475,Z1127⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1435 92),(R u121 (R u113 Z2519 113) 121),Z3945⟩,⟨(R u78 Z689 78),(R u92 Z1633 92),Z2788,Z4039⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4130⟩,⟨Z1184,(R u101 Z2304 101),Z3661,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1223,(R u78 Z2365 78),Z3866⟩,⟨Z443,(R Z1497 u125 125),Z2655,Z3989⟩,⟨Z777,(R (R Z1817 u97 97) u107 107),Z2834,Z4063⟩,⟨(R (R Z991 u28 28) u148 148),Z2060,Z3321,Z4159⟩⟩,⟨⟨Z160,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u43 Z2394 43),Z3910⟩,⟨(R u43 Z497 43),Z1544,Z2687,Z4007⟩,⟨Z804,(R u37 Z1882 37),Z2891,Z4089⟩,⟨Z1076,(R (R Z2166 u105 105) u122 122),Z3412,Z1076⟩⟩,⟨⟨(R u7 Z311 7),(R u92 Z1423 92),Z2462,Z3932⟩,⟨(R u92 Z589 92),Z1595,Z2755,Z4025⟩,⟨Z881,(R u101 Z1933 101),(R u57 Z3111 57),Z4114⟩,⟨(R u7 Z1135 7),Z2268,Z3496,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u92 Z1439 92),(R u121 (R u113 Z2532 113) 121),Z3951⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1672 1) 37),Z2793,(R Z4044 u50 50)⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),(R (R Z3208 u125 125) u128 128),Z4136⟩,⟨Z1194,Z2329,Z3668,Z1194⟩⟩⟩,⟨⟨⟨Z88,Z1233,Z2369,Z3896⟩,⟨Z455,Z1531,Z2665,Z3994⟩,⟨(R Z782 u14 14),(R (R Z1842 u44 44) u164 164),Z2847,Z4068⟩,⟨(R (R Z996 u28 28) u148 148),(R u57 Z2074 57),Z3327,Z4163⟩⟩,⟨⟨Z186,(R u92 Z1326 92),Z2412,Z3916⟩,⟨Z514,Z1581,Z2691,Z4012⟩,⟨(R u1 Z819 1),(R u101 Z1891 101),(R Z2909 u128 128),Z4097⟩,⟨(R (R Z1097 u30 30) u150 150),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3427,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1427 92),Z2479,Z3936⟩,⟨(R (R Z621 u5 5) u14 14),Z1603,Z2773,Z4030⟩,⟨Z892,(R u101 Z1937 101),(R u57 Z3118 57),(R Z4121 u50 50)⟩,⟨(R u71 Z1165 71),(R Z2272 u107 107),Z3525,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u92 Z1444 92),Z2579,Z3956⟩,⟨(R u7 Z714 7),Z1727,Z2797,Z4048⟩,⟨Z932,Z2028,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4147 u50 50)⟩,⟨Z1199,Z2340,Z3743,Z1199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1245 57),(R u78 Z2373 78),Z3902⟩,⟨(R Z462 u14 14),Z1535,Z2675,Z3998⟩,⟨Z794,Z1861,Z2858,(R Z4073 u50 50)⟩,⟨(R Z1046 u5 5),Z2124,Z3372,(R Z1046 u5 5)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z2433 u107 107),Z3922⟩,⟨Z547,Z1585,Z2700,Z4016⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1906 37),(R u57 Z2925 57),Z4105⟩,⟨Z1123,Z2260,Z3469,Z1123⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u92 Z1431 92),(R Z2485 u128 128),Z3941⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2781,Z4034⟩,⟨Z899,Z1957,Z3158,Z4126⟩,⟨(R u71 Z1174 71),(R u37 Z2281 37),Z3632,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3980⟩,⟨(R u71 Z746 71),Z1755,Z2808,Z4053⟩,⟨Z947,Z2035,Z3257,Z4151⟩,⟨Z1205,(R Z2351 u14 14),Z3757,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1220,(R u78 Z2359 78),Z3824⟩,⟨(R u1 Z401 1),(R Z1494 u89 89),Z2652,Z3985⟩,⟨Z768,Z1788,Z2824,(R Z4059 u50 50)⟩,⟨Z970,Z2054,Z3317,(R Z4156 u50 50)⟩⟩,⟨⟨Z141,(R u57 Z1254 57),Z2385,Z3907⟩,⟨(R u78 Z485 78),Z1541,Z2684,Z4003⟩,⟨(R u78 Z799 78),Z1869,(R (R Z2884 u64 64) u184 184),Z4078⟩,⟨Z1058,Z2154,Z3386,Z1058⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1393 u89 89) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3929⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1591,(R u113 (R u101 Z2732 101) 113),Z4022⟩,⟨Z875,(R u37 Z1913 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4111⟩,⟨Z1128,Z2265,Z3488,Z1128⟩⟩,⟨⟨(R u7 Z343 7),(R u92 Z1436 92),(R u121 (R u113 Z2523 113) 121),Z3946⟩,⟨(R u78 Z694 78),(R u92 Z1638 92),Z2790,Z4040⟩,⟨(R Z913 u66 66),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4133⟩,⟨Z1187,(R u101 Z2311 101),Z3663,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1224,Z2366,Z3867⟩,⟨Z444,(R (R Z1498 u89 89) u125 125),Z2656,Z3990⟩,⟨Z778,Z1818,Z2837,Z4064⟩,⟨(R (R Z992 u28 28) u148 148),Z2061,Z3322,Z4160⟩⟩,⟨⟨Z161,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u43 Z2401 43),Z3911⟩,⟨Z499,(R u78 Z1545 78),Z2688,Z4008⟩,⟨Z811,(R u37 Z1883 37),Z2895,(R Z4091 u50 50)⟩,⟨Z1080,(R (R Z2168 u105 105) u122 122),Z3417,Z1080⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1424 92),Z2463,Z3933⟩,⟨(R u92 Z591 92),Z1597,Z2762,Z4027⟩,⟨(R Z887 u50 50),(R u101 Z1934 101),(R u57 Z3112 57),Z4115⟩,⟨(R u7 Z1139 7),Z2269,Z3500,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u92 Z1440 92),(R u113 (R Z2537 u97 97) 113),Z3953⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1677 1) 37),Z2794,Z4045⟩,⟨Z922,Z2011,(R (R Z3209 u122 122) u125 125),Z4137⟩,⟨Z1195,Z2330,Z3670,Z1195⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1239 57),(R u78 Z2370 78),Z3899⟩,⟨Z456,(R u78 Z1532 78),Z2666,Z3995⟩,⟨(R u78 Z787 78),(R (R Z1843 u44 44) u164 164),Z2850,Z4069⟩,⟨Z1019,(R u57 (R u43 Z2076 43) 57),Z3328,Z4165⟩⟩,⟨⟨Z187,(R u92 Z1328 92),Z2418,Z3919⟩,⟨(R (R Z541 u73 73) u107 107),Z1582,Z2693,Z4013⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R Z2910 u128 128),Z4099⟩,⟨(R (R Z1098 u30 30) u150 150),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3443,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1428 92),(R Z2482 u128 128),Z3937⟩,⟨(R u78 Z628 78),Z1604,(R Z2776 u50 50),Z4031⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z3123 57),Z4122⟩,⟨(R u71 Z1169 71),(R Z2273 u107 107),Z3545,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u92 Z1445 92),(R Z2593 u122 122),Z3957⟩,⟨(R u7 Z723 7),(R Z1735 u50 50),Z2798,Z4049⟩,⟨Z935,Z2029,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z4148⟩,⟨Z1200,Z2341,Z3746,Z1200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1248 57),(R u78 Z2374 78),Z3903⟩,⟨(R Z465 u14 14),(R u78 Z1536 78),Z2678,Z3999⟩,⟨(R u78 Z795 78),Z1865,Z2859,Z4074⟩,⟨Z1050,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3380,Z1050⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2435,Z3925⟩,⟨Z551,Z1586,(R u37 Z2703 37),Z4017⟩,⟨Z864,(R u37 Z1907 37),(R u57 Z2928 57),Z4107⟩,⟨Z1124,Z2261,Z3470,Z1124⟩⟩,⟨⟨(R u7 Z339 7),(R u92 Z1432 92),(R Z2486 u128 128),Z3942⟩,⟨(R u78 Z680 78),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2783,Z4035⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4127⟩,⟨(R u71 Z1175 71),(R u37 Z2285 37),Z3644,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R (R Z2616 u49 49) u59 59) u179 179),Z3981⟩,⟨(R u71 Z751 71),(R (R Z1760 u66 66) u97 97),Z2811,Z4054⟩,⟨Z950,Z2048,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4152⟩,⟨Z1210,(R Z2353 u14 14),Z3811,Z1210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
