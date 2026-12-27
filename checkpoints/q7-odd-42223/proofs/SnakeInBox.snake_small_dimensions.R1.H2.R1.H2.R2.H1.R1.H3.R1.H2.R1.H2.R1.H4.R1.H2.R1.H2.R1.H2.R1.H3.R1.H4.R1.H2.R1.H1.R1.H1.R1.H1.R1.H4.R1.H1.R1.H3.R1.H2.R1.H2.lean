import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2446111 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543273516) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 98531217821735768159698950) (lf 1067481769849749676)) (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 123709085524113) (lf 17114783975)) (node (lf 1946329093) (lf 3959857203) (lf 1810525) (lf 3277079)) (node (lf 414348759850450956) (lf 9224218816401005428890) (lf 9003074085041038983332) (lf 1105987))) (node (node (node (lf 4630683653) (lf 13893009460) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 8560262142083443769480) (lf 15906709713)) (node (node (lf 1433745) (lf 15436873830) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 5570600981) (lf 17114816699)) (node (lf 30238247673875) (lf 6863008549520194945170) (lf 69825364418591) (lf 3309867)) (node (lf 2080595991) (lf 1499311) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 1053962173398220994) (lf 811059)) (node (lf 14026940553) (lf 3288719399) (lf 9076798001593970114710) (lf 17249067231)) (node (lf 7895918115861830975622) (lf 9002839869819446395028) (lf 123709890896033) (lf 3178833)) (node (lf 10805829785) (lf 1515681) (lf 128108608430249) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 1695939) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 15906480269) (lf 1859763)) (node (lf 14161240211) (lf 1369121227842879504) (lf 123159866687688) (lf 3252619)) (node (lf 7969822190145161576584) (lf 12416639145) (lf 15772475619) (lf 3187075)) (node (lf 2886000675) (lf 6778593349) (lf 9224444023324234498218) (lf 98967321215016)))) (node (node (node (node (lf 1204357) (lf 13892943916) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 8486466157489704943750) (lf 69826438291503)) (node (node (lf 918820095555379332) (lf 1835215) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438613270563) (lf 1728595) (lf 16577781943)) (node (lf 99516071190675) (lf 3691405347) (lf 761933) (lf 3244315)) (node (lf 121506572181645) (lf 103916399665325) (lf 4353927054535982596166) (lf 1105999))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 745551) (lf 1071986469257216176)) (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (lf 59926672416805) (lf 48384015106068) (lf 8255283293)) (node (lf 30238650327059) (lf 29140413874196) (lf 123710025195679) (lf 3350935)) (node (lf 1319071) (lf 2089119) (lf 7047274569) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 7315497029) (lf 2056437)) (node (lf 7674638256168252833928) (lf 495422350444281894) (lf 5973401625) (lf 17114783967)) (node (lf 396334361072549908) (lf 30239992635415) (lf 9445746397716005126304) (lf 3293535)) (node (lf 10805813401) (lf 1153024871049330848) (lf 15638012073) (lf 102265050841116))) (node (node (node (lf 110511187435657) (lf 1835203) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 778319) (lf 16443539636)) (node (lf 29138736029715) (lf 1450159) (lf 6376104027) (lf 3350935)) (node (lf 32437539397651) (lf 12416622745) (lf 59930162274341) (lf 10469212167)) (node (lf 11476967587) (lf 6778560517) (lf 7315742765) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 126455380754476) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 3837319124235667931144) (lf 17114718443)) (node (node (lf 385041) (lf 15436734566) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 6107619411) (lf 1007723)) (node (lf 99516071190661) (lf 12282405043) (lf 123709890977949) (lf 3211553)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 131407143526567) (lf 1835015))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 1695949) (lf 1007735)) (node (lf 5435957257) (lf 130303739076749) (lf 4353854988144777773126) (lf 8188166236)) (node (lf 84023517438318590189256710) (lf 103916265447573) (lf 140202699612375) (lf 3227975)) (node (lf 1302679) (lf 17114259631) (lf 7047258153) (lf 109961363914776))) (node (node (node (lf 40133852209157) (lf 125356808634426) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 14832771277) (lf 2056439)) (node (lf 1812127763) (lf 11745452199) (lf 729161) (lf 2105599)) (node (lf 88520954912905) (lf 531454995955236886) (lf 6913040483) (lf 3309933)) (node (lf 10805780625) (lf 811075) (lf 7315742819) (lf 10469629980))) (node (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277356552) (lf 1827023) (lf 974935)) (node (lf 3556941843) (lf 1450157) (lf 14967087323) (lf 3162383)) (node (lf 102814874558611) (lf 1531963) (lf 486444291670442020) (lf 11543085063)) (node (lf 12013854883) (lf 125907571875973) (lf 7315497005) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 128107668906183) (lf 140203773485287)) (node (node (lf 647215) (lf 125358687682646) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 14698569875) (lf 8255266875)) (node (lf 810731505810817156) (lf 12282388643) (lf 121510666272924) (lf 3211559)) (node (lf 1302559) (lf 1532087) (lf 8781695141208057757862) (lf 15435874311))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1925327) (lf 1007715)) (node (lf 10805715085) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 69827176611950)) (node (lf 118208171548823) (lf 134702859460757) (lf 123709890961617) (lf 3244363)) (node (lf 18143888220177) (lf 1548465) (lf 128108608659657) (lf 15033630744))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 15906480325) (lf 2056419)) (node (lf 10134659219) (lf 1958063) (lf 123709622509769) (lf 3187075)) (node (lf 6789122479188201341064) (lf 9076626847213796245654) (lf 6913024035) (lf 3285391)) (node (lf 1335331) (lf 1859779) (lf 7181459499) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 13893173320) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 14027432137) (lf 8523800631)) (node (lf 29138736029701) (lf 11879653521) (lf 14967070931) (lf 3293455)) (node (lf 981886983952629915) (lf 549471593488007194) (lf 9003074085041039229092) (lf 12214255623)) (node (lf 24741763391523) (lf 1630279) (lf 130307900350637) (lf 139649252048936))))) (node (node (node (node (node (lf 286739) (lf 13087637548) (lf 286739) (lf 286739)) (lf 55528894275619) (lf 127008023060679) (lf 1957999)) (node (node (lf 112711552868493) (lf 14362001487) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 14027399313) (lf 17114783959)) (node (lf 3557007381) (lf 3557187619) (lf 761947) (lf 3326231)) (node (lf 86322065875085) (lf 12685107381) (lf 1892455) (lf 1597575))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 8560262142083443753096) (lf 17248919761)) (node (node (lf 1302663) (lf 17047486590) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 6241689621) (lf 16846250171)) (node (lf 47830433718291) (lf 1482805) (lf 12913148743045081579550) (lf 3326251)) (node (lf 6375596059) (lf 1499295) (lf 7047274597) (lf 92369177608216))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 5436448837) (lf 679987)) (node (lf 11879587985) (lf 7449485359) (lf 1777753) (lf 17114816751)) (node (lf 7896026205551422750854) (lf 9002857884217955877012) (lf 9445746397716005191888) (lf 3211615)) (node (lf 123705863954585) (lf 2105529) (lf 15638241481) (lf 94568469331996))) (node (node (node (lf 92919001325701) (lf 14362001475) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 1695823) (lf 1728691)) (node (lf 7748434236364146507923) (lf 11879702701) (lf 119311374549144) (lf 3285391)) (node (lf 7969822190145161560200) (lf 12416639129) (lf 15504007331) (lf 3219847)) (node (lf 6644129827) (lf 4899512325) (lf 1941613) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 117659287601196) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1646665) (lf 13503516619794991923246)) (node (node (lf 918828891648401540) (lf 15301640271) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 712787) (lf 16577650871)) (node (lf 99516339626131) (lf 3691405331) (lf 6241755165) (lf 3277083)) (node (lf 121508719730837) (lf 103916399665309) (lf 4353927054535982596134) (lf 1695879))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 876623) (lf 1153052362329948336)) (node (lf 927837191354318982) (lf 216197523944275980) (lf 50583441014804) (lf 8188166236)) (node (lf 47832446984211) (lf 29140413874196) (lf 140202833862871) (lf 3178821)) (node (lf 14966595743) (lf 17114292407) (lf 7047274537) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 7315628109) (lf 2007267)) (node (lf 1204243) (lf 11879702695) (lf 5973401673) (lf 17114718431)) (node (lf 396330512580509704) (lf 30239925518358) (lf 9445746397715736690848) (lf 3318163)) (node (lf 123705863938201) (lf 565315) (lf 1049465172316979368) (lf 10469531676))) (node (node (node (lf 110512261177481) (lf 15301640259) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372964) (lf 909391) (lf 2023543)) (node (lf 1677893651) (lf 11879686313) (lf 6241869851) (lf 3211529)) (node (lf 50031738724379) (lf 101716973658265) (lf 486445941139456068) (lf 10470088732)) (node (lf 12013838499) (lf 97926681079912863791333380) (lf 7315693645) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 3837319128084159971336) (lf 17114718439)) (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 5839151123) (lf 1007707)) (node (lf 99516339626117) (lf 12550840499) (lf 123709890863261) (lf 3277089)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 135805726941351) (lf 1835143))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1794253) (lf 974947)) (node (lf 3288604689) (lf 130304812884109) (lf 4353854988144777773078) (lf 884828)) (node (lf 84023517546408279781031942) (lf 101716973625493) (lf 9371954918371161129118) (lf 3342663)) (node (lf 1826975) (lf 17114259615) (lf 57731139051561) (lf 10201194520))) (node (node (node (lf 40134925950981) (lf 126456320278586) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 15906513101) (lf 2023651)) (node (lf 3422740499) (lf 1433771) (lf 5973286937) (lf 17249067233)) (node (lf 101715094446217) (lf 64874877337622) (lf 7181475939) (lf 3211631)) (node (lf 123705863905425) (lf 1614019) (lf 7315742763) (lf 13892812828))) (node (node (node (lf 7379454313395251101828) (lf 17046683715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335497) (lf 1958095) (lf 974903)) (node (lf 15944596496389) (lf 11879686289) (lf 14832853203) (lf 3211535)) (node (lf 120407060603027) (lf 67074169126954) (lf 486445941139210276) (lf 11543830572)) (node (lf 15235080355) (lf 1026932878649893058) (lf 13429720636300764741676) (lf 15033761832)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 8560262142083443769540) (lf 131407411994799)) (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 981902380672499858) (lf 8255135803)) (node (lf 810733705035423876) (lf 12282388627) (lf 123160135041180) (lf 3227943)) (node (lf 2214846491) (lf 1532079) (lf 9076843046387410583718) (lf 15436144742))) (node (node (node (lf 1105927) (lf 15033876534) (lf 1105927) (lf 1105927)) (lf 25841275035683) (lf 1794243) (lf 1007699)) (node (lf 14026940557) (lf 8707709976289488486540) (lf 9076798002144061571222) (lf 69827176611934)) (node (lf 118209782161559) (lf 6936804533563976614036) (lf 141302345474265) (lf 3260747)) (node (lf 1297054836638056464) (lf 1548449) (lf 128108608659625) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 647235) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 13758931085) (lf 2056403)) (node (lf 10403094675) (lf 1450033) (lf 123709622509721) (lf 3195139)) (node (lf 7969714099905612644488) (lf 12416639157) (lf 15504023779) (lf 3309935)) (node (lf 2617548835) (lf 1613893) (lf 16040960235) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 15034024008) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123428) (lf 15101206733) (lf 7986798679)) (node (lf 1677893637) (lf 1450129) (lf 16846151899) (lf 3326223)) (node (lf 981886983952621714) (lf 549471593488007194) (lf 8707908163813707907236) (lf 12214919222)) (node (lf 29139809902627) (lf 56630687899719) (lf 15906676941) (lf 98967589650476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962706092076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 7896134315035445444742) (lf 69826438324327)) (node (node (lf 95118293049477) (lf 14362992726) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 15101206673) (lf 17114783927)) (node (lf 3556941829) (lf 3557187603) (lf 6241869853) (lf 3162395)) (node (lf 121506572230797) (lf 12685107373) (lf 61029808365639) (lf 13422878792))) (node (node (node (lf 2508919334607006007301) (lf 15033860148) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 95119098552453) (lf 647245) (lf 1153052362330144976)) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 50583441129540) (lf 16846119099)) (node (lf 30238650343447) (lf 3557179428) (lf 123710025195735) (lf 3211569)) (node (lf 6375596055) (lf 2089143) (lf 57731273498697) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 7315529805) (lf 549504032302579762)) (node (lf 14027071633) (lf 7449468971) (lf 5973401673) (lf 17114816735)) (node (lf 1253401) (lf 9002857885867424645268) (lf 8302034753247350751392) (lf 3244383)) (node (lf 15100813471) (lf 2105505) (lf 15638241449) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 663631) (lf 9224480056518695862450)) (node (lf 1220629) (lf 11879702697) (lf 123159866572952) (lf 3293443)) (node (lf 1269787) (lf 101717107875993) (lf 1876069) (lf 10200743943)) (node (lf 3615787041520735256611) (lf 55530236715013) (lf 7315742821) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 15033794604) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 3837319128084159971396) (lf 13503584176538449985582)) (node (node (lf 918828892453707908) (lf 15302516836) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438747488291) (lf 745555) (lf 2056315)) (node (lf 86321931657349) (lf 3959840803) (lf 761885) (lf 3326235)) (node (lf 121508719730829) (lf 103916399599773) (lf 4353900032388126785574) (lf 14362001415))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 876611) (lf 1153052362061512880)) (node (lf 1187857) (lf 486415151055323172) (lf 1761367) (lf 999532)) (node (lf 47832447049751) (lf 3557064724) (lf 123710025162911) (lf 3227973)) (node (lf 1302683) (lf 17114292399) (lf 57731273269289) (lf 10201096216))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 7315496973) (lf 2007251)) (node (lf 1543675923) (lf 1450159) (lf 48934106505241) (lf 9445881521099734106334)) (node (lf 396334361072549896) (lf 64874877435942) (lf 9445746396616225063072) (lf 3342687)) (node (lf 10805813393) (lf 581699) (lf 1925227) (lf 13087506460))) (node (node (node (lf 110512261243017) (lf 15302418532) (lf 110512261243017) (lf 110512261243017)) (lf 468396903785332744) (lf 1712335) (lf 1040503)) (node (lf 29139004465171) (lf 11879686313) (lf 6376087579) (lf 3178765)) (node (lf 10404368998033204142098) (lf 12416524441) (lf 486445941139456036) (lf 11274616839)) (node (lf 15235063971) (lf 125907840344261) (lf 7315693613) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 3837319128084159954952) (lf 16040911023)) (node (node (lf 253959) (lf 17047347326) (lf 253959) (lf 253959)) (lf 102816082665643) (lf 14698602707) (lf 1007675)) (node (lf 702645114753925252) (lf 12148170915) (lf 123160135155916) (lf 3326241)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 9076870068535266394310) (lf 15301640199))) (node (node (node (lf 11074183301) (lf 12214460470) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 1925325) (lf 974931)) (node (lf 5436088337) (lf 6936768500368374268044) (lf 4353827965996922093590) (lf 2089087)) (node (lf 100615582834835) (lf 134702591025301) (lf 9371950412022486253726) (lf 3162443)) (node (lf 1318945) (lf 1144016572148727966) (lf 7047028777) (lf 13892780056))) (node (node (node (lf 22541666230281) (lf 139650460008506) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 14027432077) (lf 2023635)) (node (lf 5570224147) (lf 1433767) (lf 729113) (lf 2105569)) (node (lf 119307280490633) (lf 12282290327) (lf 6778806307) (lf 3244399)) (node (lf 15100813465) (lf 1630403) (lf 7449960547) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 1712209) (lf 8523800679)) (node (lf 29139004497941) (lf 11879653521) (lf 16846135515) (lf 3244303)) (node (lf 120409073885339) (lf 67074169126938) (lf 130307497435301) (lf 12080021511)) (node (lf 8338730055520019054755) (lf 918844288368394372) (lf 15906726117) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (lf 125905424130211) (lf 8560226109437932765320) (lf 9372022478413690945710)) (node (node (lf 1187975) (lf 139652339056726) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 6241804357) (lf 17114816747)) (node (lf 1237015) (lf 12550824099) (lf 1826911) (lf 3326247)) (node (lf 2214846487) (lf 1532063) (lf 9076870068535266164902) (lf 17046683655))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 1925315) (lf 1007667)) (node (lf 10805715081) (lf 8707709976289488437388) (lf 9076770979996205891734) (lf 69827176546398)) (node (lf 118208171532435) (lf 9002857885867424759972) (lf 123709890961569) (lf 3293515)) (node (lf 10805829789) (lf 2105533) (lf 15638257865) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 1695811) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 15906611405) (lf 2056371)) (node (lf 12013723795) (lf 26941189365801) (lf 119311441666201) (lf 3219847)) (node (lf 7969822190145161576596) (lf 101717107974313) (lf 15772459235) (lf 3342703)) (node (lf 2885984291) (lf 5167980613) (lf 15906726115) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 14027432081) (lf 7986798647)) (node (lf 3556974613) (lf 1466419) (lf 14967070875) (lf 3211543)) (node (lf 1286173) (lf 12550824091) (lf 9003056068993060733092) (lf 12482723847)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 15906676909) (lf 100067101294636))))) (node (node (node (node (node (lf 1106053) (lf 11543371820) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 8486430125394151096454) (lf 69826438324271)) (node (node (lf 112711552966797) (lf 1835087) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 8265082710607389065360) (lf 16577781975)) (node (lf 86321931657363) (lf 3959873587) (lf 6241869853) (lf 3195163)) (node (lf 103914386137229) (lf 12685107357) (lf 61029808136231) (lf 647175))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 125905692598437) (lf 876621) (lf 1153052362330144944)) (node (node (lf 1433759) (lf 139653278580836) (lf 1433759) (lf 1433759)) (lf 59926403964965) (lf 50583441129492) (lf 1144052309766652090)) (node (lf 47832447000599) (lf 3557179412) (lf 140202833862875) (lf 3309873)) (node (lf 10805829783) (lf 2089135) (lf 57731273498665) (lf 98966247473176))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 6241755205) (lf 2023669)) (node (lf 14027202705) (lf 7449468967) (lf 729175) (lf 17114783983)) (node (lf 13745439023113) (lf 1499191) (lf 9445746397716005191840) (lf 3277151)) (node (lf 88521223381137) (lf 12685025441) (lf 128108474212521) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 1835075) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 647239) (lf 16443547829)) (node (lf 15944596496403) (lf 11879702697) (lf 1794139) (lf 3326211)) (node (lf 32437673631771) (lf 12416622761) (lf 59930162520133) (lf 10201653272)) (node (lf 11208532131) (lf 6778626117) (lf 59930565189677) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 3246987285079943315464) (lf 16040943847)) (node (node (lf 139271) (lf 15435874383) (lf 139271) (lf 139271)) (lf 58827831861283) (lf 679955) (lf 1040507)) (node (lf 99516339658901) (lf 3959840787) (lf 6241755165) (lf 3178785)) (node (lf 6936696433977169445004) (lf 12685058221) (lf 4353927054535982366758) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 99517413499013) (lf 12175328519692063703106) (lf 1153051262549885104)) (node (lf 3288473609) (lf 103915460010125) (lf 52232641372183) (lf 999516)) (node (lf 84022336846697872777953286) (lf 101716973740181) (lf 140202833862815) (lf 3211591)) (node (lf 14966579355) (lf 17114292383) (lf 7047258185) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 15033909306) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 14027432133) (lf 2007219)) (node (lf 1812111379) (lf 16040468655) (lf 5973401625) (lf 17249067233)) (node (lf 396334361072533512) (lf 64874877435926) (lf 1859683) (lf 3178861)) (node (lf 15100813469) (lf 680003) (lf 7449976939) (lf 109961632350236))) (node (node (node (lf 6198790635083801870468) (lf 15435874371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372936) (lf 1695943) (lf 974951)) (node (lf 1946329107) (lf 11879686289) (lf 4501428942933745877018) (lf 3326221)) (node (lf 102815008792731) (lf 833265998702641304) (lf 468429893160960036) (lf 11275395112)) (node (lf 11476983971) (lf 112713432342661) (lf 59930162339885) (lf 13892911144)))) (node (node (node (node (lf 1597603) (lf 102266661453876) (lf 1597603) (lf 1597603)) (lf 88255274414894044026257412) (lf 119311039013063) (lf 17114718383)) (node (node (lf 647199) (lf 15034138710) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 14430134419) (lf 8523833403)) (node (lf 810733705035423890) (lf 12148170899) (lf 123160135155868) (lf 3178789)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 9076870068535266394278) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 13893025846) (lf 13221666949) (lf 13221666949)) (lf 8412526037914533249156) (lf 1794255) (lf 974899)) (node (lf 5436219409) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 572024230805094494)) (node (lf 118207768879251) (lf 103915996881045) (lf 123710025212113) (lf 3195211)) (node (lf 18144022470681) (lf 1548473) (lf 15638257893) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 14832738501) (lf 2023603)) (node (lf 3025491222364862709779) (lf 16040452263) (lf 5973286937) (lf 3162371)) (node (lf 119309428007061) (lf 16577388695) (lf 7181492323) (lf 3260783)) (node (lf 15100813457) (lf 1728707) (lf 7449960491) (lf 15033663516))) (node (node (node (lf 24740957888517) (lf 13422420040) (lf 24740957888517) (lf 24740957888517)) (lf 128105521160357) (lf 1513254010252525584) (lf 8523800663)) (node (lf 1946361877) (lf 1450153) (lf 14832853147) (lf 3260687)) (node (lf 120409073868947) (lf 67074169061402) (lf 9003074085041039229124) (lf 12080701492)) (node (lf 1351717) (lf 1026932878448541828) (lf 15906726061) (lf 126455112319016)))) (node (node (node (node (lf 2483200005) (lf 12080242740) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 8560262138234951729288) (lf 17248919785)) (node (node (lf 1302673) (lf 15302656100) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 6241804309) (lf 17114816731)) (node (lf 17044108140563) (lf 12550824083) (lf 69825364451415) (lf 3195179)) (node (lf 6375612447) (lf 2089147) (lf 9076870067985174806694) (lf 17046757502))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 1925339) (lf 811091)) (node (lf 11879456905) (lf 1433647) (lf 9076798002144061472918) (lf 69826908110942)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 141302345474257) (lf 3342667)) (node (lf 123705863954589) (lf 1515697) (lf 15638257833) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 1597519) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 14832738445) (lf 1859795)) (node (lf 14161207443) (lf 26941055115281) (lf 123709622395033) (lf 3227907)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 15369789603) (lf 3252619)) (node (lf 6644080675) (lf 55530505183301) (lf 15906726059) (lf 94569274638376))) (node (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 15101206729) (lf 7986667575)) (node (lf 29139004465157) (lf 3691421747) (lf 9224371956933029675162) (lf 3227927)) (node (lf 414348759850500116) (lf 12550758555) (lf 9003074083391570215076) (lf 12483354682)) (node (lf 29140078338083) (lf 98531217785703672605851654) (lf 15906480301) (lf 102266124582956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ae2598643069d 0x1bfc002823d025d 0x1bd436e86e10db6 0x10f400c412f8de6) (w 0x21441f084a4887b 0x96414046dd908e 0x1a7c22048ad8b7e 0xdfc15d48af8d3a)) (q (w 0x1a5435648b1871a 0x22d60ba83809167 0x1b9e00286e90dcd 0x22de24282f90c59) (w 0xa0414181e704c9 0x1b7c3af87389173 0xd3a45dc005085e 0xbfc19348bd823a))) (q (q (w 0x230624a84c0917f 0x1b7a461c3010649 0x231600286e18dc2 0x26c36d87630de5) (w 0x4c11a48c7800a 0x30431742358012 0x3062e282f90506 0x1544464c2090ad9)) (q (w 0x233624285489197 0xa8a060c22b0181 0x7a615e82bb03d2 0xc92467c301064d) (w 0x8c42bc48d1841a 0x19c45c48d38bfa 0xdb41d482f70156 0x2356122834c9173)))) (q (q (q (w 0x2aa46bc5e30d61 0x99246cc1c503ae 0x84c19248db83de 0x237e03f80c891bb) (w 0x17cc36b87610e9d 0x81419248e1800a 0x26c37486fa91c7 0x1aca472c7330df7)) (q (w 0x23a62f188e78a02 0x122c475c50d094d 0x16ac43f48ed898e 0xc940fb828291df) (w 0x23ce28686ae91e3 0x23d628985110881 0xbcc15e80bb0c5d 0x9142c548f78bfa))) (q (q (w 0x23ee2ad859691f3 0x1ada47ec31b0031 0x16ec2cb48ff8a3a 0x5941ba49018ab6) (w 0x1bcc3b187369207 0x18b2482c09b085e 0x8ac13f490785ee 0x1fca484c5c706d6)) (q (w 0x170c413490b83aa 0x243e17b8626921b 0x244626f81d502c1 0x244e422877f0031) (w 0x24562a885a30add 0x1c7a48bc223101d 0xd9c13c471f8ec6 0xcfa48cc2eb0446))))) (q (q (q (q (w 0x247618b891b8212 0x18ba383c7630e0d 0xbc448fc47f0daa 0x122c25449218bfa) (w 0xcf2492c4c71247 0x86c19e4927862a 0xb9617280aa9253 0xb34495c1a90155)) (q (w 0x24be1ce80aa925b 0x24c633982ff0699 0xd62499c2ff0651 0x1aba49ac2510632) (w 0x17b435649378d2a 0xbb414149398d1e 0x156c2bb493b8446 0xc7c18e8018927b))) (q (q (w 0xbb41138282927f 0x250e17382809283 0x251614081e70505 0x251e1d383a90155) (w 0x252623f84df0a99 0x24ba4a5c5ed0d65 0x1ba439f492f8736 0x25360e5815a8dd3)) (q (w 0x23f24a7c2990701 0xebc05548fd8632 0x17641bd43ad875a 0x25461158340875f) (w 0x10ba4a9c30706e9 0x157c2bc49558e6e 0x256629680aa92af 0x1f8a4adc63d0d5d)))) (q (q (q (w 0x137c4a6495d85fe 0x257e33c834e929b 0x258631b863d0d75 0x1af24b1c69706e5) (w 0x12a235ec6bf0c62 0x103235fc3270c86 0x14ca058c4110162 0x15aa299c1af09fa)) (q (w 0xcaa2eac5cf0baa 0x1a3c356432b8602 0x259e3b186da92cb 0x10ba4b4c5510ad9) (w 0x2aa36cc6d90e6a 0x2aa167c0c3059e 0xba4055496b8906 0x15742bb496d85f6))) (q (q (w 0x7542a6496f8bea 0x125425b49718daa 0xea44b649738a4a 0x25de309862d12eb) (w 0x1b344bcc52b0809 0x184c34088af0b2a 0x6ac06180aa92f7 0x25f6116827e8357)) (q (w 0x25fe1c183130679 0xcb24c0c66706d2 0x16b4136498381fa 0x9141354985848a) (w 0x18e435649878b4e 0x1041a849898ada 0x193c1a2498b807e 0x19f446a433b8676)))))) (q (q (q (q (q (w 0x100c2dc859a868b 0x23f24c6c55b0d0e 0xd640ae81610052 0xb41fa48fd8276) (w 0x9fc2bc857d08b2 0xc04471498f845a 0x1ac431c856c9323 0x26561f8857c9327)) (q (w 0x265e02d84d70295 0xaf24ccc2410699 0x1b8c39d499b810e 0x81c13846e3885e) (w 0x26762e4862e8e77 0x15e24cfc0fd0951 0x19bc45449a18b76 0x269602d814e9347))) (q (q (w 0xf8425549a789a6 0x15bc31f84a89353 0x26b609d84bc9357 0x12924d7c5510ad5) (w 0x1ce421749b18916 0x26ce33988408e73 0x15e24dac13f06b1 0x8c41a149b78b6e)) (q (w 0x8ac1b3833c9373 0x26f624584a69377 0x5ea4dfc1af02f5 0x1bcc04d49c181b6) (w 0x270e1c7833c8de7 0x2aa4e2c6030c55 0x1632171c2ef05c6 0x19fc1a749c787f6)))) (q (q (q (w 0x190c25349c9824e 0x15fa194c3291397 0x12ac35583db0bc6 0x26be1f089ae939b) (w 0x273e0928121118d 0x26ea4e8c2ff0649 0x18ec25349bb8cce 0x11024e6c9cd13a7)) (q (w 0x100c4b985950ac2 0x155c2ac88ba93ab 0x27661f084a893af 0x1ac24edc48b098a) (w 0xe4419d49dd8c7a 0x27862e288a693bf 0x1aaa4f1c65f0b3d 0x180c31649e58d2a))) (q (q (w 0x27a62f6881293cf 0x24ae1ac82d51255 0xc9a4f5c2ff06a1 0x199c45349ed81ea) (w 0x1cfe39f842e93df 0xc9a4f8c3670675 0x27d608189f39396 0x2f4014815100e1)) (q (w 0x1a04309859480e3 0x27de090814a82a3 0x1cb24fcc06d0501 0x1b5c002472d8ebe) (w 0x71c0cb46d78ec2 0x1a3c35d49fb80fe 0xbe4035828093fb 0x95c30a859693ff))))) (q (q (q (q (w 0x642500c6470c96 0x157430e4a0382e2 0x256c1934a058ab6 0x135407e89f2940f) (w 0x22ba505c5011413 0x2aa506c6a1108a 0x14044f94a0f8efe 0x284e2ad81509423)) (q (w 0xc9a50ac68f0d5d 0x1944be4a178c6e 0x146c219851692fb 0x62c45e81588a2f) (w 0x2ac17a80670792 0x19cc17f83a70752 0x1e4c1b683a51076 0x145c0e486d11112))) (q (q (w 0x184c2db88fa8a37 0xe7c4c8884e917b 0x228434088bc91f7 0x22f61a683450472) (w 0x1fca50cc5c30aed 0x282c3dc851b11f6 0x4dc11680188a37 0x19c0ac8283128a)) (q (w 0x10fc28a48fb85ea 0x286e24584b4928b 0x15ee2c0864b0af5 0x1606357863b0949) (w 0x2876239846d0c59 0x58c06484170809 0x23ec033855b02a2 0xe941d380ab1172)))) (q (q (q (w 0x171450e836d0752 0x56220bc6d105ee 0x105c45cc047008a 0xbdc1e4818b031a) (w 0xc9a20bc6d106da 0x62c45c48fb8206 0xe9c1d483970156 0x62e1b683c9073e)) (q (w 0x15040c58767128d 0x1b3c191846d090a 0x84c3dd454185ee 0x110245cc5c5064a) (w 0x18ba50fc45d0c22 0x1eac34a88b911ae 0x14043d482ff073e 0xa942a082f70d9e))) (q (q (w 0x288603380c89173 0x218431584170c01 0x28840c584730872 0xe7c1cb8513031a) (w 0x22e40ea836d0792 0xc8c36782f70a82 0x62e28d8a0b054a 0x105e24583fb0969)) (q (w 0x2aa2a0c1390155 0xb921d8c3b10766 0xe940c543b385ea 0x218610289d08317) (w 0x25b4022804b0841 0x1b4c26f854b0a5e 0x16d43c248b983aa 0x23bc3f54a238ede))))))) (q (q (q (q (q (q (w 0xf4c1ea841a91df 0x1ef423f8976944b 0x1ed42da85ab0f62 0x168436987a30ece) (w 0x16d42d487f6944f 0x23d43e048ef91de 0xe7c4164a298fd2 0x8144c889d11457)) (q (w 0x8144ae4a2d9452 0x28b4081832d064e 0x20ca4aec4730c22 0x251a516c7eb10c2) (w 0x17d43128a2f890a 0x1fbc3b78a290fea 0x28c636988e311ba 0x28ce17f83011455))) (q (q (w 0x26445154a319462 0x1a541b94a2b8fc6 0x1784142839f0fca 0x28a434e85f50aba) (w 0x28aa2f0c8e30fde 0x28c42e585e105fe 0x28b42688a110206 0x11ec4bd45e192ba)) (q (w 0x1241ea846f12ee 0x16dc2ad859702a2 0x257630986810da6 0x25ee3698a2f12ed) (w 0x2846024804b0b39 0x11b421c86010c49 0x1b4c508897b0862 0x1fd2514c6130d02)))) (q (q (q (w 0xc92515c213040a 0x274441e85ed13ba 0x14042f0895d1456 0x156c23781508bc3) (w 0x16f45088a2912f6 0x22424bdc6810c26 0x284641b87ef068a 0x18b431784f1143d)) (q (w 0x170c26f88b90a96 0x1fbc3d187e91216 0x11fc36982051456 0x242e1c387c69173) (w 0x178445c8a330649 0x146c1d2818b1416 0x152c24089468317 0x2aa28dc6d30a56))) (q (q (w 0xb922f0c3a30742 0x106a172c3c90362 0x12fa45cc45708a2 0x14dc240861b0a82) (w 0x22e421089d50882 0x137c343840312e6 0x150633689a28a6f 0x186e27984f1096d)) (q (w 0x1a1c20188b90a2a 0x6c405549a389ba 0x287e30186b893ab 0x28a60e481d50a2d) (w 0x18bc22e85db0881 0xbdc4784a2b8c5a 0x238c3fc836d00da 0x17b43df88a70b86))))) (q (q (q (q (w 0x256c35786b30d1e 0x97c4ac48f18a02 0xd8c47e84bf00d2 0x268c201813b0a6e) (w 0x21042de8a2909ba 0x21d43cf87bf113a 0x19c43398541112a 0x15ea29bc66b0cda)) (q (w 0x1fe40fb88fd8b8a 0x1acc47183250bc6 0x16041ed83e1114e 0x21524acc4d105fe) (w 0x140449b89a38732 0x140444089591082 0x140450a48f191e2 0x140450a88f092b3))) (q (q (w 0xd320c5ca0b0316 0x4dc25d48f18472 0x18fc250856e9417 0x61449f8380945b) (w 0xf6c2bd4a2f810a 0x28ce339834e9463 0x28d624584c70949 0x234251bc11d06a1)) (q (w 0xdb41e44a3985fe 0x28f60eb89469477 0x22fa28dc4d90a35 0x17dc3154a3f8206) (w 0x137c1b74a418c22 0xe4c0e783c90a96 0x11c450e87d30b92 0x1462521c47f05e2)))) (q (q (q (w 0x10dc5218a4582fa 0x8344b44a438862 0x170c2f187df101e 0x28ac31585a10b92) (w 0x18444ba88091006 0x1dcc401851111ea 0x27d2523c47f1012 0x146c41c8a49898e)) (q (w 0x1dec47a8a3d0f8e 0xc8c52185011062 0x1b5423f82f11482 0x16f4309862c9497) (w 0x1dac4a68766949b 0x1f224a6c047008a 0xe7c527c84511ea 0x11fc1788a410206))) (q (q (w 0x140449b83270daa 0xc8c5218a4b05fe 0x27d43e14a418daa 0x146c40584c7148e) (w 0x20244bd8a3d1022 0x1b542808a410ee6 0x146c4ac88128a37 0x164449f866492f7)) (q (w 0x13cc27a83b50b26 0x1f428c827d0876 0x1874064807f0562 0x28404f81d700d6) (w 0x108a03ec45d013a 0x281a158ca2507ee 0xf4c1fb493f8a02 0x40c07e87a087ef)))))) (q (q (q (q (q (w 0xf5449f88f51483 0xac426f83f7083a 0x11fc2e4862f08ba 0x199449783208563) (w 0xb5c30e85930b22 0x28ac13e84f309ea 0x1c005800d044a 0x17dc03e82b10012)) (q (w 0x18bc31689210cd2 0xbc41918a430b92 0x1e8203ec6d508fe 0x40c07e87af11ea) (w 0x17dc03e806d127e 0xbc423f85c90c5e 0x1f619186d51486 0x32422f807f0a31))) (q (q (w 0x13d65128a2a8563 0x27f43cf892f10a9 0x1abc34788548b23 0x24fe49b85908b27) (w 0x152c28e84f10562 0x51451484df0a6e 0xbc423f86d50a02 0x285408187dc8563)) (q (w 0x14f41e48393140e 0x17fc315453d8a02 0xed428c82d9144b 0x6cc1c9838509e2) (w 0xbc436a83c90a96 0x73c5208a069457 0xc8c1b7853d1456 0x14f617886d50a02)))) (q (q (q (w 0x152c034851d127d 0x28a426f82b10a6e 0x290c03e853d028a 0x1b5423f851b12f6) (w 0x63a03ec5010646 0x120c46f42b180fe 0x213c3c9892e8a37 0x19c433988388a6f)) (q (w 0x10c421b85148a7b 0x140449b853691bf 0xbc428d853791be 0x24fe03e85171452) (w 0x214c4bdc2ff0689 0x28ae49b882d0fca 0x2032520c45d0a29 0x213a49fc07d127e))) (q (q (w 0x24dc2c94a43926e 0x24fc0348536948f 0x7dc13e453780fa 0xbfc1a689330472) (w 0x24dc3d5882d01fa 0x292e26a87b8927f 0x24fc4d9c66d1365 0x146a49fc92f128e)) (q (w 0x24ca528c2f1039a 0x1d9c13e80fd03ee 0x172449f80490ef6 0x294e4978a42927f) (w 0x12ac2fe85c31461 0x24cc0fb820d0f2e 0x1dec3b3876f01fa 0xbc4525893f14a6))))) (q (q (q (q (w 0x18ec46b82bc927f 0x62419484a703ee 0xca2518c50101ca 0x294449f4a5583ee) (w 0x14dc46f85170a02 0x170c2bd493f80fa 0x1aac2f18569101e 0x129c255863b07b6)) (q (w 0x1e9407e893303ee 0x22c2528ca4b0ffa 0x28c40c784f71482 0x292c0e6807f1486) (w 0x294428b839305e2 0x294c280807d0a6e 0x294449f804511be 0x1f6280807d0a6e))) (q (q (w 0x1bda29bc4af0b19 0x22c40f446f78eb2 0x13dc28a843508ba 0xbbc03f8a31031e) (w 0x145c1c980a1039a 0x24fe08e815c8a2f 0x146621884370a31 0x251c4978501148d)) (q (w 0x195425f4a418a32 0x24dc3e444b98972 0x27c1da44bf93ea 0x18ec46b4a518142) (w 0xa7425381f7056e 0xbbc4974a538652 0x135447d87a094af 0x13543d482ff14b3)))) (q (q (q (w 0x1f60c5807c94b7 0x297635c86030c4d 0x15ea52fc8b1031d 0x1c3a530c5fd044e) (w 0x38a531c6f10ec2 0x4f600c80ab027a 0x1e4c46f8517125d 0x237e268887a8a2f)) (q (w 0x26a28bc07d0a2e 0x14045214a6394c6 0x184c31345178a2e 0x24dc4164a438da2) (w 0x62c28b880c94cb 0x28be1c68a2e8a2f 0x17dc11b801711e9 0x17c1bf88b1056a))) (q (q (w 0x121403f80c9031e 0x1b541e4836d125e 0x18aa02fc2f1070a 0x1fc497847308da) (w 0x297e1c282f114be 0x1aac02f868f1129 0x28c452f85e30bfa 0x1b541cf85010646)) (q (w 0x17e514838505e2 0x1aac30185e30c55 0x1f74242868f0d72 0x14044fa805f1482) (w 0xbc436a839f0ce6 0x180c29c862a9483 0x1a3c35c85f702b6 0x1dac3cf88f51462)))))))) (q (q (q (q (q (q (q (w 0x29043c1878b008a 0x1b541cf834f023a 0x27d417f8a2905e2 0x14e61c286730a02) (w 0xf8447a85f9114d 0x18ec34784a510ea 0x17e628085e30d56 0xa743518a2f0575)) (q (w 0x4bc04d4a4191ea 0x148428f8904825f 0x123c24688ba94cf 0xca4253820b03f6) (w 0x122c247813094d3 0x16dc3af86dd0dfe 0x180c30586270eaa 0x28ac0d282450482))) (q (q (w 0xd344fe86b90fca 0x1b541e4836d069e 0x212417f898b028a 0x4c63478393126e) (w 0xf2429d893f069d 0x21542fc81308a77 0x27d44258a4f0b9a 0x24dc29c8a29097e)) (q (w 0x167a098c5010ce6 0x158430c86cd12f2 0xd3451582390d02 0xdb409886d3115e) (w 0xbfc5148a310a76 0x27d44258a4f0efe 0xe4c2898937108a 0x14043398539097e)))) (q (q (q (w 0x4c628b807d05e2 0x1e14423805f0f9d 0x14044fa89370262 0x290202fc51700fa) (w 0x23d43c281318bee 0x295c268887910b2 0xe14268878510f2 0x14e447d87ce8a73)) (q (w 0x211a29cc4d105fe 0x17c2688539126e 0x17e28b807d0a02 0x20c447a877b0261) (w 0x20dc3bd8a57106e 0x40c5034131870a 0x140409887c70a73 0x145c280805f14ca))) (q (q (w 0x297c1cf85f880bf 0xe4c51881cf0daa 0x3f4529413189a2 0x4c43c1876711ea) (w 0x4c626883930a02 0x173425583dd14d1 0x1e043b388f501fa 0x295c3b787830f12)) (q (w 0x262c280813105d6 0x4c633982ff09a2 0x22344cb85c50fdd 0x191c4e6453b87c2) (w 0x14ec08e84c10ca6 0x221444685e30af6 0x122c1ed83e10d56 0x12ac0fb84890c76))))) (q (q (q (q (w 0x1ed407e8329094e 0x1344098847108de 0x295415a41318a02 0x23d414e86a3145e) (w 0x216426a80fd14ae 0x4c443c87b10f0a 0x4f2098c3930a02 0xa6c03f8185010a)) (q (w 0xadc15e864f052e 0x157417589cd1462 0x29a442885e30fca 0xf741f086ab109a) (w 0x7dc244863b0916 0x173419484a70956 0x21243d58a4f01fa 0x212c3bf88451086))) (q (q (w 0x1404268898b126e 0xe4c0be82ff0ce6 0x4f450487b0827b 0xf22098c5010262) (w 0x1b542e2813d86de 0xadc14a88d8830b 0x178c2bd82f1030a 0xf6c1f086ab0fb2)) (q (w 0x129c25581f70c76 0x1f3c3b580fd0652 0xe1452c89f50f42 0x4c428c82ff0646) (w 0x140402f807d0a2e 0x12fc2688846852b 0x14040988937052a 0x4c602f851700fa)))) (q (q (q (w 0x17c0988a090f51 0x23ec3ee405f8a02 0x1a5436e413185fe 0x199214ac6b10c76) (w 0x27120f8c1f303e2 0x1b5449786b9090a 0xa6e50a8812852f 0x17c2808329873e)) (q (w 0x17d414a44bf8316 0x121431542958bc6 0xa544a3851985f6 0x12fc50a88130c22) (w 0x13443b985010daa 0x200c47a807d100a 0x145c0c5805f1012 0x1f447d87c280fb))) (q (q (w 0x62c02f87fd05fe 0x1f62fe857a80bf 0x62e228845d0c55 0x12e214ac84b141d) (w 0xe6452344bf8276 0x1aba28bc501074a 0x117c15d453b8a02 0x13543db445d88ba)) (q (w 0x145c02f45f9898e 0x145e49b87fe80bf 0x58c22f802f0119 0x1c8a36ec0671442) (w 0x1ba6148842f0dd2 0x64c37fc37f0569 0x1d8c3a94723871a 0x2116217860b0e6e)))))) (q (q (q (q (q (w 0x322442c51d0d75 0x27ec242854d02aa 0x1b84384415580fe 0x414370c16d000a) (w 0xc940ee80d10342 0xd3c1b98375119e 0x24dc281869505fe 0x1a428d47098ce6)) (q (w 0x82c302824a8a37 0x1c6c39b8005085e 0x1d0c3af87630dbe 0x140c28485230e8a) (w 0x14e2105c2c703b6 0x174445d45398a1a 0x1914356832503be 0x3c424f86950602))) (q (q (w 0x140c1808327020a 0x1d3c2f941df8a12 0x1b7e21787350ec2 0x64c01a81710231) (w 0x1c6e03f8723032e 0x15b239ac68f0d55 0x17fc15d47378c82 0x19b40ef8a148e9f)) (q (w 0x23d607e8326915f 0x20ea061c0c31259 0x552496c1f71266 0x1c8c072892d0daa) (w 0xe4c497807f13f6 0x1c8e467884e82ab 0x1b4c1e481570a8d 0x41c0bd84fd0e46)))) (q (q (q (w 0x27ec1da819301ca 0xe4c050809f00fe 0x22bc427472382aa 0x1e4443388871146) (w 0xe4c1b683c90daa 0x24b6391894702aa 0x219c41d8709109d 0x17c0aa817d0f22)) (q (w 0x25e61f08572927f 0x2144423820d0b62 0x17f44a489cd8fca 0x178c45985e30daa) (w 0x1032503c92d02aa 0x21442578a0987c2 0x136c23a85b7109a 0x180c2a385490c4e))) (q (q (w 0x164435c88530a3a 0x13442da834f068a 0x1f9442382ff0d1e 0x25244d9882d10aa) (w 0x240c0c844af8daa 0x1a5446780e51207 0x24b450384af0602 0xe4c0aa8723128e)) (q (w 0x162a0aac05f127e 0x6944fe44af8c06 0x1c2442a4723869e 0x914136492d90e6) (w 0x288445989cc927f 0xf2431185fd0a36 0x5ec21f81e90bc6 0x64c1d189fb020e))))) (q (q (q (q (w 0x1fc1d0839900be 0x5541c983630bc2 0x146e1f0841082ab 0x11c444486d50a91) (w 0x17c0aa862388da 0x27362f182b682ab 0xc8c1c9871b125d 0x27ee459884e8e37)) (q (w 0x5f442788670e11 0x281e33982ff1316 0xad2507c06104f1 0x1c6c5034a298546) (w 0x281e41d805f02aa 0x1c6e0aa805f0e35 0x233c38480fd0f59 0x28be36a83c89457))) (q (q (w 0x6143134a318726 0x1cd41f085e310a2 0x484499820b0956 0x210c3d5884701fa) (w 0xbfc391898b0646 0x28ac23586030ce6 0x152423f84e3095a 0x1ae44fe851d0a8e)) (q (w 0xd341a7892d0d1e 0x61617f86731316 0x13542a6847f0f61 0x6160c284c309a2) (w 0x1efc496c51d13f9 0x28c41e181849317 0x28a20c2c39302fa 0x46421f800b044a)))) (q (q (q (w 0x64c0cb80db02f6 0x251c1d483a700fe 0x6161c98323030a 0x61236dc6db0009) (w 0x1c6c503815500be 0x6141b78a2e830b 0x281c0aa83930646 0x281e07e88ce830b)) (q (w 0x1c6c0c287a9105a 0x17c311418582aa 0x4841054185830a 0xd341a789fd0d72) (w 0xe640c2420b9392 0x36c01a81188c47 0x178c0c98197057a 0xc8c2f089fb00fe))) (q (q (w 0x3f450b471b8726 0x55402f871a93f7 0x270238dc623030a 0x23340c9819709fa) (w 0x1b541d185e100fe 0x17c311871b0726 0x233c4254185830a 0x6143da80fd0c46)) (q (w 0x14344fa415582aa 0x188e36a8948830b 0x5541cf81311081 0x19cc47d87c68263) (w 0x1b543eb471b8c6e 0x27061b683c91293 0x1f642fe82970fad 0x6143478933041a))))))) (q (q (q (q (q (q (w 0x2b4120812e852f 0x4be497834d069e 0x259e00289670df9 0x4ba37bc6f70135) (w 0x1f0414b810501e2 0x1da40a283851382 0x1c8c0c287d10f96 0x1c6c0c287c705fe)) (q (w 0x1f3c31187d6825f 0x270626882ff11f6 0x270441986231075 0x17c098812f09a2) (w 0x82a097c39902aa 0xbfc3e887cb0ed2 0x23f43ec41318d1e 0x12ac2f183db0ad2))) (q (q (w 0xa5c3e081310e6a 0x6141cf87dd0e46 0x3f449981f705fe 0x49c25941318f42) (w 0x100c2ca420b8916 0x4bc09842978d0e 0x6143e3818502aa 0x55452d81550e36)) (q (w 0x1f4a097c399025e 0x4be0aa812f0a72 0x22bc3e383a50fb9 0x1f2c3e887c90e12) (w 0x151a098c5390ed2 0x1aba311c6d30a56 0x15442c5471b93a6 0x55409781308e47)))) (q (q (q (w 0x4c62388532825f 0x101a038c04500e1 0x11cc30e415587aa 0x10161ea8404880f) (w 0x14d2204c3d50811 0xf4c1f9453388e2 0x126e1eb849a87e7 0x982132c04904c9)) (q (w 0x12413142618092 0x14d616888da84c7 0x5020a1c0470285 0x11b42434141808e) (w 0x1be022806e890f 0xfd2039c04500e5 0x11c40d543f587a6 0xb3e23982ce8357))) (q (q (w 0x280230ec4731409 0x199c46948db8b7e 0x4ce01f813291a7 0xff223bc46508ed) (w 0x10c1ff43fd8086 0x1006021840087ff 0x148a02ec03d00b9 0x11ac305452388d2)) (q (w 0xfae1e583ea8c17 0x92a306c46b0c19 0x104126424b8082 0x24260368908849b) (w 0x2502490c5c31241 0xc1c4af49418b8a 0x25a62d1896892bf 0x82a4e0c5c913fd))))) (q (q (q (q (w 0x169c465420b8992 0x27d626389bc9197 0x21124ebc3d113ad 0x1b4c4bb484588d6) (w 0x263e006898e92ef 0x13d24e7c03f139d 0x11c17244f5943a 0x16372800485cb)) (q (w 0x26a372c6f50135 0x1be404d46f18de2 0x10be39e842e8137 0x1bc237ac7610e09) (w 0x1d8c36d46f18ec2 0x1be63b189548db7 0x1d5a382c75f0e61 0x1d2c3a447318eb2))) (q (q (w 0x163a580048e7b 0x10ba04dc74b0135 0x1ca4377442f8e96 0x1c0e39487028ddf) (w 0x1c52386c7290e19 0x1ca438e47158e52 0xf661ec80188e3b 0x621e9c3d30031)) (q (w 0xf5400c43d787ae 0x10ee21d801887ab 0x62394c85f0031 0x200c00c474990b2) (w 0x1d5e3f480188e97 0x623acc8750031 0x1f3400c475f90da 0x1d8e43880188ec3)))) (q (q (q (w 0x623e6c8650031 0x20c400c47e99036 0x1ebe3d780189007 0x110200cc8690031) (w 0x342204015802a 0x5e00b8440801b 0xff2220c7830881 0xf341ff43fd879a)) (q (w 0x10061e6840087ff 0xffa1fec46707f9 0x119c20043ff88ce 0x55623781548803) (w 0x1022202c46f0809 0x12429a440988de 0xf5602583d48a6b 0x1102394c7890e51))) (q (q (w 0x1e143a444418f16 0x1d2e3b9874a8e93 0x1d623abc76f0ead 0x1e5c3af47598f3e) (w 0x1d863b587608ebf 0x1f323b1c79b0ec5 0x1ddc3f447838f1e 0x1f363bd88028f17)) (q (w 0x623d7c7670f5d 0x19fc10540198f26 0x5c00682368417 0xaec15a85f70bfa) (w 0x1fa60198088846f 0x16662cc86530b39 0x16763e0820d0fb1 0x1ce2401c31d0701)))))) (q (q (q (q (q (w 0x1ab4283850f0d22 0x1554322481b8d66 0x216603080c89063 0x217e18183051189) (w 0x219603484830191 0x21a618f831d0875 0x12e425d868702a9 0x20cc26b87a890db)) (q (w 0x13fe35284fe90e3 0x21d63d784cf0f05 0x255624286cf0c5d 0x27fe1c6807f0569) (w 0x280644f85b10fe5 0x186634086190b29 0xfd2502c6790699 0x28a62be857908b2))) (q (q (w 0x239623388e50801 0x28ae11e81f904d9 0x273c12082dd04dd 0x29061f184aa9463) (w 0x148a523c23d139d 0x9045234a4f8e8e 0x14c1038024948f 0x96080807707c6)) (q (w 0x14e00b80151225 0xc1c4af8a470699 0x5c3a540778cf2 0x42c0bd4a53802a) (w 0xa4252ac1970326 0x146a002c0050e42 0x42c19f451b8b66 0x87c19e4721862e)))) (q (q (q (w 0x82c4264a59862a 0x54006878a94b7 0x123c2534a5f802e 0x294e0068a5294cb) (w 0x35e247812101ad 0x792534c04f04d9 0x1302535c2890ab2 0x3402949e393c6)) (q (w 0x16cc1f089aa80a7 0x169c2a8858c94db 0xffa537c67d048a 0x15ba538c6e50e0a) (w 0xb541314a7387c2 0x37e06f866494eb 0x5c00680150f99 0xf8420a4a77906e))) (q (q (w 0x6c406c814094f3 0x4740a5414186b2 0x8e41a0835901ca 0xc44138826f03ee) (w 0x297e4108a5e94f7 0x29f601f803d0295 0x2242536c4d314d9 0xe8c1714a7f8b3e)) (q (w 0x1b643764a818792 0x28661f68a188ddb 0x1d5a541c3a312d9 0x2a160068017002a) (w 0x165a543c22f0675 0x1fbc5424a898c06 0x12a41f486da950b 0x155451686449517))))) (q (q (q (q (w 0x1912546c30d03fa 0x1ada547c3cf07a2 0x6ea548c46b08d2 0x67c35d4a6394c6) (w 0x1a5c0d286ba9527 0x123c4b38132952b 0x13a425349678916 0x2a540a444e9891a)) (q (w 0x148a54ac6971526 0xf2c2544a978e86 0x13a42914a99879e 0x1a5c4e486bb1537) (w 0x141427484ee953b 0x932277c48d02d6 0x93638c8743153a 0x2a7e027802304e1))) (q (q (w 0xfaa550c4490955 0x1b9c395830d1062 0x1912418c73f0db2 0xf6433243af875e) (w 0xd6c19f4aa387ae 0xf40a64aa58622 0x15642c64aa7807e 0x2a3c183882e9553)) (q (w 0x2ab602d826c9557 0x227a557c0ad0115 0x244a558c80d0462 0xcf2559c10b0226) (w 0x15b255ac31106b6 0x19cc40a4ab783fa 0x2aee23f85489573 0x53a55ec4d90c45)))) (q (q (q (w 0x152255fc0550372 0xb7c1384ac188f6 0x3ac08f81489587 0x3441bc411f89aa) (w 0x2b1e3378588958b 0x9ba564c66d1529 0x2314565c27103b6 0x13c1078270959b)) (q (w 0x14ac46683b0959f 0x2b4e186864495a3 0x149c055807f14a9 0x16c53c4a558a5e) (w 0xaac226807895ab 0x1e60fc8289055a 0x15fa155c5c307e9 0xff42c642ad8abe))) (q (q (w 0xd34523834e889b 0x7e411e826a95af 0x2314027873a95b3 0x2a0c1e4473b95b2) (w 0x14744664a8386b6 0x53a56cc5e10d76 0x12543324adb80ae 0x21ac3ca890495bb)) (q (w 0x20044824adf9116 0x2412570c8070ee2 0x15e2571ca7d1532 0x2ada572c55b0b72) (w 0x2a7c1f54ab78aaa 0x2a761838a9c95cf 0x26cc41d8abd1065 0x1ff255ec6730a7a))))))))) (q (q (q (q (q (q (q (q (w 0xbf418383430462 0xf3c1e584a485fb 0x2bae18b87cc95d3 0x8843a5810b0f85) (w 0x2a9419e82330462 0x20ea576c35b0622 0x2bbe33989b30da6 0x62578c05b0825)) (q (w 0x2bce3eb810b0226 0x2bd602a804f15ad 0x4cc57bc1a106e9 0x190c31a848f15ea) (w 0x1cac1f584a9124a 0x2a6439f86d90e06 0x1f0a381c04f09aa 0x104257ac391071e))) (q (q (w 0x1fc2f04af980b6 0x2bf633686b895f7 0x2bfe3eb83951019 0x2c063c888671209) (w 0x20c2303c6070d71 0x148c24589250246 0x5240a786bb009e 0x2b2433681bb134e)) (q (w 0x1d0c39f871509aa 0x15441264b038df2 0x2314187848f0c8a 0x1234252424d959e) (w 0x2b161878ac4960b 0x17cc15382070dce 0x2b2c1378271049a 0x1540a7814b0166)))) (q (q (q (w 0x13545648b030122 0x1ce437c873f0cda 0x20ea217c42f0ea2 0x227c3338aed153a) (w 0x2cc565826f049a 0x2c0c0488055029e 0x1d0c451866d1592 0x221c37c87390da2)) (q (w 0x1b5426a8a9914fa 0x93611e834c8123 0xd0c18b83150eb1 0x65c3338231010a) (w 0x2bf43ee88a71026 0x2bec0cb45f38da2 0x22543ee88130ea3 0x2a7633689b30f3e))) (q (q (w 0x228a393c72705c1 0x173c36a86d115fa 0x2a343734aed8d2a 0x221c4338a9d0e7e) (w 0x39436a86d10f22 0x1b5443386de95f7 0x3ec57d85f308d6 0x24604880e501d6)) (q (w 0xc342f9c28906f1 0x3ec0c886e702ca 0x1cfc21780e501d6 0x221c43387d71146) (w 0x24436a86d10f22 0x2441c889488123 0x1434225850315da 0x24634a88b30d5e))))) (q (q (q (q (w 0x2092576c3070689 0x2460488a070daa 0x1ee257dc30706f5 0x83c4d54afd8daa) (w 0x8c44e14b0787d2 0x24457e49c38cce 0x12a40ce89668123 0x13541f08997134e)) (q (w 0x244c0b980529613 0x65c0c88085010e 0x522559c84b1566 0x213a549ca93024a) (w 0x4ba048c0910daa 0x2c363ff8b0b85e2 0x2c3e39c85551189 0xf6c2e1840d10ed))) (q (q (w 0x157c588c57f0af2 0x119c23286670442 0x42c08987289627 0x156c563888e962b) (w 0x2b1e23584670a9e 0x2c4623384651621 0x53c0a489a70e05 0x1e4462470389aa)) (q (w 0xb7438180eb01f6 0x1bbc39c86fb0376 0x1b9a03cc73f0e2a 0xdd40278289061e) (w 0x6740cd814b06ee 0xdde39f84d50e06 0x2314186828906e5 0x1ce41bb80eb01f6)))) (q (q (q (w 0x8ec14681e48513 0x123c2b488c503cb 0x12ac58386430c7e 0x79211dcae9094e) (w 0x231418681fd0aaa 0x2ba411d80eb01f6 0x15a4059827083cb 0x8ee02a84ab029e)) (q (w 0x5b4186828f06f5 0x10b437987070db6 0x2aac339882e851b 0x1e0440087cb0ea2) (w 0xbc4409428f90ba 0xdde1ad83a50792 0x20cc1d38a551575 0x210441d877b106e))) (q (q (w 0x1bbe1bb87c70ffa 0xddc55e8645060e 0x20fc205895c8ea3 0x2af44d9883d1076) (w 0x269a58bc6730cde 0xd3a58cc997033a 0x1bbc58dc307024a 0xc1c56b4b1d9632)) (q (w 0x251a58fc42d0856 0x295652a8b21919a 0x1ff441d877b106e 0x2c8e1bb88410f8e) (w 0x2c5a592c3071331 0xeba593c66d06ee 0x1b5c187848f01a2 0xebe21682170e2e)))))) (q (q (q (q (q (w 0x10b64468797128d 0x22f4490895d10fd 0x2484440442d885a 0x10b621688a71146) (w 0x1dcc40489471025 0x190c3778245085a 0xebc54f84a9082a 0x9c456584d50646)) (q (w 0x15aa1d7cb2704de 0x2c7c591442d8aa6 0x1d4245ec2bf0c0e 0x18d433686731612) (w 0x135454c8a7d0c66 0x29f458486ee8ea3 0x2932377c4d51532 0x21dc44782f108fe))) (q (q (w 0x2b8c57088871126 0xc1c04c8ad692bb 0x224c1d38a549613 0x118c3c488870fa2) (w 0x1bbc5848ae315c2 0x295626a8a99163a 0x29f452a8a911605 0x135458387511532)) (q (w 0x2c8c15f89048ea3 0x2c4252ac377106a 0x2b1c33382310bfa 0x13545718adf15c2) (w 0x2c7452a83071332 0x2c9c26a8a9914fa 0x103449088769333 0x119423388071116)))) (q (q (q (w 0x6ec58c83ea94ab 0x1b6438187110e56 0x2b8626a8a990df2 0x13c0dd819d0295) (w 0x1be4388870315c2 0xdd20cec4d51532 0x12a40dd86430336 0x1be4381819d0e22)) (q (w 0x2af20cdc4d51532 0x2a7420083a515f2 0x67657a86710cde 0x29b424e8abd1061) (w 0x2a6400181fd1356 0x1544fb400389aa 0xc3a886ef118a 0x29f4217873906ee))) (q (q (w 0x2bd426a8b071532 0xc34339824c8007 0x1e245418751106a 0x140c00184630126) (w 0x2bd42f585e50d2a 0x2c72001c8b30bda 0x794571842f9592 0x2bd454c8a7d0e72)) (q (w 0x129c24686350476 0x16244ae41e589aa 0x11ac04b80991522 0x12341f081e508ce) (w 0x12ac11d86350c7e 0x135434a8003094e 0x22cc2f585e50bda 0x79634a88f28007))))) (q (q (q (q (w 0x8ee04a81bb154d 0x67454688c5011e 0x1be439c872f0e22 0xa3c07d80eb09aa) (w 0x254a0cecaf501ca 0x1bbe0c8883502ca 0x118c3c487d11506 0x1a5428184a3033a)) (q (w 0x17b457a85eb0bca 0xb0c135419d81ca 0x6743574751858e 0x79400186951166) (w 0x67624786448007 0x13542174831861e 0x22f4146442f95ea 0x5b457d428d95ea))) (q (q (w 0xafc30387071646 0x53c0dd8a630e22 0x135453e828d009e 0x1ae41d7428d95ea) (w 0x52c0a780b50166 0x20c414680ad00aa 0x1b7c2e785d10ba6 0x2c9c2178a9914fa)) (q (w 0x2662146c4d515ea 0xa34049842b1522 0x2312146caf5164e 0x52c1538207158a) (w 0x2cc02a8acb04e2 0x29f439c87030336 0x1bba059c4d51532 0xe445898a83162a)))) (q (q (q (w 0x118c3c487d11116 0x142414685e90166 0x22cc2f186950a06 0x66e00184d503ca) (w 0x1aba146c6b906ed 0xbf20cdc6950336 0x1914183883d0cce 0xa362e785d1051a)) (q (w 0xa3436f8a55110d 0xa3657a8b27051e 0x2c5c1d289ef1549 0xa2403c428f8cda) (w 0x1be438884d50476 0x15416f8acc80f3 0x23e39c8079011e 0x21741478a831555))) (q (q (w 0x8ee3e583910f02 0x286431782fb0115 0x21dc11985c308fe 0xe440cb86671622) (w 0x222c5638887081a 0x23c23284670fa2 0xa3415285e90476 0x140c28484a3093e)) (q (w 0x13540f285e30d2a 0x1abc07d80eb01ca 0x24445980030336 0xd6c54040038d2a) (w 0x182c39887468337 0x174c1b9423b8a46 0x1d4c30542898d2a 0x6840b6428d8e3e))))))) (q (q (q (q (q (q (w 0x1c341ba834f01a2 0x19cc18382890e7e 0x14241c88a830f52 0x1abc35687a10a06) (w 0x1eb43b3869503ca 0x24400187b50f66 0xf2417789468007 0x20ac3368ad88343)) (q (w 0xbc41e4836f074a 0x23a144c8210eee 0x17a405980eb01f6 0x140c35681e50bda) (w 0x23e34a86af0a12 0x23c3fd83930511 0x206440f87c5104a 0xc34a81e5140e))) (q (q (w 0x2b443db408f8122 0x1c2433887bf0f52 0x24dc0ef87b9115e 0x1ed43d3830111f6) (w 0x1d9c3d687650f66 0xe0488003011e 0xe942958a5b1059 0x154c464408f8a3a)) (q (w 0x1dfc0478b208167 0x265c573408f9096 0x1cec24781210952 0x104a0efc4d50e5a) (w 0x2b8a144c05b07f2 0x2a4c0ef82df05ba 0x77e39c867309aa 0x1b9c1f5805b1455)))) (q (q (q (w 0xa3e36c873f0e56 0x259442a808f109d 0x266c1fa857e85df 0x157c17886671242) (w 0x2acc428800b043e 0x1f242f185cd0bca 0x2b5217ec84f0a1a 0x2aec2a4884708ea)) (q (w 0x23c42a86bb0a3a 0x142442782fd0dbe 0x212442186af0a06 0x19cc15284d505de) (w 0x212c3bf819b105a 0x65c03f89468337 0x129c07280f70f92 0x18ec34786a910aa))) (q (q (w 0xbbc425877f0336 0x51c1a8419b89aa 0x1b9c1848a2b047a 0x21540ef80eb01f6) (w 0x140c427873f011e 0x2124421877d0d5e 0x19cc2f885ed0bd2 0x212c1778a83105a)) (q (w 0x3ac147408f8efe 0x1aa42c084a70042 0x20b4047863b0d26 0x17a42f685f11506) (w 0x1dfc177819b0ffe 0x2124421877d1096 0x143438d408f89aa 0xe443e4819b81ee))))) (q (q (q (q (w 0x1eac26a8091011e 0x814586408f8006 0x24640b877f1306 0xe00187ab011e) (w 0x1d8a047c55b11a5 0x65a0efc7db0216 0x100c44b428f8216 0x13642a642ef90f6)) (q (w 0x228c440889d08fe 0xdde4438b0085fb 0x22a21d7c6030d6d 0x17f457243eb942a) (w 0x21ec4508ab10cce 0x10be36a82a51402 0x2b4579808b032d 0x286403c82330442))) (q (q (w 0x1ab42f185e915ca 0x143428185090fae 0x219c333855b142a 0x221c500887b1142) (w 0x1b5421788a3101a 0x16d42d586950da2 0xb4c151442f8b62 0x17f415b855f0aba)) (q (w 0x229a231c23111a6 0x25dc316851d075e 0x19cc500847f1576 0x1e5c43e88a5107a) (w 0xf2450e835b08c6 0x22621d7c5a105e2 0x153428e84d90416 0x2a0c23f8abb107a)))) (q (q (q (w 0x22343cb887d1402 0x884174826088c7 0x1a042bc85970c4e 0x181e333855b0c26) (w 0x11fc55d86cb0c49 0x178c30388ef1142 0x1a542d083a50d5a 0x19b433882fc8c0f)) (q (w 0x2aec2e788fe8db3 0x2014409880d0dbe 0x65a377c8071002 0x1f5c5798079155e) (w 0x1d6203cc88710ce 0x22c35b87dd051e 0x189428e82fb0c06 0x1e423f8abb0c5e))) (q (q (w 0x15e411082331432 0x116c0cb40798cce 0x1d241fa810b051f 0x8cc11080790f9e) (w 0x1b6433385770af2 0x1894174840680f3 0x23bc450847f0c5e 0x17a403c855b0aba)) (q (w 0x178c28185090dde 0x1b640f286ad0d5e 0x10bc1d784630c0e 0x16ac2da85b10b42) (w 0x262c55d40798d2a 0x1ea433987b9144e 0x1ed43d88afd1506 0xc2da80790ece)))))) (q (q (q (q (q (w 0xebe2868a1480f3 0xb41e983ed0029 0x10844b9841b0c1e 0x2634201825d0b2a) (w 0x22742ad847f09b2 0x26cc3cf88951102 0x19ac33686710a82 0x1adc3018624885f)) (q (w 0x147421787dd0bc6 0x11fc55d89770d5a 0x1f4c3e787db0daa 0x7943eb87d90ed6) (w 0x16d42d885a10722 0x1e434a80030b56 0x118e503882680f3 0x2c5c1d2842f1145))) (q (q (w 0x20aa303c5a10cda 0x25dc301851d0d6e 0x11fc36a86250a92 0x207441488250bc6) (w 0x281c35687771042 0x16c42d084630c0e 0x118e34a85ab0b6a 0x1ee451388af0f7d)) (q (w 0x1eb43b287b30f4e 0x1e6001807908c6 0xf5424c83170cc9 0x8cc1108053141a) (w 0x15dc2be85fb0bea 0x100c4268a3507b6 0x156c425868102a2 0x296a231c5930cce)))) (q (q (q (w 0x1534416851d09b2 0xe4436a8a831576 0x14343e4884f08fe 0x211c425877f08c6) (w 0x1eac42888530122 0x16c42da85ab00f2 0x5fa001c0030b42 0x26f203cc167036e)) (q (w 0x132449140918992 0x1f1c08987cc82ff 0x1f6c08981de88c7 0x1f0c390874a83bf) (w 0x181e119874a8b27 0xcec18b83150462 0x8842c946d9867e 0x1fea2c9c2310466))) (q (q (w 0x1f5a377c7c50726 0x682381c80d0726 0x140c35741a1871e 0x5b4386873e8e13) (w 0x3441b983750ba6 0x8c403e40d186ea 0x1c3616b82608ba7 0xf22388c5ed1191)) (q (w 0x1f2238dc2f1071e 0xe4c1e4471f8722 0xbcc23e8a248e57 0xc2418586da85e7) (w 0x124424988ba88fb 0xc441af83588e5b 0x2ce2f380b28e63 0x50a39dc63d0d71))))) (q (q (q (q (w 0x11fc21140dd81ba 0xb440f782a08ed7 0x1f4634a882c8eff 0x166a3e9c22b13e1) (w 0xbd41e448318ab6 0x46a457c1cd10bb 0x162208bc1170012 0xe41fa411b87f6)) (q (w 0x190c31a8ad6917b 0x23fe24584b091a7 0x2ad245ec8bd0aed 0x194c4d64923871e) (w 0x18e435546538cbe 0x254e11c858e8cbf 0x177e15a85df0545 0x2576014803504fd))) (q (q (w 0x15aa4b9c5e50e71 0x7342f0465f8cbe 0x262e39b832492ef 0x18324ccc0f50659) (w 0x18e42b5460d8ea2 0x26f634986ae8c73 0x27be07580fb0db5 0x105e33e8127082d)) (q (w 0x28362f281fd1175 0x244a512c47d0de5 0xd42513c315062e 0x13341fd84b50c86) (w 0xfd252ac67d024e 0x8f44634a6d889e 0x17a435648c78482 0x6d40a74a7d8d22)))) (q (q (q (w 0x1a040d986cc9503 0x1b3c3664a8d8c26 0x18e43564a998a56 0x284e2db8a12953b) (w 0x25ae5268a8d12d5 0x2a9e019845b07e9 0x156c4c6870d052d 0x63c22f808a955f)) (q (w 0x6f40554ab18322 0x183c2b085969567 0xbdc1b3827a957b 0x183c2b08296958b) (w 0x2ace0e68ab2958f 0x23a2efc5df0579 0x80c462408f8b6e 0xc94320856e9593))) (q (q (w 0xb0c160858a959b 0xf8426886be8587 0x58c0d3815e95a3 0xc9431e86ac834f) (w 0x2b6610985ed15ab 0x1ab4283850f12e5 0xc0c4ad88c512e7 0xc9407680ff0c7a)) (q (w 0x217c4b94ae1865a 0x26f24b9c63d12b6 0x179439c89bd8a0e 0x3b4462881b0bd6) (w 0x80c10a8973064e 0x1df4421884915c2 0x293424189468407 0xbd42f0481b8da2)))))))) (q (q (q (q (q (q (q (w 0x2b862a98b0e92e7 0x15aa46ec2ff11b9 0x262a572c4a90c7e 0x1aaa573c5ed0426) (w 0xc845514afb93a6 0xc8600a800d0882 0xc8257ec2050fc5 0x1a0c4604321802e)) (q (w 0x10ec3c183d5008e 0xc5c1b4891a9183 0x199c11089269237 0x1a7c3418adc924f) (w 0x26d618d89b495bb 0x2c0613d80bf04fd 0x242581c31907a9 0xb41fb40918a1a))) (q (q (w 0x5740148160805b 0x1584307859e87ef 0x5b434c83749613 0x1a6637b870b120a) (w 0x101a385c06b0505 0x11c43664b0d8bb6 0xe5419d4b0f88e6 0x11402482809623)) (q (w 0xa8616982a09627 0x2a9220fc403083d 0xe2c19f4b158722 0x24a618a8928962f) (w 0x2c7610d82290eb1 0x178258fc22d0505 0x2c4e589828100d6 0x1072590c25906b1)))) (q (q (q (w 0xa02591c06507e2 0xd62593c27b0056 0x1ac2594c0470092 0xe9c5594b2b8a1a) (w 0x4c42604b2d8792 0xf7c1f288ba8263 0x16942a889c687bf 0xbd40308282938f)) (q (w 0x1016025840480c3 0x1782418c5bb1061 0x17045894b2f915e 0x171c4be4b1384b2) (w 0x130420c84ba92fb 0x12ee4b98b128833 0xe02507c2f5141d 0xc7c009843f0542))) (q (q (w 0x543ac417782ee 0x2952150c895002e 0xa741c04a55848a 0x15442d28a729627) (w 0x1540278a2494e7 0x225400682a0944b 0x17ce34a85f28543 0x10220aac04b02a9)) (q (w 0x116c3f444098096 0x1fa61898a2688b7 0x294a029c84b00a5 0x158430c4a279012) (w 0x186657a86ee8ac3 0x26d2377c5bd158d 0x10c47249b58d16 0x28662fd8a1891cb))))) (q (q (q (q (w 0x26da36cc6670db1 0x1a2c4d649b78ab6 0x294e3418a98935b 0x26ba54cc5c71645) (w 0x1a940bb49af8b4a 0x35e18580d682ef 0x27b2535c30d14d5 0x1a4c38449ed8602)) (q (w 0x164e33385928e13 0x105a557c5b9155d 0xc342f94417898a 0x13164be898e861b) (w 0x259a2f9cb291255 0xf3c396492b807e 0x259e1b08b2e8e5b 0x1ada25dc3610975))) (q (q (w 0x1a6c277497d8cee 0x1a6e2348a6689df 0x231a469c3cf11a5 0x19fc45548c78082) (w 0xf7e1e583de9157 0x251a4c7c03d1449 0x11cc2cc4a25961e 0x12c2cc4a6788de)) (q (w 0x1a7c0294ac78092 0x35a591c6a10d3a 0xf3c49540d781d6 0x43c1b4833e9257) (w 0x562597c6470cae 0x13fa598c36d00ce 0x8e454444ff82ea 0x2cce4b083449513)))) (q (q (q (w 0x158c1d283a704c1 0x2cd634085990b2a 0x1a9a58bc10f162d 0x2cde551843d0876) (w 0x4ca59cc5a70e21 0x282a380c6f70e02 0x2fc4ea4a0b892e 0xb3602283c9059a)) (q (w 0x200a4eac5f50af1 0x285442048038d46 0x15e422b82aa9677 0x144c53b42ab8afe) (w 0x17b43584b3d8a22 0x25d64ba83c8967f 0x2baa5a0c0550299 0x6f44b64aeb862a))) (q (q (w 0x6f63688b2d12ea 0x251c3e888d70a31 0x1dec41b839f0c22 0x20ec36a8b3d0a02) (w 0x64259dc5011676 0x20ea59ecb3b035a 0x17c439c4b438daa 0x29f44b2830f118a)) (q (w 0x1de44178375061a 0x139c4208697106a 0x251c497882d02f6 0x22c004801b167a) (w 0x65c3fe877b106e 0x6e59d819102ca 0x2ac1e182d90c55 0xc363bd883712da)))))) (q (q (q (q (q (w 0x2d0c187c5491075 0x11840c8830d035e 0x2cec0cb801b08aa 0xc365a183c88037) (w 0x6b43bd883712da 0x6e59d81910036 0xbc0458455061d 0x2d0c0d681b30326)) (q (w 0x1dec00d8b3b12da 0xcb2187c30d106e 0x20dc49742138426 0x42c1b744e78ef6) (w 0x4341b74b3d820e 0x5f459e87cd08c6 0x2cf607288ce88c7 0x2d16273882d0036))) (q (q (w 0x2d1e1b380030fc5 0x2cec5a28815021e 0x6e273830f0036 0xc3e1f084d115c9) (w 0x233c41644e78b5e 0x200a5a2c0e5073e 0x17142038463053e 0xa7e315862f0b6e)) (q (w 0xa7c231c5e312c9 0x60c05d8213107a 0x21043fe80e50142 0x2d1400d82fb14a2) (w 0x9cc0fa429f902a 0x1f341b7855f043a 0x84c0a98029107a 0x205407282fb0192)))) (q (q (q (w 0x54c242883a82a7 0x64c06d837f06fa 0x6c59d8a51053e 0x2d0c40a8b450ffa) (w 0x1b5449688cc82a7 0xa139c66d1076 0x1f8c1398841073e 0x2cec0a9810f06ce)) (q (w 0x6c17d830d0036 0xc9415386ac82a7 0x9ca14fc30106f2 0x1ff200dc01b1676) (w 0xda45a34273853e 0x6f40b28273102a 0x1dec1cf882d0fa2 0x2cec0a98191106e))) (q (q (w 0xa00dc01b1082 0xd9c3f183691676 0x54c5a1871a82a7 0x2cf440a41538036) (w 0x27320dec82d02a6 0xc94356828503ee 0xc043e882f106f2 0x6c4168153102a)) (q (w 0x2cec0de819102ca 0x17fc2fb8a7682a7 0x1fc0c988b102ea 0x2cec3bd8837125e) (w 0x6e0a9801b05e2 0x54e31684530c4d 0x6e00d81cf1075 0x29920b2c5e31165))))) (q (q (q (q (w 0x3ec58341bd81d6 0x1a94434894e84e7 0x251214fc38d02ea 0x2e4045430d886a) (w 0x8da0cac191032a 0x24ba11bc2bb0bfe 0x27221bcc01100fe 0x18cc1a6437d85fe)) (q (w 0x49c25a44538c82 0x18dc1a547cd8916 0x17dc00b434b86a6 0xd4e008800b053e) (w 0x5bc1a982e30575 0xa641bc80171006 0xe34008800b053e 0xde452b874e853f))) (q (q (w 0xa7c1c680110532 0xe1c457892e8533 0xd4e4b28894853f 0x278a1bcc3071409) (w 0x1a04587474f8d0e 0xc2c09083508fa3 0x21a636883529007 0x22c62e282f71439)) (q (w 0x25162e2822b1589 0x18042f188691161 0x22c63f784390862 0x21a2066c0cd06a1) (w 0x26bc44848698bc6 0x18b42e488790b7e 0x21a4176847308da 0x17f444687ef0bc6)))) (q (q (q (w 0x7dc4b448699162 0x14c1d588949163 0x10e421886950d1e 0x253e35683ab886e) (w 0x18f41d588d5106d 0x9821d5c66f0d5a 0x5445338563129e 0x118c44a83ab1122)) (q (w 0x99c2f1846f0152 0x9141bc40a990d2 0x2844183884a8ac7 0x180231ec837073e) (w 0x1a34356484b854a 0x1a361a98681161e 0x178c34683ab1121 0x2a643480a90c3e))) (q (q (w 0x22521d5c10f1629 0x7541d2854912b2 0x11b423888890daa 0xcf41e385488c3f) (w 0xd6c18886670a02 0x7dc1028821142a 0x170c43c805b04e2 0x11c44b285ed111a)) (q (w 0xe9444a82db08da 0x168436a82f11012 0x1b54315861f0f6a 0x222423680a908e6) (w 0x21e402d87b4878f 0x223441085c31302 0x9bc0fb8209040a 0x202416d85a104d6))))))) (q (q (q (q (q (q (w 0x10c41bc805305e2 0x225221bc4370872 0x224412284370c7a 0x10e641b82670b6e) (w 0x261c44887d106a5 0x10e444685ed0412 0x202416d86d5106e 0x91453f435385e2)) (q (w 0x196423784730472 0xc1c1a644398ca2 0x10dc44a8b2308df 0x19cc21883530872) (w 0x222436a862b106e 0x2a42368473078e 0xf1e11189f086a7 0x18ac218c6d51111))) (q (q (w 0x11cc1a987ef05ee 0xd2a1a9c0a908da 0xd7c19f4437848a 0x10c431244398622) (w 0x11cc23680a906a6 0xd4e0f782608153 0xcea218c10f13bd 0x43c21c446d8222)) (q (w 0x11c633389b88873 0x4ba239c45b0579 0x1b9c399461f85d6 0x19461fc84108c7b) (w 0x65a27dc4fb0cc9 0x21c15a845d006a 0x65c27b817a88bb 0xfbc20f417b831e)))) (q (q (q (w 0x18f420043ef80ca 0x2ae05480aa883f 0x236231ec0a9125d 0x2a44b6468d8152) (w 0x17ce05485f28f6b 0x1642171c0a905c5 0x2a417245918152 0x1f460548a3c85cb)) (q (w 0xeb23f7c0a9128d 0x2a41d843ad8152 0x30e05480c28763 0x5a2f0c0a90bc1) (w 0x2a452b40178152 0x5605480149013 0x2a0a006c0a90019 0x2a41d948218152))) (q (q (w 0x68605481a08767 0x25aa41bc0a91565 0x2a44bb48698152 0x2226054896690f3) (w 0xc8240dc0a91035 0x2a44b943218152 0x22460548974911b 0x8da44ac0a91659)) (q (w 0x2a425d42378152 0xb3605482cc8977 0xa7a14cc0a90531 0x178c2bc40a98152) (w 0x23563098596853f 0xa7a46cc1e704c1 0x26bc450429f83ee 0x55425b492f913e))))) (q (q (q (q (w 0x184c2de8624928f 0x259e3098a52929f 0x25ae17d848309e9 0x100c30985bd1669) (w 0x16d42d8887c92db 0x234631b88d092e7 0x5400680170031 0x5400b878292eb)) (q (w 0x13642a54977801a 0xc6e18d8b02935f 0xc6a4dcc4970cc9 0x198412c859b164e) (w 0xc9414f86ac939b 0x2b9a14fc6310c6e 0x19c444d49e38b5e 0x30c0ac4a058cde))) (q (q (w 0x9641ac89cd12ba 0x2aa061c06306ca 0x31c313495d80d2 0x74c2a540c78c4a) (w 0x12e40aa83b108fe 0x273609d84db0a56 0x3400a80170ebd 0x284600a87ae8ebf)) (q (w 0x14c634f85310d99 0x28760e881c10155 0xfd40438457032d 0x20c418d8358947b) (w 0xd6418c87589063 0x30c4184319936a 0x1942418c36504b2 0x1abc4d6804d0946)))) (q (q (q (w 0xa7c072864d02b6 0x18c431b84d1064e 0x19c444e89b30276 0x16d433689fb0f7e) (w 0x20c43fc88a3085e 0x1e7c335855b0b6e 0x19c444e89b30276 0x56e33689fb0f7e)) (q (w 0x19b40ad88d1114d 0x16fc061831882b7 0x4ec3cf836504b2 0x56c26d88a28187) (w 0x26cc33580c30ff2 0x19c444e89fb0f7e 0x19b445140c38cda 0x1f740818a1682b7))) (q (q (w 0x1efc061815b0396 0x104a061c66d13f6 0x1a7c00b405980b2 0x5c508415b8d3a) (w 0xdc2be429f801a 0x10be1d280c28633 0x20ea318c01b0f8d 0x188a217c673085e)) (q (w 0x1ea426d81d500be 0x10bc33989fb0a7a 0x30e06183a50186 0x38a217c1f71185) (w 0x1b3c4e6453d82e2 0x4ec29584b90096 0x281426d8673107e 0x22842a089fb0f7a)))))) (q (q (q (q (q (w 0x342061c0c30cde 0xac03940d195ee 0x27c0d481590057 0x18de2338a708c47) (w 0x21423c5c10d0f15 0x1a3c35c48318406 0x273649c880c91a3 0x228a4fdc3af0fad)) (q (w 0x6b40c74a11875e 0xac40554a1782f6 0x2572158c00f02e2 0x29d4398495d808a) (w 0x8cc11080188e63 0x18ec44284c094a7 0x71c0ac4a578912 0x18ec35d41c780ce))) (q (q (w 0x41c00c44b18962 0x24e444f463b821a 0x8a400c4a65901a 0x76c2c64a678436) (w 0x198c18d89ac94e3 0x29d610688c28637 0x57c0ae80bd0be5 0x2ce205ec68b0276)) (q (w 0xa140fa415f8aa2 0x29fe24184208be7 0xc9a258c3fb0961 0x14f2182c30501e2) (w 0x4c4071453d892e 0x8843ab4131892e 0xf844024a838466 0xfa42b74ab3901e)))) (q (q (q (w 0x2bde23e834c95cf 0x166630182390b31 0xd341a7812b118d 0x10dc22985369607) (w 0x14de12285ab1666 0x166c2ca81e70e19 0x2c3e22585728e1b 0xd2a29ec31f0a79)) (q (w 0x1d8a591c03f0082 0x2b9a593c2210466 0x9143914ae7841e 0x5c458980148e47) (w 0xc4c58b431f863e 0x2c5e09c84b89627 0xc92543c111150d 0x1af242fc85f03fe))) (q (q (w 0xd0235ec46b08d2 0xffa596c3170212 0x1d6259aca1b0e5e 0xcea59cc1090222) (w 0x1d6459dc1110466 0x17443564b43924e 0x2c460878b10968b 0x1eb2587c447161d)) (q (w 0xf3e1e783cb133e 0x10024cfc04f029d 0x103e20784150b52 0x1aaa5a3c5eb0d55) (w 0x16d41384b498bca 0x17f43174b4b80b6 0x267e07d899e969b 0x2cda380c03f0e01))))) (q (q (q (w 0xcfc3908035043e 0x255a1cac395067a 0x2a2435c49578442 0x17dc4ba4a8986f2) (w 0x8bc10f8756966f 0x8a43a54b4f8fbe 0x8a65a782230436 0x2c42541c22b1505)) (q (w 0x41c3c54b118446 0xecc38580aa8f17 0x1a8c00a470b8b92 0x16c137431f863e) (w 0xdcc0f0824a969f 0x2d46163884483c3 0x220c235846912f9 0x2d4e17f88f492fb))) (q (w 0x1bd60b686f50e1d 0x2d1a387c5e30c49 0xdac5884b478a12 0x2d5650d85229623) (w 0x2baa5abc47d069d 0xb441a94aeb8622 0xd4e1c88b2e85a3 0x218c3690861))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117405154332609019945),(2,2150098839976533167854894152990724),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,123156175143044),(13,103366308110390),(18,328787514561372165),(21,900812295524974729),(22,125358017388681),(41,1053962173263855674),(44,31435318297265438485454865),(46,9740061028098951421956),(47,1810485),(48,8560118005452407709829),(55,756688309946753156),(56,109961968525449),(57,900812294115631236),(59,2576059158259343650326785458044932),(60,3394466638984948949012),(62,1044961020786090148),(71,127008962420909),(72,47830702170132),(77,14942214005766452543494),(84,9445575240036021149830),(85,95668115996806),(88,3837319124235667931153),(89,481942341511651369),(94,65289927187904619238072468),(96,77379960349964539975245969),(97,974901),(99,1153052362330144913),(102,4353679326865300561939),(104,20272937941219549022912571888621551639),(107,30238314799123),(110,963870387829194903),(111,75566940623001154357485715),(139,98966516727957),(141,35667370430758769427931209),(143,17594266624019),(151,792728652911525941),(152,5152341173534631584959373908279443),(153,10256777044239291965458),(158,633882126343062175851065114776),(160,609131183648982553635815882901),(161,963870386419851410),(168,1148545463832297670),(169,1153052362061488304),(170,15436677319),(173,140204578537635),(175,56631627194409),(178,1941563),(187,986391685037916307),(189,465521675725584822268471689356),(191,47833319415828),(194,5906014237),(197,1153052361323290800),(202,544755279439118144216222564484),(205,5905817625),(206,549504032302317587),(208,77380661123575707902148742),(211,7969822189595405746312),(213,1004400035360940166),(222,50583440662547),(227,55616823408919120069165201),(239,8486317514509389709340),(240,727945619100703378736155000871),(242,483357),(244,584378427639960483573290868876),(248,9224480056517621768355),(257,837725059920863261),(261,51682885427225),(265,55528894341140),(276,815242252061605928),(282,1026915284316102803),(283,539798683283568282616250826892),(285,274854729019137891185879007262),(293,10847144907794660253730),(294,531454995955261475),(304,819750800968704162),(305,1035923583082487970),(306,1035927981531652258),(313,3837377679275214446597),(324,60147896844955885601366041),(326,1346637318593495086),(327,66498484131187316948705428),(330,837765198806908986),(331,8781695141208057897161),(332,102815948365981),(333,139649520205868),(335,1053962173263577112),(336,1144042962843959422),(341,73753182891143744879624324),(342,9003074083389556687011),(344,3813556047655863219273580453986451),(353,4353900032388126613551),(358,9445579743635044491401),(359,1076457628526428294),(360,100067035119783),(369,97318390186118),(370,77378189259863232879976592),(375,1040454672580264008),(377,1153052360249286801),(382,77380624392205599041568840),(386,434195),(390,15772418269),(391,486445941139251220),(396,73753035317191151377883269),(397,7969961814379738636420),(399,65893984287358909412515987),(400,5071211541165355067697820354396340),(404,102815880675372),(405,32439150084116),(413,846777897163456660),(418,56628540227625),(421,3691298838),(425,135801834021017),(443,67703757013528611200942096),(444,69822948237350),(446,47832447229977),(458,42207978943104538286714888120928804998),(469,1098978926540333209),(470,140200283078790),(471,1040413),(472,140200014643334),(473,97318121750662),(483,846776247359185044),(487,83568789839925),(489,887298196832829572),(490,109412279795844),(491,950348591616016516),(492,1022406185653944452),(495,2150185509078721673959301611405318),(501,139653412601948),(503,574474001664461018863875989637),(505,125358017413317),(506,112163609419908),(507,7969822190145161576581),(510,179226167279687),(511,179227241021511),(512,179227241136199),(514,14362935495),(515,1144045712696983726),(516,15436792007),(519,98530701312902803938115592),(523,463918595274367001),(524,74357535088955371766227094),(527,252565762539074205341745987588),(534,486447590608248900),(535,11073445941),(536,99516809453721),(539,56628540153878),(540,9002857885317668774041),(541,986377388634980484),(542,1058434982672908420),(544,128657491853447),(550,807172572763133262769930436646),(553,6644228134),(557,108312365498509),(558,507612242114560930430376452229),(561,1941631),(566,6936804533563036999813),(567,64875145912358),(568,8449455562006669402260),(569,584367245076084010607212462224),(571,184723389906960),(574,14499438109751106387972),(579,1008921229187940496),(589,119861130453138),(599,8818075149170713051174),(600,38387748668288316323061833),(604,999917878962077846),(605,1040442027123482758),(607,8191327264457341984921),(610,604184865318429923084078465157),(627,59380406493204),(628,52232909946900),(631,409875948561997844),(634,633895425966095133300089233584),(637,74357940935343790536409266),(639,8191345281055680061597),(651,102266124861484),(652,1153052362330087569),(653,3726638659793410400264),(657,1576312102422495262),(664,9445881518900173824215),(665,1144036915530088606),(666,126456052408487),(667,4686004476108943581225),(668,434205),(669,1810554),(670,7932942211147155800211),(672,17047535735),(688,1148547113166889158),(689,572013781484757033),(701,1062977070777794724),(704,6174736452),(712,1143993478108921914),(713,69217939977471083355144220),(716,1044962120431427623),(718,8412471988114417819676),(745,1044961020786155693),(746,499958389490360388),(751,465521676315952699018382164108),(752,12282101894),(761,8338730053320861573163),(764,14362542169),(771,69217681669002059599462444),(773,1648378493627318318),(774,110621361574202984026677284),(780,103907338846236),(781,9076793500193768792262),(782,1144045712361414830),(783,779215655006158901),(785,495231632500703573028054941844),(792,103366307266588),(795,30830265051100522454581254),(796,554002134774620228),(797,1008895387510186133),(798,12550537350),(808,7342272564081059201032),(809,8375794705194437501081),(815,486445941139406916),(838,123706736386182),(844,1003639714661362119252287603636476037950472198),(845,2576128491667288936085706539925510),(862,1040463),(863,48383075459092),(875,14351864145614343290884),(876,8449455563656137965612),(877,14499438098204019703812),(878,300845505733192607123278528083850012336273),(879,269902968788186869195566759980),(880,1825580282690812405835944039596036),(881,14794766178158820032578),(882,14610172612439680614406),(883,15089733908562725355524),(884,2150158270771006118235230364327970),(886,9924825742699498405954),(887,129208120172745),(888,14351918195407746891782),(889,14462598659850004201478),(890,10662623415065137864722),(891,14794640053176776130566),(892,14499618272979467206722),(893,15089787958356128956422),(895,56826413396899791763628172),(896,212949262803023434589264822288),(897,123157986246684),(898,3252551),(899,3219739),(900,91),(901,60755311621173496046141574),(902,609136625549358428175966994597),(903,1153052362061512813),(904,468429893160771625),(906,3350817),(909,1153022671824724128),(910,3350823),(911,851282596301586460),(912,9002857885867424587923),(913,35667370430758769628995625),(915,1819481190579929104),(916,89070240825423),(917,9445561724839360987293),(918,262469585527588075253608267780),(920,609136019315358511308014297238),(922,8523710556),(923,486445941139071012),(924,14610298737421724516418),(925,69826908110899),(926,3318111),(927,15053020595190753755202),(932,900808995714924616),(933,774708206148550700),(935,71939609662749817773015190),(936,499956736397221924),(939,756693807639068712),(940,1144003375592931454),(943,1053967671761666148),(944,729668911339962396),(945,1035916984536039526),(949,8560302678878136598664),(959,128654404575399),(961,963859390498111574),(965,6641557535997004259380),(983,729666712316706840),(986,11879563398),(998,4353827965996116664345),(1000,140202833354886),(1001,1031427680908943508),(1012,99517815881786),(1015,17113940102),(1025,531454995149824019),(1028,102816216883334),(1037,1148544912062808198),(1040,9445579743086698037382),(1048,1026922973514604573),(1051,95668317429894),(1058,33551602663466231138893870),(1061,1067481769849749549),(1068,62870636635070970534658181),(1070,9445579743635648544913),(1071,119988322805685196861521924),(1072,30240126902313),(1074,7416383839136856023180),(1076,633902378359527612239668691078),(1078,67103352950441143751065734),(1080,900819991233503286),(1082,7895936130260004798553),(1084,100616119754886),(1090,122604070322294),(1092,9445579743085892706438),(1094,100617193595014),(1096,9445881487010712256646),(1098,77380661141591755880374406),(1109,423386749323370518),(1110,8523224525002375504008),(1111,9445579743635648520337),(1112,90716957892709),(1113,884795),(1114,75565944246598154432364701),(1115,9445804950009054306449),(1116,8560284664479895593158),(1117,2150158270771006118228631549427716),(1118,604186074354943536046485864613),(1119,3691421716),(1120,77077212341178725563400278),(1121,3959857188),(1122,14647012050793696116740),(1123,1582191373794258791636246970105860),(1124,3984965149814423920681),(1125,486445391383207977),(1126,9445746397716004733073),(1127,3959857172),(1128,8523792494),(1129,25088088696799575236804612),(1130,9408947490659057287334),(1131,15905800284),(1132,819750800968704165),(1133,134705677983913),(1134,55529028624429),(1135,15034024025),(1136,18112881625598445728196437345271070724),(1137,29140413947945),(1138,3763523139640452431888),(1139,1810540),(1140,1941725),(1141,48384014786580),(1142,5838708756),(1143,126457260343401),(1144,91817140215858),(1145,999453),(1146,3557179417),(1147,77379812776014148785176721),(1148,35667370430758769427669033),(1149,3557179421),(1150,1062975419295539364),(1151,531476438982516806),(1152,9076870067985375895718),(1153,544750442702754458627427754034),(1154,2150158270771006118235229424582662),(1155,1153052362061512873),(1156,8449514108801221181593),(1157,851283146124476444),(1158,1049449226176331828),(1159,1153052362330144937),(1160,8301940157859738337416),(1161,837758600931737658),(1162,56631627382820),(1163,8412530542063915925548),(1164,815246651652620424),(1165,1098981675319369875),(1166,9002857885867424555155),(1167,1062977070509400240),(1168,125909182521517),(1169,1098978926540464292),(1170,5839028244),(1171,1031427681110368419),(1172,9002857885867424686243),(1173,3062402729309374701572),(1174,14966317174),(1175,1035953273654050889),(1176,3691421734),(1177,30240126828564),(1178,9076626847213192241302),(1179,753723),(1180,8523653165),(1181,8560118012050081652872),(1182,9003074085041173471428),(1183,3837386668332527419400),(1184,1031425481348817032),(1185,8560118008751278309512),(1186,125906229469350),(1187,74357424408491479600349384),(1188,17248256028),(1189,6778748973),(1190,8301940138067320078360),(1191,9445881513402145833161),(1192,73752924434039987816964244),(1193,6161744005855139651654),(1194,9408902454662380519569),(1195,9003074085041038860451),(1196,1810559),(1197,753715),(1198,905319193217540233),(1199,69822948237334),(1200,8523595827),(1201,69822948196394),(1202,1040492),(1203,1148555359436939479),(1204,59380540940324),(1205,77379812740001847326613649),(1206,1148544913002537128),(1207,1099007517265797316),(1208,1013430876934635673),(1209,125357748199465),(1210,128657894621388),(1211,1053962173935091798),(1212,486445941139251236),(1213,56628540252201),(1214,117656267997263),(1215,1098981125765111972),(1216,1031427131153088665),(1217,3557064729),(1218,3800358072196287201288),(1219,3800484172986323378212),(1220,59380608049188),(1221,486445941139087396),(1222,1040457422434017446),(1223,1582191373794627758048966672064521),(1224,32439150157865),(1225,486445941139406884),(1226,73753035317191153861034117),(1227,328785314464317460),(1228,29139474292761),(1229,71334187369106840803901597),(1230,9445795929614049476777),(1231,396339309344661509),(1232,73753182900152593737392292),(1233,139650258681914),(1234,3246955742287815188500),(1235,328785314934104084),(1236,454914145805475860),(1237,3837377679277026476052),(1238,7969961829224420925593),(1239,77379554490086765215948960),(1240,50583441170500),(1241,17047142519),(1242,968375087236694163),(1243,1099008066954502308),(1244,75566940623001156840734867),(1245,1031427680909017257),(1246,745501),(1247,1004422576154566802),(1248,905324691513983121),(1249,1031425481885761709),(1250,1153051260939010159),(1251,4353895527688249614374),(1252,47832447205401),(1253,50583440875540),(1254,123156846076005),(1255,1582191373794443236556237485244420),(1256,3691421732),(1257,67626139844628),(1258,9003069581441411858596),(1259,255045572327589054522597621764),(1260,454911946379567124),(1261,55531176271892),(1262,7248511027),(1263,828761848245624980),(1264,1144042409799172196),(1265,55530236583981),(1266,7248511035),(1267,1153049061915754607),(1268,1144008871808704613),(1269,531454996156563478),(1270,32439150026777),(1271,14499438098204489588742),(1272,846776247090708628),(1273,50583440891924),(1274,6174728212),(1275,3246874668697624141832),(1276,70125113957525223174881433),(1277,15033663615),(1278,8523792478),(1279,56523776100114064710279313),(1280,125359359328361),(1281,66497856896837421186056339),(1282,15436791927),(1283,3959857177),(1284,3837377679277832085574),(1285,9076798002144061104275),(1286,148379895306585960579731324446134734209028),(1287,6789163018732612755589),(1288,17047486493),(1289,140203236565190),(1290,1040476),(1291,56826376431345253139759244),(1292,1099004218328064201),(1293,531473140380385302),(1294,95668317397126),(1295,131400163344502),(1296,62870636635070971071570060),(1297,109962438172777),(1298,9445881521099733336198),(1299,1053962173263740972),(1300,73753035317191153793925252),(1301,3837170490052855488520),(1302,468429892154064917),(1303,1013413282600845472),(1304,1159744929389318345341210996211433194479747076),(1305,3691397142),(1306,6174728260),(1307,680108418610380838),(1308,55529028624425),(1309,9445579739237602033817),(1310,495235562247523112868297998468),(1311,3691421725),(1312,414379549128818693),(1313,1148547662922703024),(1314,121510666272797),(1315,1582191373794258791633498526580740),(1316,50583373783069),(1317,15033630809),(1318,9445881510651823202480),(1319,1801492083791020062),(1320,139650460467345),(1321,1031447472118210706),(1322,3800421132487614603289),(1323,74356870898046587466858579),(1324,9002857885867424719011),(1325,7896044184759318274073),(1326,77379960363470937186582646),(1327,1053962173263806516),(1328,1044961020786090153),(1329,23575750731575332442341382),(1330,125359359361151),(1331,1008905833676054674),(1332,3837107435809445978117),(1333,3800295016303744548899),(1334,114912388489348),(1335,463926291654434857),(1336,35667149065323534627414051),(1337,56631627423780),(1338,55529297059881),(1339,1053962173263822902),(1340,3837377679277832085512),(1341,334878394236491395816100643687565768204296),(1342,876589),(1343,8560262138234951311496),(1344,725127920196157448),(1345,1031423831544315944),(1346,1053962173263708200),(1347,6936804533563640979589),(1348,4990047236500343923828959371288631),(1349,7971237064722435718232998034948102),(1350,1153061709118496927),(1351,67078128689202),(1352,69827176611919),(1353,314473646569812784415519219732),(1354,38387748600715076633305108),(1355,1765463286772056094),(1356,8449545644995675234437),(1357,12913148741945569558548),(1358,59380608049220),(1359,3837233542096906035205),(1360,490942942824472596),(1361,619044377583409274917980520580),(1362,1098981675453816980),(1363,13423386765),(1364,4353900032386247475235),(1365,819722210310119483),(1366,3837251552646923583513),(1367,69823915659915026832359586),(1368,465517444485211665817465389188),(1369,1026930677746540588),(1370,1098981675453816996),(1371,486445941138989091),(1372,100067638698036),(1373,9445746397716005068960),(1374,1108014716520554662),(1375,3246811620502199762961),(1376,9445746397716005101728),(1377,3837125451857222836232),(1378,1044934630695026852),(1379,130857454854279),(1380,982954919004746136508650536964),(1381,468400752277348360),(1382,468429891147571236),(1383,3837377657284981891077),(1384,55530236583956),(1385,4501537032622733484067),(1386,7248191524),(1387,2393517471826331020040672383205380),(1388,6778429485),(1389,3246955737339543060497),(1390,9408938480160462266546),(1391,564532698138107373520033136656),(1392,2048768509300306193827614299308036),(1393,17614096578915487738135293733546131472),(1394,3984965149813753020436),(1395,468429893160738821),(1396,6174736451),(1397,99517815881782),(1398,56628808704041),(1399,17248469111),(1400,31435318297265438485454873),(1401,1008905833206161436),(1402,103915995889692),(1403,118781315506006526395465732),(1404,31435318265738591692202009),(1405,59379802636308),(1406,6715371477258046119973),(1407,1008910232526880796),(1408,8560118005452542083217),(1409,19607877700601622254568052447063965700),(1410,50583642505284),(1411,3837377679275214405637),(1412,1108014716453175462),(1413,95118494318645),(1414,1144045712898310318),(1415,468429892825489444),(1416,815246651652546713),(1417,9002853382267797217433),(1418,1098978926540333204),(1419,8191327264457341788313),(1420,328785314866995220),(1421,531457195313979417),(1422,9371761233896812986494),(1423,70126146975193350909526149),(1424,74357461130824696754151574),(1425,450567),(1426,531457195314110505),(1427,8486533697737938059366),(1428,1107986675685277831),(1429,8188166173),(1430,9002839869818506780819),(1432,6235720156976914792593),(1433,572013783833567273),(1434,118479084213250600917860374),(1435,1067476271620522157),(1436,9371761230047717007486),(1437,8449455563656138006661),(1438,9999704117),(1439,67076988043309),(1440,3246811622151467221009),(1441,628942757896950650731305779326),(1442,8188158051),(1443,8188108877),(1444,67077390770268),(1445,328789163828871193),(1446,9445777926760881848493),(1447,3837251556495415623705),(1448,33551602663466231138893863),(1449,3691421721),(1450,866593694316731570344528429078),(1451,118781315506006525321723908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446111,get4 s2446111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c21e3c38f078d 0x199c4ab45318d06 0x1e2e087878a92af 0x2cc228cc6d50a31) (w 0xe4400d4b2f83a2 0xc7e1c6831e8037 0x18da4e3c67b138d 0x1b4444846378086)) (q (w 0x2cc606189ea9123 0x1c8a1f7c5c107dd 0x99c00145a78b4e 0x188e0d886228007) (w 0x2b82158c38d0561 0x18d452b43d187a2 0x14de33b85368e47 0x169a33bc67f1605))) (q (q (w 0x16bc4bc45a78cfa 0x1a5c0f0837892f3 0xc6451441e1860e 0x2a8a52bc3430633) (w 0x2722570c00d002e 0x2c8239dc6790e76 0x2aaa581c35d0d12 0x27fa590c8430d2e)) (q (w 0x5c41bf8119006a 0x2d6e2f5856a96b3 0x784305871d0eb9 0x258c35c82c70bae) (w 0xd020f0c30706f2 0x211238ec1110466 0xe41e9475d8a1e 0xf4e2ae89d48073)))) (q (q (q (w 0x49c39d85990695 0x275633c8a888b33 0x11de378874108ed 0x1bc62f885e90e7d) (w 0xc1c4e447418dce 0xce01981969513 0x2d761c583890f85 0x2d743e2838d0ff5)) (q (w 0x92412389ce96bb 0x1aea5afc34d069e 0x2a5e54886f9152e 0x1eba49dc06d1275) (w 0x2c123d7c00f000e 0x172449d4b058a06 0x217c462493b86d6 0x414108832c90bf))) (q (q (w 0xa643b14b6190be 0x22f645e857896c7 0xf442b78a0d0ad5 0x1ac0644a0d960a) (w 0x2a463478a9096cb 0x1bc22b7c3d10add 0xf9c2c04b678df6 0x14741054b698a12)) (q (w 0x14242f886b296d7 0x218c3c6890496db 0x2dc6349864496df 0x2d925b9c67111fd) (w 0x23fc4414b658766 0x220c5b74b7588ce 0x2dde38488ba96df 0x29aa5bcc46916e9))))) (q (q (q (q (w 0x2b82535c1f9047e 0x12342534ae1802a 0x199427c849a96f7 0x2b820f9c01303e6) (w 0x144c56044418882 0x1b3430884410937 0x2aec27185468883 0x14ee29d80029577)) (q (w 0x2b062fd85c30c49 0x1f1a545c9ef1515 0x3f45684ae196a6 0x11fc29589ae95a3) (w 0xf7423b49af8d9e 0x1f3223bc4110826 0xc0441647cd8cfe 0x10640aa4b7d85fe))) (q (q (w 0x122426044198982 0x120c4ce4b7f823a 0x24607b8090933b 0x20a25c0c3ff1435) (w 0x251a5c1c8a50cce 0x234c25344e589ca 0x13043c748d384e6 0x251e32686470096)) (q (w 0x2e160f4807f0155 0x2e1e089810b0eb1 0x1b8210ac2151591 0x18ba370c1dd09d6) (w 0x111c2b54ac98bf6 0xfec2d4858c9713 0x17141414b8b8ce2 0x26225c7c22b171b)))) (q (q (q (w 0x16c44c4c2090bda 0x2e4e340870c9723 0x245640789151021 0x240178143165d) (w 0x2d362e28b4c8013 0x23524f2c5ed13c9 0xb1435c48d58d02 0xd744a842c586e6)) (q (w 0xe6c41b435d8622 0xa7440482ba92a3 0xdd40d186ba853b 0xdcc11c85f28347) (w 0x18b215dc307069a 0x1a445a445f38906 0x285e0d48a169693 0x29025a7c5ad169d))) (q (q (w 0x2fc20e4a4181f6 0x2e5e34a8644972b 0x1ae25ccc5090949 0x8e44984b9b8d2e) (w 0x2e7e5be8324973b 0xaae00582210555 0x175c0ee80cf0009 0x7c4b183750d72)) (q (w 0xf7c5ad4005858a 0x33e24984910e5a 0x18f20eec1d10791 0x182248c3c903a2) (w 0x1a5c322472d845a 0x26fa5d0c0c30602 0x81c45d49bf89fa 0x1c2439c4ba383f2)))))) (q (q (q (q (q (w 0x217c5d2ca7d16da 0x2e9e182810510bf 0x9fa4d0c55b1341 0x2dca2e0c06d0b82) (w 0xc145bb4ba9898e 0x2eae2e8864496ef 0x1c025d6c4531715 0x28325d7c8e5048a)) (q (w 0x26aa5d8cb4707c2 0x1a40ac4bb381f6 0x28c65158a30976b 0x2ede2fa85fb0019) (w 0x30c5bb849f1755 0x233c18086af0896 0xe344a881929757 0x175c1468290871b))) (q (q (w 0xde411e837b0d72 0xa3633c83070d1e 0xcec19e831503bd 0xcec08887628523) (w 0x4c09a87308ec7 0x2ee60f287da8e63 0x2a725ddc1e510a5 0x23cc3ed4a9d8bda)) (q (w 0xc441ad80bd021e 0x22a41cc88530d2e 0x136c45040bd874a 0x1d4442240bd817a) (w 0x2cc35d86b909d2 0x15044d5869707ce 0x22941d285b11152 0x249c0fb87f71022)))) (q (q (q (w 0xe44148892914b2 0x4c005811502fa 0x1ef426a835b10de 0x77a5dec0e5017a) (w 0x214a5decbbd03ca 0x2ef65de8bbf8732 0xfae28683a507d5 0x2c565de8b150fb6)) (q (w 0x2e0c11189391021 0x2c5419183a51152 0x1f6c0e6853a977b 0x2f45de87f703ca) (w 0x214c34a879b0bc2 0x2d2445d4bbd8732 0x76428081bd1783 0x3940ef800309d2))) (q (q (w 0x2d1c3ed89df039a 0x16c413989fd03ca 0xd6c447886f0f32 0x2e0c05e87bd09aa) (w 0x1a542a0879b0bc2 0xe94454839910a6 0x2f0e5de8323162a 0x9e403586d509c9)) (q (w 0x1f6c0ef888904a2 0x193405e868b06b6 0x1fdc1d98bbd0bc2 0xce43cd83a31786) (w 0x15041f58885162a 0x22a41cc88530d2a 0x277c5dc40bd874a 0xe644298bbd017a))))) (q (q (q (q (w 0x140446640bd86b6 0x27f40eb851d0d5e 0x2f4502879b0bc2 0x1b5434a83a51152) (w 0x22341e440bd9142 0x2f605e8bbe83bf 0x228219cc3e91189 0x249c3b143eb8daa)) (q (w 0x1c8459344e5964e 0x2e0c45287db0522 0xc4c4dd42918646 0x2e0c48d84e48ec7) (w 0x2442272c323114a 0x285c3118ab1004e 0x8d40d6839d0362 0x1e6c17887b505f6))) (q (q (w 0x10c408784e50aca 0xfac3de81c90792 0xe7c454402784ce 0x6c634a868f10a6) (w 0x9d445782e502b1 0xf2445080270fee 0x1ef40e4810f0862 0x18f45dd402787d6)) (q (w 0xf2417d82758f36 0x9c3ed88a103aa 0x2702013c7bd07d6 0xf841a6887f0472) (w 0x9d425384ab0c86 0x135405e883f0ce6 0xb9601380f70a1a 0x16c413a80ad11a5)))) (q (q (q (w 0x143407b82e50fee 0x135405e883f111e 0x8f45e04275804e 0xd34447886f0f32) (w 0x2d42172c6730c86 0xa021f5c6b91692 0x22bc03586c10832 0xea434187ef0766)) (q (w 0xb943fb83eb1152 0xd3443f811d0472 0xf9c1f083e9069e 0x226c2448643091a) (w 0x1e6c4fa84a70956 0x19cc0de81b110de 0x20dc44842e589aa 0x1d4a272c79b074e))) (q (q (w 0xb1c305864508fa 0x1cd435c8b490ace 0x21bc3cc84e51152 0x129417280fb0362) (w 0x8a2272c4d50ce6 0x9b442985ed0a7a 0x51c18387371136 0xd2c1a6811d024e)) (q (w 0xcec0fb8a2d09ca 0x9d43ed82e501ca 0x2f441f80270ce6 0x148c4b088a885cb) (w 0x2a2c4298743073e 0x4840938309060e 0x1e641a5834d024a 0x139626a867310de))))))) (q (q (q (q (q (q (w 0x28340cf84a30291 0xb1c12586f304e6 0x22a405686b912c2 0x214c38c839f0c7a) (w 0xc2c1a483071516 0x21bc3cd87990612 0x139428481b1111e 0x92e26a86730a06)) (q (w 0x22ec1f480fb0951 0xd3c2aa85530242 0x21bc3cc824b0c8a 0x135433981b1111e) (w 0x1c6a125c5030a12 0x2b942f688110daa 0x73c125849f093a 0x2f441f82e51142))) (q (q (w 0x9d43ed802709aa 0x92e0e78a2e804f 0x16c43fb82f71142 0x9e13a87db004e) (w 0xc6213ac2c111c9 0xb0619d833d0cc2 0xb961d3868d1121 0x1e6c17283af1151)) (q (w 0x9e45080270522 0x17b41c188b310a5 0xa46013838f1022 0x1fba172c7d1135d) (w 0xc6636a854b090a 0x3043fb802515ad 0x20fc339888f10de 0x21fc46b80ad017a)))) (q (q (q (w 0x1fbc544889b05ca 0xc1c1c788110f36 0x143436a80bd107e 0x1a544508291114a) (w 0xe443ed838310a6 0x29f454b40c1804e 0x143c28389c91636 0x19cc34a8307142a)) (q (w 0x20fc43780c11152 0x1f6c1c18853017a 0x9c1c788110722 0xa4659f88a48183) (w 0xa2c422850f1429 0x1a5435c8963058a 0xc1c43789fd0a3e 0x1f6c1c788110ce6))) (q (q (w 0x9c1c188530722 0xdd2272c0bd107e 0x27d4080867702ce 0x223c43785c50fee) (w 0x235c4aa4507860e 0xa4229ec79b0fde 0x1fbc056853d0a0e 0xee428686950f36)) (q (w 0x2f441f84e51152 0xe3c40883910fb6 0x2284013838310a6 0xc6629583188523) (w 0x1ae4145816b0475 0x68c162837513fa 0xc64454869512c6 0x19cc148889b09b6))))) (q (q (q (q (w 0x3043de88a103aa 0x20441c887db0f36 0x2f441f8307071e 0x9e013838310a6) (w 0x30609281b70291 0x1d7211dc1b91681 0x1ae44de86af0bae 0x19cc1bc824112c6)) (q (w 0x13543de428b860e 0x2a6a148c02706d2 0x1d4c3ad89ef0e7a 0x140439a85cf0c16) (w 0xa2c3ed81cf0006 0xde44fe86b9047a 0x21bc3cc8b1b164a 0xd9c3fb83690f7a))) (q (q (w 0x9c05e883f0ce6 0x214c0d884ad0522 0x2b45d784768517 0xd3c1a681210fde) (w 0x23bc02d8b1b164a 0xa2c45482e510fe 0x1ef4447879b0f32 0x19cc1b387f706d2)) (q (w 0xc1c2568291004e 0xa2e05e883f10a6 0x146428085e30e69 0x180c1e0863d119a) (w 0x22a44fe86b90a3a 0x1e6c0d8828b073e 0x9c05e883f0ce6 0x3cc0dd41b18daa)))) (q (q (q (w 0x263c4cb8713029a 0x148431b86f7118e 0xe7c31e88a9015a 0xc2c183824110a6) (w 0x1f344e4834b1156 0x223c437879b0f32 0x6c444d87f7024e 0xd9c1b487bd0522)) (q (w 0x9e05e883f004e 0x228205ec16901ad 0x8244c94027804e 0x1a5c35d40d78bda) (w 0x6c62f6897882d3 0x2c7a145c07f0c79 0x2c344ce429180c6 0x120c05085c90c5a))) (q (q (w 0xf2417d863c8633 0x13961c3895108ef 0x436083810d16c5 0x1bfa283c8090791) (w 0x60c08c82e3006a 0x36e08b80db02de 0xa0a08bc2150e71 0x204208cc06d06da)) (q (w 0x1e641c9830510be 0x9c414888f10de 0x1afc011832c82df 0xe8450e4023820a) (w 0xa2e3cd828a8307 0xe32002c6970009 0x214a06dc19701b6 0x20fa054c7db0152)))))) (q (q (q (q (q (w 0x9c41483a516a6 0xc0405445198f7a 0x14644548327075e 0x9c41480fd0f36) (w 0x2a645086d50f7a 0x204417881cf0e55 0x1e6c27288531322 0x2a43fb80271052)) (q (w 0x27ca054c8a10daa 0x2a43ed45198a1a 0x9c41480fd0a32 0x36a054c7bd09aa) (w 0x214c02f879b0516 0x14643ed81cf119e 0x9c41480fd09aa 0x1fda06dc7bd1142))) (q (q (w 0x260c41f820506c2 0x2a4013882916a6 0x36c40840a98f7a 0x1f6c42983870152) (w 0x20a407e8519119e 0x2a63de84d5004e 0x292206dc2d9080d 0x2e9c19342d98a1a)) (q (w 0x1ab40fd8baa8a7b 0x65a0fdc6951186 0x2a40ea810d0516 0xc1442f410d9142) (w 0x1fdc0fd88528517 0xa2c408861f021a 0x17c16c87db02de 0x223c437879b0f32)))) (q (q (q (w 0x8c26d889b03aa 0x20a426180a91142 0x238c3fb410d804e 0x9c41482f702df) (w 0x20a418082f11022 0x7844544553804e 0x99c2f087ef107e 0x9c41480c30f36)) (q (w 0x20444b8848502de 0xc0434a8553025e 0x228405481d50f36 0x9c414805f021a) (w 0x25c4242863c82df 0x43445080a90f36 0x214c013882900be 0x24b43cf402782de))) (q (q (w 0x2741cc82948153 0x4363bd80a50146 0x1c575835b1651 0x281c3bb416f8ef6) (w 0x13020f0c10d02de 0xd6433183a50152 0x11c0f0876706c6 0x30c3bd804b0092)) (q (w 0x1eba054c16f0eee 0x786008836311ea 0x154e08683010ef6 0xdd40d186e11185) (w 0x3d407c80e906e6 0x443d78327142a 0x30c34a87810076 0x7543c940e98602))))) (q (q (q (q (w 0x11c261816101f3 0xa9c37441a3808a 0x78c2ec832b0d5a 0x1e245d08373058a) (w 0xc0406186950f02 0x1c24357850903c7 0x3e40ac80e50916 0x1a54022804701d2)) (q (w 0x154c1d2879f0f1e 0x5bc3bb80a90ef6 0x1a5c47940a9821a 0x1dec05486850f3e) (w 0x3c0088761021a 0x68c43a40e9800e 0x1a2c0088007001e 0x6207cc77b0152))) (q (q (w 0x5be0088007001e 0xd8c07c41a38daa 0x44003800f10ea 0x3e63bd80a90d16) (w 0xd6c3bb830103c1 0xa0f0c77b021a 0x2db428081e30f16 0x5ec0728a150916)) (q (w 0xbc4045876f0ee6 0x1c007824b05ee 0xdc4051809d0022 0x1e4c0e7849b0a3e) (w 0x27f428e868b0f1e 0x78407481a30cd6 0x2a408686850f3e 0x161450d417b8ef6)))) (q (q (q (w 0xc0424580d10c8a 0x1ab450a87770896 0x1ae428f817b0722 0x3a40be80f913fa) (w 0x9c33587810f12 0x1a5c345878f0d12 0x1dec05486850f3e 0x16dc56340a9821a)) (q (w 0x14ac4fe879e81d3 0x1e3c3c984b90a3a 0x19cc0258047098e 0x12f207cc4c30152) (w 0x2722086c6470c9a 0x2b5a0bdc0a912b6 0x9d413641a384e6 0x78602d8b4b130a))) (q (q (w 0x16d42d78a830f2d 0x16c49f41e3801e 0x9ac057826c8497 0x1e2c1b48158815f) (w 0x11400880470eee 0x39447642758392 0x114023836902b2 0x2443b3816f03aa)) (q (w 0x1ebc280817a854f 0x1c007876104ea 0x5ee19182a70022 0x14742568abb02dd) (w 0x2a400887af0416 0x9d40bd81cf0daa 0x4415387610646 0x5ee0b78007001e)))))))) (q (q (q (q (q (q (q (w 0x136c0ea836902c1 0x43213ac045008e 0x9a086c04b008e 0x23aa153c6871666) (w 0x1dbc15384bd0912 0x1474086833f06ce 0x2a402580470972 0xf8c463410d8706)) (q (w 0x1e240f0826d0822 0x78602d80a90f02 0x11c323872311d5 0x4840f042a78096) (w 0x78c3b78abf132e 0xcfc1a1836703ee 0x13643c280c10706 0x5f408a80f7021a))) (q (q (w 0x1fa41cf879f001e 0x2940f28295000e 0x9d43d780a3013a 0x1e3c07c80a90022) (w 0x3dc153816f02f6 0x79414a839f0f3e 0x3e405280a3013a 0x5ec3c782750f5e)) (q (w 0x1642060c01102de 0x1474295879f02d2 0x19cc04e8047128e 0x5bc054817b0f1e) (w 0x1814074879a821b 0xf741f086f90f2e 0x15c0a780b5081e 0x3e427487810f12)))) (q (q (q (w 0x12e426c87850c06 0x1e3c02580470a3a 0x1d14382874302de 0xb1c0288af681d3) (w 0x3a40dd86f7029e 0x1d0c3a3874d0e2a 0x19cc35c803b1536 0x1e243c0868f0152)) (q (w 0x12e426c878501f2 0x1e3c02580470a3a 0x1a3c4fe8a9302de 0x9d43d780f90ce6) (w 0x2a40b7817b0f1e 0x1102074c0110182 0x230426086630cb6 0x14ac34186d303c3))) (q (q (w 0x11c08680e90eb2 0x73c0bd878f0096 0x44060876102de 0x782074c007001e) (w 0x14ac34186d3128e 0x1c023800f0eb2 0x73c3c7804b0022 0x124023874e821b)) (q (w 0x28c1da40498096 0x1ad40548347014a 0x1e6c50f80488147 0x13643c28a230496) (w 0x7dc02580470972 0xd9c3b7868f0686 0x4340518313067e 0x5ec3c782750f5e))))) (q (q (q (q (w 0xe44054867302de 0x3c00880c10ec2 0x12607480e5000e 0x124025c51d0b21) (w 0x28c1b886b5013a 0x3c0608761021a 0x5bc0bd8011000e 0x251a024c0a90ce6)) (q (w 0x28c1b880490096 0x3043b0810d0d6a 0x440038047001e 0x5bc0548673013a) (w 0x2cf43bb404982f6 0x1c00789130092 0x7ec3b7404b8022 0x8c3b3815906da))) (q (q (w 0x1e2401d804716a6 0x1243bb80450f02 0x1c48980a901f2 0x5bc0e78011001e) (w 0x28fc3b040238096 0x44003800f0046 0x8e05480490eee 0x1f42db897b004d)) (q (w 0x238c3cb874b147a 0x5641b6876f1472 0xe1c5a98767129a 0x7dc0818761039e) (w 0x3c193832501ca 0x1140088007008e 0x1243bb82ff02de 0x2dea003c0230152)))) (q (q (q (w 0x1714317400f8a06 0x17d4312401185ee 0xee2db80268047 0x552022c8ad004d) (w 0x160c20340478b06 0x12e2c184088093 0x9a04ec55b004d 0x165401340a38c26)) (q (w 0x2a62cd8026814b 0x9a060c597004d 0x160c13240e98b3e 0x4362c1826281f3) (w 0x9a0aac5830a69 0x16e4013416f8b7a 0x786344802682f7 0x9a0f1c5830b95))) (q (q (w 0x16fc01342638b76 0x9d6343802684cb 0x9a14ac681004d 0x183c013425984b2) (w 0xb1630a8026854f 0x9a195c403004d 0x94c013425d84ba 0x95e12b802684a7)) (q (w 0x9a12fc25f004d 0x2634013425b84b6 0x5460a88026876b 0x9a1eeca4d004d) (w 0x158401343e391b6 0x101e52180268807 0x9a177c2ef004d 0x2a3401344099426)))))) (q (q (q (q (q (w 0x11064db8026881f 0x9a24dcabd004d 0x2abc01344bd8dde 0xa5e14b802689d3) (w 0x9a29ac869004d 0x206c013408f811e 0x156e58480268aa7 0x9a25dc4bb004d)) (q (w 0x259c01343ef87de 0x16164b680268ac3 0x9a2c8c94f004d 0x160c2a04595927a) (w 0x165e2c1892e8a83 0x9a2cdc901004d 0x2c0c013459f8e1a 0x16662cc80268b6f))) (q (q (w 0x10622dcc9d5004d 0x235401344198b06 0x16f62c189148b77 0x9a2dfc5c1004d) (w 0x2e4c01345c19342 0x172e2c18730804f 0x36a18cc5830631 0x96405440db8b06)) (q (w 0x22ea2c1c26503c2 0x1766139800f037a 0x2afc02d8a310295 0x184e1fe8aa88c1f) (w 0xd444e48705139e 0x9b416e898f0dca 0x19f42d5824504d6 0x4ec1b183f68c2b)))) (q (q (q (w 0x8244bc431b8636 0x19ae1028ad48c6f 0x2aa33bc50d0d65 0x1c31e40ab800e) (w 0x6ae00381aa8c7b 0xb3a340c0070f69 0x1c17142cf800e 0x1a1600387ee85c7)) (q (w 0xec21d6c0070759 0x1c2f043b1800e 0x4be003812e8bc3 0xf5a343c00710d9) (w 0x1c21e43d7800e 0x10ee003843a887b 0x20821ecc00707b1 0x1c5514689800e))) (q (q (w 0xece00383b28d1b 0x20da0d0c0070341 0x1c29a4697800e 0x1afe00388788a6b) (w 0x2892360c0071111 0x1c2a946e1800e 0x1ba6003888c8aa7 0x2252377c0071121)) (q (w 0x1c25d46f3800e 0x1bde0038a1c8977 0x1c2a1cac0070729 0x1c5b246ff800e) (w 0x1c360038b848e17 0x124230fc0070c3d 0x1c01c4491800e 0x1c4e00389508073))))) (q (q (q (q (w 0xe3214ec0070539 0x1c172438d800e 0x11de003847685cb 0x141a272c00709c9) (w 0x1c0c14507800e 0x77e00381de8307 0x2882003c0071615 0x704171471585ea)) (q (w 0x257a0e0c5070922 0xbec2f04719824e 0x1cae1b187238792 0x1caa398c0670bc1) (w 0x6e44e7472b8306 0x58239ec14f0296 0xc5c53347458dee 0x283c07c82648e8f))) (q (q (w 0xc4438e406180c2 0xc5c00c435f86be 0x18ec5ac471d862a 0xe1c0cb838d15e6) (w 0x18f403f8299039a 0x4bc412474d8fae 0xa6431e81cd15e6 0x8bc11b474f8fae)) (q (w 0x13dc00c89ff044a 0x1d3c0c782b106fe 0xe1c14c807f0e9a 0x18f40e6839d0736) (w 0x54c30042258fae 0x285445142b1880e 0xec04e85ba8c03 0x1d361b689f88b77)))) (q (q (q (w 0xa2a3a7c55f07b1 0x219c3c889d10422 0x20ea145c80d110e 0xc0429e475b874a) (w 0xe64427475d909e 0x1e441cc875c8ecf 0x1d7641d888710ce 0x18ee0e4863b02b1)) (q (w 0xa2e406828b0eb9 0x26223aec8f30fad 0x20342db87f31402 0x227c14588250622) (w 0x1dce33b87d68edf 0x20342f68777821e 0x17823bdc28b104a 0x1c443f94781965e))) (q (q (w 0x168c2a8877b0f02 0x1dbe44f880d0ede 0x1dbc33383ab13f5 0xa2c41283a51146) (w 0x28044c4889e8757 0x299c3b7c6670fe6 0x20341c884310872 0xa2c41283ab026a)) (q (w 0x1a543b343ab8eba 0x2db406843ab8756 0xebc4af89650e12 0x1f5a21cc68f060e) (w 0x227c28686671626 0x213c1b48b91142a 0xeac41d88a30872 0x221c406828b104a))))))) (q (q (q (q (q (q (w 0x167a3b3c7f310ce 0x2734451477b82de 0x1d9c08787d3113e 0x209450887d70722) (w 0xe4437747678516 0x20943b383690392 0x14343eb47818516 0xe0c19f47858f02)) (q (w 0x1abc34a884f0626 0x17b444f86670f0a 0x1f5c1b4880d0cee 0x1e0614588250f02) (w 0x101c2bc82cb11b1 0x14d2165c5bb013a 0x1a7c1d3840f0d02 0x1e1604e8a1912ea))) (q (q (w 0x25d43c4c5310809 0xb2c2fa87850bf6 0x54604e80a302a2 0xe7c1a28307109d) (w 0x54601d81508f0b 0x1a123c5c3830921 0x2e5a3c7c6ef03a2 0x171c4ca4793860e)) (q (w 0x21ec46f89a88f2f 0x20943bb87808f33 0x1dde40685ed0516 0x56c0f986d10d99) (w 0x28c2fd8a29052e 0xa54220803b0b76 0x294c333871d0ece 0x643bb889f0abe)))) (q (q (q (w 0x20943c081110212 0x23b444b415b8516 0x28641e9801715ba 0x1c7407287670b86) (w 0x294c333810f0fae 0x643bb889f0abe 0x20943c081110212 0x3543a041f38516)) (q (w 0xd445bd84a70d66 0x25fc4278025060e 0x17143f9824506d2 0x7cc43d8a2911be) (w 0x203444388670f22 0x3941d5883b0ce6 0x76408787d70a1a 0x227c2af8a530cce))) (q (q (w 0x44408480190eee 0x56c14588250f02 0x4c08a89f081ab 0xd9c1a040138016) (w 0x2b120adc3150436 0x76610d825304ca 0x1fca0f9c9651145 0x1c8453343ab9196)) (q (w 0xf4e1b3839113be 0xd9c4f88747067d 0x8ac4a5889e8e83 0xa2c412850d101a) (w 0xe9c03086e08e8f 0x20ec21c88a30da2 0x195c32e871d0622 0xe0c42787470682))))) (q (q (q (q (w 0x56c1e987d70e82 0x2034443886706ce 0xd02030c28b104a 0x2bea1e9c31106b6) (w 0x2c9455f800f16ce 0x1e4441d86731636 0x1354406888710ce 0x3dc1c1884f0fe6)) (q (w 0x1f5c28680d50f72 0xe9414588250722 0xe443eb83af1146 0x1976145882500c2) (w 0x21ec4e48585112d 0x17b410487370c6e 0x1b440a8889f1402 0x3543dc87f3101a))) (q (q (w 0x1cdc4e441519076 0x1ee401d85988dc3 0x1b823a0c83b01aa 0x1d0444f85ed1402) (w 0x122c09384b507f2 0x3543dc84d5101a 0x1d060fb883b0ce6 0x21ec177854f0ef5)) (q (w 0x28042f686371192 0x9d43f9880d113e 0x17ec2ca4747912e 0x16c208897507b6) (w 0xfe417786a30b6a 0x125c0bb859f0cca 0x1d1c529809d0076 0xd0c3a0889704ea)))) (q (q (q (w 0x228c21c884f0626 0x2034443886702a2 0x1ee403087f309aa 0x1974552883b01aa) (w 0x10da2cfc28b104a 0x1a8e06a87b9024a 0x92c057804f0c29 0xc4c1a181f704da)) (q (w 0x1e144518439109e 0x221c43387910d46 0x167c2d58245101a 0x3543dc80610fe6) (w 0x209432e8aa51076 0x49c21b40618516 0x7dc4ef87728b3f 0x232c3f9836712d2))) (q (q (w 0x184333889f0bda 0x18561458825101a 0x264a32ec3910ee5 0xfa41f383d10a06) (w 0x299c2b9856d0196 0x1e4432e89f103ee 0x199c44f85ed110e 0xa2c412880d00c2)) (q (w 0x7cc36885348adb 0xf8c2b685af10f6 0x227c2f6864905ee 0x209440680610cce) (w 0x23422b6c6150516 0xa5c45187678c06 0x21ec44b816f0b0a 0x280410486370dc2)))))) (q (q (q (q (q (w 0x19cc30a856d0fe6 0x17b432580d50f72 0x20940308667113e 0x203214bc80d0516) (w 0xa2c41280610ede 0x101409f8a668c2b 0x12ec12c8583158a 0x209430a82650b6e)) (q (w 0x184327864b0516 0xeaa09fc2971076 0x227c2f6813f0ada 0x209440680610cce) (w 0x143457d40618516 0x20ec3c281f2827f 0x4fc5798221156a 0x199c03080e50cba))) (q (q (w 0x1ee426a815f113e 0xa2c412880d01aa 0x1a8c54d89fc83e7 0x17c42f486f90e86) (w 0x221c433880d03e6 0x1ee426a866f001e 0x12b403080e501aa 0x26d41d0810c852f)) (q (w 0xd6c55a892714a6 0x227c33382971076 0x209440687f302be 0x88415642978516) (w 0x2444928af307b6 0x18407280d50f72 0xeae14588250cce 0x228c2b6c7850eb5)))) (q (q (q (w 0x178c1d58897052e 0x20340af889f03e6 0x1d442c542978fe6 0xddc5d1863f0486) (w 0x2afc0de84a700f2 0xe4442787d70a1a 0x17a42f882970706 0x1fcc2d5800f03e6)) (q (w 0x203444388670f22 0x39406a87b909aa 0xa2c412866f00c2 0xe0c0f2884e80f3) (w 0xa2c41283910fae 0xa5e11c8ac483e7 0x1bba1bbc5ed027d 0x273412788a30d2e))) (q (q (w 0x13541bb87d715e6 0x18407280d50f72 0x20340f9807906ce 0x21ea127c28b104a) (w 0x1e456285c90b2e 0x209444f880d0bda 0x17b412788b10516 0x1c72127c80d113e)) (q (w 0x1845c789bb0052 0x209403c836705ee 0xa612781f30516 0x26ec5798377113d) (w 0x1ee426a880d03b2 0xa403080e501aa 0xa2c41283830626 0x228c3a0889680f3))))) (q (q (q (q (w 0x191c14a8275067a 0x20941c183130052 0x183a0f9c0790516 0x21ec57985b5004a) (w 0x225c3a383b5124e 0x203444388670e82 0xe0c03080e509aa 0x209406a87b90fe6)) (q (w 0xa41cc883b0516 0x5bc054424f80f2 0x18dc370887b05de 0x227c50085ed0412) (w 0x1ee4406864b0cce 0x20943f9802901aa 0x93c45140a98516 0x7cc054833d02a2))) (q (q (w 0xc4c01483991076 0x1e414588250706 0x1e41cd88d88153 0x2bc56b41f38152) (w 0x17b41048b070e6e 0x25fc333889f1402 0x219c41d867303e6 0x39426a880d110e)) (q (w 0x1ee403c87f300c2 0x8e4145882501aa 0x228a03cc3990152 0x2bcc2868a15074a) (w 0x184145882504ba 0x18dc43d40a98052 0x227c34085350bda 0x1924333840f074e)))) (q (q (q (w 0xa440687f302a2 0x7ce368828b104a 0x2bcc20385e3027d 0x7cc17b81d904ca) (w 0x2a441d84391146 0x1354406888710ce 0x3543dc828b104a 0x213c014806101ca)) (q (w 0x126c15840a980f2 0x16ec0f982f704ca 0x228c36880a3052a 0x221c433883b0872) (w 0x1e44278029101a 0x299c56240798152 0xc441ac80d904ca 0xa40f0828b104a))) (q (q (w 0x36603080a900f2 0x265c53283b510f5 0x47445180d90fe6 0x7841ac8141074a) (w 0x209405480790622 0x39406a87b90516 0x225a03cc02900c2 0x15f41da83db124a)) (q (w 0x39404e803b14ae 0xa41998331065e 0xa2c4128061066a 0x67c08f40a980f2) (w 0x1b8435d88bb152e 0x2d1c5838ab70166 0x227c50085ed0412 0x203444388670f22))))))))) (q (q (q (q (q (q (q (q (w 0x3c34786730fe6 0xa41b381511146 0x1e41ad883b066a 0x39406a87b909aa) (w 0x2ce145882500c2 0x5dc35288b50229 0x28643bf8975006e 0x11042fa857d0152)) (q (w 0x2cc04e803b14ae 0x5444518439109e 0xccc19a83671076 0x1e4197833106b6) (w 0x221c43380610052 0x3541458825101a 0x88c46188248053 0x1404481406183ee))) (q (q (w 0x1a540148393126e 0x8944278b3d0602 0xbac0e48b11104a 0x1ee203cc02902fa) (w 0x228a054c079140e 0x944342883b06f2 0xad40fa807f0472 0x296432581130e3a)) (q (w 0x88c1e3817d15e6 0xa41c982eb06ce 0x20ec57782ba8167 0x1340a5811d126a) (w 0x191c05981ef1232 0x1c7452c84d50c96 0xd9c072811315e6 0x2a44128223078e)))) (q (q (q (w 0x1ee4014839302fa 0xdca03cc69500f2 0x20ec1838695050a 0xa41c980790d82) (w 0xbac0b282b680f3 0x2a603c80290726 0x1e4059842f1049 0x1c4c09740798152)) (q (w 0xf1a054c02905d6 0x2092059c02915e6 0x213c14c80b30152 0x1e6014817d00f2) (w 0x20ec03c8a3f0fad 0x1bfc3cc40a98732 0x227c286863d013e 0xd9c07289bb0736))) (q (q (w 0x209411183c70626 0xe1403c87d70152 0x1e44fd40a98052 0x115424340b39146) (w 0x36634280b281ab 0x19c41d8b9d04f1 0x27b43dc836d074a 0x2a442780790fae)) (q (w 0x36401482eb0166 0xaf405c81a0823f 0x47c412838f06ce 0x1b4401482eb01b2) (w 0x27b43dc411f8166 0xa0c31080c88283 0x1e3c0e880670566 0x2e42ef415185d6))))) (q (q (q (q (w 0x20941c781a10026 0xbac0a887b913da 0x213c03c87d70052 0x47c05986d10152) (w 0x2092009c0d90142 0x4c1b3836d0282 0x2a442780790fae 0x2a4427802900c2)) (q (w 0x11639880448027 0x4c2030c10f0eb9 0x21ec27083e10ca2 0x57402680690986) (w 0x4d42f083c502b2 0x87c11786470032 0x1a3c030833b067e 0xe3c1d2872b1146))) (q (q (w 0xc444e18a01113e 0x12ba030c0130052 0x17942ec8627047e 0x12ac57d84490bc6) (w 0x2cda034c66f0aa2 0x28c203853102a6 0x28044fa889700d2 0x221c4338791113e)) (q (w 0xa417880130fe6 0x1a650a88a30da2 0x17f42e988f708e5 0xe3c17880690462) (w 0x285445186d10052 0x1e1441d406989aa 0x8c4047892300f3 0xa400987f30cce)))) (q (q (q (w 0x2862868a151146 0x6040da868900f1 0xa41c780130fe6 0x1e650a88a30da2) (w 0x28c31580bb01a9 0xbc403a807902de 0x285445186d10052 0x1794376807a80eb)) (q (w 0x1e44c98abf001e 0xfa41f0887b0b0a 0x221c43389ab07ce 0x4c3f98029054a) (w 0x225c26a8a151146 0x5f403485a113ea 0x28444f850d01ee 0x178c03a82bc80f3))) (q (q (w 0xe7c42786950d62 0x228c034807903ee 0x3dc50a82f1071e 0x1a6286817d0052) (w 0xe2403ac3690f1d 0x1ee401481e5109e 0x180429c882500d2 0x1cbc22640698a1a)) (q (w 0x176437c8079847e 0x3c2558b4907c2 0x1fca03dc4a70c7e 0x62050c0130ada) (w 0x266c0c7822f02e2 0xa414c85ff010e 0xa403f863c8033 0x65c0ba8514810f)))))) (q (q (q (q (q (w 0x2bcc00c8087031e 0xa643898007104a 0x1a438182f10fae 0x1c3200cc029054a) (w 0x1cd42f183a10746 0x1fcc0018501061a 0x1c0c17887d70026 0x6401482a500d2)) (q (w 0x1a43eb86bf010f 0x6442785631076 0x4c3f980a11146 0xfac276828c8143) (w 0xde4592889f0bd6 0x1404047873513fa 0x1c001883b104a 0xa94433866d010e))) (q (q (w 0x28400987f30052 0x21e00c884f0d2a 0x23c44f8a010345 0xdbc0568673060e) (w 0x1bcc1d286851076 0x219c04388a30da2 0x1f5c00987f3110e 0x1a43dc870305e2)) (q (w 0x213c0508029054a 0x2ec2043ca4b0032 0x2a64cf89a701d6 0x3ac50684a31429) (w 0x2ce34a8b470b62 0x15403b83a11075 0x1fcc4438867029e 0x23c44f40778026)))) (q (q (q (w 0x1dc07e80b3104a 0x1a5c1d388a3133e 0x1e445258087036a 0x4c3f9888710ce) (w 0xa403487b90fae 0x6600c884f0142 0x1f5c01481c9000d 0xc9a03bc01900d2)) (q (w 0x219c3c881fb020a 0xc0400987f3110e 0x20ea043c399109e 0x4c3f9808712f6) (w 0x20ec2b1884e810f 0x1d403088a3044a 0x209457f82f106d2 0x1fcc01482a5010e))) (q (q (w 0x21e00c80690026 0x5bc08e80730c75 0xc1c32585b9069e 0x2944347884f072a) (w 0x20ec4d982250e3a 0x18454388a3043e 0xda403a89df06a6 0x1c0c1788013021e)) (q (w 0x4e3eb8029054a 0x1a400980771049 0x2a1a009c0870032 0xe140e0401986d2) (w 0x18608b86de8053 0x1a6233846b0b11 0x1a2039c4d715e1 0x46203ac0c30b56))))) (q (q (q (q (w 0x1dac17b891f0aea 0x1de2e284df00da 0x2de2043c2f70e99 0x1dc3d984d505ca) (w 0x2a4406188930026 0x30c03485a910ee 0x1a203ac0750fda 0x30c03a888b0b46)) (q (w 0x1d60618a9080d3 0x1b6c13486eb00b9 0x23d41828413003e 0x1344192858f064e) (w 0x119406188770b52 0x24c3c3846b08ce 0x1a42ac864110b6 0x1dc47187ec80bb))) (q (q (w 0x201c32088f50f66 0x1544445805d1242 0x282202ec01300d2 0x1a623384650b4a) (w 0x224a039c5b500e5 0x196c2b040779522 0x4ec4f588348143 0x9a40508687023a)) (q (w 0x14ac26d805d0186 0x212435085608143 0x2a4444980a11186 0x2de4009805d0186) (w 0x1cc3d984d10826 0x119c23280c30b6a 0x22dc34240a18816 0x1d444980a30d9e)))) (q (q (q (w 0x2843f6805d04ca 0x3439440758026 0x4a050c017002a 0x1b4c00940b3839e) (w 0x35636a80128177 0x4a06cc1cb0025 0x11ec00941178a26 0x47e29580128233)) (q (w 0x4a098c5270025 0x14bc00941418a52 0x596296801282a3 0x4a0c0c47f0025) (w 0x1214009419f8902 0x68e29f80128343 0x4a0e0c4df0025 0x136c00941cb89b2))) (q (q (w 0x7560ea8012839f 0x4a0ecc5110025 0x71400941ef8a4a 0x70e0e18012838b) (w 0x4a0dfc1bf0025 0x74c00941d783ae 0x7ce2a6801283a7 0x4a0fac5430025)) (q (w 0x152400941fb8a8e 0x93e2a28012844b 0x2982009c54b0025 0x11e456042518b8a) (w 0x77e1b081de84bb 0x2e6a0b4c67902d1 0x74438a428b8cf2 0x21e2e4808683a3))))))) (q (q (q (q (q (q (w 0x11204fc09f0e15 0x16b4125404586da 0xa3601d82ca8497 0x2d7a158c6750961) (w 0x7540f942b58cfa 0xb1431642bb8382 0x2ea2165c0ab0d02 0x2822172c46908ce)) (q (w 0x119c23282eb8b5e 0x60431742ef89a2 0x7ec06281f4861b 0xcbe0d08684818b) (w 0x224a198c2210e51 0x119403943358d7a 0x1a0427a435388ce 0xe2608f807686ef))) (q (q (w 0xe5635e80bb1125 0x29fa1d5c3db0819 0x13740b280ab12ba 0x103e1158b2c87d7) (w 0x1612217c4c711fd 0x10a41728b6f04ce 0x24c04c8097084a 0x2a42226c3350856)) (q (w 0xfbc05044558ce6 0x12dc24a849707ae 0x11544498403023e 0x12ec12988350396) (w 0x2dbc13a832b076a 0x26404b809305ca 0x5ec2158429084a 0x2eda172c44d0fda)))) (q (q (q (w 0x224c05184090f12 0xdc1ae883508aa 0x8ac51485790afa 0x199c04e839504c6) (w 0xb9443b8075103e 0xcc6119833086bb 0xcc41ebc03b0af9 0x73c08f83db1416)) (q (w 0x1ecc14a8b79081a 0x19cc22a83531126 0x134404e846708ca 0x16d403a881f0cce) (w 0xb9443b835d0fda 0x28a401b83d287df 0x1d440f86670afa 0x11941d5440390ee))) (q (q (w 0x1fb42da84d108ce 0xd76172887706ba 0x1264332869f0669 0x25bc2bb85fb0142) (w 0xec201833106ba 0xfbc41a81e10622 0x21dc03a881f0cce 0x106a03ac09d05ca)) (q (w 0xb9619581cb0302 0xcc619581cb0835 0x6040b7846916ea 0x131c1728b6e866b) (w 0x109404c80970126 0xb960b7842b0852 0xec423c8b9502a5 0xcac25e85310142))))) (q (q (q (q (w 0x224c5b788350146 0x24c33686710ce6 0x10a42128099012e 0x2860b783950856) (w 0x72c0f981ab03e9 0x1a3c4be82ef10ee 0x18bc05182c51126 0xe5422b84590c4a)) (q (w 0x220a0a9c0751116 0x108419581ab96e6 0x6aa162c46908ce 0xfcc01682c50396) (w 0x1d4234846702a6 0x5bc177887682a7 0x54e03a888b02a6 0x16840b78a0910ed))) (q (q (w 0x1d4445846708ca 0xf84387856a8357 0x224c43b80a30b5e 0xe54319866d0142) (w 0x6ac0a980751116 0x1d4177888a8143 0x6ac19a88768357 0x2860c081530142)) (q (w 0x119405082eb10ed 0x28603a888b08ce 0x18943178165059d 0x115c22c81f503e6) (w 0x6041728421005a 0x2dbc43b832b02de 0x28426184c709a2 0x109404c80970126)))) (q (q (q (w 0x1d41ca842b0852 0x67c0eb801280eb 0x16ac122858e8143 0x1d4337846b08ce) (w 0x284342807682a7 0x72c03a866f072a 0x119c4a9894480ef 0x16a402e881f08d6)) (q (w 0x19bc268806915be 0x1094214809700ea 0x17621580930132 0x1ecc41a81cf097d) (w 0x1743f6835302a6 0x1d403b8877008e 0x17603a866f0712 0x11a402e842f1105))) (q (q (w 0x17603a866f08ce 0x245a034c1c50155 0x157c51440758456 0xd9c3968b0101f2) (w 0x199c34283a7074a 0x13e427d40778456 0xf241d182e28127 0x123c2258a0c812f)) (q (w 0x20043b884a915ca 0x93a04cc05d0b62 0x23d43d041538282 0x6ae0eb85e0833f) (w 0x7ca127c2590b35 0x79c08642598232 0x4361b183590742 0x275a0f3c05d139d)))))) (q (q (q (q (q (w 0x17437242c580ba 0xb9602e8738859f 0x26a175c05d148d 0x17437d409b80ba) (w 0xcd602e873e85df 0x1b8a1a9c05d0df1 0x174571435980ba 0xe2602e86de86bb)) (q (w 0x2b5a1cac05d1209 0x17453143ab80ba 0x34602e80d08763 0x1a621f7c05d118d) (w 0x1741ef43f380ba 0x100e02e898e87bf 0x1c021e8c05d07a1 0x17415a441b80ba))) (q (q (w 0x109602e856e856b 0x1bc2214c05d1175 0x174506442b80ba 0x113602e8ba2885f) (w 0x2dda22ac05d1749 0x174067445780ba 0x116602e860e819f 0x14f2232c05d0e79)) (q (w 0x17421c446780ba 0x1ee02e807a8873 0x182054c05d0151 0x14c400a405d80ba) (w 0x28c2fa85fb080a 0x274368828d004e 0x8e1538022804f 0x1c82030c03b0b29)))) (q (q (q (w 0x714165428d8722 0xb2165c0d503ae 0xcc40f984211172 0x5bc0e5832b0596) (w 0x2cc344402d8302 0x70c0a944698722 0x96c00b895d0c36 0xed4274842107da)) (q (w 0x12f413a832b0662 0x54e0b781c10302 0xcac25c825f07d5 0x54c0e0813b076a) (w 0x96e0d9853282a7 0x97e22585cf0711 0x18f2127c1e1049d 0xed61c2850703ae))) (q (q (w 0xc32035c06b04f9 0xb4c055430d8b92 0x1661fd805885a7 0x17821f5c1a10c55) (w 0xb7c0f343ed8342 0x2d3c515820705ba 0x11ae122805b0496 0x1082239c1a10025)) (q (w 0x131451444798302 0x8ac33382631212 0x75c055447b813a 0xb8c315447f838a) (w 0xa61b480288903 0x1ae40d086030901 0xf22242c39d0c7a 0xcac30d407180e2))))) (q (q (q (q (w 0x6a4169448784ea 0x2e615e82b70172 0x6a62f081d703bd 0xb4e0fd84510025) (w 0x13d215ac0ad0569 0xc62228c5c905ee 0x7dc14b42f985f2 0x154433789690b16)) (q (w 0x1a400942978b46 0x60408f80a1074e 0x7140b2801280d3 0x7161ce868082cb) (w 0x187218cc0d902c5 0x12562bc862705ae 0x14040d088850449 0x1bfa24bc68f0d5e))) (q (q (w 0x17141d380770752 0x72c03440778456 0x126634a853a80d3 0x113e2bb844f0c49) (w 0x1124192846700b9 0x1604359895b0d22 0x126e18287090d5e 0xc1622a830516c1)) (q (w 0xecc09c81c302c1 0x1374036836b171e 0x70e1c58a028273 0xe2e333836b081d) (w 0x27412987970eb1 0x28a417b8290881f 0x2741c5847b081e 0x8ac333836b04c6)))) (q (q (q (w 0x9fc17380f884c7 0x2c031829106be 0x9fe115866706d6 0x143409c8a351139) (w 0x28a408783db0fba 0xc542af83410afa 0x8ac333827f0eb2 0xdac2e282630716)) (q (w 0x80610084288273 0x204a131c50d0955 0x14343ee8b11153a 0x229c2d783e10b02) (w 0xcd2148c4d10272 0x129437385050a16 0x18fc2aa801f01de 0x802173c573085a))) (q (q (w 0x204a100c5ef0bce 0x404100835f9276 0x12ac246848f145a 0x21cc3ce850d094a) (w 0x27a2080c139114e 0x80609c88a71622 0x40610081010fb9 0x1e742b582e715c9)) (q (w 0x40409c88a710e6 0x10c2100c2911102 0x4e4453857303ee 0x220408082010fba) (w 0x95c4a141018522 0xecc08481a68403 0xdac2df8281163a 0x229c2d185a100da)))))))) (q (q (q (q (q (q (w 0x74c05542578272 0x94c59c81a702c6 0x229c2d1820104ae 0xdac03685a10272) (w 0xa4444081010382 0x69e2f6835e8203 0x80614881c11101 0x94e2e481810845)) (q (w 0x94a12bc10f0631 0x1b408083db0402 0x1f72080c2911102 0x40426182570cee) (w 0xdac148888100da 0x220409c88a7034e 0x2e1c4ef41018522 0xd9c1468929163a))) (q (q (w 0x35438d41398722 0x17b440980b3034f 0x204a100c5af061e 0xcec1e381f70362) (w 0xd9c1c8820101ca 0x80607b82628363 0x1efc10081b10fb9 0x35417e41b18202)) (q (w 0x12ac49285010166 0x18fc5cc83d084a7 0x7dc40985ed0ae2 0x3ec075833b078e) (w 0xe44582825301ca 0x4043df83670f3a 0x94c10087dc84a7 0x6c608087bf0362)))) (q (q (q (w 0x66e080819b0f7d 0xa5c30181810c59 0xbdc186425385ee 0x3542e482530bc6) (w 0x6c60d883e11102 0x4e41e483e30d2d 0x94e17b83670722 0x6c4129819b0fb9)) (q (w 0x79442a419b81aa 0x8ac09c897f0fba 0xd9c0cd88a70cce 0x40608087bf09aa) (w 0xe345c3805f1055 0x4e614c8385031e 0x5d43ac845d0541 0xe1409c837f02e2))) (q (q (w 0xe6c34b839d05c6 0x4e614c863d00fe 0x7ca0c7c5f70539 0x66e0c080d90382) (w 0x63a0d8c20f14d1 0x10fc18f8759010a 0xe1414c8139086a 0x48411e86da810b)) (q (w 0x4e623e8b57069a 0x39c0a681b707dd 0x63e11e846505d6 0x2e1c3ac823313bd) (w 0x184a129c9270e42 0x49416781e70e0a 0xc5c4dc4125824e 0x95e06a890e83cf))))) (q (q (q (q (w 0x2054131c01b0f8d 0x6941ac8a4e851b 0x6a606a81a8834b 0x1e8a148c5cf0c15) (w 0x1c7a14bc36906ce 0x4ac25942998706 0x604312429d8926 0x22f432380a485cf)) (q (w 0x18940c08119080a 0x12b404e803b0bfa 0x1f2c17f84670f86 0xbae30189490ed2) (w 0xd141758a390fb1 0x19cc46842eb85fe 0x29f422b42eb85d6 0x7c3b487cb03fe))) (q (q (w 0xc3e17f8327064a 0x112c187861f0f85 0x1f040ea8a1512ca 0xa6423b42eb85d6) (w 0x147c068430f8f92 0xc3c183895f02d2 0x112c1b481d501aa 0x1f143e58a1512ca)) (q (w 0x1212068c68f05d6 0x1a3c3e485e301aa 0xbae356812712be 0x3443d0868f0ce6) (w 0xc6649c87c2861f 0xb7c1d8431f861e 0x3444e487a0864f 0xb7c1d8814c86b3)))) (q (q (q (w 0xb7e5a5805b05ba 0x9c21afc7510e75 0xd7c201814d064e 0x49c3b487cb06b2) (w 0x1e841058521099e 0x9a41a5427181a2 0x7dc1a180e50296 0x604165822484d3)) (q (w 0x1f3c2d085ab01aa 0x148413482df04e2 0x133c3b4820b0a3a 0x1f0418787c312b2) (w 0xc4c18f87d91376 0x49c4af82990f92 0xed2105c0d10f42 0x49c4af87c91292))) (q (q (w 0x199c3ec831906ce 0x9a606887a10416 0x1f042d8820904e1 0x82c33387d904d2) (w 0x82c17587c28417 0x3443d086730d1e 0x3441be87a08417 0x892068c20b0f8a)) (q (w 0x82e219811904b6 0xf240c881ad0d01 0x138a12dc369021e 0x9a611281fb0302) (w 0x9c61b2873104f1 0x9c2022c6e90089 0x3540c181df0772 0x58216fc35504e3)))))) (q (q (q (q (q (w 0x82a175c06d0382 0xc3e046820b88be 0x1142f0867b092d 0x278218cc0d50306) (w 0xa0c18c8881138e 0xe9402282eb0772 0x9c411c80d503be 0x60c16f83650e62)) (q (w 0x17842a0849684e3 0x1141d280d50306 0xa0c0e7889c8507 0xd943988161074a) (w 0x9c6138818305be 0x28841578187061d 0xd40d480d507da 0x1bdc1b2873102b2))) (q (q (w 0x178417a82710742 0xb7e1d087448507 0x1782175c6dd03e5 0xc3e0ea80d508e6) (w 0xa0a16fc36505bd 0xd940b083a5039e 0x21620b0c2550dee 0xd540b040318062)) (q (w 0x9561d2828282c3 0x286c1fd85c90e91 0x1143378255023a 0xd941d183b30502) (w 0x1163c184c302c2 0x1142f081a10061 0x60c1d183b304e2 0x89404985328063)))) (q (q (q (w 0x82c046818d0cd2 0x6a42f083571442 0xe941f6828301aa 0x86410e821b03da) (w 0xecc138800b03d6 0x952022c1830746 0xc60228031026a 0x13c42f081a103e5)) (q (w 0xe9418780d50a66 0xc601883a303aa 0xc409d81cf05bd 0x1446740318e62) (w 0x70423c40059186 0x6240f9404580da 0x19c064816305d6 0x6b4071406d83a6))) (q (q (w 0x172402240938caa 0x18bc2ed80da808b 0x120c04f40c98c5a 0x17841de82f8813f) (w 0x60e110860682c3 0x1b441d3847f0449 0x6364b288128313 0x10520d6c8b30ffd)) (q (w 0xc320f5c449088a 0x1dc400241ed81aa 0x82e18080c31002 0xf2210cc50d0a2d) (w 0x354391421b8d02 0x7341d787c284ab 0x9541d288130bc2 0x82c0f2861884ab))))) (q (q (q (q (w 0xe6440987ff04aa 0x16d4556420b874a 0x9c61cc87fe84ab 0x9c2140c3af0c31) (w 0xd8c3d280fd119e 0x82e105835b0ff6 0x1f7a138c5091541 0x16842e2803b11f2)) (q (w 0x19cc49981f70af6 0x17442f1820b0ffa 0xa0e2f2880f0b9e 0x62608f832f0311) (w 0x165403a85ab0fbd 0x203c33385a10af6 0xbae03a88fc85bf 0xbac3ef88f900c1))) (q (q (w 0xa0c3fd866705be 0x82c3fe85e30ce6 0x179440785cf0ba2 0xb7e45f87fa8507) (w 0x12ac03d802d1565 0x1ff433988010ee2 0x202c2d885650416 0x72c0f942eb81aa)) (q (w 0x2cc04c8ab30302 0xbac280850d0f86 0x16c4583856501aa 0x167c5c040999016) (w 0xe2404c89db024e 0x9c417287050ce6 0x266400820b0ffa 0x1f0c30c80b30791)))) (q (w 0x12ac3fd850d06ce 0x7b44028ab315a2 0xe2417b856501aa 0x178c40080990fbe) (w 0x9984e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,990894183341555753),(2,314472435725401180633120997382),(3,11611144245),(4,529893349174646373061598748805),(6,128657491853445),(7,6107627540),(8,1153051262348558505),(9,1153043564894748832),(10,128657491853459),(11,128657491853475),(12,846776247359053957),(13,100067706118198),(17,9445791439210440949862),(18,328787514561372165),(19,42374091848060881067499055235248316518),(20,1153024321092165785),(21,900812295524974729),(22,1153046863362465894),(24,12282306713),(25,66498188942734347585355909),(28,108312969625746),(29,15638241382),(34,110514207531161),(35,13423403111),(36,1144045712696524903),(37,14362927207),(41,1053962173263855674),(44,257522661258232988006093234193),(46,18112881600839644942529369742768226310),(47,1810485),(48,1099008066820014182),(52,140754602877129),(53,70125113921492577663877265),(54,5192831711502730727317198710448273),(55,756688309946753156),(56,77378631999743647829631113),(57,360328107062009881),(58,815244452360388652),(59,9408870903073757012071),(60,7950996749916597936591788721905699),(61,10779734354278851155228553986015743816162900869126),(62,1044961020786090148),(66,1144017121300422782),(67,110512261349529),(71,125906229502054),(72,5838708761),(73,9113493300567432396947),(75,9445579743636588175520),(76,425884320653870429184662380564),(77,1823983139865886726),(78,15369789542),(79,905316444572622988),(80,1153043564894691473),(81,17114718310),(82,9076870068534930620518),(84,20272836556409233832707380434012676102),(85,11678236816),(87,468396903785332753),(88,3837319124235667931153),(89,1319069),(92,8707709976289488437409),(93,2105599),(94,265742616530984979),(96,9076870068534930358374),(97,974901),(98,1153043565163249809),(99,1153052362330144913),(100,9445877007601951440999),(102,4353679326865300561939),(103,17614380564842424918034215736241602564),(104,702631366697082908),(106,257),(107,468429892758118441),(108,10805813401),(109,139654017663079),(110,963870387829194903),(111,75566940623001154357485715),(116,9076870065234516426854),(124,819750800901554279),(128,139650124816510),(134,609121814252452050233088720999),(139,14832738461),(140,1712333),(141,35667370430758769427931209),(143,17114587351),(146,10779734354274032176319467837779868041422905065476),(151,96768634388533),(152,17114587355),(153,10256777044239291965458),(156,973056536625205465882197803012),(158,633882126343062175851065114776),(159,59379533717524),(160,14967070879),(161,963870386419851410),(168,17114587295),(169,70126147114818683186389094),(170,100067035111527),(173,1098977826223448212),(175,56631627194409),(176,9371851316885684822119),(178,1153040266292756639),(180,69825297080375),(183,15638012006),(187,986391685037916307),(189,128108474212454),(191,47833319415828),(192,1712329),(193,8449424031860602847276),(194,5906014237),(196,17114562775),(197,1153052361323290800),(198,139649520336940),(199,119790360402781995772444074232451812098052),(202,544755279439118144216222564484),(205,1153042464376070297),(206,549504032302317587),(207,702645108310687772),(208,1712273),(209,17248788689),(210,32040039506532928508674071),(211,101167217877152),(212,12617965737),(213,1499297),(214,102266124992556),(216,3837377653436489867269),(222,50583440662547),(223,10805829789),(224,14564270233),(225,66497819976327676002730131),(226,1532081),(227,55616823408919120069165201),(229,14564384969),(231,14564384921),(232,936841641494454412),(233,10805780625),(234,1319065),(235,1319057),(236,14832853149),(238,9445579743636118249617),(239,1153024870982164640),(240,16577388646),(241,1049464070926041191),(242,483357),(243,75566940623001156840759443),(244,584378427639960483573290868876),(245,4021858630813608386568),(246,129755862401193),(247,14967070935),(248,9224480056517621768355),(249,1153042465383121056),(250,1153043565163249872),(253,1153043565163249824),(256,48383075262489),(257,837725059920863261),(261,12282331180),(265,55528894341140),(266,119989614136321549866778630),(268,102266124468253),(269,1153024871049199774),(274,1153043565163184288),(276,815242252061605928),(282,1026915284316102803),(283,539798683283568282616250826892),(285,3246811620502199779345),(293,3800358072196287201305),(294,531454995955261475),(295,1071982617677865062),(296,125907236135081),(297,628947292881425235684550221950),(298,328785315336847385),(299,130857723297961),(300,1153042465383096480),(301,77379369869504945870577817),(302,1153052361860161737),(303,33551713334925124348428332),(304,819750800968704162),(305,100067705274396),(306,15637749862),(308,9445732885817208340632),(312,59929289924628),(313,3837377679275214446597),(314,16577650790),(319,70126146961678702662951015),(320,103912372076588),(321,7231898355960616681492),(324,60147896844955885601366041),(325,69826370822199),(326,100059182432284),(327,66498484131187316948705428),(328,1648378493828644910),(330,17114783846),(331,101716972601368),(332,103915996004380),(333,139649520205868),(334,4353854988144777551891),(335,1053962173263577112),(336,1144042962843959422),(339,16040943718),(341,73753182891143744879763619),(342,9003074083389556687011),(344,4685936917166798069833),(346,43827361287577307082596356),(349,1153042464846192793),(352,604184865318312831693796843684),(353,4353900032388126613551),(354,31133492715769044853112836),(357,127557308784742),(358,9445579743635044491401),(359,1783450743219552262),(360,100067035119783),(361,1153043564894724256),(364,5838905373),(367,810742494618026004),(369,11879686302),(370,1783483732595408962),(371,1153052362330144969),(375,1841997538375368710),(377,1153052360249286801),(382,77380624392205599041568840),(386,36287440855046),(397,7969961814379738693785),(400,5071211541165355067697820354396340),(404,102815880675372),(405,118210990497894),(407,2089169),(408,8560257638483816382566),(410,1837526928123854914),(412,119989614149839495373144070),(413,846777897163456660),(418,56628540227625),(421,3691298838),(425,1769972933713297474),(430,2150158273793320577191013385404432),(443,633895425966095133300089233566),(444,69822948237350),(446,47832447229977),(452,32947139744651717296799788),(453,1031423831812808851),(458,262470491963644309505084358662),(469,292173798576740436888661393412),(470,17114292368),(471,1040413),(472,1697249090063535570950),(473,11879653534),(474,140750039220397),(483,99517413531796),(487,83568789839925),(489,1098978926540390548),(490,109412279795844),(491,9003042556542897651814),(492,124805442584708),(494,9445881498006969516134),(495,262473817026188621641226010630),(497,134701919838310),(501,1153052362329686161),(502,1712311),(503,163424709428498568361369796612),(505,122514281096282929426523348456495055503366),(506,112163609419908),(507,7969822190145161576581),(510,179226167279687),(511,179227241021511),(512,179227241136199),(514,14362935495),(515,1148547662922252390),(516,140203102093414),(523,463918595274367001),(524,74357535088955371765809255),(525,25993897577256564964868112),(527,252565762539074205341745987588),(530,2109620689871344523598971118075908),(532,262470491963644302907209203716),(533,1837528577391214637),(535,17282012686474294180316370933691498500),(536,99516809453721),(539,56628540153878),(540,571993440519643181),(541,120407396073604),(542,129203489095812),(544,1099008066819752038),(550,2150158270166174178968100162125830),(551,633899053370824349284533289165),(552,77379406898120326785867945),(553,6644228134),(556,141572087627843360651513801045029018566660),(557,108312365498509),(561,1941631),(563,297266715820400646),(564,140749770760349),(565,2109625636493197938334576721207319),(566,6936804533563036999813),(567,64875145912358),(568,8449455562006669402260),(569,1153043564894355601),(571,1153024871250722976),(574,14499438109751106387972),(575,1425569),(576,9445804952206936744094),(579,8154447287659701805158),(584,9445579745285922750617),(586,5192925805827967506366335093629092),(588,837757501822165033),(589,414379548659326982),(605,110513200898150),(606,129207046316134),(626,140750039220381),(627,59380406493204),(628,69218936178212807294337126),(631,409875948561997844),(634,633895425966095133300089233584),(639,8191345281055680061597),(652,48382068629524),(653,3726638659793410400264),(657,1576312102422495262),(665,1144036915530088606),(667,572013783363805225),(668,434205),(669,837757501822681129),(681,140201222864998),(685,1108014714238320742),(689,572013781484757033),(701,1062977070777794724),(706,1148536115969720422),(712,9445881513400602271846),(713,69217939977471083355144220),(714,9003074085041038983270),(716,70125003020314914723389465),(718,8412471988114417819676),(723,495452590638030889),(732,609136625364445089288950341687),(733,140203101831270),(734,8412489973376875855908),(736,9003074083387744747622),(741,74355690229874573739974759),(746,499958389490360388),(752,1499280),(761,9445804950007443751057),(764,14362542169),(774,110621361574202984026677284),(780,103907338846236),(781,9076793500193768792262),(783,95119098511413),(785,60453080139246041629401236),(792,103366307266588),(795,486444289992532009),(796,554002134774620228),(798,1532048),(809,8375794705194437501081),(815,486445941139406916),(821,59377185038377),(832,1450142),(834,2089104),(836,1153024870982262944),(838,75566940622974765004636292),(843,11678261405),(845,2576128491667288936085706539925510),(875,14351864145614343290884),(876,8449455563656137965612),(877,14499438098204019703812),(883,15089733908562725355524),(887,140200350515360),(890,10662623415065137864722),(891,11678261401),(899,3219739),(900,91),(904,468429893160771625),(908,572004985391734809),(909,1153022671824724128),(912,9002857885867424587923),(915,1819481190579929104),(917,140750106321049),(922,8523710556),(933,774708206148550700),(935,125909316288644),(936,499956736397221924),(939,756693807639068712),(940,1144003375592931454),(943,1053967671761666148),(944,729668911339962396),(945,1031427681311695017),(947,16040058998),(959,128654404575399),(965,9445575240036826611865),(969,531478637602889783),(998,396364600662482969),(1001,1031427680908943508),(1025,531454995149824019),(1048,1026922973514604573),(1058,33551602663466231138893870),(1061,1067481769849749549),(1070,9445579743635648544913),(1072,30240126902313),(1074,7416383839136856023180),(1080,900819991233503286),(1090,122604070322294),(1113,884795),(1116,8560284664479895593158),(1118,73753182904656193365049544),(1119,3691421716),(1121,3959857188),(1122,14647012050793696116740),(1125,486445391383207977),(1127,3959857172),(1128,8523792494),(1131,15905800284),(1132,819750800968704165),(1134,55529028624429),(1136,18112881625598445728196437345271070724),(1137,29140413947945),(1139,1810540),(1140,1941725),(1142,5838708756),(1144,91817140215858),(1145,999453),(1146,3557179417),(1147,77379812776014148785176721),(1148,35667370430758769427669033),(1149,3557179421),(1155,1153052362061512873),(1157,851283146124476444),(1158,1049449226176331828),(1165,1098981675319369875),(1166,9002857885867424555155),(1170,5839028244),(1171,1031427681110368419),(1173,3062402729309374701572),(1176,3691421734),(1184,1031425481348817032),(1186,125906229469350),(1195,1062977070777671843),(1196,1810559),(1197,753715),(1199,69822948237334),(1202,1040492),(1204,59380540940324),(1205,77379812740001847326613649),(1207,1099007517265797316),(1209,125357748199465),(1211,1053962173935091798),(1213,56628540252201),(1216,1031427131153088665),(1217,3557064729),(1219,3800484172986323378212),(1220,57181383008297),(1221,486445941139087396),(1225,486445941139406884),(1228,29139474292761),(1231,396339309344661509),(1233,139650258681914),(1234,3246955742287815188500),(1235,328785314934104084),(1237,3837377679277026476052),(1238,7969961829224420925593),(1240,50583441170500),(1241,17047142519),(1245,1031427680909017257),(1246,745501),(1247,122608030015634),(1249,1031425481885761709),(1250,1153051260939010159),(1251,463926292795432998),(1252,47832447205401),(1253,50583440875540),(1256,3691421732),(1257,67626139844628),(1260,454911946379567124),(1262,7248511027),(1263,828761848245624980),(1265,55530236583981),(1266,55531511701549),(1267,1153049061915754607),(1270,32439150026777),(1271,14499438098204489588742),(1273,50583440891924),(1274,6174728212),(1275,3246874668697624141832),(1278,8523792478),(1283,3959857177),(1290,1040476),(1293,531473140380385302),(1295,131400163344502),(1296,62870636635070971071570060),(1299,1053962173263740972),(1300,73753035317191153793925252),(1302,468429892154064917),(1305,3691397142),(1306,6174728260),(1307,680108418610380838),(1308,55529028624425),(1309,9445579739237602033817),(1311,3691421725),(1312,414379549128859653),(1314,121510666272797),(1322,3800421132487614603289),(1323,4949482416688578001972811191959716),(1325,7896044184759318274073),(1326,77379960363470937186582646),(1327,1053962173263806516),(1333,463903200232415267),(1334,114912388489348),(1335,463926291654434857),(1336,35667149065323534627414051),(1337,56631627423780),(1338,55529297059881),(1339,1053962173263822902),(1340,3837377679277832085512),(1341,334878394236491395816100643687565768204296),(1342,876589),(1344,725127920196157448),(1345,1031423831544315944),(1346,1053962173263708200),(1348,47832715681817),(1351,67078128689202),(1354,38387748600715076633305108),(1356,8449545644995675234437),(1359,3837233542096906035205),(1363,13423386765),(1365,819722210310119483),(1369,1026930677746540588),(1370,1098981675453816996),(1371,486445941138989091),(1372,100067638698036),(1375,3246811620502199762961),(1377,3837125451857222836232),(1380,9445777926760882086064),(1381,468400752277348360),(1382,468429891147571236),(1383,3837377657284981891077),(1384,55530236583961),(1385,4501537032622733484067),(1388,6778429485),(1389,3246955737339543060497),(1392,819740897645395993),(1395,468429893160738821),(1396,6174736451),(1398,56628808704041),(1402,103915995889692),(1404,31435318265738591692202009),(1405,59379802636308),(1406,6715371477258046119973),(1410,6107627588),(1411,3837377679275214405637),(1415,468429892825489444),(1419,8191327264457341788313),(1420,328785314866995220),(1421,531457195313979417),(1424,837769594772832323),(1425,450567),(1426,531457195314110505),(1429,8188166173),(1430,9002839869818506780819),(1431,761192459732680849),(1432,30240126844950),(1433,572013783833567273),(1434,118479084213250600917860374),(1437,8449455563656138006661),(1439,67076988043309),(1441,628942757896950650731305779326),(1442,8188158051),(1443,8188108877),(1444,7181475932),(1445,328789163828871193),(1446,9445764404414980137129),(1447,3800358068347996520473),(1449,3691421721),(1450,866593694316731570344528429078),(1453,468429893161033796),(1454,851283137400242204),(1460,6778716237),(1461,122601385418777),(1464,531478638207057970),(1470,102266795630643),(1471,9076798001593163866135),(1476,3984965149814424313933),(1477,463924643527991334),(1478,8449437544858776797320),(1479,8449437547608025669768),(1480,6778363945),(1487,102266795630628),(1494,463918595274367014),(1497,31435797948637400891858949),(1498,60755311558114304230326417),(1499,130307497607301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc1128119144d 0x143406a87c30166 0x1ffc28e84890a02 0xa2c35b84a90956) (w 0xbae10587fd0ce6 0x12ac40585010311 0xf6c175881302fe 0x173434885cf0506)) (q (w 0x5fc007809882ff 0x5fe21887c28133 0x26ac25581f70a1a 0x15944028ab30b5e) (w 0x1914245880a8313 0x6042c8855100d2 0x1ff418380bb0ce6 0x123c10a42838416))) (q (q (w 0x27642d789ab0ff6 0xa0c4028ab30312 0x1e942f188010ee2 0x1ff20c4c5650132) (w 0x1bba10ac20b117e 0xa0e0ea83690706 0xc2418583390951 0x28cc3fe42eb8c86)) (q (w 0xdac0e342f98416 0x4a417741c7821e 0x2c1c120823d0852 0x2b40e387df0b62) (w 0xbe408e834d075a 0x8543fd88f30f86 0x1e9433981890ffe 0xe2417583350132)))) (q (q (q (w 0x204c007827105ca 0x1dc4400820b0ffa 0x4a435489d28253 0x17430c83c88253) (w 0x123c28680d503aa 0x16bc4ec89ab0956 0xbdc3b888051566 0xe242b287a506da)) (q (w 0x264007880104e2 0x174478808680bb 0x1dc417282eb0f4a 0x3c40082710712) (w 0x26410587fd0ce6 0x704442801280bb 0x10ba043c6730302 0x201455989d9091e))) (q (q (w 0x2c1c06a81d5010e 0x159402e87df0b62 0x1a3c00782710712 0x1ff440087710252) (w 0x17604c87a50416 0x1ae2043c30b0339 0x1a4410587fd0ce6 0x23e2094c05d0b9e)) (q (w 0x1a120c4c6730b56 0x2ec051803b018e 0x31c0948812818f 0x4a62f2880f0bc6) (w 0x17442e787df0312 0x67610587fd00ba 0x1d2a094c12900b9 0x17144ab827f0716))))) (q (q (q (q (w 0x1ff40ce812905be 0x2643d285e30416 0x17602e85e5101e 0x2cc001839f0319) (w 0x2bec28687c30a02 0x96a04cc05d0fbe 0xd0a094c0d901aa 0xb6c137418d8306)) (q (w 0x71e02e8964833b 0xc4c0e18b5d0319 0x6363fd86670f86 0x1f0c3fd810f035a) (w 0x2014273880f117e 0x71c40980bb0336 0x14343e1809901b2 0x1ff402e8afb0a02))) (q (q (w 0x199c16040998416 0x14341b3807515ea 0x171445f8afb0ff6 0x82c3fe84e7101e) (w 0x176402809900ba 0x17203ac0bb00d2 0x1a140d0806d0382 0x26417b80bb06da)) (q (w 0x14045b5826880bb 0x1ff402e87a513ea 0x1d440580bb0416 0x1741d3847e80bb) (w 0x1740e3881280bb 0x18c17b8b8e80bb 0xc5c3a580f70f4a 0x1f4c1a0815b0c32)))) (q (q (q (w 0x174072822b0cce 0x1e2a031c3670646 0x3dc3d2821901aa 0x1b617b836700ba) (w 0x15442de84a10c89 0x1a5c183869507c6 0x35427283c90ffe 0x277c0fb82290e42)) (q (w 0xbdc03687c315ea 0x39410587fd0ce6 0x203c1b3826700ba 0xc24126406380c6) (w 0x1aa4043842e80db 0x14242a8856b15ce 0x3ac162864480eb 0x1e94183869501f6))) (q (q (w 0x1b640c683690ffe 0x2bd40598075101e 0x142428685030f86 0x1dc428084a3093e) (w 0xc8c02e80e51002 0x19cc03187df0b56 0xd3204cc20b0ffa 0x1f7c12284a50c86)) (q (w 0x82c3fe867300c6 0x156447040d98132 0x1a5432286b10aae 0x1dc41c187ff060e) (w 0x82c3fe86731002 0x158c08f881282b7 0xc4c2be87ff0832 0xd0c33086570cc6)))))) (q (q (q (q (q (w 0x51c405826d03ee 0x914072811d024e 0x199c2d5820b0ffa 0xc1c19487fe823b) (w 0xda43d2811d06a2 0xf6c250815b0db2 0x91402e80e501b2 0x1ff433980630fbe)) (q (w 0x36640780990416 0x1c5c39a82170c19 0x129436b87530892 0x190c184847d0312) (w 0xc8c40087710c82 0x1ff403187df0b56 0x36421380990416 0x1ff403187df068a))) (q (q (w 0xc2c06640d98416 0x7400f826c819b 0x15a44ee8344803b 0x33400e80d90132) (w 0x18c3ef82450b56 0x82c3fe867300ba 0x4765ad842e8133 0x1c941a9847d16e1)) (q (w 0x2bc3a885e505c2 0xf9c04c898712d2 0x15442d3811d0942 0x16ac066801d01b2) (w 0x19cc4008771048a 0x1ff403187df00ba 0x101c14d401d8416 0x1f7c2d8826b05b6)))) (q (q (q (w 0x178c02e84a300c6 0x742b28ab302de 0x204c2c2880a8133 0x19141a486b91436) (w 0x1ccc349829107fe 0x231437384290eaa 0x7433988010ee2 0x82c3fe8241047a)) (q (w 0x204a066c0630fbe 0x1a3c1b481c90dde 0x21c3d287c315ea 0x26406680eb01de) (w 0x19cc51685e50ace 0x1f7c2d8820b0ffa 0xf9c02e802100c6 0x264c2b28ab307c2))) (q (q (w 0x1f7c2d8805d0946 0x3ac212402180c6 0x2bd409487a501f6 0x1404284850d0f86) (w 0x28b40108b05094a 0x1f7c2d8805d0ee2 0x123c08e402180c6 0x10c43d240878c7e)) (q (w 0x143421787c301d6 0x1dc404384a50a12 0x18c3ef85b11002 0x174010801f03ee) (w 0x3bc0bf87a48133 0x1a4c17240cd81d6 0x231435880d98d22 0x128c1f38569019a))))) (q (q (q (q (w 0x7dc00f81fd0132 0x17440087710042 0xf5a00fc0630fbe 0x199c0304021813a) (w 0x7c00e88d7101e 0x18602e84a307b6 0x1a54409839f0ffd 0x2cc0c840998d1e)) (q (w 0x3844058a350a02 0x18404e866503ce 0xa5418b80e50132 0x1e9407b87c3003a) (w 0x7c40786671236 0x118406340e180ba 0x289c0598117032e 0x1f0c070869d0d3e))) (q (q (w 0x199c48d87a501ee 0x60c02e80e5003a 0xf72063c01f101e 0xee401d80270302) (w 0x82c03180c70176 0x203c0c1801d0cce 0x6340014027803e 0x31e3e185010166)) (q (w 0x16c11e841f0821 0x13a440285b504aa 0x3dc0638a351016 0xa0448d87a501f6) (w 0x60c06580271026 0x20043b881f70442 0x1ff403187df0646 0x26403086670416)))) (q (q (q (w 0x39400e801f101e 0x173c214402780ba 0x8f439a880503d6 0x31c2d0817b028e) (w 0x16e44af828b06f2 0x1e943ff80fb01ee 0xda432b8313160a 0x1dc414086d90686)) (q (w 0x18c3ef83231002 0x274333820b0ffa 0x7c407809900c2 0x9c06680e5003a) (w 0xfe420440c780ba 0x20142da805b0822 0x18c3ef802107e2 0x204c00e809900c2))) (q (q (w 0x1b641b487a5018e 0xd0c18a83170e96 0x203c333805d01ca 0x982030c027003e) (w 0xd042dd831505aa 0x186407b87a506d2 0x9c063881300c2 0x7400f880f0cce)) (q (w 0x394105832300c6 0x1dc424d401d80ba 0x7e00e87fb1002 0xb92013c1db1261) (w 0x127c2818645168a 0x19cc17f80d9003e 0x1dc4462820b0ffa 0x1fec0788801020a))))))) (q (q (q (q (q (q (w 0x126a00fc05d003a 0x20043b8801f0a12 0xc9200fc01d0ff6 0x1ff417f801f004e) (w 0x7600e87fb0416 0x3cc0c7401f89a2 0x2c6c59283510762 0x9e0a6814b060e)) (q (w 0x2d2435585eb0669 0x18606a819a80bb 0x33a031c1810c55 0x4e439740998c7e) (w 0x31e3398a6f07fa 0x3360e081d502c5 0x1ffc0b785630fbd 0x7bc3c584f508a2))) (q (q (w 0x5940f980130d02 0x82c3fe80d50302 0x202c261801f100a 0x1e940ea8369098e) (w 0x1a2067c01d09aa 0x202c06788130176 0x7c00e8805098e 0x201402f806080d3)) (q (w 0x7426a87a5003e 0x1a43fd8a3f0f86 0x89200ec20b0ffa 0x604536401f8a3a) (w 0x1a606984b480c3 0x33e462812d059d 0x15c20980b50299 0x2d64f6883080af)))) (q (q (q (w 0x34e0c0816f0661 0x72070c2e3046d 0xbc400e40f1870a 0x4762378816820b) (w 0x29e2043c0870949 0x4e602d85b309a6 0x134c1f08273010d 0x1f400e40878b66)) (q (w 0x19b429086ba80fb 0x56e37b8012828f 0x93a022c0450fc1 0x89c00e417b943e) (w 0x3400a83d482ff 0x60415d4183802e 0x49c264814a831b 0x49c4f78b34831f))) (q (q (w 0x1f641c881288337 0x56a094c5010a1a 0x23dc00e415b8302 0x70e2fe801c835b) (w 0x720e3c2310039 0x17ec22741db85e6 0x7ae26889f283cf 0xb2a0b0c1610975)) (q (w 0x1ec20fec18102de 0x19041a2420b89a2 0x26c39341898312 0x6042e1862e8137) (w 0x69e0d3801c842b 0x8660ea821786d2 0x72113c4d50f4d 0x3dc09f42298c3e))))) (q (q (q (q (w 0x1f341fc85988463 0x63c02786da846f 0xc2c1ff819b0e5e 0x49c4e48a1b0612) (w 0x3ae07589f6831f 0x95413782a90d59 0x11ac21b419b80b6 0x163409383fc847b)) (q (w 0x1b6c39784530696 0x914401820703f2 0x13c092843683f3 0x7e413680af0ea2) (w 0x9142d58189047a 0xf8403a404f8ce6 0x1d441704075810e 0x8fc2c580af04d6))) (q (q (w 0x16ac1a984290e4a 0x15456140af8cde 0x4961c7801c80ab 0x720fcc3930039) (w 0xbb400e42078446 0x8f6157801c8447 0x72117c22f0039 0x17fc00e421f843e)) (q (w 0x9362fb801c8483 0x72127c2a5072d 0xadc00e425b857a 0x20e041801c84c3) (w 0x72135c2b90039 0xa9404541e983d2 0xa06159801c8117 0x72046c2a50119)))) (q (q (q (w 0x1fc00e42918526 0xa4e4a0801c80ff 0x72097c12f0039 0x270c00e429b85c6) (w 0xabe38d801c8553 0x5da159c2a50efd 0x11c400e4177854a 0xae61e3801c856f)) (q (w 0x72128c2510039 0xa940ca42bb969a 0x8d61528234832b 0x72047c08f0039) (w 0x25c00e4007800e 0x6600c801c812f 0x7205cc0b90039 0xed400e40298052))) (q (q (w 0xaf6240801c854b 0x72042c0850039 0xfa45d9401d81c2 0x123c07784a681c3) (w 0xb0624189e681df 0x124208dc5ad0235 0x26620e2c383038a 0x75c23b42cb840a)) (q (w 0xbbc21542df8c7a 0x2df4485863085c3 0xd843fc42e385fe 0x84c420820d054a) (w 0x229c45f832d016a 0x1f741c381a8816b 0x233c05a884110aa 0x2e3205ac0d5117e)))))) (q (q (q (q (q (w 0x53c3fc804d06c2 0xcb442081f7134a 0x2b22109c4d5117e 0x2d4c42042eb8232) (w 0x36c44084bb05db 0x6040f6862d0bea 0x171417b80d51102 0x36e17b80fd0426)) (q (w 0x2d606d80fd0169 0x36e102808510a9 0x14644c18a070fba 0x135407e80b50ff2) (w 0xcb446780da816b 0x229c1f3807a81b7 0x34c21185ab0b86 0x18d41ed81cb0302))) (q (q (w 0x12ac44e8881009a 0x23b44d3814f094e 0x21cc3ce80f70a1a 0x20ac08087f909aa) (w 0x2bb442a407b816a 0x21cc3ce804f010a 0x76425e82a081a7 0x63c17e889d022e)) (q (w 0x1354439879d1102 0x84e06a80b301a6 0xec06c88d70b29 0x110c1ed84a30cce) (w 0x146c0398411114e 0x231436d872f0802 0x16d426a88730f3a 0x1b408087f900b6)))) (q (q (q (w 0x26940a680eb024e 0x2104069821300b6 0x1ec3ee84691366 0x1fe426a80d5133e) (w 0x1b605a882b0202 0x1ee09180e70291 0x16c406382450361 0xd6c0f08a7a816b)) (q (w 0xfbc16788410486 0x1fe456588c504de 0x3663ce88730202 0x21042fa80d30881) (w 0x45c0ec84690542 0x7dc06c81b90fba 0x290402d85b51696 0x1fe40de866701aa))) (q (q (w 0x140402f882b0202 0x1a040cc82db09aa 0x84c420414980da 0x1fe406a84691366) (w 0x72c0b2414d8202 0x5343ee8091113a 0x1a040a488810302 0x52602f882b01aa)) (q (w 0x8543ee85e30461 0x20ac06a8881029a 0x5260a484d500be 0x52c16e84590835) (w 0xb0c04d419980b6 0x18d431f8199011e 0x24407b80d9094e 0x21cc3ce81b70372))))) (q (q (q (q (w 0x29040de866700da 0x1fe42da805b09aa 0xec45e40d98202 0x21042fa855d01a6) (w 0x45c0ec84690542 0x52420580d90fba 0x20ac08086670ff2 0x52628080d500be)) (q (w 0x165445e8333051d 0x27401d86670882 0x6540b987588333 0x5ce11982210666) (w 0x28a401080370065 0x17ec2fa82a102e6 0x23c01d809d0332 0x1fe4129884101a6))) (q (q (w 0x404333839108d2 0x3540a4806d036a 0x233c4d188408043 0x8441580fd117e) (w 0x12ea010c7dd0816 0x1fe2019c2f70192 0x2d4c420803301b6 0x6042e1882b01fa)) (q (w 0x1f740108881029a 0x24417e402181aa 0x3540a4806d036a 0x146441540338042) (w 0x3dc286803301b2 0x1f72010c4d50042 0x21544f181f913da 0x6a40b083991102)))) (q (q (q (w 0x4044158021114e 0xce080882b05da 0x135413980eb085d 0xf84043805b0a12) (w 0x11a44d988410426 0x229c2d888730f3a 0x8401987f901aa 0x24404382fc8193)) (q (w 0x6d4439879d0a1a 0xcc3fc80d5114e 0x3243ee806d0042 0xd6c06b81a68193) (w 0x31c01640d38b62 0x34c0488841113a 0x21c440814d0fba 0x32428084d504e6))) (q (q (w 0x16c40da88730f3a 0xcc3fc80d5114e 0x1f72036c06d0042 0x17b407a8855010a) (w 0x8344c5832d1186 0x1fe42d8806d1056 0x8601088a70066 0xce1cc897b0f8d)) (q (w 0x1c3e587690609 0x1b6180819f03aa 0x1b43e480330f81 0x1e841d08ae08067) (w 0x11fc019822903aa 0x1da418280330452 0x127435840338f96 0x15442f6856b0c8a)))))))) (q (q (q (q (q (q (q (w 0x1f02036c66f0b46 0x1b43ec8077068a 0xe943e383070d2a 0x1f1414187c906d2) (w 0x1dc3ec40858066 0x1f2434a830700da 0x13c3e08367073e 0x2143d083a50f8e)) (q (w 0xcc3e287cb0ed2 0xd141b387c080db 0x75c3e38307034e 0xe7c34283a50f92) (w 0x1f7401987c500da 0x246c59d876080db 0x18f203bc667124e 0x4dc3e783c5176a))) (q (q (w 0x1f243ea8a730052 0x172c3e3856301a2 0x87c3b0891b0c8e 0xae419d87c103ee) (w 0x6403b87d900da 0x69a014c0330f8a 0x87c13082910dee 0x41401481090ec2)) (q (w 0x1dc3ec85ed0032 0x662f180330f8a 0x4143e280b9034d 0x45406580ae8053) (w 0x81c11780e10f82 0x394007802903ee 0xcc3e287cb0ed2 0x1e8426a85a30aa2)))) (q (q (q (w 0x180c06a80628053 0x29cc3e7868f0d72 0x414014833b03ee 0x19bc2f685e50bd6) (w 0x178c03680330f8a 0xbc3b040298032 0x1b642c9831704b6 0xbe49381050552)) (q (w 0xdc19e86610afd 0xb2201ac667006a 0xb7414386090486 0x1540078a95072a) (w 0x13c3e383990f92 0xcf43e081f70b56 0xd408a83171376 0x19bc3e5876901ca))) (q (q (w 0x199c3d084d500da 0x1d8201ac0330f8a 0xcec19f8233062e 0xbc2f885e9006a) (w 0xa43ec8667124e 0x178c01987c50032 0x147415887d48033 0x134412c8225039e)) (q (w 0xfd406a81d500c2 0x255c15585c30f9e 0x4543b0855f055a 0x1f6433385e300da) (w 0x1f1419b81250bda 0xa014c0190066 0x1f3c280805b1502 0x17142e186af0f82))))) (q (q (q (q (w 0xdc3d0857b09aa 0xd72017c0e50222 0x2a5402a847f057e 0x113435785010006) (w 0x1c24347866f0b56 0x35424a403589aa 0x1f0417b85c5128a 0x32c59687a1006a)) (q (w 0x39419b802f0052 0x1a3c35a87cb0ed2 0xa641c185e300da 0x1f6433385e90be2) (w 0x1f1400c81250bda 0x2b4c21440298066 0x3ec281849f058a 0x1da43d080350d5e))) (q (q (w 0x1b4347866f0f96 0x13f41f68224805f 0x5e406a81d509ee 0x4d432a809301c6) (w 0x158c3e3802f0b96 0xc5c1a0822b0f82 0xa641c1806d0196 0x1f6433385e90be2)) (q (w 0x1f1400c81250bda 0x1d82017c0290066 0x1f1c1e982210466 0x199c014802f0872) (w 0x49414c85ed0fb2 0xcc3e287cb0032 0x2594036401980da 0x3540c640198032)))) (q (q (q (w 0x97c03a80b48053 0x13544b286af0e12 0x16ac0c480d1009e 0xda43e087c70f42) (w 0x1a3c00c836706b6 0x1da401987c500da 0x1f5200cc66f0f96 0xa5413a87dd01a2)) (q (w 0x2b34251895a805f 0x1f642ce8325065a 0xe643e3403384ce 0x230c3e482ff006b) (w 0x7540974037864a 0x116c12d4055820a 0x1f2406a80f1035a 0x1e8407e88cf020a))) (q (q (w 0x81403e81c300aa 0xcc01d803703ee 0x63c01a40338032 0x6040f981cb0faa) (w 0x233c3e480d503fa 0x1da426a80fd00be 0x1f3c06180190f96 0x1541028036806b)) (q (w 0xcc2da80350f42 0x1f742a987ce8067 0x1aac32f868f07c2 0xe7c3e440358032) (w 0xde34786950fba 0x354051832f0c55 0x2c944224063820a 0xf843e387c9160a)))))) (q (q (q (q (q (w 0x1f3c2f0863d09a2 0x189c315816f0342 0x3543e586b90c06 0x19b401b85eb1692) (w 0xd42f180630fba 0x642d880d7020a 0x68400f89fc806b 0x19cc1cf863d0fba)) (q (w 0x1a241b487c70006 0x3545c88125034e 0x1f7434780a8803f 0x1e8434287cf09aa) (w 0x6d40ea81d703fa 0x1da401a8501003e 0xcc3e280190f96 0x19cc237401f8b62))) (q (q (w 0xe9411c87c90f8e 0x295a01ac5bb073e 0xb5446c83130656 0x2943e482990faa) (w 0xbc2dc80d10182 0x199c00c809d068e 0x1a3c33686b90c06 0x178c06a8626805f)) (q (w 0x17843e482fb1166 0x180c01787c70732 0x1f74347866d0d72 0x1f6400c803b006a) (w 0xcc3e28267003e 0x3542318626803f 0xbc3368766805f 0x64019c265005f)))) (q (q (q (w 0xd600f87c105ee 0x28c368832f0c59 0x99417b80350fba 0x6600c801f0f82) (w 0x1f8200fc0d505bd 0x205a01ac36d06d2 0xde10187e506ce 0x62031c0210f7d)) (q (w 0x864031406d8166 0x1fe445385b11312 0x24745a140758202 0x94a03bc0750cce) (w 0x64031839106d2 0x21540f280750cce 0x18c1b480770706 0x18c29c882a80c7))) (q (q (w 0x1e74182800680eb 0x724031882b10e6 0x1d400c80210f7e 0x18e0fc80188043) (w 0xb8203ac2cd02b9 0x1ac4143816b02ce 0x1de34a837306ea 0x28da042c18b0449)) (q (w 0x21e21484c1048e 0xe0c00c81e50fc9 0x2a243f240938722 0x5b42eb837a8153) (w 0x148c3a1870706a6 0x30c55c40af860e 0x2d63ca83048167 0x2e63f3876d08cd))))) (q (q (q (q (w 0x3063b287ad0609 0x28ea063c0f709dd 0x2bf419240c983aa 0x1fd2065c81516fa) (w 0x20f2068c5a30b56 0x34e42888990e32 0x3660d082fb0c55 0x36e41c80910f51)) (q (w 0x7a070c55914e1 0x79442340e38706 0x3ae1d78021073e 0x64234818f0035) (w 0x6e26380d50122 0x25aa078c9590005 0x10840f9806f090e 0x35419581cb02a6))) (q (q (w 0x62037c18103fa 0x6ac34440fd875e 0x684317410181aa 0xb2084c5e10772) (w 0xb0435c402d81aa 0x712088c63d077e 0x65c00c411586d2 0x3f61c880fc825f)) (q (w 0x180c39a85e301b1 0x221411286b90a02 0x19b406a81a103ae 0x17c435540d98d1e) (w 0x35406441358a12 0x47c010413785ee 0xf4020826c823f 0x1a541808a8e807b)))) (q (q (q (w 0x2ec01041498186 0x28e05180208177 0x1de20a6c15504d5 0x10601f80411662) (w 0x1618080c30009 0x30e07f80ed0851 0x37a076c1310041 0x1d8a06ec14301ba)) (q (w 0x88c15d40df8706 0x4c62698a4081ff 0xa72011c03b0045 0xbdc0f641538cfe) (w 0x5862e2827e82bb 0x46a0adc1c102b5 0xc4004411b8cf6 0x436018810c8013))) (q (q (w 0x295a084c3bd0211 0x1a0c01041678cce 0x5b634e802082d7 0x820b9c69f0041) (w 0x1b0c0104179852a 0x63636580208317 0x820c7c6c70041 0x185c01041958c22)) (q (w 0x6663628020832f 0x820cfc6c90041 0xe7c01041ab874a 0x6c61d38020835b) (w 0x820dec3a90041 0x1b34010415182a2 0x71635a85328043 0x1a9a024c6b50091))))))) (q (q (q (q (q (q (w 0x5c400c41c98d6a 0x5d60ba801882e3 0x62040c0810031 0x42c00c410f821e) (w 0x41e08380188217 0x620f6c3910031 0x73400c41f9870e 0x61e0c38018839b)) (q (w 0x62089c1130031 0x76400c407f80fe 0x45e08b801883b3 0x620dfc1bf0031) (w 0x64c00c41918322 0x2260be80888033 0x93a046c17d0119 0x93415e417d82fa))) (q (q (w 0x7340ec82248327 0x3140df80aa83fb 0x54405540c583f6 0xfec2668410837f) (w 0x84e0b782e6840f 0x1fc00c421f8146 0x91e0b785f28463 0x93e16385d51089)) (q (w 0x205441e8ad10f51 0x24c408e42539066 0x1a0208ec0b30196 0x60c052425f837a) (w 0x5e432c817302da 0x21ac21c885084df 0x43c311833a84e7 0x4020d9c1b302b6)))) (q (q (q (w 0x124316427f83da 0x17841d083b90342 0xba40d986808093 0x6ce0ea81ed0792) (w 0x6840558a150361 0x5cc0b6875e8507 0x5640e78142850f 0x354483414382c6)) (q (w 0x2aa0acc5c90302 0xf220b1c1bd0362 0x742147c06d03da 0x58c0be81a10502) (w 0x40209bc137035a 0x1354105417d824a 0x541ec80e883a3 0x360068183002e))) (q (q (w 0x36c12289cb0699 0x5ac01040158cde 0x68c3144017823e 0x632010c8e90c4e) (w 0x4c31584f1038a 0x5c202418391d2 0x38413640a5814a 0x4cc46283fb047e)) (q (w 0x73c0a88b1681c3 0x12b402580448267 0x75406a8012808b 0x60435d851d0347) (w 0x19bc26184cb103a 0x17ac5c4805c838b 0x148428f869b05de 0x1b403d842880bb))))) (q (q (q (q (w 0x83c22387a7036a 0x15ac39a8029044a 0x178c4748ab712d2 0x60406a81050c56) (w 0x15442d587751032 0x1814301882702be 0x191203dc66f11a2 0xf941ef809900d2)) (q (w 0xfec4e380b1047e 0x147c02e807b103a 0x1aec30286090a3a 0x19bc3ba881911a2) (w 0x1a641385510b56 0x1a403dc1c5044d 0x207423a805880d3 0x112c01482250d36))) (q (q (w 0x35450a89650a02 0x16ac3ba881903aa 0x1aec30286090a3a 0x166263866f11a2) (w 0x35411288e90c49 0x24340c0809100da 0x38204cc7a70aca 0x15c37e8a9f0246)) (q (w 0x1a6c1a982e5016e 0x1cc02d82070886 0x147c04c881d07f6 0x180c30286090a3a) (w 0x51c29b88d10d76 0x16ac33787751032 0x1643d384c700d2 0x1714231825680af)))) (q (q (q (w 0x1a64ac81fa80b3 0x154402e83e10161 0x18143048059104e 0xfec46886bb0c06) (w 0x2064022881d0b52 0x1f8403d866f0eea 0x1434036404580ae 0x1bdc23980aa80af)) (q (w 0x8944df801880b3 0x217202ec06d0216 0x38c139407b83ae 0x86a04cc101107a) (w 0x2640b181bd03ae 0x6c41d7806c8133 0x26604c82af08fe 0x25e04b81cd0bc1))) (q (q (w 0x20f40d580fd0131 0x5742f18b2a8157 0x21a058c8510d2a 0x17a4244816b023e) (w 0x1ac413884a71132 0x24409880bd018e 0x1e54139850d01ee 0xc1c339869510d6)) (q (w 0x21f402384d510a2 0xe0c09280b1010f 0x2c6055809903da 0x28c31681a102c5) (w 0x2c41328273016f 0x2641c1812505ee 0x9a058c7f50156 0x22cc42840278476)))))) (q (q (q (q (q (w 0x21f402d8026817b 0x133c339886b0f2a 0x87a013c899024e 0xd1c0698351048a) (w 0x22640938851060e 0x9e4288673004e 0x5940c486811389 0x31e0c081cb005a)) (q (w 0xeec1dc81190109 0x28c08f8017050e 0x9c063808704e6 0x2ac05880bd0bc6) (w 0x264092838303da 0x624051402781aa 0x7bc3af40858c06 0x23a4126824103ea))) (q (q (w 0x20f40c081cb018e 0x3541b387f506b6 0x894474862a810f 0x2ae04281a10133) (w 0xc1c4e48899023e 0x20f40d6816310a2 0xf0c1b387f506b6 0x2c601383c1077e)) (q (w 0x21f423a82890ab5 0x9d411c862b0ebe 0x23a40ec8117010e 0x9cc2b18379075e) (w 0x36431e88510006 0xf0c1b387f5028a 0x234430183c1077e 0x9c1ad883d0ce6)))) (q (q (q (w 0xfaa043c4d50162 0x34c134863d11d2 0xefc1e18145010e 0x147446886030782) (w 0x19cc058868f0d76 0x21e013835b107a 0x1e54016801b1131 0x16d44b9867310d6)) (q (w 0x3441ad883d0fea 0x6e0138367010e 0x6c3dd81290d5d 0x4544288695004f) (w 0x6e00d87bb0176 0xf22016c18d0449 0x1a3c013408784be 0x60c0f9401b8036))) (q (q (w 0x70403a80cc804f 0x2fc015407583aa 0x2c634081dc8057 0x209a02ec05d025d) (w 0x2f6036801b000e 0xa6a05fc86503c5 0x3361e480c7837a 0x209c05e886b0169)) (q (w 0x2ec05b40b58036 0x61205bc2f704ca 0x14e405a40bd89a2 0x56a00dc01b104e) (w 0x256401440b582a2 0x2ec123816281a3 0x29e05380b481a7 0x2d60b68195002d))))) (q (q (q (q (w 0x17b41f08639167d 0x30e4de80c281c3 0x3f608783690675 0x1892070c50d01c1) (w 0x74c2394101832a 0x25e1b18096822b 0x50a091c1050279 0x1d411a86230056)) (q (w 0x43c1b4833b051e 0x312015c1ed00da 0x8c40838157137e 0x3203ac07f025e) (w 0x2140d082d10326 0x1d40ec8117003a 0xa6c03f83c906de 0x6b40de81630362))) (q (q (w 0x18c03683470176 0x1d41e4400d82f2 0x6f40b181b10536 0x18c03680bb035a) (w 0x1e8c03ac05f003b 0x3600680c58fc2 0xdbc00e80bf0041 0x58c14d807f0792)) (q (w 0x18c03680bb037a 0x3141a381890c06 0x3b414f400d801a 0x6840ed81930132) (w 0xa3c1b48085003b 0x1b40de81630536 0x31c14740bf8176 0x2ec00680bf052e)))) (q (q (q (w 0x2640768a5e801b 0x2140d081db0326 0x45408f8026817f 0x28e405f40c58342) (w 0x6f40b1829b03ae 0x1faa083c01b0176 0x40c02f81eb0052 0x41c3f087a30a1a)) (q (w 0x3140b1400d801a 0x3160ea80bb037a 0x2ec0ea83690199 0x740b140cd824a) (w 0x7608280bb037a 0x21400e81b108fd 0x3600680cd0f46 0x3140e086371039))) (q (q (w 0xd1c05d802b0d02 0x6c56c81bd0bda 0x4b427583f2803b 0xd3c1ba8153161e) (w 0x9c2618993164a 0x26428e811f0f6e 0x1a5404281a10d02 0x1eb43b287ab060e)) (q (w 0x6f40b180ad003a 0x17b433980bb035a 0x1b400d82090b62 0x143406b401d801a) (w 0x1a0406240d78b62 0x35c00d40c5837a 0x1f8200ec01d001a 0x24c04340d791ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c0ea80d706d2 0x3405d801b003a 0x760d58630801b 0x6ac4168a751029) (w 0x21e00d80cd035a 0x21c06bc1ab0f51 0x6ac3f14087801a 0x21e00680870207)) (q (w 0x41e0d5898b1029 0x3140e080e11065 0x2ec0d581070056 0x8242d885ed001a) (w 0x34081801b010e 0x296a006c00d01ae 0x2e7a015c51d023e 0x172043c1ad041a))) (q (q (w 0x2140d082bd11d2 0x18c03f8631017e 0x1760eb829b0176 0x26c5678aab0755) (w 0xc1c34a8b1b164a 0x19cc2d88b230056 0xa6c0d680bb0156 0x58c0eb80ad037a)) (q (w 0x76c0c98a768057 0x26e0d080ed031a 0x78c07b81cb0029 0x28c28088e90c5e) (w 0x135404c8013044a 0x17401581a10136 0x58c14d81d7010e 0x51405d81ad037a)))) (q (q (q (w 0x5600681ab0036 0x6840ed81931509 0x54405d8163031a 0x72c3f8402b81da) (w 0x28c31781e31392 0x894009809911d2 0x1f8c0eb81a1060e 0x6b40d581630fca)) (q (w 0x414015805d8176 0x20ca00ac00d002a 0x3a411c825508a6 0x1c442a780d3080a) (w 0x8242d885ed1196 0x6ac08f818d033e 0x262015c1bd0d02 0x232c0d080a30d02))) (q (q (w 0x6f40b181d70056 0x5400685ed0176 0x6b405440158036 0x172015c11f0fe2) (w 0x40c01581bd0d02 0x562006c00d002a 0x138c0134015832e 0x2ec0d0815900bb)) (q (w 0x58c0eb81bd0766 0x341b6811f031a 0x2cbc2ee80dc810f 0x288404081871096) (w 0x18c1d9866909c6 0x6840ac862b004e 0x67c08f81d70356 0xecc1478199031a))))) (q (q (q (q (w 0x34043807b037a 0xa7a040c1630176 0x18ac0ed8193026e 0xecc0b180bb0342) (w 0x2ec03d8125037a 0x68401340a982c6 0x2ae0eb83b309c6 0x64c4bb837d14bd)) (q (w 0x2a40d0809b03b6 0x47c0de81ab024a 0x21c03d818d01da 0x2040b180bb001a) (w 0x24230808c810f 0x9c27183b31442 0x21c0d081590c56 0x2ec08f818d0102))) (q (q (w 0x75c00681bd0766 0x27c02e400982c6 0x32403f81d70342 0x7a2013c0630766) (w 0x68405a822511d2 0x2ec031807f004e 0x6f41d981b1035a 0x240b181d7001a)) (q (w 0x45c4f28052804f 0x8940fe81950a02 0x6c01381a10132 0x6f41d981ad0176) (w 0x240b181d7001a 0xdcc1838252804f 0x9dc34a8261050a 0xd9c1b683b7006e)))) (q (q (q (w 0x23a40ae801b04ce 0x13cc0f880f8806f 0x20c11e832104f2 0x75c0338a210cd2) (w 0x17603d83b30156 0xd3a033c203102d 0x19c183879316fe 0x69c02e81cf04a6)) (q (w 0x5743178047006e 0x62c0c7819511d2 0x19bc2a88013044a 0x2ec05b81a10132) (w 0x6c40d581ad0036 0x75c00681bd0766 0x36013800902c6 0x17b40d088e70449))) (q (q (w 0x58c0eb8009001a 0x58a004c01b0176 0x10f2006c1bd0162 0x58a009c10b0226) (w 0x72013c3c9039a 0x18c04b401d83da 0x17615a8162806f 0x9e03180c7004d)) (q (w 0x6b43d540678176 0xda405d800c80f7 0x17b44b28008801b 0xbdc147407f8036) (w 0x8da040c0d506ce 0x2854004408389aa 0x25e09580ce810f 0x2a607380f30851)))))) (q (q (q (q (q (w 0x3c214835300f1 0x1434043400f93ea 0x21e30182bc80f3 0x5a41458121015d) (w 0x2ae38c8b1b12be 0x10341bc8587049d 0x16bc1f087e5160a 0x6040d087eb0c7a)) (q (w 0x180c28e809908ea 0x13545b488d113fa 0x20431887e70f46 0x41406a821902fa) (w 0x24336801b00da 0x2be03c807f15ea 0x2c1440b866d0155 0x20740d083e10c7a))) (q (q (w 0x180c28e81590132 0x89c5b488d113fa 0x20643f080350f4e 0x41406a80070792) (w 0x2bc336801b0c62 0x1e4036807f00c6 0x1f8201ac0090d1e 0x2bc01a80070352)) (q (w 0x1e4036807f00c6 0x1eac09c8846806b 0x2c142b387928157 0x2ac5928845091a) (w 0x78c2f08ae90c62 0x11d40c081a103a2 0x234430180210c56 0x1aac5a4810501aa)))) (q (q (q (w 0x19b4001850111d2 0x1b403f806304ce 0x6c01a8b4700f2 0x205a010c0090d1e) (w 0x2c1412740ab842e 0x60440e84d107c2 0x5a4301851d0132 0x18c41bc85630516)) (q (w 0x206408280d5006e 0x16c45a380630156 0x24347801b006a 0x1e40368021042e) (w 0x1b403f800700fe 0x147404c400780f2 0x68446889fd0c06 0x1fc08280d50c7a))) (q (q (w 0x2403c806d0cda 0x44c1a14007800e 0x36431e4009845e 0x860a488428037) (w 0xd60b9816d14bd 0x1a03cc5c7000d 0x8ac003407f8cce 0x2be2e280068157)) (q (w 0x1a058c1c3000d 0x15fc00340b78abe 0x31e2bc8006817f 0x1a064c577000d) (w 0x170c00340cf8bf6 0x386110800681bb 0x1a073c233000d 0x87400340e9845a))))) (q (q (q (q (w 0x40e2be800681e7 0x1a083c5f5000d 0x2604003410f8526 0x1f603e8006822b) (w 0x1a090c7d3000d 0x249c00341279532 0x4ae4a280068253 0x1a096ca29000d)) (q (w 0x59c00341379506 0x4f645e80068273 0x1a0a1c251000d 0x9740034147855a) (w 0x3fe07f80068293 0x1a0a8cb8f000d 0xec0034153976e 0x55e27480068077))) (q (q (w 0x1a047c08f000d 0x1704003409d813a 0x56e4b7800682b3 0x1a0afc38b000d) (w 0x58400340238046 0x59e0f3800682c3 0x1a0b4c17b000d 0x71c003416d842a)) (q (w 0x5ee15b800682e7 0x1a0bec17f000d 0x37c003417f85d6 0x46008800681bf) (w 0x1a037c06f000d 0x7e40bb40078e9e 0x13542da8af882ef 0x60e1e583cd10ae)))) (q (q (q (w 0x1f40c2caa704b5 0x205421c881680fb 0x1fc0558158830f 0x1d5c09b846c82b3) (w 0x1fc04981291236 0x28c12f80d28317 0x636231815c81a7 0x23d43d6876508cd)) (q (w 0x6360c680d2831f 0x292019c2f70065 0x5e404e80a30176 0x2ec0b3826e814b) (w 0x294324809d0146 0x9940c680330147 0x414058862e8067 0x63a052c0d50302))) (q (q (w 0x2c037416785c6 0x354091406f82ae 0x4140588a5c8247 0x55e347803b01aa) (w 0x20640ab801b030d 0x2cc0ab41798166 0xbfc47180b88167 0x1de441783048173)) (q (w 0xcc0bc80b30172 0xec06980a28067 0x1ba019c0330147 0x2c403e406f82de) (w 0xcc231815880fb 0x1fc404187a28167 0x2a12041c1ed01fa 0x56c09b80cf02ee))))))) (q (q (q (q (q (q (w 0x2e603f81030192 0x27409c806f0105 0x45c542408383da 0x5dc0b880230322) (w 0x39c09b833300c2 0xc4c00f80b90106 0x23c0f6806d013a 0x10e43f2402381aa)) (q (w 0x8e04787e70046 0xc4c00f81110271 0x1a3c33681450006 0x23a406a81ed00da) (w 0x18603f809d018e 0x1bc07289250f6d 0xc4c08a81390686 0x1fc04e810307b6))) (q (q (w 0x3541b481b280df 0x23a403780028107 0x1fc04e80c700c2 0x18604181ed00da) (w 0x1be00f80d50221 0x2a9c08b81710031 0x274064813d0072 0x4bc06c808a8073)) (q (w 0x1bc01c88e9019e 0x19b403f801f0666 0x3840f6806d0d1e 0xa9c109401f81ce) (w 0x23a421c813d00a6 0xc59081d9022e 0x19b403f809d003e 0x20c03080d500da)))) (q (q (q (w 0xcc01d808f0046 0xebc01982630166 0xc5c085817a803f 0x7e00f80a28047) (w 0xce07681d903f5 0x10c04a874316a9 0xc141a986bb007e 0x112c2f48503079e)) (q (w 0x1a3c3368965142a 0xfe07887e08073 0x10e03684bb0732 0xc3d18a070fc9) (w 0xe64021800380be 0x10e036801f0976 0x19b43478169007d 0x8a201fc39900da))) (q (q (w 0xfc0e880030072 0x7c03680430732 0x422001c0a3075e 0x1cac01cc9650bc6) (w 0xc00f803b01aa 0x722001c01f0356 0x4c21d868d0732 0xcfc094810b0226)) (q (w 0x1fc0f0835b03da 0x28c001801f0622 0xc1d780a28007 0x4e37a81ba8007) (w 0x7e09d81cf07ed 0xee18b810b067d 0x20543f08aed102d 0xacc1c0403f8006))))) (q (q (q (q (w 0xc7431e82f500d6 0x1a9421f807903f2 0xe6c07c404382ea 0x10ec1d9806504fa) (w 0x5dc03c8043073a 0x3a421d40438006 0x10e0bb804301e6 0x1f82029c68f0221)) (q (w 0x20643ba87a7009e 0xf6202fc003102a 0x1fc33080b70012 0x1e405240098046) (w 0x61a030c7e10047 0x89452f80ed0086 0x3544748107019e 0x2064036815d0302))) (q (q (w 0x122021c7e100c2 0x5740d480d5020e 0x1260d5800300f2 0x48a021c7e10086) (w 0x59c03680630046 0x18606e80a48047 0x1963b687e70609 0x10c01180610092)) (q (w 0xe6424c88168047 0x184133806d00be 0x260c06040438046 0x8c0308043040a) (w 0x38c02981ac8047 0xc06e80d50cde 0x7640808a848087 0xac112811711d2)))) (q (q (q (w 0x1f9c02187e50872 0x60406a80dd0f46 0xa34030806d0102 0xec09b402b8646) (w 0x7b403f835b156a 0x54c045402b8056 0x8940d781410032 0x18b4474868105f6)) (q (w 0x62430181490c4a 0x60406a80dd0c62 0x7b4030800300da 0x66011827f0056) (w 0x60406e80a706ed 0xcc05d81c10052 0x70403680d10176 0x1a040b640198032))) (q (q (w 0x285428680188047 0x47c05081628057 0x6fa019c0bb0396 0x33c0468225013e) (w 0x540ae812708fe 0x60403080bb0032 0x5944748022802b 0x57447480148047)) (q (w 0x5404887f0802b 0xc00c80330096 0x3c16d8a9e8077 0x17c42f4863f02da) (w 0x3bc25584a70bc6 0x27d4431878d027e 0x102c07b803b0b56 0x19bc00c80bb0a1a)))))) (q (q (q (q (q (w 0xc01985f900c2 0x9140ce862c801f 0x35c00185ab010a 0x26c41ed841d009a) (w 0x143400787b70f46 0x3740c080190176 0xcc02580150bf2 0x8a007c02b0006)) (q (w 0x704014818101aa 0x68c2788a44802b 0xa40c080dd1172 0x5402581c10032) (w 0x1f2007c00f0006 0x3c111817d015e 0x9ec553814c802b 0xbdc0be81430162))) (q (q (w 0xc007836d015e 0x19c00a836e8033 0x18c00a402380c6 0x89c10087a6802b) (w 0xa401880188053 0x1f840a183db002a 0x10e400d88168033 0xe40ef40299032)) (q (w 0x3540368029102a 0x2bc347801911e6 0x143f240198fc2 0x48c3b687e70732) (w 0x56036801500c6 0x22fc0d085e11065 0x1ec43f580f501fe 0x222014c0d5001e)))) (q (q (q (w 0xb5c07c826b0016 0x43c13e836102aa 0x11d40d08415009a 0x5f4313817f07b6) (w 0x354057814301fe 0x2e00181050162 0x6400a80bd0051 0xba00ac01900aa)) (q (w 0x6403282f7015e 0x6e456d4015802a 0xdbc152803e8033 0x180c1f6862a8053) (w 0x354347866f0d72 0xae00181050162 0x35400a82670052 0x11d402b82248053))) (q (q (w 0x1aec2c3851d00e6 0x2074347866f0d72 0x28540018501001e 0x1e9c06a80290336) (w 0x16ac347800f103a 0x20b2014c003002a 0x84020897b000a 0xdbc06a82a50006)) (q (w 0x16014801504ce 0x21a017c1830f59 0x178435c80318342 0xce05880d50746) (w 0xb8a002c02b0009 0x14ea015c7a90596 0x30c347806d0732 0x17a42f883030056))))) (q (q (q (q (w 0x2184192803d065a 0xa400282050cd6 0x3c00a802f0b56 0xc40c440058006) (w 0xfc40a863d073a 0x35405880370053 0x18c2018c00304ce 0x18c01982e3068a)) (q (w 0x1a3c33780310006 0x99c01440318006 0xcc00180b101aa 0xa6001868f0cde) (w 0x18f40d089c511a1 0xc08280d50cde 0xc429c80288067 0x73c44280688053))) (q (q (w 0x35434781d50cde 0x19045c540318006 0x9140188823068a 0xc007881d102a) (w 0x43432680be8063 0x26b4329825907ea 0x1a2c00f813b0636 0x7540078047039e)) (q (w 0x7e001836301aa 0x140400f80451045 0xc44b285e3142a 0xc1200fc0030d1e) (w 0xb8c39581f90042 0xc9401e853901aa 0x16ac014801f040a 0x1600280150006)))) (q (q (q (w 0x7f2005c00b0045 0x2d40b18a5f0342 0x208a00ac0bb023e 0x3c40e8015082e) (w 0x5600181ab102a 0x6440b830700ed 0x206407b81ad0a1a 0x54007881d0eea)) (q (w 0x5fc0d588150016 0x1e9c2d480af05ee 0x3c40e87e1044e 0x2e00180050176) (w 0x3c0d68a07108d 0x18b4474802c802b 0x460b181a10022 0x1400780150f61))) (q (q (w 0xbdc05d8010802b 0x2f4057806d0023 0x56002800b002a 0x543d18b530fc5) (w 0x2e00281ab0016 0xd408c80cf0c55 0x2d3c411801705b6 0x20541228a55010a)) (q (w 0x56001881d0f4e 0x9c1528b7d11f5 0xac47140178176 0xdbc00a801710c2) (w 0x1400582670176 0x2e00281ab001e 0x560ea80af0021 0x31200bcbad0005)))))))) (q (q (q (q (q (w 0x91400b8823039e 0x3c40e80150fc2 0x16200fc003102a 0x20e2010c1cf0266) (w 0x860cb802105b2 0x262011ca3f00e9 0x8c04d81a10042 0x1d40de81630536)) (q (w 0x3c0ea80bb008e 0x25c50d40218006 0x8440ff824907f6 0x2b44e8811d0fe2) (w 0x6b40b184c3039e 0x1fac3b687e7018a 0x84007866f10c2 0x8e001801f002a))) (q (q (w 0x8401181ad0195 0x2c002801f002a 0x2912002c0050356 0x73c0fd82d30c36) (w 0x2fa005c11f02d6 0x1c0964015830a 0x1fc00780af02c2 0xda40c5815f0156)) (q (w 0x52003c003000a 0x1fc00780b1020a 0x140f6800902e6 0x10e400d87e48013) (w 0xa3404087e70012 0xca00ac0050646 0xebc00a401b8162 0x7e0f2882c802b)))) (q (q (q (w 0x10dc59985370349 0x285428181350043 0x1814007802f0d1e 0x18c400480030312) (w 0x2600a800503da 0x28544de844b0041 0x1a3c0c486050d5a 0x2400a800f005e)) (q (w 0x6c00f40218006 0xbba00dc0210012 0x2a44d38abf036e 0x90c11f850f0856) (w 0x28544b28a7d137a 0x1de43d4801b0336 0x2401088711066 0x1a3c00785ab005e))) (q (q (w 0x12004c003002a 0x99c00483af0106 0x37c4234009802a 0x56002800f0fd6) (w 0xd9c00780710241 0xc1c478401b800a 0x143f580150256 0x56001800f0cde)) (q (w 0x54400d83bb0021 0x2ec17b800506ce 0x6b43f24011815e 0x51c0d882a28037) (w 0x1fc00780b5154e 0x98412d80bb000a 0x53a00fc0b1020a 0x3ec09884eb0026))))) (q (q (q (q (w 0xdd4056800100a2 0xc183816300ba 0x3dc00c80768003 0x600083070a1a) (w 0x2c6c34a8371003e 0x4c00081728027 0x1a5458d8a890fe2 0x1db43f387a30036)) (q (w 0x74400a80110126 0x19bc0048005001e 0x2bb442340018006 0x4e001800f035a) (w 0x21340278125003d 0x92c0fb81ad0efa 0x2403d8003000a 0xbc009801715da))) (q (q (w 0x240078001048a 0x443f140018006 0x6b2008c0010012 0x7c06d40138012) (w 0x240028173024a 0x129c495814a802b 0x9407b850d1632 0x3b453b401980b6)) (q (w 0x18ac04c80cf020e 0x6f40b1868103ae 0x6200dc0090176 0x4c416801514d6) (w 0x1ea40048005003a 0x3c000883310e2 0x1c000c0030022 0x360068004800f)))) (q (q (w 0x3ac00b8aed1099 0x7540058245035a 0x340f6800f008e 0x3600180bb000a) (w 0x1dc00186410235 0xa0c056801b0c06 0x143441c81bd02c6 0x1de4417882d0016)) (q (w 0x11c006828d1066 0x6b40668323001e 0x14000800703aa 0x600180090176) (w 0xebc000827f0009 0xc0d580008007 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h42 h48 h56 h58 h60 h62 h64 h95 h96 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446111 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,Z1791,(R Z2804 u126 126)⟩,⟨⟨Z288,Z4113,Z288,Z288⟩,Z1021,Z2055,(R u121 Z3036 121)⟩,⟨(R u42 Z458 42),(R u57 Z1242 57),Z2329,Z3427⟩,⟨(R (R Z678 u30 30) u142 142),Z1498,Z2593,Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1869,(R u120 Z2897 120)⟩,⟨⟨(R u71 Z321 71),(R Z4148 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u42 Z2126 42),(R u121 Z3144 121)⟩,⟨Z496,Z1282,Z2401,Z3524⟩,⟨(R u7 Z716 7),(R u96 (R u95 Z1584 95) 96),Z2647,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨(R u71 Z367 71),(R u7 Z1135 7),Z2222,(R u95 Z3247 95)⟩,⟨Z541,Z1338,Z2476,Z3689⟩,⟨(R u96 Z790 96),(R u96 (R u95 Z1638 95) 96),Z2683,Z3960⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z964,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R u65 Z431 65),(R (R Z1206 u32 32) u56 56),(R (R Z2270 u106 106) u124 124),Z3322⟩,⟨Z597,(R u96 Z1425 96),(R u121 Z2525 121),Z3866⟩,⟨(R u1 Z823 1),(R u42 Z1726 42),Z2748,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,Z1817,Z2824⟩,⟨⟨(R Z295 u69 69),(R Z4119 u48 48),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1028,Z2064,(R u121 Z3040 121)⟩,⟨Z469,(R u57 Z1250 57),(R u62 (R u42 Z2346 42) 62),Z3445⟩,⟨Z696,Z1531,(R Z2615 u179 179),Z3919⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,(R u37 Z1879 37),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z332 71),Z4161,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1089,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z505,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2412,Z3613⟩,⟨(R u95 (R u71 Z739 71) 95),(R u96 (R u95 Z1589 95) 96),(R u60 Z2655 60),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨Z386,(R (R Z1151 u31 31) u151 151),(R u42 Z2227 42),(R u95 Z3256 95)⟩,⟨(R (R Z569 u28 28) u140 140),Z1355,Z2485,Z3755⟩,⟨(R u96 Z796 96),(R u96 Z1658 96),(R u120 Z2692 120),Z3964⟩⟩,⟨⟨⟨Z185,(R Z4090 u48 48),Z185,Z185⟩,Z973,(R u37 (R u7 Z1973 7) 37),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨Z443,(R u120 (R u96 Z1217 96) 120),(R u37 Z2278 37),Z3328⟩,⟨Z605,(R u96 Z1432 96),Z2560,Z3897⟩,⟨(R u65 Z843 65),(R u42 Z1732 42),(R u62 Z2762 62),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z881,(R Z1842 u164 164),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z305 7),Z4123,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z480,(R u121 Z1265 121),Z2359,Z3470⟩,⟨Z701,(R u96 Z1538 96),Z2633,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z908,(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨(R u7 Z341 7),Z1121,(R Z2191 u171 171),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z515,Z1326,Z2420,Z3645⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1597 95),(R u60 Z2662 60),Z3948⟩⟩,⟨⟨⟨Z156,Z4059,Z156,Z156⟩,Z945,(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨(R u1 Z398 1),(R u71 Z1167 71),(R u60 (R u42 Z2237 42) 60),(R u120 (R u96 Z3299 96) 120)⟩,⟨Z583,(R (R Z1365 u28 28) u155 155),(R u57 Z2490 57),Z3816⟩,⟨(R u96 Z801 96),(R u37 (R u1 Z1678 1) 37),(R u37 Z2706 37),Z3969⟩⟩,⟨⟨⟨Z189,Z4094,Z189,Z189⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u42 Z450 42),(R u120 (R u96 Z1223 96) 120),(R u101 Z2304 101),Z3382⟩,⟨Z631,Z1447,(R (R Z2566 u58 58) u178 178),Z3901⟩,⟨(R u65 Z851 65),Z1754,(R u62 Z2773 62),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1852,Z2843⟩,⟨⟨(R u7 Z316 7),Z4141,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u121 Z2109 121),(R u57 Z3123 57)⟩,⟨(R Z490 u106 106),(R u121 Z1276 121),(R (R Z2380 u106 106) u126 126),Z3500⟩,⟨Z705,(R u96 (R u95 Z1580 95) 96),Z2643,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u101 Z1896 101),(R u57 Z2923 57)⟩,⟨(R u71 Z362 71),Z1125,Z2218,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z526,Z1333,Z2472,Z3665⟩,⟨Z769,(R u96 (R u95 Z1634 95) 96),Z2676,(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,Z952,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨(R u65 Z415 65),(R u95 (R u71 Z1175 71) 95),Z2254,Z3318⟩,⟨Z593,Z1391,(R u57 Z2503 57),Z3823⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),(R u37 Z2719 37),Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4104,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,(R u120 Z2049 120),(R u57 Z3012 57)⟩,⟨Z454,(R u120 Z1227 120),(R u101 Z2313 101),Z3388⟩,⟨(R Z649 u69 69),(R (R Z1472 u30 30) u157 157),Z2589,Z3905⟩,⟨Z865,Z1765,Z2786,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,Z873,Z1799,Z2806⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,Z1022,(R u120 Z2056 120),(R u121 Z3037 121)⟩,⟨(R u42 Z459 42),(R u57 Z1244 57),(R u62 (R u42 Z2335 42) 62),Z3430⟩,⟨Z683,(R u96 Z1527 96),Z2594,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1870,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z327 71),(R Z4152 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u42 Z2135 42),(R u121 Z3149 121)⟩,⟨Z497,Z1288,(R Z2404 u48 48),Z3525⟩,⟨(R u7 Z720 7),(R u96 (R u95 Z1585 95) 96),(R u60 Z2649 60),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨(R u71 Z368 71),(R u7 Z1139 7),Z2223,(R u95 Z3252 95)⟩,⟨Z545,Z1339,Z2482,Z3752⟩,⟨Z791,(R u96 (R u95 Z1639 95) 96),(R u120 Z2685 120),Z3961⟩⟩,⟨⟨⟨Z181,Z4087,Z181,Z181⟩,Z966,Z1958,(R u121 Z2944 121)⟩,⟨Z436,(R u96 Z1210 96),(R (R Z2273 u106 106) u124 124),Z3324⟩,⟨Z598,(R u96 Z1426 96),(R u121 Z2529 121),Z3868⟩,⟨(R u1 Z830 1),(R u42 Z1727 42),Z2753,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,Z1818,(R Z2829 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u57 (R u42 Z2067 42) 57),(R u121 Z3041 121)⟩,⟨Z472,(R u57 Z1251 57),(R u42 Z2347 42),Z3446⟩,⟨Z697,Z1532,(R Z2616 u179 179),Z3920⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,Z905,(R u37 Z1880 37),(R u120 Z2909 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1097 u30 30) u150 150),(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z509,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2414,Z3632⟩,⟨(R u71 Z740 71),(R u95 Z1592 95),(R u60 Z2656 60),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨Z387,(R u71 Z1161 71),(R u60 Z2231 60),(R u95 Z3257 95)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2486,Z3756⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R Z2697 u124 124),Z3966⟩⟩,⟨⟨⟨Z186,Z4091,Z186,Z186⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2999⟩,⟨(R u42 Z444 42),(R u96 Z1219 96),(R u37 Z2285 37),Z3352⟩,⟨Z609,Z1434,(R (R Z2562 u58 58) u178 178),Z3898⟩,⟨(R u65 Z845 65),Z1735,(R u62 Z2770 62),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,(R Z1843 u164 164),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u57 Z2080 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z483,(R u121 Z1268 121),Z2370,Z3472⟩,⟨Z702,(R u96 Z1540 96),Z2638,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨(R u7 Z342 7),Z1122,(R Z2193 u171 171),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z519,Z1328,Z2432,Z3651⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1598 95),Z2663,Z3949⟩⟩,⟨⟨⟨Z157,Z4060,Z157,Z157⟩,Z947,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨(R u1 Z401 1),(R u95 (R u71 Z1169 71) 95),(R u42 Z2238 42),(R u96 Z3300 96)⟩,⟨Z586,(R (R (R Z1366 u28 28) u31 31) u155 155),(R u57 Z2493 57),Z3820⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3970⟩⟩,⟨⟨⟨Z190,Z4101,Z190,Z190⟩,Z1004,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z451,(R u120 Z1224 120),(R u101 Z2307 101),Z3384⟩,⟨Z632,(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R Z2567 u58 58) u178 178),Z3902⟩,⟨(R u65 Z853 65),(R Z1759 u106 106),(R Z2776 u56 56),(R Z3992 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,Z892,Z1865,Z2845⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4142,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R Z2112 u106 106),(R u57 Z3124 57)⟩,⟨(R Z492 u106 106),(R u121 Z1277 121),(R (R Z2381 u106 106) u126 126),Z3501⟩,⟨(R u7 Z707 7),(R u96 (R u95 Z1581 95) 96),Z2644,Z3930⟩⟩,⟨⟨⟨Z88,(R Z4043 u48 48),Z88,Z88⟩,Z918,(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨(R u71 Z364 71),Z1126,Z2219,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z529,Z1335,Z2473,Z3666⟩,⟨(R (R Z782 u32 32) u48 48),(R u96 (R u95 Z1635 95) 96),Z2677,Z3954⟩⟩,⟨⟨⟨Z161,Z4081,Z161,Z161⟩,Z956,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨(R u65 Z418 65),Z1182,Z2256,Z3319⟩,⟨Z594,(R u96 Z1421 96),(R u121 Z2516 121),Z3824⟩,⟨(R u1 Z814 1),Z1712,(R u101 Z2729 101),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4107 u48 48),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1018,(R u120 Z2051 120),(R u57 Z3013 57)⟩,⟨(R u42 Z455 42),(R u120 (R u96 Z1228 96) 120),(R u101 Z2316 101),Z3390⟩,⟨(R Z651 u69 69),(R (R Z1473 u31 31) u157 157),Z2590,Z3906⟩,⟨Z866,Z1773,(R u120 Z2791 120),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,Z1813,Z2817⟩,⟨⟨Z290,Z4117,Z290,Z290⟩,Z1023,(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨(R u42 Z460 42),(R u57 Z1245 57),(R u42 Z2336 42),Z3441⟩,⟨Z687,(R u96 Z1528 96),Z2606,Z3916⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4027 u48 48),(R Z61 u130 130),(R Z61 u130 130)⟩,Z902,(R u37 Z1873 37),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z499,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2409,Z3546⟩,⟨(R u7 Z723 7),(R u96 (R u95 Z1586 95) 96),Z2650,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z369 71),(R u7 Z1145 7),(R u42 Z2225 42),(R u95 Z3253 95)⟩,⟨Z546,Z1340,Z2483,Z3753⟩,⟨(R u96 Z794 96),(R u96 (R u95 Z1642 95) 96),(R u120 Z2686 120),Z3962⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u121 Z2945 121)⟩,⟨Z440,(R u96 Z1213 96),(R (R Z2275 u106 106) u124 124),Z3325⟩,⟨Z599,Z1428,Z2541,Z3895⟩,⟨(R Z833 u145 145),Z1728,(R u62 Z2758 62),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z879,(R Z1839 u164 164),(R Z2830 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1034,(R u57 (R u42 Z2070 42) 57),Z3105⟩,⟨Z477,(R u57 Z1253 57),(R u62 (R u42 Z2348 42) 62),Z3449⟩,⟨Z698,Z1534,(R Z2618 u179 179),Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,(R u37 Z1883 37),(R u120 Z2910 120)⟩,⟨Z334,(R (R Z1098 u30 30) u150 150),Z2170,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z512,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2415,Z3635⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1594 95),Z2657,Z3946⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z943,(R u37 Z1915 37),(R u121 Z2933 121)⟩,⟨(R u1 Z389 1),(R u95 (R u71 Z1163 71) 95),Z2232,Z3258⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2487,Z3757⟩,⟨(R u96 Z798 96),(R u37 (R u1 Z1672 1) 37),Z2700,Z3967⟩⟩,⟨⟨⟨Z187,Z4092,Z187,Z187⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z446,(R u120 Z1221 120),(R u37 Z2291 37),Z3372⟩,⟨(R Z621 u5 5),(R u96 Z1437 96),(R (R Z2563 u58 58) u178 178),Z3899⟩,⟨(R u65 Z847 65),Z1750,(R u62 Z2771 62),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,(R Z1844 u164 164),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z311 7),Z4131,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1051,(R u121 Z2102 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z488 u106 106),(R u121 Z1270 121),(R (R Z2376 u106 106) u126 126),Z3475⟩,⟨Z703,Z1543,Z2641,Z3927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,Z913,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨(R u7 Z343 7),Z1123,(R Z2194 u171 171),Z3211⟩,⟨Z522,Z1330,Z2434,Z3661⟩,⟨Z758,(R u95 Z1605 95),(R u60 Z2667 60),Z3950⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,Z948,(R u101 Z1935 101),(R u121 Z2937 121)⟩,⟨(R u1 Z402 1),(R u95 (R u71 Z1172 71) 95),(R u60 (R u42 Z2239 42) 60),(R u120 (R u96 Z3310 96) 120)⟩,⟨Z587,(R u95 Z1384 95),(R u57 Z2497 57),Z3821⟩,⟨(R u96 Z803 96),(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3972⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1008,Z2011,(R u57 Z3010 57)⟩,⟨Z452,(R u96 Z1225 96),(R u101 Z2310 101),Z3385⟩,⟨Z635,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2586,Z3903⟩,⟨Z859,(R Z1760 u106 106),(R u120 Z2780 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,Z1867,Z2858⟩,⟨⟨(R u71 Z319 71),Z4146,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u42 Z2122 42),(R u121 Z3142 121)⟩,⟨Z493,(R u121 Z1279 121),Z2382,Z3506⟩,⟨(R u7 Z710 7),(R u96 (R u95 Z1582 95) 96),Z2645,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,(R u101 Z1899 101),(R u57 Z2925 57)⟩,⟨(R u71 Z365 71),Z1128,Z2220,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z532,Z1336,Z2474,Z3668⟩,⟨(R u96 Z787 96),(R u96 (R u95 Z1636 95) 96),(R u120 Z2679 120),Z3955⟩⟩,⟨⟨⟨Z162,Z4082,Z162,Z162⟩,Z958,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨(R u65 Z427 65),Z1183,Z2258,Z3320⟩,⟨Z595,Z1422,(R u121 Z2519 121),Z3825⟩,⟨(R u1 Z817 1),(R u42 Z1723 42),(R u101 Z2732 101),Z3979⟩⟩,⟨⟨⟨Z285,Z4108,Z285,Z285⟩,Z1019,(R u120 Z2053 120),(R u57 Z3014 57)⟩,⟨(R u42 Z456 42),Z1235,(R u101 Z2317 101),Z3424⟩,⟨Z652,(R u95 Z1485 95),Z2591,Z3907⟩,⟨Z868,Z1787,(R u120 Z2792 120),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,Z1814,Z2821⟩,⟨⟨Z293,(R Z4118 u48 48),Z293,Z293⟩,Z1025,Z2059,(R u121 Z3039 121)⟩,⟨Z467,(R u57 Z1248 57),(R u62 Z2339 62),Z3443⟩,⟨Z695,(R u96 Z1529 96),Z2613,Z3917⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,Z903,(R u37 Z1876 37),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z330 71),Z4157,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1083,(R (R (R u42 Z2140 42) u58 58) u170 170),(R Z3155 u126 126)⟩,⟨Z503,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2411,Z3550⟩,⟨(R u71 Z736 71),(R u96 (R u95 Z1588 95) 96),Z2651,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u37 Z1910 37),(R u121 Z2930 121)⟩,⟨(R u71 Z370 71),(R u7 Z1148 7),(R u60 (R u42 Z2226 42) 60),(R u95 Z3255 95)⟩,⟨Z548,Z1341,Z2484,Z3754⟩,⟨Z795,(R u96 Z1646 96),Z2689,Z3963⟩⟩,⟨⟨⟨Z184,(R Z4089 u48 48),Z184,Z184⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u121 Z2981 121)⟩,⟨Z441,(R u120 Z1215 120),Z2276,Z3327⟩,⟨Z602,(R u96 Z1431 96),Z2547,Z3896⟩,⟨(R u65 Z840 65),(R u42 Z1729 42),Z2760,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,(R Z1840 u164 164),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z303 7),Z4122,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1041,(R u57 (R u42 Z2074 42) 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z478,(R u57 Z1254 57),(R u62 Z2349 62),Z3469⟩,⟨Z699,(R u96 Z1537 96),(R Z2619 u179 179),Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z907,(R u37 (R Z1888 u5 5) 37),(R u120 Z2911 120)⟩,⟨(R u7 Z340 7),Z1119,Z2188,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z514,Z1317,Z2418,Z3644⟩,⟨(R u71 Z746 71),(R u95 Z1595 95),(R u60 Z2661 60),Z3947⟩⟩,⟨⟨⟨Z155,(R Z4058 u48 48),Z155,Z155⟩,Z944,(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨(R u1 Z392 1),(R u71 Z1165 71),(R u60 Z2233 60),(R u120 Z3298 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2488,Z3810⟩,⟨(R u96 Z800 96),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3968⟩⟩,⟨⟨⟨Z188,Z4093,Z188,Z188⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u42 Z447 42),(R u96 Z1222 96),(R Z2299 u173 173),Z3380⟩,⟨Z628,(R Z1444 u124 124),(R (R Z2565 u58 58) u178 178),Z3900⟩,⟨(R u65 Z849 65),Z1751,Z2772,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,Z889,Z1849,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z315 7),(R Z4140 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R Z489 u106 106),(R u121 Z1271 121),(R (R Z2378 u106 106) u126 126),Z3488⟩,⟨Z704,(R Z1551 u126 126),Z2642,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,Z914,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨(R u7 Z344 7),Z1124,Z2217,(R (R Z3232 u64 64) u191 191)⟩,⟨Z523,Z1331,Z2463,Z3663⟩,⟨Z759,(R u96 (R u95 Z1633 95) 96),(R u120 Z2674 120),Z3952⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,Z950,(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨(R Z410 u137 137),(R u71 Z1174 71),(R u60 Z2243 60),Z3317⟩,⟨Z588,(R u95 Z1386 95),(R u57 Z2499 57),Z3822⟩,⟨(R u96 Z804 96),(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z264,Z4103,Z264,Z264⟩,Z1011,(R (R Z2035 u48 48) u56 56),(R u57 Z3011 57)⟩,⟨(R u42 Z453 42),(R u120 (R u96 Z1226 96) 120),(R u101 Z2311 101),Z3386⟩,⟨Z644,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2588,Z3904⟩,⟨Z864,(R Z1763 u106 106),(R u120 Z2783 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1868,(R u120 Z2896 120)⟩,⟨⟨(R u71 Z320 71),(R Z4147 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R u42 Z2124 42),(R u121 Z3143 121)⟩,⟨Z494,(R u121 Z1280 121),Z2394,Z3519⟩,⟨(R u7 Z714 7),(R u96 (R u95 Z1583 95) 96),Z2646,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨(R u71 Z366 71),Z1129,Z2221,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z535,Z1337,Z2475,Z3670⟩,⟨Z788,(R u96 (R u95 Z1637 95) 96),(R u120 Z2680 120),Z3959⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,Z961,(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨(R u65 Z428 65),Z1194,Z2267,Z3321⟩,⟨Z596,Z1423,(R u121 Z2523 121),Z3854⟩,⟨(R u1 Z821 1),Z1724,(R u101 Z2736 101),Z3980⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,Z1020,(R u120 Z2054 120),(R u57 Z3015 57)⟩,⟨Z457,(R u57 Z1239 57),Z2325,Z3425⟩,⟨(R (R Z675 u30 30) u142 142),(R u95 Z1487 95),Z2592,Z3908⟩,⟨Z869,Z1788,(R u120 Z2795 120),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
