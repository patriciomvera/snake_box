import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3178789) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 116561924366468) (lf 1071984270166999206)) (node (node (lf 3288604689) (lf 3424597) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957412) (lf 5704933395) (lf 139104127590573)) (node (node (lf 48930482233353) (lf 3408255) (lf 48930482233353) (lf 48930482233353)) (lf 62125695672337) (lf 9224371956933029675162) (lf 974931)) (node (lf 12819112095) (lf 31339638497305) (lf 106390194929471083827036192) (lf 140204511707326))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 12101532530699875680264) (lf 128108608659625)) (node (node (lf 1234031379621265427) (lf 3539297) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 129205167055019) (lf 119311307530437) (lf 69826438291503)) (node (node (lf 972865490711134356) (lf 1736788) (lf 972865490711134356) (lf 972865490711134356)) (lf 16174686377) (lf 68725718556701) (lf 2056315)) (node (lf 10625473221738958618640) (lf 2072757) (lf 6913040483) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 3277113) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 7315496973) (lf 16846282987)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 11068532857727317475340) (lf 122060287918278) (lf 1144046262788374702)) (node (lf 120407194820755) (lf 20669988917) (lf 9298167940976811344076) (lf 17114816699)) (node (lf 8264866511433774596240) (lf 12819325103) (lf 59930162274341) (lf 3260687))) (node (node (node (lf 918820095555379332) (lf 3457353) (lf 918820095555379332) (lf 918820095555379332)) (lf 57728185999397) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 3539315) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 6376104027) (lf 111225898279994892218925104)) (node (lf 14832345237) (lf 11437512784544570728486) (lf 140202833862815) (lf 70927023792191)) (node (lf 55528088969251) (lf 12752126112) (lf 1062977070777794724) (lf 3522841)))) (node (node (node (node (lf 10872832132) (lf 3375401) (lf 10872832132) (lf 10872832132)) (lf 95119098552453) (lf 21878325319) (lf 1908841)) (node (node (lf 10805715085) (lf 3359067) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 10330573028832560988168) (lf 3539327) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11879702701) (lf 53332555816989) (lf 1666398940256026706)) (node (lf 12819095703) (lf 1414197357364863018) (lf 123710025212065) (lf 70927023841393))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 181426532859980) (lf 128108541542568)) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (lf 1053944578930204834) (lf 119311307415701) (lf 132507192090855)) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 139103322218715) (lf 8389615675)) (node (lf 123705863954589) (lf 1135009372759752860) (lf 6913024035) (lf 3449251))) (node (node (node (lf 92369178402948) (lf 3522875) (lf 92369178402948) (lf 92369178402948)) (lf 127005875298467) (lf 15906513101) (lf 1941613)) (node (node (lf 99516339626117) (lf 3260783) (lf 99516339626117) (lf 99516339626117)) (lf 15906218149) (lf 122059885166742) (lf 62129856946257)) (node (lf 981886983952629915) (lf 12148170917) (lf 9298154428528259072156) (lf 70926889607261)) (node (lf 10699552938607316860963) (lf 12819292319) (lf 13134568224772871192612) (lf 3490065))) (node (node (node (lf 148437157003280) (lf 3195211) (lf 148437157003280) (lf 148437157003280)) (lf 89464347790445215167578120) (lf 7583965201) (lf 110016382146554406048989228)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 6376087579) (lf 132507057856721)) (node (lf 2214846491) (lf 105015642841255) (lf 17114587295) (lf 69826438225983)) (node (lf 29140078370853) (lf 5167947781) (lf 108203214782563847118798918) (lf 3277083)))) (node (node (node (node (lf 4630618117) (lf 3506473) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 4765294601) (lf 7584161895)) (node (node (lf 14026940553) (lf 3277151) (lf 14026940553) (lf 14026940553)) (lf 58827831894059) (lf 1744981) (lf 1957999)) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (lf 16174686383) (lf 53332555767885) (lf 1859795)) (node (lf 1318945) (lf 12819325083) (lf 123709890896033) (lf 1729453183866896480))) (node (node (node (lf 1677795333) (lf 3522869) (lf 1677795333) (lf 1677795333)) (lf 56628540203047) (lf 15705260236) (lf 7449960491)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055131661) (lf 972894631594852500) (lf 132507192058031)) (node (lf 50031738724379) (lf 12282388643) (lf 123709890928845) (lf 8255266875)) (node (lf 88521223381137) (lf 69823216705591) (lf 15369789603) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 3547567) (lf 24740957888517) (lf 24740957888517)) (lf 1035927981531652258) (lf 13758931085) (lf 68726792478821)) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 5973385241) (lf 70926084186217)) (node (lf 51129237069837) (lf 99517749035156) (lf 69825498701855) (lf 1711438235534573660)) (node (lf 11476983971) (lf 140200551866551) (lf 130307766132901) (lf 3227927))) (node (node (node (lf 11678236816) (lf 3342667) (lf 11678236816) (lf 11678236816)) (lf 97318121824421) (lf 123709085556881) (lf 139104127639781)) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (lf 16040583343) (lf 14832853203) (lf 1085498367919587536)) (node (lf 2080595991) (lf 104465887019174) (lf 70925010329633) (lf 115457138711704186097745982)) (node (lf 55528894308389) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3490077)))) (node (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 7046995977) (lf 62129454227497)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 1531272257522516036) (lf 69826572574823)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 11879686289) (lf 53332555702301) (lf 8523800679)) (node (lf 18143888220177) (lf 1532061) (lf 1013431976714698912) (lf 3195139))) (node (node (node (lf 2751602697) (lf 3473719) (lf 2751602697) (lf 2751602697)) (lf 96218610196643) (lf 6241755205) (lf 15906726115)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (lf 59926672416805) (lf 14967054535) (lf 140203773485231)) (node (lf 120407194837147) (lf 6863008549520194945170) (lf 123709890863261) (lf 16980599003)) (node (lf 10805780625) (lf 69823216672799) (lf 1053968771944571042) (lf 3244301))) (node (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 8707854109071898083468) (lf 62129722662957)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243495) (lf 15101272217) (lf 111225898279995991999184944)) (node (lf 1279072873855819788) (lf 34638307581975) (lf 140202833862875) (lf 16980599005)) (node (lf 8338730055520019054755) (lf 9371806279240076607646) (lf 1062977070778040484) (lf 3408153))) (node (node (node (lf 3288473613) (lf 3277139) (lf 3288473613) (lf 3288473613)) (lf 128104984289447) (lf 123159329734800) (lf 132507057823917)) (node (node (lf 12282224791) (lf 3506557) (lf 12282224791) (lf 12282224791)) (lf 62125695688749) (lf 16846151899) (lf 1085498367650955440)) (node (lf 6375596055) (lf 855784546461073558) (lf 106390194929471084095537232) (lf 140204578824383)) (node (lf 55528894275589) (lf 117111747289221) (lf 128108608413863) (lf 3277089))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 125358017388676) (lf 1044962122311188646)) (node (node (lf 5436088337) (lf 3473749) (lf 5436088337) (lf 5436088337)) (lf 1044928033423917192) (lf 1522266157712302098) (lf 130307497500845)) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 62125695639569) (lf 1810525) (lf 1007715)) (node (lf 14966595743) (lf 1405154423310975000) (lf 106390194929469984315408416) (lf 140204511576254))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (lf 25841275035683) (lf 12101532535097922191368) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (lf 837765199746654370) (lf 121510330785941) (lf 13503521126143666995246)) (node (node (lf 972861642219094152) (lf 1835104) (lf 972861642219094152) (lf 972861642219094152)) (lf 132503030800529) (lf 68725718491165) (lf 8523849851)) (node (lf 10625756950164884652048) (lf 1417373) (lf 7181475939) (lf 3293443))) (node (node (node (lf 92919001391241) (lf 3359035) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 100344827939109294114897932) (lf 16040943787)) (node (node (lf 99516071190661) (lf 3539307) (lf 99516071190661) (lf 99516071190661)) (lf 11068532859376786243596) (lf 122060287918230) (lf 1144046262788341934)) (node (lf 120409073901723) (lf 169328549208100) (lf 8265136760400524181660) (lf 16846250171)) (node (lf 1335331) (lf 12819325087) (lf 13134568226422340206660) (lf 3293455))) (node (node (node (lf 918828891648401540) (lf 3490121) (lf 918828891648401540) (lf 918828891648401540)) (lf 57728186064937) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 30238650327059) (lf 3228023) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 6241869907) (lf 132507192107241)) (node (lf 14832345229) (lf 11437512784544570728470) (lf 17114587355) (lf 70927023726655)) (node (lf 29140078338083) (lf 1613893) (lf 1892455) (lf 3162395)))) (node (node (node (node (lf 1089541) (lf 3408169) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1884359) (lf 62129454243941)) (node (node (lf 14026940557) (lf 3277149) (lf 14026940557) (lf 14026940557)) (lf 32438747504683) (lf 1794259) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210760) (lf 3211649) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030849709) (lf 68725718605909) (lf 2056419)) (node (lf 14966579351) (lf 1414197357364863002) (lf 123710025113761) (lf 70927023841377))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 22541129293829) (lf 22541129293829)) (lf 56628003282983) (lf 1794253) (lf 131957033582760)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 121510330671253) (lf 140203907735787)) (node (node (lf 17044376608787) (lf 2064508) (lf 17044376608787) (lf 17044376608787)) (lf 12148170915) (lf 123709890977949) (lf 8523833451)) (node (lf 10805829785) (lf 1564735) (lf 13060772241828668530722) (lf 3457285))) (node (node (node (lf 1155085) (lf 3277119) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 14027432077) (lf 62129722712165)) (node (node (lf 117108525670533) (lf 3285391) (lf 117108525670533) (lf 117108525670533)) (lf 15906218125) (lf 1777753) (lf 62129856946225)) (node (lf 981886983952621714) (lf 12148170901) (lf 9298167940976408625308) (lf 70926889492573)) (node (lf 11208532131) (lf 17114325175) (lf 13134568226422339960868) (lf 3358995))) (node (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 89464347826474012186542088) (lf 62128917192721) (lf 132507057873125)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 6107586587) (lf 132507057856689)) (node (lf 2214846487) (lf 105015642841239) (lf 1144037465621479582) (lf 115457138711704186634747998)) (node (lf 24741763391493) (lf 6778691653) (lf 108203214782563847118798886) (lf 3326235)))) (node (node (node (node (lf 9592613182895642705925) (lf 3522857) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 125906229502117) (lf 5973352519) (lf 62129454243881)) (node (node (lf 14027071633) (lf 3318163) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 48933972369477) (lf 62129856929895)) (node (node (lf 119307280507029) (lf 1277980) (lf 119307280507029) (lf 119307280507029)) (lf 11879686313) (lf 68725987057749) (lf 1859763)) (node (lf 18144022470681) (lf 9224227823600260169882) (lf 1013431976714764496) (lf 1729453183732678752))) (node (node (node (lf 2751537157) (lf 3359031) (lf 2751537157) (lf 2751537157)) (lf 10846928735012546469922) (lf 1679437) (lf 7181459499)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (lf 59926672416811) (lf 990909030104334484) (lf 140203907735727)) (node (lf 10404368998033204142098) (lf 12282388627) (lf 139103322218709) (lf 8255135803)) (node (lf 10805813401) (lf 69823216705583) (lf 15772475619) (lf 3522821))) (node (node (node (lf 42333143932933) (lf 3211591) (lf 42333143932933) (lf 42333143932933)) (lf 1384489) (lf 15906611405) (lf 59930565189677)) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449485359) (lf 6510288921) (lf 70926084186161)) (node (lf 1279039888305635340) (lf 1499191) (lf 1576312652513886238) (lf 1711436586065690716)) (node (lf 12013854883) (lf 140200551866543) (lf 128108474179749) (lf 3277079))) (node (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (lf 92919941079177) (lf 132505178579089) (lf 130307900350637)) (node (node (lf 12282175639) (lf 3416479) (lf 12282175639) (lf 12282175639)) (lf 8781505959783715651750) (lf 16846135515) (lf 1085498367919587504)) (node (lf 4228112411) (lf 104465887019158) (lf 53332555735073) (lf 115457138711701987074490430)) (node (lf 29140078338053) (lf 55530505150469) (lf 108203214782563297027211302) (lf 3522845)))) (node (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 7047159817) (lf 7047258153)) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (lf 129205167038635) (lf 1531274456545771588) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 1474612) (lf 88520954912905) (lf 88520954912905)) (lf 16174686381) (lf 68725987057693) (lf 8523800631)) (node (lf 53328528777241) (lf 2072763) (lf 1013431976446263456) (lf 3227907))) (node (node (node (lf 2751668233) (lf 3506487) (lf 2751668233) (lf 2751668233)) (lf 100616656707747) (lf 7315497029) (lf 16846266603)) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (lf 59926672416781) (lf 14967054487) (lf 140203773452463)) (node (lf 120407060603027) (lf 1482805) (lf 139103053717709) (lf 16980598971)) (node (lf 123705863905425) (lf 11732696719070832476190) (lf 1876069) (lf 3162383))) (node (node (node (lf 95117487743109) (lf 3375433) (lf 95117487743109) (lf 95117487743109)) (lf 57728185999399) (lf 1712209) (lf 68727060930637)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 123709622493337) (lf 111225344864161882050265136)) (node (lf 14832345243) (lf 65425170161703) (lf 123710025195679) (lf 16980484317)) (node (lf 1351717) (lf 1564849) (lf 8707908163813707907236) (lf 3424537))) (node (node (node (lf 5435957261) (lf 3342675) (lf 5435957261) (lf 5435957261)) (lf 128104447402121) (lf 131955422757008) (lf 139104396091597)) (node (node (lf 819742003801809042) (lf 3539325) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695688745) (lf 14967070875) (lf 1085497268139327664)) (node (lf 6375858207) (lf 31339772813353) (lf 106389051217826615441096736) (lf 140204578693311)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 131407143526567) (lf 3326241))))) (node (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (lf 125906229436579) (lf 125358554259588) (lf 1071984270166769830)) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915957384) (lf 1745107) (lf 9298240007368016167116)) (node (node (lf 10330573015638421454856) (lf 3473791) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11215841098488869093392) (lf 53332555817045) (lf 1007699)) (node (lf 10671579287) (lf 1531963) (lf 123710025212121) (lf 140203706269886))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 12101532535098593296392) (lf 132506789388457)) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 121510599237829) (lf 13503584177088541573166)) (node (node (lf 972865490711134344) (lf 1867876) (lf 972865490711134344) (lf 972865490711134344)) (lf 16174686353) (lf 105180088500219139439820828) (lf 8389615723)) (node (lf 10625756950164884619280) (lf 2072749) (lf 6778806307) (lf 3326211))) (node (node (node (lf 83572548509828) (lf 3391803) (lf 83572548509828) (lf 83572548509828)) (lf 100617059360931) (lf 14027432133) (lf 16846250155)) (node (node (lf 117108257235077) (lf 3309933) (lf 117108257235077) (lf 117108257235077)) (lf 11611234469) (lf 118761350283414) (lf 1144045712696983726)) (node (lf 837756402579759250) (lf 20669964324) (lf 9298167940976811344028) (lf 16846119099)) (node (lf 2617548835) (lf 17114325179) (lf 13134568226422340206628) (lf 3326223))) (node (node (node (lf 918828892453707908) (lf 3539273) (lf 918828892453707908) (lf 918828892453707908)) (lf 89462576903014139050622984) (lf 7584096337) (lf 59930162339885)) (node (node (lf 1252017190694215698) (lf 3252619) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16040468655) (lf 6241869851) (lf 132507192107217)) (node (lf 8117288054694580748428) (lf 11437512781245968597014) (lf 14967070879) (lf 69826975227999)) (node (lf 55528357404707) (lf 5704884293) (lf 65428391780423) (lf 3195163)))) (node (node (node (node (lf 872488965) (lf 3424553) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 5436399685) (lf 7047274597)) (node (node (lf 10805715081) (lf 3211615) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 1728659) (lf 9298226494919463764140)) (node (node (lf 10330573028833030774792) (lf 3244417) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11879702697) (lf 51133398294557) (lf 2056403)) (node (lf 14966841503) (lf 1414197357163397146) (lf 123709890961617) (lf 70927023743073))) (node (node (node (lf 1140924421) (lf 3473717) (lf 1140924421) (lf 1140924421)) (lf 56628540153895) (lf 1925325) (lf 1925227)) (node (node (lf 12013723795) (lf 3506533) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 990910679573217476) (lf 132507192090799)) (node (node (lf 32437673631771) (lf 2080894) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 139103053766869) (lf 8523833435)) (node (lf 123705863954585) (lf 34638576148527) (lf 15504023779) (lf 3482023))) (node (node (node (lf 24740152582149) (lf 3309887) (lf 24740152582149) (lf 24740152582149)) (lf 819750800968704162) (lf 14832738501) (lf 68727060930667)) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (lf 8707655931444491223180) (lf 6510288981) (lf 70926084202545)) (node (lf 1286173) (lf 99517816152213) (lf 1826911) (lf 14020102025499227553884)) (node (lf 11476967587) (lf 17114325167) (lf 130307766132963) (lf 3490067))) (node (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (lf 89464347826477860678582280) (lf 12396716473473078755344) (lf 139104396091627)) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (lf 12819226791) (lf 104576584825608357357961242) (lf 132507057660081)) (node (lf 4228128799) (lf 100617327796375) (lf 1843297) (lf 115457138711704186634747966)) (node (lf 55528357437477) (lf 5704818693) (lf 108202919607636519910162470) (lf 3375389)))) (node (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 5436399625) (lf 7047274537)) (node (node (lf 14027202705) (lf 3342687) (lf 14027202705) (lf 14027202705)) (lf 129204361732267) (lf 12544200349672429731908) (lf 69826572574827)) (node (node (lf 88520954929289) (lf 1376296) (lf 88520954929289) (lf 88520954929289)) (lf 97318390276241) (lf 53332555767837) (lf 1728691)) (node (lf 53328528793629) (lf 1532085) (lf 8302034753247350751392) (lf 3162371))) (node (node (node (lf 22541666230281) (lf 3408183) (lf 22541666230281) (lf 22541666230281)) (lf 10847144907794660253730) (lf 5436448837) (lf 109412288176133265261609002)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (lf 24741897609229) (lf 990910679573102740) (lf 140203773485287)) (node (lf 10404369013426501148690) (lf 12550824099) (lf 123709890928797) (lf 17114833147)) (node (lf 10805813393) (lf 69823216705567) (lf 15504007331) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3227975) (lf 42334217805837) (lf 42334217805837)) (lf 31338833174565) (lf 14832738445) (lf 68726792478765)) (node (node (lf 7822230220957885309074) (lf 3441009) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3154468903) (lf 15101272277) (lf 62129722499121)) (node (lf 1279072873855819802) (lf 34638441930791) (lf 1576329145188302878) (lf 1711438235534458972)) (node (lf 15235080355) (lf 140200551833775) (lf 130307497435301) (lf 3326231))) (node (node (node (lf 1140957193) (lf 3178833) (lf 1140957193) (lf 1140957193)) (lf 128104447402149) (lf 132506252353681) (lf 139104396091621)) (node (node (lf 100615985488019) (lf 3441021) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 14832853147) (lf 8892402629997261095088)) (node (lf 6375596059) (lf 100617260679318) (lf 70925010313249) (lf 115457101795695841518534718)) (node (lf 55528894341157) (lf 55531042021381) (lf 131407277777095) (lf 3359007)))) (node (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 12101532535098593296452) (lf 7584161833)) (node (node (lf 5570224147) (lf 3490145) (lf 5570224147) (lf 5570224147)) (lf 102816082649251) (lf 1531274456747122756) (lf 69826572574767)) (node (node (lf 119307280490633) (lf 1490998) (lf 119307280490633) (lf 119307280490633)) (lf 132503030833297) (lf 68725718556749) (lf 7986798647)) (node (lf 53328528777233) (lf 1482925) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 3522871) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 5167947789) (lf 15906726059)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 11068262641749675245580) (lf 14564253847) (lf 1144046262788374758)) (node (lf 120409073885339) (lf 169328549208100) (lf 121510330736797) (lf 17114816747)) (node (lf 15100813465) (lf 11732696719070564040734) (lf 57731139264581) (lf 3211535))) (node (node (node (lf 112709673787525) (lf 3408201) (lf 112709673787525) (lf 112709673787525)) (lf 57727112241161) (lf 6510223437) (lf 68727060930605)) (node (node (lf 17044108140563) (lf 3359091) (lf 17044108140563) (lf 17044108140563)) (lf 7449600047) (lf 123159866671256) (lf 111225898279995991998988336)) (node (lf 10805813397) (lf 65424633159703) (lf 17114603743) (lf 139105000063196)) (node (lf 24741763391523) (lf 1564833) (lf 1044961022799544484) (lf 3473689))) (node (node (node (lf 2214731785) (lf 3375445) (lf 2214731785) (lf 2214731785)) (lf 128104447385737) (lf 1728595) (lf 132507057627309)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 26941055115281) (lf 14698569883) (lf 1007735)) (node (lf 86441664369572614550798358) (lf 31339772813337) (lf 106390194929471084095537184) (lf 140203773386943)) (node (lf 95119098552483) (lf 125908377182341) (lf 131407143297191) (lf 3359011))))) (node (node (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 9731940489) (lf 3539285) (lf 9731940489) (lf 9731940489)) (lf 1044931881915941000) (lf 14698586323) (lf 9298240007368016167084)) (node (node (lf 10330573028833030774806) (lf 3506559) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 11216124826914795126800) (lf 68725987057755) (lf 811091)) (node (lf 12819095707) (lf 34638576050203) (lf 123710025212113) (lf 1148555359906676926))) (node (node (node (lf 7231862348606289805445) (lf 3375413) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 12101532535098593280008) (lf 131957033582820)) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (lf 1053944579064430763) (lf 121510599237781) (lf 13503584176538450182190)) (node (node (lf 972865490711117960) (lf 1884262) (lf 972865490711117960) (lf 972865490711117960)) (lf 8855234388183685070992) (lf 123709890978005) (lf 8389615707)) (node (lf 10805829789) (lf 2072733) (lf 7181492323) (lf 3350935))) (node (node (node (lf 92368641532036) (lf 3440955) (lf 92368641532036) (lf 92368641532036)) (lf 127005338427555) (lf 14832771277) (lf 9224444023324234498218)) (node (node (lf 117110136316053) (lf 3211631) (lf 117110136316053) (lf 117110136316053)) (lf 15906218155) (lf 122060287819926) (lf 1974385)) (node (lf 981871590655615122) (lf 169328549208100) (lf 9298167940976811278492) (lf 2072701)) (node (lf 2886000675) (lf 12819292335) (lf 13134550210374361710628) (lf 3457297))) (node (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (lf 89464347826477860678582308) (lf 6510223377) (lf 68726792233005)) (node (node (lf 1252030385236402194) (lf 3277175) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11745452199) (lf 6376087635) (lf 132507192107185)) (node (lf 1302559) (lf 11437512784544503480342) (lf 140202699612319) (lf 69826975227967)) (node (lf 55528894275619) (lf 6778626117) (lf 65427854647335) (lf 3244315)))) (node (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 7047012421) (lf 57731273498665)) (node (node (lf 11879456905) (lf 3244383) (lf 11879456905) (lf 11879456905)) (lf 58827831877675) (lf 14698569875) (lf 9298240007367613317292)) (node (node (lf 88520954929301) (lf 3277185) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 68725718605853) (lf 2056371)) (node (lf 8191210140627843104918) (lf 12819325099) (lf 123709890961569) (lf 70926889525345))) (node (node (node (lf 22541666164741) (lf 3506485) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 1925339) (lf 7315742763)) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (lf 26941055131685) (lf 990910679573217428) (lf 140203907735783)) (node (lf 32437539397651) (lf 12550856883) (lf 121510733455517) (lf 8523833403)) (node (lf 15100813471) (lf 34638576148511) (lf 15772459235) (lf 3490053))) (node (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (lf 1035923583082487970) (lf 15906480325) (lf 62129722712109)) (node (node (lf 117110136283269) (lf 3342703) (lf 117110136283269) (lf 117110136283269)) (lf 1433647) (lf 53332287332377) (lf 62129856716849)) (node (lf 18143888236557) (lf 12148056213) (lf 69825498701915) (lf 1711438235534573676)) (node (lf 12013838499) (lf 17114325151) (lf 130307497681061) (lf 3211543))) (node (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (lf 89464347826477860678565896) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 14967087323) (lf 132506789224625)) (node (lf 6375612447) (lf 105015642742935) (lf 53332690051105) (lf 115457138711704186634616894)) (node (lf 29139809902597) (lf 6778560517) (lf 108203214755541699262988326) (lf 3391773)))) (node (node (node (node (lf 10000343173) (lf 3375405) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 5973254153) (lf 7584161893)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102815948431523) (lf 1531274456747122770) (lf 62129856929839)) (node (node (lf 119307817394327) (lf 1409068) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833321) (lf 68725987057741) (lf 137454121795762)) (node (lf 53328528793625) (lf 1532077) (lf 1013431976714764448) (lf 3187075))) (node (node (node (lf 1677860873) (lf 3424567) (lf 1677860873) (lf 1677860873)) (lf 10847144912193109418018) (lf 6241787981) (lf 16040960235)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 59926403964941) (lf 14564352151) (lf 131407411994799)) (node (lf 87421711769747) (lf 12550824083) (lf 139103322218701) (lf 16980599019)) (node (lf 15100813469) (lf 69823216672815) (lf 15772442787) (lf 3178765))) (node (node (node (lf 9887797112474236461060) (lf 3260743) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241189) (lf 15906480269) (lf 68727060930661)) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468971) (lf 14564368537) (lf 111225898279995991999184976)) (node (lf 1279072873654468620) (lf 65425170178103) (lf 15101321435) (lf 16980599021)) (node (lf 12013887651) (lf 140200551833759) (lf 1062977070778040516) (lf 3375385))) (node (node (node (lf 2214731789) (lf 3227987) (lf 2214731789) (lf 2214731789)) (lf 97318121824393) (lf 131956429430988) (lf 132507057823949)) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (lf 26941189365801) (lf 14967070931) (lf 1085498367919390896)) (node (lf 4228112407) (lf 104465886920854) (lf 70925010214945) (lf 140204578824415)) (node (lf 55528357404677) (lf 125908377247941) (lf 131407277777063) (lf 3178785)))) (node (node (node (node (lf 13221601413) (lf 3359023) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 12101460473105837752328) (lf 132506789404901)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (lf 129204361715875) (lf 121510599237843) (lf 69826438324327)) (node (node (lf 720660063086346376) (lf 1523770) (lf 720660063086346376) (lf 720660063086346376)) (lf 11879653521) (lf 51132995575837) (lf 1684415537855905846)) (node (lf 53328528744465) (lf 1482909) (lf 1859683) (lf 3260675))) (node (node (node (lf 92918464454789) (lf 3227961) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 7315628109) (lf 16040943843)) (node (node (lf 86321931657349) (lf 3441003) (lf 86321931657349) (lf 86321931657349)) (lf 11068532859376786292772) (lf 14966907031) (lf 1080995317913796782)) (node (lf 102815008776339) (lf 169328549208100) (lf 139103053717661) (lf 17114816731)) (node (lf 15100813457) (lf 12819325111) (lf 59930162520101) (lf 3244303))) (node (node (node (lf 112711552868493) (lf 3424585) (lf 112711552868493) (lf 112711552868493)) (lf 31339370061861) (lf 7583965261) (lf 62129722466349)) (node (node (lf 30238247673875) (lf 3424627) (lf 30238247673875) (lf 30238247673875)) (lf 91277957943850287122169894) (lf 1794139) (lf 111225898279995991730552880)) (node (lf 121506572181645) (lf 11437260579666835849238) (lf 15101321375) (lf 2089087)) (node (lf 29139809902627) (lf 1450145) (lf 1062975421309026468) (lf 3490073))) (node (node (node (lf 3288473609) (lf 3391829) (lf 3288473609) (lf 3288473609)) (lf 792726454291169416) (lf 6107603027) (lf 139104127590605)) (node (node (lf 31338296188937) (lf 3383707) (lf 31338296188937) (lf 31338296188937)) (lf 62125695672361) (lf 16846119067) (lf 974947)) (node (lf 10805829783) (lf 31339772715033) (lf 106390194929471084095471648) (lf 140204511707358)) (node (lf 99517145063587) (lf 125358554316997) (lf 1071984270166999238) (lf 3457315))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca56ec02101ad2b6e27884ef09812b661e483c700e12b5e3d4833e936b0c7c4da4ad58f0a1e0c387864106e2090c35f4ad387aa0f5c03849bf8086025a442c885137e1d52568c4650dc1152e12086bb0c0115162a5842b0a892b3e3808aba959b1dcc1a0482b86420f823b9c82b0ee61d42565c0db0a9a130a564c5ad0b5e1b12563c64305490a5e14b81d8958b1c8c3c5876e958723ac3ca80009583037c0844abf8d5e17fa55ec67b0eb9046e04680170236011255dc341157325c424b4ab7890a12ca55ac7291567146c3a8487190e210a2558c3411052040a557c1f10c3209ba556c5a10c1e28c453485c4955704344148340955314b428049bd86ea0dcc17689bc954f0d44552c71509612a8e00d8044954322ac2e245e98c220fb455085ef0bd208bc349893e9543169c2d4893e953f144c24b4a9d8e0a125a54dc0e101be251a54cc22106e9299e1f58a669373036c2a684c8901f26e44074a978ea62a564e684968aef1f6442e810d0aee1092549c74f0633262c370430986320c240384933860a24cc0344a919156170a4e5c19b0b0522ae4e588aa94e3134c5384a8f89a6294a3efc9bf0fbd1f8632b874e8fb723a43ed47b58f6a1f82546c73512591ef63de8068951724d442e4a8983e20e0419ec33d10520432543c4d7095929ae0ec83ab14d52a164a1834495070eac1f04a7f8e1a29fa540c70d09b629fe2ce8a7d888a12b23d6c7ad101d29ee1a78a7981da02c2170c2e1054d29de1218370901b23a44064a7588a2177a539c61f0bb129c6232858294df101c3014a6d81ee0dd2435c86b085129ae144838894d3229c4054a678b42170a532c0f30989298e1f586170b95298628a8a5894bf19642e24a5d8b8e1c1c24c4a59899a296252dc54d0af529661f5849c94af03cc1b94a538336294a52ac4d114a700ec0864a518c421762527c3210df5293608a827e949708ec1b84a4987ee177a445c1eb04dd21b644587a188521e844364a4784520eb41b04a4585ce07441554a43913e1f7a3d4c82b105a1ea43d688f5115629063a987030b89286e2d68621143528fe5138211147b0a0c2ec85dd089e006c200496b835a25aa51dc61d08ca109251cc0f306e928de38e822d06c127c6394878907621c6c4f8874e946b18841404a338b8a1c0c3a74a318c1e08b41334a29845a1854135421f8a5a28a210dc21b000a087a517c1b9145b0c7c1f0484b8f82232c4254a2b87ee12b2514c4870965289e10883fd0bb9289639a85ad0d6a19c430087810c8e176411e8241078a082c1514a238d5216cc2ff4a218aae122c2604a1f81de01c24b9c9731085287624384ac943708042ec48fd91fa23fc4134a19929a23ba50bc30f00e1285633585af0bad284e06284b090cf0c9418880708f2f1e5c4338428942323b43cc4a0f88d61b82506c7230e9d282e1a289550e9d1dce47488f48ee31dcc37e877094131cbc1c44a0792860cfa502c91b03e224924e6c8f5110323a444047b1905620bc3d487b111ea22144e64a0386260f0a500c71b07620d8a4ffc321050d27f6176828493f71a6436b49f98b6217624fbc86908511fc63d887f093eb15743c149f383fa07621e1c1fd04fd0f061e083c293e31dbc4f7c98311dd27b61e683cf00e127ae14281cb050d27a63c785130b05279e1df837293cb08fc03849e38b42270a4f0c9710931277e4b8834493bb16b42eb49db8d0217623f7c8f30fdd276633a85d893af113c226875c93ab1cd43ae48579196215a4e9c7410725274639186630e9d273e3948750939b126c3828750936f0b0c4db874e9397236447b49c984760cc41ba49c787961e024e2c3431387250c2e343c3878601c24e0c23f078e0dda4dfc89f11f126f60c0807093770c3411f828493731eb441647f38f6a1fca4dbc8f71037236440d49b5861a01c24d9c8d3114f23cc45349b1890e12ba4d7c51b02b126b6290875293571f3c3f2c8ed0fc926a64d4882a934b02f44d249a991d220624d3c20b04fd269624480b0915323a445449a386421bca4d0c76b133f260c44b499d8e2617724cdc94d101126661d8876e932f041c419c83311fe1f5a4cac06908521ef4476886889431c4425085dc932714d425749918a6612ba44ec89f1139263e2be88f191e223cc44c498d890a13124c5c95111a526264c188d0916b23a445a483d8f6a20f24c3c3fd0bbd2616094838a930723fc47e49818e761c5a4bfc5ad0c421802055c185015603ea4bec903106f23a441b48318f6a20c24bdc485098125e60848829905223cc3ec49778c921d3a4bac3cb0f0525ce47f88ee92e3254c417496f816e1224257496d8a421d424b5c1bb00e1237646e870890b30c840d583e08f8b21643d3c0690f4e1f124b4c51b0af9259e094818e92cb07a419f496383ea0cfa4b0c1d104a1257e0d781bf00e1257633c82130bb1256e0f8833e92b31d4c4abc34112ab24ec47a49538f6222124a8c8f311e1253e2478716916323fc458494d91fe20ca4a5c62506460a1c04886fa929305640aa8051025e04b44a3c00100d21e6447687bc8f3b00043cdc79d0f3525162e28943905a250646c88aa90ff23cc43f493f800210a43cd88e510d524f6299875c92771ea441549398e521d3a49bc47506461be249ac8f3105124ce3dd88eb104124c6118869b0bd524be23085190b05) (ReplayFast.packedGroup 6 0xbc4454bcd83ba089413348ed86c223b41b14bcb8aba16625e4c5b10bbd2f1e13781c504d92f1611b826c97870ebc1b14bc186520f2c1b84bbf8a9a1dba5dec3e30bbd2eee33a875c97730bf41374a9984d6036c54c4bb7806a06640864bb587720edc3de41e183c217125aec19d0b051a5e3708b5d08d61ef2282c7990f3a1ef434b886a886f14142be4435886e10d424e451188761272230c4610a2215e25d9c79910052ec623f81310a1a13842764baf89c2154a5d6c88d0aa52e363978ba9171a041a270c47f09c2125a5d5c47f0a0a153c2764a119422039a5c6c72f02f22e325d4c16d02de1dba57ccaf903452e9e397855117192d7637086d908c22d725d2c72f07662e8e34e876c9743056424e804b07c6009a5cfc6910c012e762a887c493c70fac4f1834496ff07c45bf4b9b87020d025ccc22116712e5e2a68b958d321c643b54b9385fe2d2a367c5810d9e1dc2325c64b1723168c2e24b8f88fe141424b4b8d876a1dba5c5c1290a9a14025c4c9890db12e1e097838c970307a41c08347105a206c4178b4305860afc02a805117011e5e3cb87b6970b036c1bc4b83905a1eb45a04b81851a0a2c147886b10e21e743d38481025e03743df4b7f89a22d525bec347105229525a9c64f16a52dee437882c96f3168430785c496ef229c42e4b75915e171a5b9c67f0ce210c25b8c1ed0b892dbe194826d04420dd45b6c0db02112dae31b86be96d3133c5b3c515092d2d96176824e96c71cbc5ac4b6187d6171a5afc46708ba2d225aec69510a12d6e2d6886110e61b8436f86490d22175c2ff83e3080e10725acc7190d321db25abc5a10bdd2d5630d83eb14b92d4e32f8b4896a327d44914b4f830e06342804b4d874e244a5a5c3a5122d2d262a7855113292d1e01a819f02192d0601d8b408b530a342d481c8968b120406f80a096870bf402782c2968318741374b3f8902125a59ec71b04521a74064c36112fa1db205cc0c90172002259dc65914c51f7643087dc958711844ca4aa98986122c2184001800229e640a8292944b0a3c49f4a0b813604cc4d580e493ef0ec438d837f140223b41b049d38076134c51d48ed845223b247fc8910aa523ae01d88ea91e70a2c4a348ed844a2a6a475c10910662802474c3ed0939239e17f86e091cb1b8440688d491c708940ee826a8f8b1f1420448e18bba1764227840091bf01ac19347bb809e119c3dd48d983da09ba46bc71b06c1232e38684ae91931ad42d9864691870d8c460c341117f24d441a48bd8e8a140245dc5af0e2d22de19783d113a5200619b8800914702dc53c489f88a6113c259413f866e1224074813f0161224e38684b091131c542594801866a00220fdcac30f3a2004435866103f517a638e85e890f7188451248798e52282a427c73915511e9642787a4900f213c40347fb909e1fea3f5c84f0fd51f5642787d48853224c2144069912601a2000c89300011e7e465879e90ef232c464471f91ca1c7a241c8e5090520fe472883e900b239440247d191ca1f4242ac8e510a9214647689f68f3323b43cc47b391d61eca3f1c8eb0fc5004e428801290272144409481d90a220723ffc8e90ffd217e474885e8f9723cc3e5484591e621123dfc89f0f7d1eee44f87ba8f47227c3d14863913e218a3e6c8d90f99110e46c84428f8723643e1408591b202123d5c8d90f5521ce46c88d690df236445b486191b221823fec8ff0ff913b647f84ec85bf23fc16f41c991fe07220bec8ff02f9028647f80a08e3f238c38f481f91ce1c7a384c8e10e111ffe46f87088c6b22fc31a47fd917618d23fac8c30c691f3646086348f9722f431a45ab914616aa276c88909d9120e43b84828f9321ec24147c790f2120a221c873088510a6437842885bf207c16f41c98ffa07223e1c7ff039105f63fa817c81431f2c05047bf8f9a0282042c7c701091eee3e4808480d31f0c03447b38f7601a23d7c7bf00d1004e3d980128f571eac00947a38f5e004a000c7a300011e7e3cf80008f4b1e9400045e987ca17a22bbc4d30aed294e2668a52950314c45404a7f8a6229fa498c71d1261176e31085da9553121c554496185ce2582563c2eb158d2ce62d085ea966f2a743a84b3587960f82599c55d0b2d1f063e080689423000450887ce966314845664b2f84820bca3ccc79900012cb601f827e9657010c5014b29845a09aa593c54d0f0d2c9647a874e909321444244b238716209c421c8ff10852c862d881d8963f23d43a94b1d81ee0dca3cac00103f61e54475880091bb23fc46e4b1b89b21672185c31d061601c258cc0010b561e9442788a2962f03a424780b0962b0a640ec479b826600043cd87e690d310a4351886911da231a22ac043137e049c22a801d00c92c4e2a684c0962303e41b94b0f8e1e1e0a586cad50f0608fc585c70f06e12c2635986f6952b2a543a84b078d561e02582c44708a61bda581c32508ea1bda580c1d515ff074c38b4afd8d5e1bca57ccaf900d12bee03481a115f31eec47587f695ef19e410585e095eb1ad43c0484b8e461d421ddc3bb109601a23e0c8cb0f812bce33e86f695e305342a44aef8d562bb633786f695d703a40904ae98686203c1334ae781da130a2edc20b0b5a176a572c28f07112b8e00d85dc93cb0dcc1b880ef13c92b86079812095bf08fc1b847738e46)) (q (ReplayFast.packedGroup 6 0x2269cc53d0a5e10c269bc4b1095e0f8c28185c31a6b22ac3aa4d33896212bc226840291e3066c28d858311e21d521eac23f07aa0dc2689c657183a344a698c28100320a12697c315007e34b6104828694970cc45254d2b8e2212ca694c729152d349e2678d258a2633ca691c211050d348622786fa9a3f195c61248858a42221424b4d1d8a422a5265ac657196a344a679ccf30689346e1d88b629a3312bc5b4c0bd0011277e4ef8b689a2f0f2c1b883e1047e069a68ac3cd0d661e02689c6571a1d344638d8bb50f7a15443b74d0f8b42182c2e24d0d8c921bea07ac33301e9342638c8d0881eb2b6407a80709a1701c44f683e103061e0a3efc7df0209342634c88ef11623412683c3b106cd34162d0860b0bd503d607a83728fd31f043f4899502661cc41c54d0380620432148c86b05221eba4c8c4d5132134062ac873f0f0533fe2d986a90c0d33f61e4856a99f70cc4124837499f3011c0924cf78242005c0924cf58bf2102a679c82f1276254c47a8b3699e30a04047828299df146c4c74ab38e462aca536c33314d933b61088201001133ae2818aba99d3121426a85331871339e3948b23067d339633d866d0861338e01d84d30219338617482ed03b12f4639f8bd094eb115c53a4cdf953a1d32392c7250ca21d3a66ec4990e0e170a66dc4650af12f662d18bd899b30c7c1868ad900e2335e077837699ab03cc669c4d713192a8655089d0994b143c6524cd18a12153c2bc4ccf8d760f343c04ccd900a1eba665c2d305a217aa664c1e70f39331e30f89dc998b07c42e54be98c3e2fa20d3c1b5034d330e190828099831aa42d98600997f03a408f41a7834e01c265ec5ad0cf2082c2ec4cbb862e1bca65cc7250caa1d3a65bc19107c132d64558a0c928f08a41128946932714d44c981b7095a16740658445080532ce18d86790bae176437d8215088a1002658c94d11620d942f780db080e131262ec37f18b932be176824c995b1dbc4cf857c97132e243b640c98e36180c2ff82210d220322655c95110152dde4f78b58883b170c5bb841c95231d543838a90995316b42d88250994f141c652c7270ea1328e3a8874f087e141c4354ca18e9a262c06c4c9f88ca146c18c4c9d85fe0c62557c1f1155e326e4058c99926a0cfa587c17f03062c3a18cc3190ea9325e32e87549573255c3a883410e0a2ae25bfc38103e20d1c417882d12a625045bf4c958f122832649c6130d361b7a648c64d0e4a1d3a647c69d0d2a26524c7c98f0ea1323647887509917005c01082829913006c0128282990f119430880d8990b066c4b44bfb97f6109a5fbc4650a261c8c3a688f511ee23e44408873113a1b5c5fb85830d3a1a540cb8c129907195c30b8a9299031d34478857898ff1c445324c7d818e2a9a587cb0f06e51c26198824906f1170638488dd106221f44778345093617043a94c7b8b6217742ec867f080116062328580932f265c1b14c79814603ea62dcc5b0bad1ede3d987b700ad31de25e860298e31cac6384c75890a12b2639c69916b21dc43958b4898e31cb44ca4c6f96921f141f3841c98db00a42124c6b8b661c5a634c0c50962319e00d812298cb14b42574c638e5a1daa630c8b512061daa561c46b1585317e38385c896f307c45bc4c5d8e0223b262dc025080127ee4148a8e81b31e344fd40d581aa000c06c483386ca20cc0844c5985fe2d0262bc8dd104d315601085dc98a7121438b497d92fa2d62628c203042a002250cca1906c9313e1a88aa7188f0cb41958c46989b16b43014c4b8e2a12ba624ca8d1775276631289d8988f0ff40044c458ffe23d2621c4cf06fa31066158a9e942f0bb41778780854b0b9c0e882a486470c8c50b4c3f926a0d0261ec32906e1279e19789e6987705fc07d4c39895a12bc61bc023080530d60e9824c9867149c2ac8596805f00bc0864a1f95b20dc41b9824b143d2f963298be498630ca41ba4c2f81e62632616c33106660022556c1ed05fe19645564af38d6615744af859a863b0c742398af2981b0dfc6064c2b910e30a64188340984f1dac4c4c9890dad30965068c2393161b62610c7db113528a64b281e9105a1eb45144c1f9812198c60ec94111ee1d3a60dc74f13161b5a60cc65703e2305e3a78c1592aa0cfa609c4cd093a2e3c608c3e51329303e2908beb12d9303601d86150e3a08b451488e306ca09b40f58c0b85fa2a6a5cdcb9b12aa273a604c66316e1301e177824c980b170c383849498070e2c04d8389071618bc600c1330fd621c25ffc65d05fe2a4a4d0c9a10af12ff6194835097f721844414bf9865a0cac0044bf7899e11ac0cf89e897eb04b40c98154973b1344232819b13d128ee232861d0e9a23d447b88f910be21cc44e8a3b0dc21b5c2bc82fb06061a645ce4bf3899e2a7a5f8c3af075a1eba5f7c48f17db0cb438b4bab82622eaa5f5c8f5110212725f4c5ad12b92f9e240849897cb168c5b848c7918e1a8a5f1c2d1060d0b6e16d82d304cd25b6394896c97c305ac0844bdf85a621a25eec5a30b852f0e0708bc297b71aac39e877e97b321ac2d2879c974721445da8ba3132923162da82490c0120961d8876c860f01a441283068cd319a421488c497af1f94099486d8d2a1db2292c86d0a492f561e5837297a705c41c541e18b4a07825e8c48b0e2d2f3e01b810c9117) (ReplayFast.packedGroup 6 0x4f445e4d7d8e22175a6bbca8d1ae714b43ae4d358086047a5d1c71b174528a61bd8a2888cf00dc2334d1f86fa230a4c8c37b12b51a3e24289908d0f1a1c216868e8d2f1e3434b4c738f1a31ca476c37f11d91b3e3c686ce88cf134c2334c258c1a34d24cbc37d132d2ec63c48c248e671ccc5d84cbd8f12347a63dc61f19792df61c08b7c8f77001463d419d833a1eea65ac7891969324e17d8c92961f0f5c5874bab8e662eaa6b8c3151aed299e3068a669a0f1c6c6834a738b5a29ca451c48d1145331e6b88914919319d466347dd8e7a232209fc0b7027d119e233819f084a1f740854d2f8f1e1d52644c8ab0ea531be1f781f90b8d30be0908123011a011a5fbc44508f52d4e24289209043168430685c48d7b132c26984cd122230bc49040ff8f1a03fc48f83991226066c2698465073624ac3918c8c88c302ec48940ff90421cbc48d8d5d1ae2245423089250f1a1b1c3af80fd0ade249c35e87190d322e541108909120e24144188863113a21bc4398b5309a61194308858101b217ac07f86490b3e2ef42134b5383b60d12468c6110bd5208648d8d5d1ae2245423089250f1a1b1c3af80fd0a9a15bc35e823b1042084463748219ae224546ae878d1236118449280fd0ebe1b1c2b786bd047e15344108d67081635a2410cd71122a35743c6891b08c2249407e875f0d8e15bc35e823b0442249c34c87190aa21534039831f19120a1c304846517ee167c2f588b1116a234448180d90dbe2e943d9882116a60c125fbc0fd0ebe357448d854d1ae224542308925063e1b1c2b7878d0d7a08ec644828719ea354c0048d6908ca18240398221124e1a6438c872f17ee12141fe87170bbe192431d80d911a222c44c185eb174a169c5a4843308621ce46c04bf79ae224546ae856d0f1a246c230892501fa1d7c363856f0d7a08ec2a6831f19120a1c67a8d5300121194269860900e608fc493871912421374260847d09162fdc2ef83e3003e0fec24c8477086221f444080970c5a260c44d8191034e2e942c189130a322d225fbc4d30f1a19245b98bf71255322601f8c6f8816354c00446bd924e0e14363875f0d7a0cc452582010b620eac0ec8b6305122424456c84914111af6536800904222cb456c837701f20dc403887130d7a22b2596c31f165922b6108830d078e0bcc13f801b0bbe18f416382a88d7b084436186bd061a18dc13f801b0bbd15be12185ad0c4235cc53689bb0c02002467686c1191218dc2f0446181fa119430b84610a9a22b42f182431a0a247c52c8917062615ba52cc65903ea154430b846509a61e346978d7d0dae1b8434e830114b231ba6becd7b11b534be39786590d2a168c325828f0ffa229252cc1f51af621922b7c0fd08ca185c2a688ad048629b4269878d0d8e1d7c1cb891f0e5e15bc0048331149616d40fe8a0307560f1c0ec802905120a643608607080e35fa2b7c2431af203e406d861708ca134c1048d7704fe2b6403880290036005c00a83710e261c546c18607080e12f421284b110ca24843da8a590ade0412456c5bb0d8e249c20586271ad6354c4dd8917062635d411d8d691a5e0022230c78d115a1182630c0cb001122b62698907113a16040cd8913074635f40fa891688c322b430b846509a61e34630891706260e5c48f872f172a249c121846107562b641b587710d2229b46bb80090b6a07f4501860703b200a420382891aff109442d8843141111863c68397123e1cbc5ca892704860c4c30b846509a60dc452587130e2a0ccc004820904fe00a401f801b002e0054230870101f201c46bf86071b071a4417582cd074a19246c0cc1b125535fe20384bd084a12c442e892110fe356e1f5849888c31e343978b95124e1194269876b174e1a443038407097a1094258885d10be248443f889b08c22e3c6ad858098c3185c2328d6b124e090c630891f1a0b0efc197837098c319640fa84d30f1a341463085809a0b07d46bd88a098c3066c4898879074e24aa456c61708ca134c3c68c61122e07d432c8d6b124e090c1bb837513ce0eac56c871306620ccc48f831f00121cbc01f827f0042009468286910c0e101c6be876f0dfe10742e283eb115a248444e8ab70a0615e26bec9091af720c41a24d0593121dc2630c78d13ce247c3978d790442090c49387190d3231846824d79862629b41bb837515b20cc40048d7784122cb26bacd31050207f40044d73949608046788ad8989b18846264d718702246a6b7c657141935b607c83769a5f34bc6b34d698e2a0db426449bb937608fc1868d6900320a026b5c6591a1e26cc06c4c8d8a3632342c14d6980da01144dd4d6795b22c440384d6599e201141414d638e2a1302687c1f50cb2343a6b0c31f007e0a1a6afc2cd072e0aaa6aec91b06fa24726adc19f191d356600280171916008c14385dd05c616b41284d5793de2d8a6aac5b5047a18025abc60d16ad354e24680f70991267600b801b133a0d426a8c3e707de24fa6a7c37503120dc26a6c0230801352e391878b0ed52fee1f58c048c6b1a4c147863494b30fac2328bfb14b1352600d827e9a8f19640fa8a851a1d351626984650f1e23c2602c75311ea22044548c049a8707d41a24d418c2e0fac44088a919b92afe55f86af09721dfa69ac5131a6a299a69fc54d0afd34f62448d3b0e2a0d4269dc1ff041a))) (q (q (ReplayFast.packedGroup 6 0x1dce4a085c28ecb16b46768a3f1ac91d8638084d1092d1b3e0488095050910863b0842109aa215449144218d9e140c3b9876512521084492833b140a1d842488b530e36247438c89270702186c01d8855124614c429384310d520cfc64d87a9105a0bd432486630f5a1bdc581891704d6161c11084c301f22b64038829505e5215636785030ee6108419d8a0507021e2c38446cf884224943b0849116a61d9430d8773067628141c086cf0996135449188298c3600ec1c086ff068620bc4168a430f5a25045a38109021a09bc1358c0902d62f8a27cc4f90e2d1dce2108925067628143b0849116a60e0449588291bbe14cc3b989229053186c1c083a50d9e245c26a83a712ca248c4fd89128ecb108449283810dfa1d943c48c188ee720a45474765884224ac492833b140a0e045038df316951b3e37f86cf09591c263b9833e8dab16cc3a18d7e8d9f0f8c4e244218ec20e0438c86fd124e1c2448f89790842140c36789290c3e1b54416893b0f5a23d44e787530f1619244918a730a62149c0ed84310076330435482211bd21bca36ac965067e245c0ed8de08d9f10842818709123e25e41c087890d93255c4e744218ec212445a9871b123a1c64493838101fa0cec01d86cf1246135463a84af07fa10844948de7032206dc0df8ab101a2036c199895f15b2092c1bc442187021d84384891f12f21b3c49184d5068224ec47a882d0f5a20bc4318827130631d41fb83fd07c600ec38c89270b5a1c6c48e86fd0f1218743a7865d122e1d942e986d5080e17e42108c2d0d9206444af8ab1078e2e1236ac4d5131a288407b8431185a00241248b148d93187422d84690d921b542ca8bc704da15343b883b5076637423b2c6490c3a16b42ec81db193609ac36a822114de1082367c76109222d4c01d89790e32249c2d683810dfa1e2c26988550c12187c494846517fe245c36786490eca1d9e1f18427185221923b2c4b30bbe080c10a8dcb08c20022367c46509a61e2c01d86fd1476306c5068a930a2e141c3b287670d2a1a7447788f9060626544c1889d032e1b3a42ac9790f161c2448f8719124e16b41c088f11c0a134c4bc878b00761c2448f8719124e16b41c086fd122e07a419f882f1276218c47a89cf19721d3c651864910aa175c20483e3083e15cc5554e05925219e42ec81db067e24ec47a8ab51c0123c64bc878b0e32249c2d683810dfa00ec269861d08ca2ffc48b8e050c9223c2702c5d70bb20f8c0ed8e03884e2a2e545833e91e323c4700c3a3122525e63b08491070224ac4bc85331bbe248c6ffc9fb068125e638c89270ec20e046ff8929007618746ff8979125137fe4648bbb1bfb0fdc6fdc7370e7210c24bcc3a5122e07a417f8c9a8e131c6449385ad0ec212445a9871b123a0e0437e83bf065e1c5c39d87430e8a24ac21883f70e12140c29884531246175c30f8341125224ec47a878d0ea11c261fb85ad070212b425984cb09aa248c01d8dcb1226032c05d800914921c2448b80db03d225e419f4df9844220b43d6826a9bef1bfc0f886190cae25164a2834298ef31dc1ba4a99953204223b0c761124137ce37f8df29beb2dfc49047618ec224ac5a5876112561c6449383810e0207a41a1882f1bea254c17f8b7f1252249446484d107c612626fac1e90ec224ac38c892707021c04417882d12a61eb45bf892509a22d0424c892907c623226f9c6590c322dc26f8c9171bdf0e944954ded959e1fee28a8b4c8ec31c6c1c086fd0682209c417884314861fec3b0803b09a229540848acf02d6142c290891313560e2c6f5c399123d26ae04d81331356039a6f4c2f504c9379e30f85970b3a157c2ab846f086219ac35488670de51fee3fd8b7f12491fee38c89270b5a0e041a0893b11ea212c2858a0d087e192437e8b310e0220bc4a98bf310c6290c01d84d114aa042424c816b07c6175c49386090c3e24a4648887110a21fec42981a30812020c2124ce98d1e33a401189d714fe05760ae80d09937326c1374de5895e378e0118c2c9bc319e4539482990520d0a6efc921122614fc4954ddd8a5a376e29d843096bb1a543e6446b88d62d726ecc0fb099136fe26b8dbe9943119430885130e461e3c6504dd78a262ae26eac65b0a461d526e9c65d0e9d1b2e365826e9ba3333411b497d92fa37026e7c395123d27361f58657092a27343a641d183a209326e6c39b123d372e0cd8aaa9b9308b41af4dc789ae25ea6e2c0db0991370e0f8837b04d537061bd8a369b7f031c6274dbd8c4a083c6614dbb86f625926dcc0df06c936de0f88a0716f136d61168ae89b6720b449d894111ea28ca6d8c24906e136be1bd891c9b5b20a40834dab95961dba14bc23d052d36a649289290cae24aa524c2030d0629226d3c6730d0610c26d2c6570b95368e37e874e91af0ec446b4da18f32200c11b4d9f88ca2ffa5cdc5131735367637c84490de5366e0fa8ce69b33144c6c74d978a2612724dbc66303da26da6cac76f05ba1daa466c0691199364e3318bfa960f1cf45834cdf90fe254466f4d918c121bca6c7c66303ea362a6c6c66b0bb1362e394834512aa1d4a6c4c55d0b3602444f64d878aba2b9e2468ae69b0b1f043e980e69b0707bc0ef879c9b03157426c8596852f0cd42da81fd052d236630d88d8973f08845cf4d7f853619bc3548646827b) (ReplayFast.packedGroup 6 0x245a182ca5f1256178c1ae8253084203f437e835304860f2c38f881f14da0dc41bb882310ae1d9438780db0812249441489291b52119430b878f1526368c60d846711f60b4c41889630609297e1ae873510f624941a0882d1282297c49483210c461abc57e877f1703158c6724a5f8dfe185c1d2891703ea297a43dc735074e121443d85ad0bce1c5c218839b0ac6213c3c18187170137d639e88ba9bd318842d68a27081934e64a185c898931cf439f8430960731042ee4af3985a121453f88bb1a722ada4dcc929090a102c4dc4a7f87fa0fdc6168717117616c421880090ac6354a4dcc4d3068220bc521889d020e26e42c0440d985a1c5a1c8c48d0e2d0d7648a840d07220d746748a7f0a061d1c19d86fd124a281457983cb13da247438e8927067e24ec47a87530c9236a43578b0295e7140c680855d13ea1e1439e84310a62111c4908acf1bee132c579892894ff1034674835d14fe0f34492895f166613546fa4a7f881a33a4680835d124a15744fa87850e7a10c46fa870d0aba135453f8c490d76257a2b9c73d0ae50d762068ce90e0237a4705873d0e7e10c41ae877b079a27b44af84710b32166c28184cb15750d762068ce91c160d044178a430e1a0d742ae8e0f1891384617783709c1f132c205803b1c1b2db42644c49881613021aec40d19d237a47058341105a1eb44178a430e7a1cfc218870f0e161c042ae87850d76257c1ae8503088e2aec265859a86bb15743c286bb12be1abc4948b331796132c2248445189200ec30e85df123a04240ed835d04d5382e6f486fd13ea0eac1e583c5079a27b448e891f12be1c741a08927104e20bc2ae884312a61dfc1c586b50252382428187609c1315745e584710862122c2804de981fa24845a98de589aa379439e873f086231042988c749bcb13542ae84c313ea0f2c1e783cd01f6257c0568b33186622ec2988430872310341c88ce894ff135453f4391872203f419d892b124a05746fa4c4988e21124222807113ba03e42fb8378970302bc0a245778a6e15da286c533090a135438b8de518e90e46210892d12560e4449083a712261344210892d18922b3c49485030a1a275432486810736245c48f82ff1701379e2908aba98830fdc2184a6f8a06273a414c6af138d179e29d85778cfe27522b9c6b5138d10363808923081a133c6f68c4112551036491833b0076134c6f4892b1bce10344928a05105110366f389291246248401d84d31bd224ac210892d1c121c2c3a0873d0e7e247c218867707ee177c2eb81db0c12187c19f8927127624d453785e711ea103455585770ae6273a704c421125a248c26984851b96244c61a89270e3a24741e589c70f061aac2b1843107ee14f455b80cb017630b40048e078b621c5a61acd150b5a1abc30f87170c02271c61a4de7924600ec2698de912561e3c30e84651bcd38161fb86830bc137a61d38dcb1225379e37e8dcb17fe37864898ceb8746245a624c70119d63122347cdb3067d05762ae848509aa14cc34784c310ca165c051815c9647028c068493d8a6e14a421843918e6a1bf449e8b730d0234042ac884f122e0eac094839112ca2c8c48f4d798e8235e26bfc7c5084535e6197871697c712cc1fe83f7185a22ec38b84310b6200242b18be28bcf185419f882f105a218c3d685e7084533a6210892c99472b4c3c187810ad21acc0384c778f3222342aa4c3782ee042a614cc7507c6109a5f1c13b0a012e1605785009597072c1264ab18e6a1dfa537c615067e20bc41688630f5a10942f3c5e704d529663578600947f13446ad4a3b81b626324fdc64503b127ce47a897693271c0437e8513139925e66b889f3001115be6768a3488431c6c48e8719124e108448a824301fa1c0437f856f14da1d94492897909a2356c1f58887110620c44a08d43122e0c4c6ba86090c4636a42e149798e36247438c892708422454121856f125603f44fd8a6d0eca249419d86ff12422d4c26a899312f223ec47a883111520d146a181db122e0c4c6ba827f0c12188c6d48d370b86005c1f180d10a6a12b24c9c789132624a431183211a62034469949fb8ade24ac491871b123a1c644938421122a090c3c580fd12f223ec418833b06820d1407f81db1252188c66149798e36247438c8927048629b44958a0d0eca24946d489d10c460c846ba891691e3006c201456f8e36247438c89270842245412180fd0e0215bc2688a6d0eca24946ad888710620d140fa8b4a8ecb18843b2456f8e36247438c89270842245412180fd067624845a9856f09aa14cc256886514da002419885b50e2e1cdc39c843107ee33a22b7c7190e3624744938421122a03f419d88f112f215bc4944979848629b431183210eca0a046ba8d31043a0cc42da8c768adf248c4bc891f0e36247438c8927084224543af80fd06761b1c07f856f124a0d044178a43113a27ec0cd8b4c93f70cec07f878d09a6249c12181070b02036c52c8d79122d25e638d891d0e32249c210891504863412478c9230e321c6c4908b53123a249c2108915048603f419d8a6d11e21e344bc48f18e36247438c892708422454121892114da2d4c07e833b11e225e6494862306421d946988d33074e0342478c4d316a60cec07f8b4d03360d044178a43113a041c565858090cb12b401184ae90ab12b425789d7186d)) (q (ReplayFast.packedGroup 6 0x28b607989e692d71dfc25c85fe927b157455886b50d7625ac49e8d80943b188c65d49df922e19f4337843093b719dc4e2c66b086126ee39f85630efd26be39a84851bba21524c9c20b13b52616090812701e2010c03847dd83ae1f720d8c1b1023e257e05f80b300110f0e37e838b071204bc098812d0f3a0a4218acd71062a0f0c004494b8de21e5e04a86f2881b24845a9840d09ae1c5c25880c518590576289892116a6135c0ae440d92422d4c1fe840c8aef1cd42bb879707561bf4413882d108621cc1c4828910ae14a42ac89d50b322ac4324845b0d22187436d485796e6207e3ee84308f2f340456787808d07177c34186730862149c50e47798492180a2f2cad313c916e645d8c408a1b13344c944218dfe271220ec03d024d0fe6611874e87ab1c041f584cd09290d76299850d055737f463a415d8a06146c257805d8182244a02cc33b084205746ae8cc7125a0f2c02c89f50e1e0f546b3895f145901660ae833b1aba331c210892d0796292c3b0800b01fa1c0437e892300ba24941558921099e0d74495851317e62a5c4438da90cc2194433187f306422cd448b8191161e0e8c1cb89130382247c4d7815500e60164098879686bb0aac490805d124a248c38083a5074e245c48981f513bd0aae02e815d12460cec6ae8421125a0f2c6638a4b06ba1d8420e84d30bca0c8459a83f90e1e1d0439e873f07aa359c68b82ab075210c404482090cfa0b321fcc15d0676331c1ae8d5d084224b4493892300ba107426985e506422cd4492860d081624ac1e58a4b0ec21e0c4e38d151946158c35581a70112024c21885b91226146c1fc81db04120d1448b86630f510fe61fc803f064212146b0827f004e1b8c22c84a70e2e0db44c6441d82ba0cec6ae8421125a0174492835d124e0f2c39a83a50f06271c48b856303ea0d144168941157d01760ae892306763574210892d0796331c525876101fa1c0437e821109a61074490805d1256144c54a8a970f1e19244948321166a18944a58b0f137601c202ec3cb14961d841088735074e1e0c06a85630ad22dcc4da89d507c2150c22681c100ba00fc013441d86ba057419d8d5d198e108449683cb0816292c3b0821107fa1de4495881f0ac615a44da841d0e161c3c3a0873d0bbe345c2188683075110761e58a4b0ec2084420e89290c4a3584651441d9246134c232878f14fe1074489481f8f061c2c3878a2707aa189456a47798e6a297c3b2c5630f051d866168b1d0011107637e819b19190d76210815d125a0cec6ae83cb198e090c1b8870f16a2057407e833b1aba331c210892d079606d4492824306e21c3c4148929185a1c541bb85e306fa1bfc07c881f136a215c26984650c2e10245798ccf1a1612ec6b88b2d122e00840128659096210741f58920836b090c1b883330ec905760da835d084224b40ae89270aba1c7448e83cb0f061c3c1ea8d6712be0c7c59a415d8e0205744908761124a30ac51f476182ba24840da8421125a0d742ae84d10e021bf431085ad0a96257c1a08827105e210c4a987610932140c1f18bcb126e1ad458583ab078a27b43bc891f130a3822585cd01086211242eb49378efe1e1439e873f13da11c4218415d836a1084496835d01fa0cec0ae855d090a379457983411616188c357893713da1e12585c925125624a46d486170aba135424284c30dfe1bf4416893b128223d42e1875307c6140c25a8b33014606bc07d4af384860f2c5858782959f1ad421849b9817631824d5c6b50b66181a42fc171135506d60da89211246133c56785130a2a17b65a6892a860b19c42ef41b5860a33a41ae833b1246249c38e891d0796292c624892b13722494269860d0bca0c8459a81b50e1e1d0439e873f06e60f546b38d1707520aac21880f7011219f40048209059906d61ae83210e3a247459a819109a60f2c37f89c719461e0c34881b50a9a244c28d8dcb0682209c41788b114862274083857b01b610541bb82210bd9179649389250c1a24ac37e89291b52189c3c784651a26368c6418c1b03b623d417a85e5050e217c63649b986ba0c14493871d123a33a4624892b0796292c49189b90e161c3c39e873f06e60f546b38431188203dc0048211144e00fc02e85df0c4a009c32489290196351448949b986ba0c14493871d123a33a41e589b90642328c59a8625138e1e0c04986fb0d56158c33b84309373248c6748305189224ac1ae89270e3a2474269840b079624a43c78a7f1226066c4dc4a7f924611943c7848514fe292c37e8af30422032c5f185030a5e14f43a8843111f216bc44e85df0af218dc5934af3801202ec5794c4986ba249c38e891d07961cd41d289c70f06245c2b18341105a250452f8925157f343c4948ce50d56376c4ea4a5f8e6a249c38e891d090a179c5b98431081616bc45d8a7f185a08442ef4823848634c4616430599d2248c6fb835d14be0c1419d88230642188c3578d9d1892188c35783211b3a12143c0877f078a158c21885b319821c5c55f823d0672000c0538d32904724ac4948da90f1e208a6fbca5f12560d7431085ad1bee1d0439e873f123e310421889dd0bba19dc32481db12521e3c43c4df786ba188452f892b1bee24a419086af15fa36743bf866b0ac610c26fbc5ad06ba18843c7871f1047255c6d1471f8c9219742ec84678416) (q (ReplayFast.packedGroup 6 0x1434495435b85c224b41ab83c30862044c49580c1124a195c02c891102221e3c4918a8113e90306170892d022624ac02c89110e021bf41ad83cf052e24a406084cb09ae136449089230a261f7214bc8670aed0306089892b05c224b41ad83c5123e0f3c0608309136a245c48a81e90cba21e46c5878f0a06152a060c11312560b84496835b078a27b41e5805912220cec37e80c112421a0c0768297124615745998d890b36140c093893708e205842a480d70752288410a80230bfa17d42f0856f0c9224543a98daf12ad0a5e089829712551f763c78a948d07016448882e1125a0d6c089892b024a36244918297899a0a5a060c05912220b84496835b078a16b4089833b0fba049409380ed018a030400483a9040620a459984ab0d0520a62d68a490d8e0b84496835b13da044c495892308ee1e3c04b8acd0596286c48a47dd85c224b41ad89ed022624ac02c89111b12010c49189150f1e2b321adc2e1125a0f841ad89290d5e1dc643385690f090d6e089892b00b224441ad84cb09ae13644908923052f1e3c14b435b85c224b4089892b07c2016448886fd17260d6c0788309136a245c48a865d1b5e259449d88f50ea6140c0ae854b9666248a1adc3e10b5a049467b808f008e18844da854b0ad20d6c38684c28ecb090c66c45e78a422c7a2bbc6af0c3e26ec3798d9d13890f0e39f876486af1cf457a42e1822624ac02c89110e021bf417084cb09ae136449089230f16144c54a42e1822624ac02c89110e362474516891f01e6045c38086fd157e049467b812107562b640478091008630b448a83750492002404c80b7091a02cc4908a650986244c2fe85f90a9a148437c89290f1225b447788fb11ea210c4c1883111020e2c3b88345093604c434a8d8307ca21aa089c33b00b224441ab8735199e2ac408982e1078624f44918925074a0e9c48b89130ae707d41a2882f12a629821e1c73512422d4c26b89af0d6a16cc3c0877f0e2e0f141e180ed097e0ce40e989aa8787135c39a8ccf156233dc09080b710aa00243ad87dc85c3016448883570e6a333c5588113124a0f2c41489c7074a0f844948691122e0bd432c81f505c20f0c25bc345105a250459d43c38dfe248426d89230c2e11942e289b30db50b8602c891117260d5a089c5ad06ae1cd402c89110676044c1e180ed0aee15cc25d84b7097a1e0c38b83c50672074c62682e08aef0d5c39a8ccf00b2244408983c301e201c402182e08ae7044c02c8911078603b4078812705c218844da89eb050e1036010800885c30b8402c891106ae24f420689228787044c170805912220d5c48e893d124616b439a857309960f0c1e789ed1bda0dec48a8621008626d44b5828513d61df42fe8af309910f0e39a83e10f0615a44da83c3122915ce08982e100b224441ab893d12461cd4667812506b627b4021840d922a13341e1cdaf1bd90d6e1f08783011e15a403842e1923a0d5c39a892116a60e9c43d8c3507360e9448989151252247c48b8daf05fe18744b281e91936209c41680330072210c3d6881b04ce2f341ad83c3043f197c02a82c282270d5c39a8ccf00b2244438083cb0ae620a44e383a507c224a41cd83a7122e0bd4170891f1226103426589e101d6044c0778b5b136a24540f4821f12420d14417857712a62d9c491421f8bce0ff410f885693c316b41b98377185a090c2fb8327011e047c0118c54881b0d5c02c89110e6a0e6c48f83cb07c20bd41d28917138e1a4441489290b5a333c55f80eb01de2d6c03889b5007a245409381e9004600841a285dd0bbe20b42bb86090c9221cc491835d88ca1b6a1abc05912221c04496871b123a03cc08b83a506ae245c49281f506ba132c26b892107d627841a2435d83ea0164488871b123a28b448f80f3022e1bfc55f812519ee0eac56c8029008630b448a8375068a0884413882d0c36210c3d689410b8a28241598268822f06e456c8117157d0d5e02c8911125a1c6c48e835d0922103426c8923159e24a43c68356959f19d4464861f14e600946168401143e11cc19286fa86af0164488892d0e3624742068acf15b22b4c48a862100860d5a569c059122224b438d891d081a0e9448b81e909b2248c265835d0e020d1441789530ff6125a567c059122224b426c892308ca132c38d891d06ba2b4c567440d8b5a03cc55f812519ee0f2456c8c2d01220dd41248af30e2e130c39c8759163615aa1aec5ad01e624845a9840d09ae1ce455f84c306ba33f21abc24319b20a1214bc5130e021bf454a411180b2244426b8b93123a121449286fd17c624543a788ef11f6210c4188c19018a02dc1a08d4300120d5c48b823d052e280c1898d751656247c08889ed0712263426182890bea15a459780709833121426b812717e701046994be38dfa36bc60c4bcb8e7e158c3c34acd80b2244426b8b9302ba1bf46d78acc97270f2c0798abe822f06e40d5811700e2092c1bb4b5b985a36c40044b27982a273a585c3fd042a177a579c48b091a00245b9803d023e008c01085de95a7248c02c8911125a1c6c48e80f306e60ddc38a85f90992153438087fb0af2226443f8496959f1c6c48e80f306ee2b3c1218914959f187423287fb159e220c5c98b5a959f1c0424b4abf86e60ddc616824b19ee2ac60dc81ab00e114363c7850c94ff12c452fc01b1a65) (ReplayFast.packedGroup 6 0x5e46744c3783e209ba566c16d186d109e01883e9084d233622f846915991a9646686a4916f1d0470b88b69c7f19dc37d4e3d8e260ccc513800897c719cc5f14e3b8e52247a052c337014938e61998b1c9b5b36b41a0405b8412016a71bc6571a8936c66208db09c6b0d645ab4e3388a61a2a718c6631c5f07d44104cc983f23322716c227039111060ac84410ea538ae20584c89c53253451b4a6383ea298a16fc28b05bd315e3948c569c4f00dc0188e0a9c4b10c4711c66f122d2ef62d88bbc93af275c33f89dc9c4311fc24b4e1f83ba387611385a880b7016c1664e1b8a2a055270cc431086626526d3cda7122d385e5638780854b190c1524e1597b2171a709c28d1411114611c81d8803f114400f4c5b98b6176262bcc5706812eb60f983468a93114c2a445fd90a22eb42fe4e0f8652295a705c36106c608c41178a9a8f9b0a3c34f87cc9c1301e40ac4dfd982a2aca561c72f025a0e2a4c0cac3130237de19b80089bdb033c5b44de58a0e376e333865510e12a863a188ba90eb142c23f8a948f6707d4550446d8f6621d42364db18cee175a6d5c7450e2d368e3a28c40973f1c6c5cf40bb817612ba6c6c983129a1cbc6d58a009a33219468c40bb90ca02ec0044cab99562832550c663154136262d78d8c937702dc4dd4d8787fa031425a4d818b5a187c53985d7078635ae01280089ab31c343a18745188212b24a3c033128d34ee4c888bf1b811076062841c9a6b030c10b8350852f0a5c4704d3382d60d8a667c72f199e235a68fc94d04520d825bac94d02e20d8a4c9c621132515de3c585768c6b193c31a4a818e3a2a02569c05915a5170602c85c0967b0fbc5ba48578e02215a4e2c3b7167901d638c89c4801b01d4006435b890a0d6a31ac7310c6934561088d588c17182c6b5499780b2265a461c05911852a063078a8095671e2c5594d0180b2347a59cc5ad167133f61988db099df06e469a4a498b622922674c05906c5336e02c8360942f114450b41d185ce07424c9c5ad13252f1e383849a978b03e40384b6f8a3e01540ab47f791fa0d023f1c1330fc61fda406cbc717891f6e3ed880d16dd333e1c48cbd838e08d265dc22104c909b601d826c9947125c64dc7070bd5323637c86fb0cda1b125bac05103ee00c40098b749917005c13f4c7194961d8260ec617183931b60a480b098d723d44548a6698d3010c0934c1d87d6195c60e8da498cb185448a40a5814a0e4a630c6990c1632f262ac65d0d322ec2624cd3b12292e7e4a6898311ae2e7c3b649f9840a27e200fc01f080130d605c8912986719e437d4c31891a03dc2614b1f87d62c7c3a6400d801a1eda16cc2d90bd530ae34886f49847185c2e14c1990162d02603c48111b91f765dd87dd1191300e61f889897c716bc2ec4bcd8f4a22525dfc72d0a9e1dba21fc439087e172a5c9cc2b17cd251e01c894696cf1c4c1a840b5865a02d41a843058b5e0c125b2c48718c92ce631085dc96671e943e4442186a2083c2104b2b81b6341a58fc8f51152220462f849492e325c424e4b1b851e2d7a57ac8730dbd2bce19b871695a725344c18dab06c52b0e2da83351301118e56186a310d2233c23187a6959f14b462049c58d322712566cc8f18e21db255fc48101c9253e19b894e950f120455d4a81845a2ce2510c22d11ad285e00f84028ee7180c2ff81cb180d1c0e44187030ee5284e114886893eb085c102800893c334cc01284b0938b22c44c185eb0e062e524ddc0c5001126ce3818944935f16bc32349ab851207624b5c32901e6048c67d86fc927b16843078c08926f070c149412381e6048c090808d137910de2a7843690f71a7c2f542338f32200c119485788fa1c145df84c890531a7c5a4481f96ca30c23eec44d0ee11de62b584c88ee3232433a8401004a29ca37fc019008d1bf605a80c300111a0e3c68cda8bfb3654434876a8aef1c8c677413d890e04f22a5c723166114365e98c0288430d441068d3287ab1cdc63543c38b6a1de21adc0f309ae31a400442e181e6135c67b8c2c852f008c2ee411384860dda060c3fd1425016602c89110182249c38c871d125a24741e580f306e60ddc38783310f06285c1278569022328bc03840c180b2244419d811312560b8449680c1037206cc0de81ab156227b448989230d76333c1ab87850e1e1c343a0873f0862287c48f811112520a5c43389251b3a2c143048623122a36bc502842107c60fac54389208223153428d81910f1e2ad447c889d08ca15fa060c2e1125a044c495805912221bf406089250222135c26c89211246144c28683d51252221c44086af106223d41ad875307960f6c324891d15fa2644311891482230304170892d00b224445c9891d022224a435789bb06b60eac1e283cd13da0f6c48f83c3122a010c4c28623024a0a1c4f580ed08190f0e170892d0d5e2494089892b06761bfc37e8a051322186c413882d108625041c48c090b8a0a2448b8649063a207a1adc77107c10446060892505c224b4089892b00b2244419d865706b60f144f6891f0222248c2ae8d87166636242cd8503024e24dc23886b50862362c5108c330a5628142fe85f501ae322c48a4111822624ac170892d0182249432b878f02221434490435b85c224b41ab83c308620d6c491855d1666111c2cd435b86b6248406089250226))))) (q (q (q (ReplayFast.packedGroup 6 0x16562ca89228b33166449145978b2e248a2c9c593124516762ce8922837706ec49141bf837e248a0d4c1a9124506b60d68922835f06bc49145578aae248a295c52b124514a629489228a4f149c491458f8b1e248a0dec1bd1245135626a892289b3136449145918b22248a2c6c58d124511c6238892288eb11d4491458b8b16248a2c4c5891245161e2c389228abf157c49145618ac2248a2adc55b124515662ac89228abb1574491446f88de248a298c531124514e629c89228a6f14dc49145358a6a248a2c2c5851245136e26d89228a6714cc49141b7836e248a105c20b124d2dee41688730db52a064c88b7b1501203e4078e5a9d07117428b8582973f0ec45cf4ad3890a2b4a334ce830cd126ae1d889aa94fb2c1453e4edb821a04240b58d849db3001c00280d09daf195c30c81f10d1d2936558823f149a2702611c3eb09361c1c6114ed5908625341b0838904420a241794ed3818e0d42768ca6d078e093a767c95110fe14845484cc383fe08f43118cc29d9b0cac0ff83509d9709240ec4c69837231a2764c2e315953b1e387837285430a840384ec58b620022761c61f0b5a2962760c5ad0e2d3afe0778cf89d7b1ea41a24ebb9ad612c275cc13102a92e2639186130cba0bfc34c878917113ade1bf8a209d6b1ca46e74eb38e52364e2908d92894312244fa84a09d6312a41a84c5585fe315259dc1ed16753abe33a8a729a6b0ca469a4ead8d5e1dfa755c7370b661aa43234ea99ad63522753c623064219b435486f29d4b384c47949e595b22792751c5b51d452ece46b8a01046a037c5d94ea386621c5a750c40b19a93a7e56c83e09cb70bfc72d4e5f8756397a556c37b15592e0e0f482ff1706259274ec24100e13a6e01080d088a3031c740429d866a0a742284e99863e26fa74bc2e304993a5661680f319ed3a261bd8340975315445d4857c8ef3299407984d90ef139b635983cd0f0938ae2908345105e24ec4a988f515232a743a944958a261e3c30b83eb0cae2a4424a4a5185fe392a2f1c5e31d11207e2f1881e924f29444934de99cda249a52cca59124d2dae2f18b6a9b03178c71549d793ae249a4c0c981124d2e7e5cf89269447288c4934c8d8bc632326aacd81124d33fe6aa892694ef29dc49349939326249a59ccb39124d1f763ee89268ee71dcc49347718ee2249a67dccfb124d25ae4b5892687ab0f5449347658eca249a4bfc97f124d06d60da89269047208c4934a1d943a249a089c113124d045e08b892686af0d5c4934b5b96b6249a67ecde9124d0f0e1e18926998333f4493456f8ade249a36ac6d5124d3136626892698f733fc4934be997d2249a597cc7b124d0326064892693bb27744934afd9982249a539ca73124d23264648926943f287c4934a3595fa249a462c8c5124d286e59789268bb7176c49349cd9436249a4b0ca35124d091e12389268497092c49342418482249a2fcc5f9124d08f611e89268493092449346b18d62249a2fbc5f7124d1aee35d89268d6b1ad449346a98d52249a35bc6b7124d16d62da89268487090c49345f58bea249a311c623124d188631089268c53178c31447038bc62582127c5e3049d1afe2f186be84a3178c12846078c0e249a302c605124d180630089268c07180c49345ff8bfe249a357c6af124d1b0e2f186c28bf717ec49345b38b66249a2d6c5ad124d1b162f186c48c4f178c313440b8bc6102a30fc61f124d18ae2f1862a892b0fac266878f0a26273438184949d2719ac3784e918642189437d4e218a163882225c44b08f52ca601d8b289d1f062c67c4e8d831233e2745c6630f5225926e9c7291ba53a2617886c49d0f197464a49758e6a25d25a3c07d0849274e5e18b47148e1f144e94e858a26273a741ccc910d521d63938874993b197464e4d238082348a740c48509ae12ba724c4d31c91269619689a491cf1974473488b85fe222a68fc3b71a3d26663978998968b04bc5a24e7f81c2064c0834e7d805a1eaa73dc19902b139e628a89ca9c8b07b4722481f8652001c075881f06e539de2668d9295870ed45614e758cba35124b9c38b12e61d3a6f2c7511bca1d3a611c657184529060cd833c914f229c4a88a4094a316b45284e7383ba07ac49f4b5d8e5e0a3c5ae4e7180b21cbc46e4e6f84223582736c623104629da4d4c1e905fe0d144d482c29cd7123407684c49cd3146c3c78c9696cf0ff410b8b670bbd3226644893c91e71cbc1c58a09025a04bc4794cf999ee33e2733cc091913198c6444e6592a22aca731c64918b539861b2836102ee0392210c32d017a108261dc29f05e5043e08780a31875397e1108cda887b1994161843d0b9539761d88d8c904b1cbc4124e5b83d2099a3a6c52117d61d3272cc0db08fa131272bc72911b9395601b819f021509b630a826c9387270c1a24e5383d23922728c19b0aed368e3a18da2988b31143a94e4f86060bec4ca4b3790fe254459b4e4d8e861c5a725c1e906f636d24d5c849107a0d841c4822113551dbe1da838b02ea1dba58fc663163d34ae69585de9baf133c6eb4e4980760cf21c7c38f05d20a8a723c07f1b850b5e1d9838905ae1db2722c19b0a36198c394875311f61fcc40e8b4312920a2c17b82be9c8710ac217868c9813186c6044c338c4a30ca58ec3291639390645585ca9c2f083c312828682f3) (ReplayFast.packedGroup 6 0x1e8447f4f198cc63c62568c78f15a129a61bf81ed127a29a45944f258486341222bc0970df6115c0324f23837e06bc0388f218d6209044bf4391865a0e4278fc7a913213c7641a88ec9e370e046eb4f1983ea1a3a78bc5ad0c013c5602c83649e27000c05e840309652b7e56c8adf1acd0c3e19583508507083c00280411a4634d4141830f04a13c46299875c9c8f1a947238a309e1f00ac13745938a9a116c2c9498b8f1e39a44c588e69e1b175c22286f09dcf140c2cc4ead8bb21bcc1778ac89be715647564cbf808e32fa51aca350d5e367437c868d08ea27b41ab49b790ce0f6c7734989835e157c2cd476980e6382a276c597088e166a21ec5370eb901ee34c898916c500464c188430e461e2432c81ed05fe18645ff8c1f136e37cc5f281e1087a172c5d8870700f62e94008876f191e1edc4798f070a1e1da42764f0b936a0f82784c8431d493c1e0978131127d1a16215842f0d090c2e18586f69e0b06bc0df807097770aac5dd4a3d8b5a083c3108a3c9df311d42cd4c0b845a00ec594826d11c607ac17b8c0a9deb01b423c4ebf90ce0c44749c0ef06e60ddc198824e9b5b367423c86f89abf066c6d6499b928638c222cc6f90df618dc3624405845a0dfc594899b06c1017e02f8459080a00940028d5e92b31ca44ac4e8b86461be23eec08d00e11b5615587dc839b16b43548d89142a19ac3a186470daa3bec0e68d6a954f01ac75f4a5f818e27840938a5f154d00f6061803d023d13ee27d856a9c3306fc0d78e8a960736245814a99825e0552529c3290e2d1d663548e928eaf01f457c44ff86ea0dcc1e38f0085570aac1d0875703b62a3439c87370e761c841d383a5086210cc48f8921122e246c4898345104e20b442184ff123a0ec41c5812f1c3113fe15583a112361d5c0ed83a7122624841a2882f12a6290c1d289170e6e1ce477c825308623bec3ac8ef50e6a1c34387870b153213fc48883811de629545298929032211bc6aa85990972167227fca1f00d606e478184cd0a2a12741f184ff0bad3c0e23884d90b392a6639c87350e1a1c3c54c840b1e052a6615583a112361d5c0ed8921068a20b43d6882f14863be4387891107021854268803b15313c0e52b83c90ef13c060e5824e9dff157c2cc4efd88de167277ccef912293bee001800704313be61d08dfb074a0e9c21982ab0eae076c54687390e6e1cec39082110402002404c891f1242245c48d8913068a209c41688431c320eac1d88761123938661c583891c2604b4098828b051e386449f804f07da39f276dc24314d92f9e348882493cb0bfc60c475793ca1cec48f8b69151a0aac39a87390e1624845b989150bbe17641f18be707660ec448e83a5074e245c48981e9068a20bc5218edb0eae244276dc38109a200ec5db8b931db52d6e1b980eb16b52f9e6fd870b0e722dcc2ef83e308662da44f28915151a1cec48f8721074e0e94489891703d20d14413882d10860e2c1c48e13026204bc147893f14eb014401987aa93cb2da402c873b123e0aac54687390e421c3438589d916e637ec49485df124e10cc53a83e3088a11341fd8699074e244c1d2891713ca24741d88ef912121db43ba878d0a9a2f9a77cc83110920d141c583891c2607cc098812f14492f9e2cc81bd1222360406d8d0093cb248434c80590e42279448884d11db22f9c4808ef90eea15342cc83dd18e13be61d58c7097cf24d443f834517ce12640f981e30e0e11fc49f828f0c9e1f2a76cc4d106761e3423280ff180639e25b4c3a11235279674c870f13c91d5e079875691bf219c1f047578e1a1c3c1b98375079233d43bc44ff947217e43bc44f980de237a155c7390e6e1c2c62084f90e6e1ce4620870d0eae37ec29d84b3055608145b442ab855613fc48d47578e721cdc3868021086214ec25942ab8e6e1ce4620870b05561d5c2eb4e27829a0342155c7370e72310438582ab09f31d5c2ef42ab8c421cdc108820104ea083c27c87371bba076c39b873918821c3425982ab09962a3439d870f1236247c4888009169a028c1ba8d5d123a0d1c1d88827129a389c52084d489ff2d3476c84fe9def2dcc2ef44f99bba13e276cc14d067603f476c8ef712293b6639b873918821c343858533096610c476c867f0bbe00841d282189def1cdc39c8c410e16066c77a85df03b636b277ac73916e53bce1c08b8289ff24443ac84f989ae0aaa27bc4f709f113f627e84ff0e2d3bc62ae84d909812ef6290887f1d9e12743248bbc9ddf1a6c17c86de9ddb22745384eeb835e01c2774c3cf1dcf15843c24ee5841e02d2771c1bd024130e62428c389dc311d44f64edf8b2e024c2c94edd8aba2f6a0c1c5930b3a060c0df8e8b80e2219c35886f89c4f1c747134e0b8e3a382a6c6c71b1b19333e1d88cce9c9307a47454dad870239224b9c72912e50b5e39782d68edf1cbc3b7437d86fa36b2699c16d1a652ca630a8b289a3f1c6c68f4db1885636c262bc05918ad2dd638d8b7497131c645c44a8f87022a3a72ac4d31ca9298e32c8a62916f0f4445b4e9983723a62412c71b1049266638d89989adf0df41a04af78f1235ba09ec52f0279248e3128af68adb1c6449644dd8ada13720e0c56d0381151e2b685468a8715b42a145418ada150223cc56d08f111de2b684768ad715b42b545458ada15122cdc59b1245)) (q (ReplayFast.packedGroup 6 0x36c048839d073e244c1b68b21054e0d44186848501a50db648b892b125a1c8c3048329124a189c121892116a60c342f186f70d1a114c22784ad099609e426a430d8b6e27ec38b427983361f7c559424389a2364a0fec0bd14c224544da83c903fa246c6b683210626245c18689b504e209e412187130e1e1c54616836d1252102c270892d098a13242af846509ba182c513892489c324a44e38b6b0bb20c566a3892484870f2458841fd922a26d41e48329162106d66f68bfc817b05a43638915048629840fe81b5017a2494343831509c229b4242875b1bba1a24227889f104612b41ba837115be12f41e583c70d82181c2da800900422cb23adc4e104860f54616875b104600946a44823985a22240108c8a89c3090c4da83c91ad902f648a8a6102d207f47928243036a249418a88cf09c20ca453b8bfd078e033c05e8009090a16d40ec8ea30c8a0a9a270c1fd122e06d449286591e4a090c488891b03ea225453b8a4b06ee1c5461684e11256208c55184b313720ea2551cb2d0c2e1b1c1f18bf71546172c13f88a905ea26d446a8ad1031605fc2cc44e1924a246c0fa889514ee1c3c3ae8925123607d479284e11bba328e1ab892c919f245453081b5124a0c540b481fd122e3c94121891103b6233c61e8a771496246c38a8333185a35ac01084b309c224b4411892b06ae3772411c5030c2e19643d48d4289c313843af850309221b1c3a388230a66377c4178f4103363bb2270c75f09c12d466d98d42919f076c48a8a61036a05a40fe891704860f0c44acf25123e0f2c496872f0756249430b865909c2208c413882d10862504709838b0c96172c1d383e707de3c1c4894823868a246a351c5b30c8d1386363840d1e8506d612181b50c423b6c56c8ced19e10c5653089111242134448a816903fa245c18a891b065229dc1e584e1125915c61cf891289c3246c2b888a909c11a161d0892a8ae30fac30b865919ba2204270c3a111ea2bdc4954323905e20b44a9894119b90c5649082eb83ea12da0fec6c70486244418983230c4224940fe8ad914ee0ddc389870f0e2a30b4104827f1546005c00a84e1059a0e941d1892b1b52244c6a28bc516a20bac4968607192a12f447a84b1062913860fe8ad914ee30b41898243041209fc00b86c70646188449283770e2a1c3c4888649074a24ac34283a3058e244c6a28bc516a2286c49686b7192a10c447a889f062b24842688d4083fb1b1c1918621048624440368d71185a0dd41b883cb14da002418a81fd0b6a2c5404680910d82181c25f84bd0d8e0e8c48983a5125636a46a2859a86470c4c1218a6d1ae905a648a824314c224a43118169062e0a141408d31008a1b3c18b82c90df505a648a89290c46090c0b483291a9e0c8c14083c394da31220b4c917122a24a4311824314c2244448d805902d23c94190891f050a0a046988de9005201141d583cb00e624b40ed8a6d09c233b400484d3124a0f0c46284070d220d143978827105e210c4c1886314121dd4145828f16922d7c1f3841e89c313543118243064229b44118d311bd20f74004837515be0f0c36784bf0b3505a648d80591252188c121891112423c94190891f10460a141408d311bd213441ba802903b601141d583cb01b60d14039892d104e20bc39788431306290c4a9838b071204140b4828b051e1e9c44a88cf0d461db43ba84e10ae2154a5b0c64f132929860548914937b1564294859882bf01ac4de41138376010c04b81270226057c2ce4a4d900e21c24e4c6910c012706098812d1329257e02181bb024921be23a80968ef30104696476588ea167222ac4750c4d06c61e48cd6822711542ce4111837a136c09340a98222076c089840b1d4203cc51689c10362272448f8ab1024a047c26584d90042248437e895f185a0024638891b12262f5456f80a91aa60eac1e480590a2a24b403987790a9a0d1439784df104e20bc421898312a60e2c3ba849d025a1a7c3508c108bcb16843068b6084ef1e2c74241b1822209cc0218ad906ed04460888a4d04ee0494530811f0996336411d82210bca1d940898a2d15be136452b891f0ada24b47a2892903623d041d58b630d3218444898901120a145443f886f19452986526811104ee047c0928cd904761794089832107c20a1c56c86090c4a24b47a286fd0362244c492891b09b216841f58a61138622040fa88f5122e2acc6f7411199b208fc0884cd999b23cfa088c0ef06de0442526cf2d149917963b285e5079628ba7a3ca9510af240442b476584ee1d9413f8a4d06d20f827a2c9bb12413a7e2908b368ecb09dc1948713022626d466c81ab01de09e408f8de30bba246c1898321125224946a3891684ef3a7c13b8cd88227090c3b2811304fe0104021827d985a287a089c7650226010c13e8823143d044e121811314713d0e48d891f125636a443c440d925a1e244954113822606e4199833101e6103408f411395b203cc0894f4192521e344964f3f84fe3a7e52680431d3d3cf625a8bf70122049a79dc64913b934ae10883fd1a5506b60dd81ad00e13ce624480089e6f38642cc4f3585fa2be2799c4db0a6625ba798cc6907813cbe188862304820a02796c30d15613c9e11e80088afb3c9c2be4f2b8b5a1762794c28f05162652793c0830af11d5e0de83e0820f041c3ab810891ff) (ReplayFast.packedGroup 6 0x2cd458781a71e0a01c448980d5099e024c02f8e39004e31c202fc1db04ea34347154027966a2c3c038808d0112024c78281a70a8a0a1c013862507fe10ac216844f028e017c45b83a882bf24b405c892b1222246c248823f02be133c289878b04120f840c881a710962cdc679891301aa23ec47a889903b631c43f988811cf22e8422d827b08b10826496878b0a261c8c1d5836f08162a5459b885682bf24b43918f0507c22b641df85e308ea247c49285a109a218341f5815f104614846f0415f924a0fac30686271a1a301205cc491123608fc48880b9074a245c0af8067079608220afc3a5122e0b1c11f815f166a25d439a8d0b01262e0437d415f874a245c16383a71226124411f8209191a0f84049807102fe15cc49286751d5a33b4199815e858f18243128233924a16841f58822841324b41cd891f074e244c1d58ad900e6227c4928625177619d4646894b088e2b2462d40b99b9a124411f80b907961cd44e38067074e2dac35f842d085e150c4ea40b9923624a411f80b90756019c488892d030b3b645a640b9925224b434c891b1222016411f8221058e249415584d10c2202e41b48ad900e60e9c1d28913122e08cc0ed81f303c623cc4238881116a17ac2cf87070e2e126424583e31ded02e6494892d12360db4033c9371dd60f8200ac91503fa298405e80b90412248400a837115b224440c283ab07960efc48f83a5122e01cc0338233923624b41a28827105e0e9c42189131d4a071602883ed00621e8a033c915017a07f405c891b04122484530801506e224440c281c51252184426883ab07960efc48f892d0d321cbc56c807300b20d4c0ed827f011a02441d2891703e6078c1b683a712263a944238845110224043ba854d0b32019c2818707092d019e45a87ff0bd611fc240879d0466223c033855286db3d0407f87f716c50b1e494891b1a8e2d2a0e2cad9119e24942d0860d07d6208c5a5418592360efc48f83cb15b20eac49584d1030a071449285a10c1a0fac4e181db134e0a020e2c6250bc6222414081db1a4d0616495892d1252103444a8b63122e240474f8e00829718343d9402980aa3c1a00ac0b90412246c5308921122a07f405e89110e261c3c38a8333065e0cc4616891f1a623aa430484d10cd22b641bb8455134e33b4312827f0bbe00a400b8015038a0ab40a58b73074e0f840bf81c1028a155c280414b8c9224a406d891f12560db449c88fb0f6a04140c883a902ca06140a5842b085e1a2a0e2c91503fa0ccc1988c2d1d5202f405c891b04122484530832f123e34c448884d10c1219a456c89a70e2633b42ef86490b760ddc0058059122e1a04495872912f2362c3a98a9711de1c1c24088b10f2a2f140e285eb0d220b1c17949a78c1224942d083eb1046245c1d2892b0c4e25e62908e00904707d44e14669904630b222ac503122224842688333066230b47548d31065e247c389837701b6115449587290c4e33b413f85df005219243a988fb0f6a32dc08246278e52182449286270b42363c1f586c70b8230144e1847f09021944330866888ab0ddc6168d310c121c5449083e102fe11541d381c1104725e4596892503b6278a22ac58f0b12102c2604209817224540fe80bd14c22444104892b08aa0ddc4d3837106660cc461680f91d52208c1f0853f038214ca4d3c91108aa246c495807306ee124448889a7124a16843068d0506e2247c38a8c2d1ae22cb40108025122e076c4f088230976140c1f08ddd1bbe25d40c8862d125a0d144e1889f105e0f9c1d983b50fe23ae44ca49a786e225e61998c2d19da2cb249bc1bf07c11156495891b07562b641e583bf00e624b448f84550cde0e9c48983a5122e227c49288cf8c4a19d436786fa913f16840fa860d068a2cf478488268cdf246c1df891f079624b449589291e8203fc3438909106221245a583bf123e0f2c4968ad900e60eac4958b4d175a3a9222acad9037e14cc1d2891706ea09fc14284551252351c49282ab0ba23c4222ac475119d0dd62998091119d082605c891b122a07f405e8a6106ea245c10483ab15b20f2c1df866f113e06fc22a88cf89aa167222ac6cf0122269c22a489f922e227c28d8e00913f245c6b88073113d19be1df83cb122e2b646b880730756140c44f8503079624b439183bf123e2b641e483ab00b214c429384310cde273c47789830d0e1db4494869108ea2bb2337cd71185a24b43c4892908ea19bc18586430c7e29b44bc489f923e24b439180590f16273c477884313061dbc1c482d70eda18c40348a6d102a24dc004420986ea245c488837701b60dc43878715185a082413f8029002e006c41184b10996227c25d88cf13f71e0c49648cf84f2380244fc58f07c11d6e4328b23095d0dd61ba875b124922566ab8dd2911324b43c587891252178e31284750df21bec31b85e28eb70ab43a38a6d090a3414676891f050209fc31289290cba0db449c88ef13061a1c1bb8c7106e203e400b83fd165a1c4c03885df096638cc31e863705e51a1e1d583cb16c624b21b6c7470f1e10341e5836c86eb246c331837509c322bc1e1c8311a850dd6717891a86db0f840db83a881730f0c194891503fa298413f836d06a206d405c801714da034a1b6c91503fa02f45308005000e09fc01483a105022f0419489111a0a30f41ba8045078e))) (q (q (ReplayFast.packedGroup 6 0x39722b6c72f0716384c78345458f2e11e2288c72f135513ee1808a0e89d70cec663891088b30cec22bcd5d122111562698910887723945a04437848209fa21ac015123910560fa85ca881b1cbc5cf43ff88d21b821d1c3b10e5e0e2c5c5899886eb146c4e5436f890a1354257436d8b620cd438b431d8b5a17742ef861f0d150b1e05584c285833cf42ce42b781b633ba13ac51d0a2109ce1558ec082ff05fc038423b890a38e475d42099cda3c142cc41fd89aa31d20dac54f0e5a10dc6ca857d17522bea0d3c5b31c99057e1168f1482a7221c4188d6e8297255469740bd85ea2a0a008caf711de23ec47a881d1152004205cc4db1dc5023639485c5114a22bc4548843103a23d41c682c102a21d4a044c789112901d6028804f1d49017e1d88dce80b7016c1c584e509d6311202dc84710861ffc47784e30ea500fe34f828f115a1fd200ac915017a07f400a823f004e017c496803f1e0a016c0ed820704e609d4107820d124a1a1465a83e112522b641cf847508ad016e48a8015047e00fc02f8027047607f405e8a61122201d448f83a112560ca47828adf00e624b439181b5124215b41ce839f122e244c290805b12da23bc47d88f71086260c3f98bf509a2347460788750e0e0f9416b87a7132a376c3e6405b873e244c1ce8917125a0e8449587230f120f8449485e3124a13443068d92807f009c342805f125a01d448f872f004e0ca448a8adf00e602f42b680150476088453089110f1600fc0ed8207041e312448b892501322c744e885a10cc60eac47788f5130616a44548ba7158a1db42e4854f0d421a7c3d7899507e61e7201fc78b06522b7c0da89210a26212c4778983007e002463883ab158a15342058d52807f1e2c289884b11f2227447a888111de260c4588843099e1cbc039803f1ac2016c3048c35152a321473c8707086a0b5c41485ea80eb0e54013405f804e245400a823b047e07f45308911079601d458e8c71189200fc6b0860907960e8449581b51242019c2678329073a345c48b83951226247c02f8eb31c2e249203ac027122a0f2c0fe8015047e0ca45ea807102fe0f8202fc92b036a2484494878f00be3a146e7405f8a2623e444e805b173a30d202dc8f5110223ec3f984cf073e244c0cd8ba0804f245400a81fd017a298448880271242017c02d823f090a01d40388bc50ad2360203ac3cb125201d41d283a3072e24ac489891f0e522c341f0854d0aba06443c7851b09a6263a03ac06b047608fc48b83cb1c7231c4494891b161a0f842b181a7028e22dc1d48d470e6a24944e3821107fa2dcc35f863f0bbd016e48d802712420f2c11f8b35034e121458780710126023403a89250b420164110860d18e202242b180b9138e1a4435585eb086222e4418805b1a86245a02dc39700b502e639a873d0e821ddc218831d0751022611f8b35161e01c40d383cb12ea1e0c5ed873f0e8210c41d4805b948a19f402d40758c4a30cc37d82870cea173c6bc83a880bf245453080bd03fa005401389211222017c03a8625011202e46388adf0e26289a05cc6251cde31c2044c92d1222009c03a840b0c4a248411d83c906d20dbc56c85e31cde134c0048489011224ac264854d09f6394423080b081130aac5dd88bb1bb901d6496891b0442249403a892b074e0e941cd8913122e247c0fa872f068a209c2d4808880530144014408983ea0d144168941105e1fc441388430b4218347178b3d1046194c21d8f07071a0e2c15b83ab196e054a03ac5a1125a248411f8221081602243c5807502963782044cf0507c20dbc06a407589a6102c3c580590a36066c2bb8ab316a6153447788fb11f2132445887b5113a036c5ab8105082a160a02fc91514c202f40fe8015004e08ec11f822100be24ac1d28221047e08ec013805f12561b0c494892d1242246c488891700ea19bc7a08917004e248448d823b073602246a387110912121c492800919da2dcc4c34089922e246c11d823f123e0a8c3978d47124a0aac01389211236016411d823f07c2022405c875d135e377205cc2ab1c7a1c5c1b985cf02fe1f74143408985561a6430482750816119463883fd060a37743ae86490b9a309c38b854d1ad101d611f853300ce3c141b48ad91a8e0dd449282ab0eba2dcc24387170b9a173c143405f925224b4488805f0732244c1cb89170e461e2432e874f11de2484308840b1a8a2d4c26a8b1300e9017e494892d12360164488891f0172244c02f88ef11f620c41a080ff1e0a022202fc92d12521e24391874f1ba62acc6488dd5194a192448b8851111a24b4494805f124a1e243918699124218440af88b9116a2124481876f0aa62e520afc40b0bd6167c585800901ee035626a898c817324b44948789034e02244778dd319d50226494892d0f12260c34383e080bf342457b40279236088448880b91256009c494805f125a103404484d110ea035448983a3122e37ac32e87230d3222546e983b3076a21e447788f511ee07cc0f18983110221cc5ca815f0a3a08244ca83010c221b62104c5a716b9057e59f8bcd175d0356391869900b23a7c68e88b30e0e2342044c929081a24b4495891b01fe375a02fc027017224ac488823f079624a456a83e10a9a06440d38f051226133c289878f166e22644b44027817224ac488891b092208ec11f815f0796) (ReplayFast.packedGroup 6 0x2c762ab8598962b1aa44d14b1388de38fa587c4d50a4e30e2586c3b11a751f9609987e50f792c2e3c58b9a82a714840a9849c95df1e9c6ed4aed8f163c6a56fceb10bb92b5633183eb03ea2b3c51f87071a72350a567c3c3110d2b2617683e0958f07a46af4ac587d613342be4abf8a26133458f495d8006011c4ae46ef80d63a32337c1bd10ce1bbc337859a8f2f3ad428d8c88850b1e5c142463380b2210c46e8633071929c62db82990c8d29763128d8887eb0fd452e491794e2308467147799e7212c2256c44f08a612b21cbc397122d0b9e3bc8916855b0ab41734113855a044a18ec2ad06390c2e1858916957b2c2c48b4a35855a28d227cc2ad09f12a8e1568efa8417082c48b45db8bb6245a541cbe9122d287650e8916871f0ab41c74a77855a390a4c7c98f122d298e619891694c32f8c48b49239246245a152c2ad0549264e4c9891694bf381448b4a4b965e245a524ca49122d29166598916941f314448b43098612245a501caef122d278e5018916852b0a5448b4065855a019214dc29b122d0a6614c89168d170ab434542cb8596245a339c673122d1a36156868c8d130ab434443138626245a10cc2ad0431018e1568062864f0ab419342a3855a0a8a153c2ad054d0b36166891684370ab410d421d855a0872154c2ad05510ea615683a88cfb19f448b46818d02245a164c2c9122d085610a8916858b0b1448b4317862e245a103c207122d0b7e01a8bb885b722c416d82f704560b6416f49cb845a00ec5948c0b04da238c0f58dc905fa0bdc3ce8acd0f5d272669e8a5e938f083c62749ab97d61d4a4d3c2f10d7d263e2db8b1492cf036c4b3457d8e52148424e8887110220c447a857d0689261e2cd85bf8b2e111c23d457d8afa16fc4d6457d910223d443e81e703f2016439489ad11ba1944330857c853f00ec51442398b6e08e414f81d892f301bc0d5898492eb135c436c48512de2194004417b83ce07e4000417982f605e2395c72b10d925a66338c2e929711fc55f880f8faa21c21d2c3a51296203c48b495d824a028c093439d873a245a4a5c3a512ca245a3fcc2ef049d068623287c1169226543fc858119a206824a1c5570b2d241e238859c87ff0c041ff48f38aba25d2472ca631286258a468c62518b5233e30f88b98cee3c3245bc6490cba177c109c213122d22263ea8dda8cf319e448b42d38dc20b4c36b41a58f821fe40d2481789b206f439ac48514bd180e4648bbb159e1b522a4c59b0b3a26242ab88670732152437d4013802620a21cbc3b1072d096e39186630ea5095e294813d8a6e10c2009c8570e6a180c116888904ae096c09e8013123e24b43918609102e22dc490839512360cfc49d88f5135a225245bc5ad0a4e121c45b83fd0bba008425948b78e8a097245ace190df616642ad8866912b0e644894817923e18243248745085616b44ee8f2b18b6009412ec80118a5004e444892d0e6a1c8c30184df045a16b412e825904ae096c30482250762205c47788fb129a210c418881d14020cfc48d895d122e0e2c04d88b5058619246ed89dd0f4a0f8c0094817911224b409e87350c0608b412d86090442205c4a68a010e46225240bc889125a04f439a87230c0610ac11685ad04b2095c12d860904421f5c40b8827067e246c4ae8917112a280441a8837108a240c45b88b5058619244fc8f2b13ea123c62d85271a3122de444892d0e6a1c8c1d8822d0b5a18244ae891707162824147813d0d8e180c26f842b0e36096412b825b045222dc45a82c2916f132c39185ad0c1219246ed86671e561fac43489f50eea02640ba81330f4e316c5db84db122122d61d880750ae1225621585ad01b6122c2ab860109861ac426a8f0518b619243728ee70ea504f63638889125a1cd430184df045a16b412e825904ae096c3048229027a257448b8395123e15c41d8878b0e461c6c28d88951bb6195433388690eda2424483883d10920674500838b02e21e9a44ac3b10eaa23bc47d8843103a01d4161413d8b5a1824110891b1bfa244c44a833f09be1c6c4138983113e04f448f489f927623d44138843129a1e2c39183b1139e24e450085170a1904f609e854d1392352a44ac91b0f16248428987088e6b180c217842b045a16b4304892b10ae2eec33a8ddd18b5180e304822d04422254116825b04ae2224496860312421cd4289878b0e4616b4304875111de2e7c48f83950e12246a39ac6030c1208b449582ab0c3a24a45dd89d70e69180e1168221113e187430148ad8cba305a301c6091252276c456843108de38642d689dd089a16642ce84b90c0522b62d6842d18b5227e304822d0442225630e8929111b276c4ee8afd1881080e1018916911308b411088291d86215e30e8928829719740a5833e9053186c49247f592ba245a3eec5b500111f3638e8cb08f671be46ce86cf88f21b3c03680910f2f27ac128479589460d4231ac5a70c691e0e0418b468eef0ec45044735874e150a396c65715a11c5648b8397872e247a36cc2f504dd0c6e18d89168d8714ec55e4687872e245a2c9c5030b2519be03581ab1d1d19a63cc8bb48c7f1e2c39184cd0a2607b458f42e7958e0a8c17386008c4f12142bb45e389aa25ea273c6530cca2142271c4e709c615e22e7c54f18c515f6240847f127d0b6616e82d882d305a448e457789aa)) (q (ReplayFast.packedGroup 6 0x1a1c48f83e1063611d42dd8f050b160a5410482f3123a08fc314824a84130c6c013892b041224b439183b117aa01644a688431daa33a41c58f0512ce01c21abc31b0b160f82104cee9041211bc23a807113da39b42ac8b070861082677488670ebe009c49586c70dee1be4324860906ae0eac1e2891f04121d6c219867d03ea3c6419f8ce70f2220b43d484e5121625044e088508eb71d6c7124209804e24ac2ac82090a0625623adc027125619242dd86c703ea1a3478c833f19ce18b43c8882d0f5213944858941087e21421abcee910ce1be430486f70c921e142ac875b08620d5c50185a103ea25123adcee910ce1bdc37c86090c921d7c013892b0d8e10cc33e81f51e321e444858347105a1ea44a089c110a2143c5c088de893707d44cd833e827b2f541f580271256253409e89110eb6140c29584f109de244c24d8793125a1a1c48f857d0996130c06d80f3140224723c9c75b027a244427883df08163bc224dc66303ea258c567882d0936250462f475b827a24442f2c1bd08d914de28e86610ea511b626c894287bf1cfc6f9413d87d6009c4958ad516fe134400a891d02a63782013c6c70e8e04f4496802709be1ce42948bbb16960e841ef846d1222249448d892103ea105c1cd891f0682209c417882d1086260c4a989410a6e2dfc51f85e509ce11f40b4890b0f260e8a29bc0270a520e8423689111236105c1ef8b4b177624940fa892107d613444b18323105e20b44a989410932172228fc6b10de5124e37d86f70c521ac2236c4d9004e06f45e0441787022b8a1efc0270a522eec21584d518710e9e1468a24870f08f40ec417f86e20dcc125817e858b043c1b7407d835a13644c24027804e182467282c506421bec23784311bf63a9c788860d00fa2492162c027122a185441480270c122eec15589d70a661dc2013c3a7004e244a119c3b51379054601687a2805719b475581d118f5009e013866d0e6e0e8448d8f1112420f7c01589151d4e2d2c119807d8cda10b42d788d08057132c0a6866d0e6e0e8448d8f111242094c0158925169616bc03e83e30bbe23245518add09a2105c5148911123a06f4570407d8cda1cdc1d0891b1e2224840158b4b03d20e6c48f8345105a206c3d6882f12a61fc441388430eba140c49285af099618b409e892d09361c1c23f848114ea01f4752815107660ed45b7899480fb07a439b866d00e60bf40278159057a06440cc807d0512244413786471b5e1ab474a8d6682a304b4421891b03d2094c75283b107660e1c48e87af058a38b43ce402b8cda1cdc1d0891b1e222484316813d125a07c41cd891f0e5e0d14413882f105a210c4a9894108da1c1c2d085a51d560a241c4838d07660ed409883eb0936147c0a88f07132a00ac3d5446d9ce2124c2e343df87be37321fac82710861dda1efc0270cda1cdc1d0891b07ea244478889210eba2d2c281846d07be2492236c0590c5a16bc29b8345104e20bc41687f112a61eb45fa8733093a125c1f18707142a2324312891509d60b7c16d8c1087eb009c33687371e22248448d83f5124a2d2c2d7846d068a14de0ed81e913b22452236c7370cda1d74281813d125a209c417894d12a6127424b83e308fa28544648625081613645328915123a36bc51043f5804e19b439b8f111696246c49083df83ea2fa2013cce5086214dc5dd8b4b0742249448d81f5004e06f477e84cb09b62fa449040278a6e2eec49283a112360e6c48f8b4b03ea0e9c4898433027a24b44888345104e20bc41688431486254c4a089c107be248426883f50e6615b442883b107660ed448e87bd004e0e045db43df8736247c1d38913074214dc5a5846f08663c44386846d09963bf43ad83df131a1bec37b840b0be911b648d8911177624942368199006e2aac5448ae3802a3572236cbbb124a246c0fa8345105a25044e0882f10c6209c421813d125a1cbc36389bd07620ecc1da891d08da009c01d84d5185127062d186530b8926f61c4838b051627024dbc28f0ad904f609e89b70ab233924dbc9b704123b8457149b7827a14a4672413d936e04f423789d50a5210c209ec9b716123c144de813d0aba0822584c31116112b8e3c286e513a926de355866d13aa2b8c2c689b695c71aac571878516ba27b2571c6ab0cda2b8c37b856110cd2b8e336858713a926de33689b70ded0066389801915c50fee38985d707f6316a48cc0590e36246260bc6b1064a03d2602c0eb185d300e433875695df1ca442388f507120e2c3a9828b026204b45774bf78a2634ba5f5c9f506a116f66f9892c89331c1c2de849897d30fac1a289c3105e1c1c4a98d5a902b10a440a4be38f1a01640bc8d330b012f6e0d9891297ab209c1a04bcd83d21c225e2c8f710e6321a05dc9131e7202ea5e0c52912852ee62c886f8975b300c1ba4ba1890a33f229ac53512252e7e39488ac95f732042c1816f15f52d8e17f865d16c52e762328c9c9717148475e42c58b5e19d430f8eaf0d523aac0e688c5055a0b1210fc2ff03d2087a5c0c1b712252dae17f865d1cd223dc4398b638c3a2b4217dc2fb046d2d760df8ef8871f075c1c74b5789aa30c25a3c32b1c0d2cd65fe84b1091227d2597c67914e52b060618041024d272e01d837f1582272a596c64d0cb624fa591cef50de92c860f68663114d2c7e2cc855f10cd) (q (ReplayFast.packedGroup 6 0x1ddc4898523136d1ec655884d7137626123b8c8a71e391bc60fa833f12aa096a1b4c92d11e6053419d83a8834314542668ef305fe07a402c8345104e20bc416884313062eac44e881b10e62b0c16b869708d6087c32781a083a736bc0f482ff1b6900960128856814f073c2488f45014d0096012860904a618542d68a590d5e1ac424281d30862276c5818a151bea3b7412383fd1859074e5e88bcb03a60da465746b1885a36c2351c703059919de66682348c0b05c4505429b85361a8a2aec55d1259152616b87e50715151648d8d5d0681096603a8e7b1d4907260f685a5051a07840e48259057d12be3d789950f3a0a3c5c3441b8a261ca42dd88291ced0f7e4338325197d0ece2a286f08733121c26d8527095d0a5e496892907be277a130c92900d624b423a830b0df618a435741b38d620bb4302416b8a06096a012c0251051033656c83db08ea1bea012c8570c2a0334304802512560aac4eb8770804b106c48e86150b5a03344908857125a18241298297123605ac275826103660e640128a4487331d1c33c8a2d075106ce48d8ceb004a06cc266878b1a49009653989dd1546009413bc00901e633ea0b5c609019a185442b841b123a24b414b891b124205ac48883b312260e64675891f12ca24ec47a82770cee06ce0d9866b13b627b423643b3925a1c8c29088b50a4216b44968a7313ba316c0ed83e3004a30b422683470f62287c3c581b91e0505ae30480cd0c2a215c20d891d052e246c2d6892109a229140f48347105e254c0b585211c56280c24e416b8c12033430a8857083624744968723052e246c49084d10b5a2914729803b03d20d1c4178a43021205ac4a98e21127623d441687ad104e210c0c88aed12260e6448f867710be192433589db19ce0e343a989ed163a0ecc147851d0dca265430082fd19750a5e2d68549069e0a5a2a4c3290b5a2ff44fa854918b6277422285ad119e305c37d4549902a276a20dc01306a624b4444891b1b5e106c489839919d626e448f441b86a6222448d8daf019a004c49088570c2a24b430488c10682247c413882f105a24ec1cd8687129a254c3d688f5125607a478a8cdb15661c8c2908177076e26b432486550cce152420d826505ea0bf437989950d52137c218441b8076106c4a584968a9318242378b131c320bd42a482650996106424e46778b5a19dc62d48898c2a16b4066892110ae24b430483a115060e7c1ca892b1226247c391852104c623ec55987530cee398a131c3b10e461c6c009883d1092207446b836700ea0e2c1bf826104c604c404d812d058622240724a0387c63cea460c8c111ad27b62958539086126e646b88bf917e25924cdc65d182a3252464c94d1d6d22d632486790ea61f7e4aa89648ee714b45dd434d9236331c4b140a7839e26e4053834d1d3511463918450819b033442b46738ce62af2228c1e91159033649688291192182412986150b5a033479589dd07c60ff42288773116a1a443548c41090e266c6168793123e27b410187df001127b648d81db04a62a8c10c8d550396101c4f68a3909d527b63c58059067e1c24413882f12760574421898310c623d4488845505ae352c65c803b16be107a4cdc8290c12185406689dd04a6114445a86a91882137c3b9891b1e56076c2d688c9125a24746d78dfd12ee280c19f8c53113e368c48f49779bfa378245ac77313ba0fdc1fe8f2b0b5a18040e58247090a002410c8c2d01ee0c6c62986f51b4611e403587df0ad630c42548ceb18d91f7e07b848509fa13dc05884a918611dce4ee83fd1e5616b43ac86f3063608640e586008eb3277435886a91e0a310429388b508ea01c42ad84d50b2d114641486090c2a03347958253040a27d46f68451097b12f4293836e897b27747958c41111a1aa437988671d92157c5ab44519052182430a80cd13ba0fdc22887591881114641486150c12033479589dd07fa2fe44fa85ad08a213f407b89a488a3182441486150b5a033479582051bda27741fe8f3917f227d4129871709fa1dcc27989a5097a12ba123cec916462b2a0e8c1d10c8d03460df886e819b20a44ed84870cf2192430a85ad125a232430489ed0e2e13dc3a284f3123e25dc2ee83fd01a21144488803b036e1e2c22a8adf095e130c06680db1226146c0cd87df0ea906de79b84d50dca34642cb8601048e3c12068c67913b6121c324891b03d221e43c584d506de130c2cb80a3037a06dc0684977923e192449681db0baa12cc0fe8977133527b641486150b5a2324496860904a61c3c4f68a030bba073c5128bef13e92896243891b0432008425984b10a06149c26b878b09d61c22501c829125a0ff46168bf91002247448d8919123e004c1d88daf1b7622fc1b049ed83b607a42ee8c471235276616182bf00aa3ca24cdc78b10f2246a4c6c91d1b5e0dfc48d8ed31221232642b86090c2a24ac01388c90cea180c1fb87598d5215143ac4977840a37b24b3c0c709b6313a4a2c97714e523460768c2e902b123c27e80f701611ea62ee83e31b2d19de33b8b1308de27744338e19089a3bfa3c9c32f1b5514be29789128eb72dcc78840c5818a10740938a1f00362a9233ec55f00e10b1e2ab82c70a010fd62988a2a86d70ec46c6429583120dac05680fa85270e241c582930262205211fc3f5067d082618d86f30862) (ReplayFast.packedGroup 6 0x13bc2c289df13b63a544928123191205844b583a882b706f4013892b08a6140c3ab8c0306360c9437680ef02b613bc2c2856113b633dc3918925191209f20adc59b031e136c0ad84f515e115060138541085e13bc27984f11222331c48a837f123a0ca42ac839d14ee2d1c38b85ad0b9a19b461e8b11049e219c1778bb907c119b656c83c707b611d436286f88ab30f2c4fd454188a6009c218854115e224442b88cc68a8318e431d84eb12362454488837f123a147e1948c5287ab1a341ce42718df209c41ea84ef09e2147c2c884750b1a0f841e082ed07b20624261451f87aa13c437c821b1dea09321eac6f900560f5412682ed0ae2151c2c883e087ab00ac2da832b18a60a8e578857084e300ac357827105462c1437c83b30f021dfc1e684ef0b0e2b2c12681690a810a8e3578867079e15a43c242718d5e088401586090c3e0a8c582831b10ce09c474b83cf06561e043c287410ac20bd4281892b124a247c48a841b0cc607b449088a7131a202c13342a385460ece39f873d08610a8e357802b0f021dfc1e68acb049a05a427785410ab905a61958795043500ae0b486af151a1e041e78867079a01c433d83cb078a1dfc5a583a107ba147c311896900561214218855905460f52015c67b076610c4336802b0dee12e425f8091024a2494490891b122a298e5bf89108cf719ec23986f692d305a454686af0dab158c3bf451f82d22a343578781079e219c3bf86f31b3a19b42b184308a3310c40a08b1689cf001419c44638622147a10dc5b515fd05a60b48b68833b00e417e819c80ab199428c805507ce110a0b4c3b30daa009c3638059124a0e6c5a58b4d123e07d410d8609105224540b48ea71bba139c39c875d0c920d1426f83b10e5e209c41688431306206c3bb838b00ea384c147828b025204bc09682c31aa2213c2a6877517be118c28c844289cf3a9c1cd891f07620c843978b4b03ea2d3402c802719ca10c437984330d220d14413882d1086260c3bb838b00ea384c3ba828f051604bc0988f071692354473e421b8daa0e6c48f872f076624945a581f5169a0cec24880270d8e139c48e816904a62b1c10d8911068a209c42188c71e8a0cc42da824914d63302463c49116a6135c07989690961139e1cd891f169607d45a68027005b0d141d8872f104e20bc416884312821ddc1c58e1313820a2c097812d026235442e5866505663854273802d0339180e1d8884313060b5c3bb8e13104a0a3c3cc88c68767009c15586030cea187c4eb86a907651b561d086d4949f188c52746d59236248436a89251696009c2b98b4c89cf1ef44ca84e717b90a8e0eb82a294b3121426a855d098528fe2ae8596946b187c1d94a2b80ba3a02503c1f1140e3312512c3d307a2093250ac1f11e3d26c629389b0941708c457c4a038a5e26c24f6c74107a21e024eac05d0a6a12d24e9c5031641272e24284ad1871245e0cd891693732d942b5418b898a062c2b549b78d221e124d7c4d100762f8452a49a78d6a24b62ae877e81130ec404449138efe269c4fd41a98b2e3b7c0d48070902b1acc3c0475f8d561bda0e0c4d313a505360a681c08a8705342a14547829a151a1d4c14d0751034e0a680d281af053406b4065829a0192030c14d00c1051e0a68146829305340a44145829a05120b2c165122506a60d489128a7314e4489452b8a56244a0b1c163122502fe05f89128197032c489416182c2244a29fc53f122502ce05989128a7b14f4489415b82b6244a09cc139122504de09b8912827704ec48943d98ebe0f622b5c75f0ad51b163af86c48d831d7c36047878f0e24b23bfc77f12591e063c0892c8f0b1e1449645618ac224b235ac6b51259159e2b3892c8d731ae449643d387a624b21e7c3cf12590f361e6892c87af0f5c49645638ac624b22b4c56912591aee35d892c878b0f1449643cb879624b23bdc77b12591ace359892c8d571aac49646af8d5e24b23bec77d12590f461e8892c8e7f1cfc496473d8e7a24b23a0c74112591cc626889ca8e4f0dec4ab45778e3615da02dc72700b50236331808c807f1cc401f46278e36189a288c71b0a211d6e30a8c0a86670ccc40a417b83ea05ea220c003088111463c484508c671cc431946138c263152202c71d0809073630f81cc89ff02a427f46ef85561d6a0c0c1810ddd1cb630b872c919f16b446742838c4a0a0a4a7c4891e25252e1bf8b288843122421048f387722dd2474c745129d0a6e3a1829a916b0e044b2415f86f6057a444c0cf16cd217e26888e88e6f0c5c53144bd8e6e12f2339c5af0ce5105e19d84168ab319b4755444b85aa32f2138c2711d91022e045844a897b19c44d741d38c2624740e9891a888302dc60244038a46110216dc559125903e607c855f098508ce0aa840302b100a602c802704a62444275819b12ca209c417882d108638743f887ad128200a45dd89250c1e16845f28db70cca0b7c16d8649129227543ae8509125a1c8411989948053140c6ee815502b218b4014440380a23c1a0dbc91507c6215c0db80cf07fa20a41b78925004e24ac281852708621aa4379864913be07b451a85cb125a22ac12d41b790ae100c2d684bd1bda12ac4fc89db0aae06da25ec85708062fe41a889f50baa12f242bc46f1a411f96143835100362fe21cfc3b111ea211c1ce839f04b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c295803b04f62a5c3a9883511661f644058707090223d43988109135e2edc48e8d8519961f6a151c3210c4a083c70b899d0cf507fe138866b02d2182430a816902c6114c48a801506422ee40ff427182d209c4306892484e308e43248503004e24ac492872317f508e6268891083ab244448a88eb123d05a60ea861f08a6009c1ea816908a6009c21782a283ab05a40b18453004e09c437c831b03aa29dc15141d582c609c437c831b047205a422980270cd616b40ea831d11c2008c0028bfd1d2e18020eac45302c619ac13886f910ce05a410b820503aa00241a4834f0a310756229802703aa14ac4ed41d58b5a2bc40ea84f317dd09c60b48453004e1bb42c385910b1a15c41ce83e115e229dc21784f309e216b4138829586921c5a138c5ad063a238400d8023024e0d4414a84c2847305a40b18453004e0c842b88af1085e0e74103868d04720a1c18e801b0cf505a620e863b02d20cb431c84890e2d05a624f841d0c7218ec335816308a605a430084d5090a086c00480cf14fe27844ff8e9704e105a60b4849f083a18f431c8e230c7619ac0b1815b0c92140c01386090dd61ba431185f9134e135440b848518a6262448e80fb09860cac38d85890012002c06784b114fe285c04b807105e60eac4958911122a24944e981ed0ee2202c16f4169893e107431d8a2318f61bac31184a7049a2b2c0b444a780de0bb43ab80fb01a9127e20e86390c76147a20ec45305950c3e013892a8597149c218427b90fe254454841d581a60024102830e82c7058c48e84530c6e10c429389210a5613c42778027073a1a3437386e302b6140c0ea89110b0a081c11c41d58c92009c4958395123e1ca43a988ef129a1b9c0ea86b30d5e019c38e83ab06c6102c6e241d58c92009c49587290ea623d444088fb0fe623bc42183b110be09620b1c027073a114c31b843109e213cc34686e70dc60ca42e685d10d8a19b4708415b82c61b8c373815b004e114c31b827b040e0a04177841d086213cc29382cb0d5e094400281d5073a238434642cb8c6e10c437186e7004e081c14082ef050e1b1466185fb073a1a3418e8bef0036002213dc1630dca1b9c31b86e3083a056c229802708ae1d5c218852b04f63a6402182cb050e1a34108806484f7246c013892b05e206f437283c100e206342cd84cb09b60ea433c891f124224941f5857c843b0bc43628285041b010c4c64163843a102c20e820d08ae114c0b1843109b22b6a106c02708a6056c0b18207041a09ec1ce868d0843189411cc9671a463b9411c427b804e114c0ad8163040e083410e83170dd61a341418ee51d8a17744b3840084733b144704207841e1a34103420d82c6087420e815b08a6009c19081ff0b221be431283d483ff0c8401383e1073a1a34312820f1b7a19ec176800504a1058e20e815b08a6009c217863b0c7208340b184570ae22bc40ff84a7093e3b345f6800883ff056c20e81630642115c106863d0c72388c229853508420194004832b03fe19ec0ec82390dd209ec0338f05012e166c0c6807082c7114c0ad842f0cd6087471189690dd61ba40b18735804e06f42b8873509b62bc20b1c15b08a6140c0138757037a22ac26d8af102c626fc3ca898d879e0f3403848ab837a166c089818d115525a60ad866b1c4610bc10e84530a06009c1908757037a1be423a858d07821cd41d4816102420624455c071079a1e5649589251236096c4558e308e6b15c4578858f818e2722106c21d08161cd43758003083a08340d785890b1e06f407d84c6841b001420e815b07c225a41288795000a1074128866b085e056c2298027041925a6335842f083a056c229802705da1e54106c4570ae20834578827f019e34f426a8a7e8f2b010413f802109b2049a39ac005043a10740ad83210df234c42c88ac904a108763ca8e23085e1cd40ad8623083a114c01389690dda164423a858d19fe0f841e0898d0012294c22b821d07523cbc0598aeb00e1294e2b8842115e12636698824100e2062467b84570ae208345788287019e34f453f496b81da04824b4c62306421be2453c6230efe1e042c3818d1d151e5622985bd02b61cd401384530d1a0c5c311841d05920a04120868700ce1be41ec85870b1a1e5239ac15b0c46114c01386790cd61cd410783211e460f8437c847507820ea429584308e6b114c0ad866b0e6a188c14082410df2161c2c884750b1a0f840388795831210c427884c28b7b0ecc2de84308e6b0c840ad467b8df20a1c23a80448ba30f2c1f080670b12128e3598784883b056c170c2530029048e0de802715b211d42cd84ef1d2a048c0b08af10946136c0de8ad907920efc20e814905c2299451c88a308160924004454188a6009c1ce857115e210bc27984f514ee150469a80650b9a174460180ef0cf517460de8ad907b619b423a80970ba2166c08e8bfc8cf706f40c78c028b9b16b45294541804e13cc2788a770b7a34d45a3881f0011056e48a80270a82114c0ad837b123615c42c284ef13b6205c5784585837a114c013858513b62bc426d87348b0b009c4958395123e1ca41ce81bd122a19242818a770ea623bc4a684d90b361ba437286ed08ea0f8467c818101b601c41e682ed1a0e08b478b415b837a24740ad8ad908ea161426c859a8b0b009c495815b07961c8c1df81bd0a06) (ReplayFast.packedGroup 6 0x59c48e89250cc6245448d834d105a25045bc82fb12520a9635789ed0751059e492891506fe1f6c0b3871d127a08b4452894d06c9059e1a98356828f03bc495843f036224440de84db02ce24741e583e1028e031c5fe808f024d051e0de83cb07c219ac1d484f90e820cbc4f382a50bf603ac0a341679222136c0b3881712350a5e4c6842c8413031c26d873d0596232a0b3c9250cc624540f6837b067e1edc416894110521a3a077c92b087e06c449280ef02ce24741e5839d1236331c14b86491b520824325c40b02b50a5e48a891d073a281448d8cc7068e20b44a083cb124a2de417d8929052e082618d84210d5e1cfc37b846f04110bee48a89250c32246c5028cc715ae0d1c2878523105a1eb44a081e10c962144401803b16820bec135416782ce20561ce891a8fb7036c52c435789aa1ce429885270613129c218426185260ebc4ca4167922a03bc1bf8925125610fc0d8805903e235bc413882d129a1eb40b386490cae19446d48687123e2f0c5238261150208b43078e4682cf24946b7882d128224541bf8db70fb624544928d6f105a25043d681f10c3236943258a1503c2143c2918925122a07c41bf835301fa2d046a88a591c9e02640b340ef922206f41ab891d07960ccc184856101de3b1c2ac4357836224ac1ce891b00b210fc48884db122a2814492837b1322209c416894d11621eb440a86490cae36a413085a1045a34ec307815f14620b646e1817700ff01fc183426186361abc37b8261131a0d5c3c24815922a0e7448d8925132220b44a0837b16f21edc3edc9290d1e0a5c18d86af1b211ede48a8925122206f430c8a150a0628fa39cc55d14b20b142cb468f83e21a3c50a85c50f22143c29185a310a2242a21fc1b1122a24ac490843f0a4224941ce81ed0cc620a41ca891f0e521d4c398c8f511520fac2e5443f8a422454492891b140a10fc39c8b7f0e611ce6492866310522e2a398c911037a24a418d873106662472398c9251322179e417882d12a625041e8443f83e2186432b8b8a85471d0415141b18ae206c46f08925123607d448a892b0cc610fc2e3891109d61dc4414803b1e321e444868805068e20b43d6894104d6236449e81e105a208da2e3c5351702136c02e89d50b3a044422288f0887f2494331891b122a07d402c8b8106f636ec413882d127625343d6881b128223d42e38895123e1ca449c8a4717861d4c21f8791121e20a416f87c0887f186417f82df111610fc3db82c28b8f14d448884db147d06c62b887311bc2249448d89151256248448e8a63124224541e589250cc6016441483eb0e72331449488a50bce06c445885c68ee30bfc01d8aae8e73138459d4735912a247a398c5711bc2249448d8915125624841bd8663124a20a41f58a068dff08bc49f46eb8d5e188c37c41bb83763be21ebc3d716211ba63578a1c8b8f1a445cc86ae859714c416543d1924a20a41f58bc70b8d0a963a089ed07a20a941c946e78e7a1aac49646e38d6a191a336c2ed00e10f4e3a083d31029044e26d81128cd7300c1d480ef13cd18ee29084d1157118165df86048c730f143c0461b8db61a442c445e58a52179230bc7391ae517ee16d8558811f023c37f45f98efa16622f3c7850ac2300a2e8c87316c510ee232843a854b0a941b8458987961e0222ec98d0766108202ac45d00a90eb61d689488b0b15844da45418aba27ea0b3c16701f5147e49484fd8c2e2492278cf2b0d16129e35a873d1259128e19283e0893f13f40a4442d88421e041f086bb064d1086357878082ff0f8438781b902fd0cce1e583e081630ccc0a480b0883b12ac6a643f3837a04f405480f31d2a28e45538cf907e6295c176886708ea048c1e580cd0dee10b4362861e87e706f409e8aa710ce300c09180cd160a18a42fb8a3887ab03341f041b18362300a1b1c13d0de50d261d88ea507e626f2089c75707520f0423a8112865b188c57e42f3876226f2138c93b067d05a61d48065078211d474c416383ea2b5a0adc55d0bc504f60ad891b02c604f44ed892513be0e542b8891f02d20f74138415b82c6009c495813d13b6249422984310c6e18ec4ef815b0c92140c0fa8ad70c1a186c453891482c7009c495813d13b624944ef815b0a0607fc378891a827b056c0b182f303fe249409e891a82c713cc27781630ab224720b1c0271256149c49084f109e613bc0ad86490a061dfc4fd81630756246c1a088c3105e24ec06d895311ea130c2658a9085e7009c495815b0c92140c4ed84ef09e60bcc48d816303fe1dfa179c959123e0d0449d88f50ea61c8c151c3c513f5081e49082390682379c49d87050bcd04f6293813d124105a6013892b0e5205a40ad86490a0616843068c890ea6245400a88ef0642081c48e894d07c224441d5898d167a1da2138c58909463c120ffc1ff040e15c413884ef09e2149c2a08585123909c60ff8207122a05a4281802704e1081e1ce8453004e0c842b8820715e21cd433582ca840f009c2178a77040e10820ffc1690e32056c22986490a06009c0ff89210a4e09c4187872313b624444928431002a277c2d0860d0c5a24741ca8753123e23bc47a83b1129a210c45483631c26016c2e180df1aa109c6495872313b6249464489de83ff05a438c816302b619242818027047209c433c81ff054624ac4ed8911122a)) (q (ReplayFast.packedGroup 6 0xebe39a892b011a3664492432d813e023431186af06421bac6ce8479076633bc63484bb0efd0c56495809f011a1e3c49486230d5e0c846ce86f307661a341968e5f084108ce6e6891b086a2d3449281f5046624441a2882d128220bc44e808d002a115c2b9892116a6066c04f802b125219645468315194627ec6ee854d0ac61d742188433095a132c520837d0a3e00c406f84650b8a15ec2848bd8862b24944948659013e0eac4c680730a3e0eba119cb4d122a246c04f82331242135c18a43af83ea0cfc4d98271104e211c4a681b119b50c564908a8d16a610b442a8ddd194616144c64233924a15cc046409f875e08cc046892512560c541198dcf04662494046809f12220ebc49584350ae2168438e851b0cc61ca43a988ef1cae15640cd88fb0fe62a6447a88a90c1a2cf441081e50f3e16da2dfcbf11c1516de0aa81310f8d1566331872905f50ebe1d08233813e249448d83af0466094c49584eb05bb198c6db4233875e246c04f808d124a2d34546860f04a607d402c85a1122213ac45a8827105a253445887ad12820b7c5f28b711a1e199449482dd123a162434885eb044e373448888b5105e1fc40cd802904661fec49042dd9a762a040af82dd02ee1a921d7c925013e0ebc29bc91b1256005422b849a887f246c00a8457067d0fc649084cf0a262a421d7c09f011a24945a6891b03ea01642d08911086a005422b84550c1a2cf40cd89631482270c1be8827006e10444a688b11c6a382a18ac7970ae1027e492808d013e0c542d08571072a24ac28d891f0c1a198c394875311ea22a44108a670b86076c49083e309ae31f218ac3a1013f0234492891b013e0c541d78d0f05fe22a446a83d2875f183c129891b125224ac1d7866317b614dc28d8daf02c50ebe1298929125610fc718431186220f8218ac925013e183c48d808d151a0c5432c8d0f05fe2ab423288a9123a235430d4315951a094c48d89290736247c18a891d09f2162218ac37b1a762a045148db705ba0ebc01c86530d49027e48d8315013d0f4e396892a813f249448d808d122a24a4190809f07e224ac3318e310a3622a447a87530e52247c1e28859145e0f4c03843f1924a246c0468321013e15cc49081f5151a1b0c2ac88210c920fc430b84310b0b010c036892116a61ec426b8b010b6e31a413f80a70e2d15662708924813f01642d08bdb169a0f8449588950756198c718891f00b6229445487291086395c47a838907161d4c147809f0a26145c3d087c68a6f12dc1e983a889f31acc25bc3cb1562128c7498070887f22bc4188dbb123a0f2c75f83e08647036c191442d951a0c7c4da898d085910e6363851f193e24aa216c56913f50fc6546875d0a76377423c875e850b27f4142432384420d9a05fc0bf01660022165c925099a2d5214dc6b5053502360468a8d05960f742a042cb8646023454683f105960f821f8c08d085a0fc4546832308720e841d58d5d123624743ed88c2885b0234546832308720fc42168924887315642c28332885b0e845a580271252246c6ae88e512410fc60468925122206f45a58b6907e2248426d8533147d0fc60fa8027096e24a21b4c6bb0f010c8e0468a8d0a82263403983cb075602341cd8b4d16960e84013891b122a36bc492891f122a24a448d882904750b2e4da856113f50a3648a89291de6246a0ddc36912350236046892a83532c04128407d89b201f40b081a8820308f46f6408d851a06ec080808d04a624942ae801513f61c8439f873d08620b2c1ce866306460bec490432389aa14c439c42fb8a4213441f589aa859702342ae810113f61d043908785051a06ec129843512360ea46b7831312760f8447a82cb1e090a362b8828d12350b2e35d86b3081636a40ad89ad12410a365c081bb0202023412989250aba10d44fd873f0e7a10c42768539099613542cc892108de35bc1f58da90a3e0c8a0ddc101011a157448881bd1e1606f41f08321145e13642df898882030234492855d07560f144c68101037506c61c4838b0516112c0968ccc829f1ca441a8837108a2bbc1c4852303610406039891f04a6005421a82cb05f60e74080892102b6102c1ab41018cc61ca42908aef0ea6220447788fb11f2210c5a287f307120e2c5fa828d051e0a2c4a489bd0f7a053c1f88799093a07dc08087a285f7247c394891b1aba0ea402c8d011ade1f6c413893b1242253442188f506c20e244d6853705f50b2e2b8891b1aba0b2a17dc1c705aa194414942cb80e60b2c26a85351dbd0b2e02c8729124213441f583411a0230fc5c98827105e24ec07088351086254c47a83610712388429b82d50fd106ee4888925011a15744c683cf136a010c1e2891f0e520f3426c807d03763b7c4948da90a0605843a988f5110222a46118f45124227ac063815b075233d44f1423b8cb207b413889b3108e20641c4821f03630a3c4de41678b0e1bda0a3c1ed0cc60cfc7248f19104e20b43a4891f140e25344218941071610e45238ce917ca05c4272899481df14c477e407f99b6099c13583af00fd023649281b1087e245449580ef03da051c0b3891d07960b2c1ca8c3d123e0884394823b0b4224f43078c89183e22bc287852305f61e444858851051e023217dc81305fe00ec134423b879630f41248ded17fa135411d42cb836210fc49580ef028e) (ReplayFast.packedGroup 6 0x27e0bf891b0bda249404f8253124206cc5c088290b8e244427580bd06a60b743318163007607d4503896507de0f9c413882d0f5a250416f826b11b230245f281e105ee1c1c2928dd11b42139406e80a0817b244401d8253123613ac33181f500b224746dd8a07104e20b41f7894d0f5a0b7c46c80bd11d906ce492866300aa1e2c0fa889510f2247a0bfc91b0bda2494331809f10520fac2708cc482e3015431f8924813f246c4948435002a2d34495809f170205fc49081b302e21cd20d9c53508ae136c02e80ef096a23c4093417180aa0ec449281f5067e1bc424d823f1b36209c272828b129a210c6678a011006026c0b88bd682ff027c494891b169a24ac4928435122a00540bf845703720a94270892517020c8444a891f07c207d41f586630b9210543118d8b159e126428184cb0b2e04844c284bf03650a9649283eb12361684306882283732e0422b891b02c202fc6a1882d128238c4311823d15fa13642368efd086105fe02a89250de2142c28e8735124a07d419f8827129a01541d88a01047e366c147809b02e2300204fc91b169a24ac02a89250f162744046c3c311f5016e39f856313f5015602a839d1236016c04f82a5011a249402a817f03e2357a0bfce37002a105c49489150a8a209c417893b0fe223d438a819b0a36055402c87291532256409884030c92194437487a10b42395c56287c6821f032c004405b80b6244448d809f021e0154343891f124a0a940f8808d0a3606e2087c91b013e0154494831b05921abc0bf8daf021d05fe1e5817f0b110b26494891b013e094c1648daf07960a5e27c8296859324a441480550636246c152808d0a3624940f8825315ae043c32484f90c521bca087c91d1236015438a89291052015418d8925054a264449d88f5105a25043d6882f12a6209c421894d011a146c0f880590e52291c3a986490ca2198403f8221045a0894357829305961bdc1d589210842328c3c284850e161cfc3038431097229f202dc09f1236244419182a500aa0234492805b122a015408787148373195c6c5410f854a1ca402a8313011a146c49286571a5e23e444e88f710e623bc421878f0e8e13f41e9846505a61b5c348810f07c21e140c88d3e821f0eac4c6838b00e604b4499405b9252245400a892106361a1c48f805b032206e455886b31b5a1824311840b0592192437b8479088e111424284d7098a043c25a42c98b421ca402c851b0ea623bc47d88f51cae1fcc4548c6f0b8a079c0aa812f052304c4599405b8d0e247c18d80590a360f841d5898d00e6010c16486090c46168402d86490ca2198414887ed104e2294637834503b6079c13f8f070e06055c02582cc8523168439488431cae0e2c1c4812f026204b4241829080b71ca402c875300b623bc47a884311520e2c1c485c30b8a04bc09683e719920a42191c0550e2a0a940468ac5124904961f083ab131a010c13f832302490c5635986f285930a1414382c90dd10aa62d986b50c010a9649580551695051e1d587691319027e6f080558552015417f89250c32196404681470f1e327c1964055925224940a3866300aa2444154809f011a1abc11d891f0e520cb428d875311de23ec47a881d115207260e48e44828f1a140a34055854a24ac49489250cc60aa40f68147013e02342b883950a3620a448f87290ea623bc47d88f511ee210c40e88a916862f942e583e3083624840638055137a0eac21084d711250ade26b89e117e625e409389b5086e2ac2154c2a5011a249418a8929065a0aa432c892b1a8a2442154c147067603f4046809f054a0c5449482b705520e0c4208877107e0cb44928659072a10d4495891f1cd21ca447788f7108621cc28f843908ca13ec60d82f917e22b9435342b78f1e24aa154c32d124a0c544948659028e2454152809f011a0e5421a892b123e39a439488ef11ee2534421887306ba24840638ecd0a3e10e42328c1b09f60bd434882b719460f841548a1b15610ade1d5898d03620adc1af435d811a1254492432d8ae2051a18ac147122a0a9404f86af0c460c843798d9d0df20ecc346845d012216cc143839118910a961d0814684771d0431c42338e1e287a0a3c91b0466051c11d892b062a36bc04689250cc6027c152892905fe1e3c21c4315811a146c49286631052058a11dc91b028e08cc046823b158e244211dc09f00562a340a38233124a246c046823b1b5e0f2c6518573124237743ae8689089e135c63a423b8466249404f802b1252186417f8659151a246c0a381f5011a09c446a881916860e6c48f823b07561e04348835c828f2494046809f123608cc5a6814704a624ac48884eb062a247c3a083c508421dc4494431584a613ac488866312c624ec47a89390e521d4c2ba882f1486338a14bc5890e1e295a0a3c73512362d3449589250cc608cc0468729028e24a417f86190f1e11945494147924a023420d892100ba0e145ed81470e7e1cf4218853d1d01051e04f86af04a6249402c858908420a5c6d7891d075601cc41481468467246c1198315124a07d404f808d12560cb448f8741078a10844948e69075f35ec47d432d8a36363a18ac9150466249448d81f51256005421a8663065a10fc22b88271276253447a831512721cd2196c92b124a02341d7892100ba0cb428f89290f1e07d43318db30689))) (q (q (ReplayFast.packedGroup 6 0x135466d80cb04422c3c57e843081ff246c4888d5d0922249430685a100aa1c8c0088de10d0e0d0448f8827105a315c1d8894d108625046808cdb071631bc06f822f052103761878928819714c42378182818b2b6c0c584c0817b00446f0409f925600445a5402d868a23f4412402991ae2e9433b401180aa00a4492802d013e004448f80bd072a246a05ec02d00520154492809f0022247c12987891dae36bc51684ea813f00a402a802d0f121c8c49286c70a3e196421a871b013e15c41ca8a0d123e23bc47a83b11086260c45489730712384c395876f05ae04bc09888cd1aa2320c1578da4813f00b401480550f122494363851f0cb2246c0fa8b50805b24ac1d080cb125602f45a68533005a094c49280290cb21b1c48d828d122206f426d8f330b2e0e6c2a6891f02c6027c48e80c504ed027e49281ed0052196402a809f132102f64958b69124a00a432c84650d8e147c01682ff00aa1e3437088d503da02f2016c0cb125600a4363851f00aa249432c8435002a0e8448d802d03ea14cc5a680dd08ae0cfc41689410b960f8c0fe40dd8a6606f426d839b0b2e247c2a68345013f0ec4397871b104e20b44218983103601d44cc87750d9a0b0a016c02908ca015421a8915019624ac363851f124a196448d81f50c16027c48885ed005a247c39d8a850b8a167c06e89bb066a314a016c9250052015421a81f50d8e147c01640dd89222d4c15b409f924a00a423280550c1607d43c6871b0cb203fc269833f04e226cc413882f105a226c46a8903129a290c4a084fb05a62f8c2e585c51a220fbc2d2809f0f31032e0148055124a248406e87230f12032c0f68c1c81972494014892101ba0154391878902d6246c24a86c70a3e196448a84350326090c5068c1d0196244447781db037a05fc421832b0b6a08f40ec82890eee373a0c9c0dd124a00a449080550e461e240b58571123505ae0fa8c1c81bb24ac1d0892100522494175891a8197015438d8723005224943c487e111de260c2d08d1318c22d6460381e503ee0c0433440bd92760d12050c0cb08c230b43ee8ecb001100a60148928807f148c1f38e410ea500a601480bd0366248401f816b122a20a449281ed01ba02840c980550e46198c26a84850372140c293853113a6399c3a98431106a168c47788fb11ea210c40e88a91686172c1f183e707de12c46f6832b034e247c4fb856d123a0eac1248c3c837313544e58c391dfa11bc0d78f0510ce124a0b5c0550642188c6618ded02d606e40ff858d149d06e66f68d3d0966215c3f2894f1ad505ae69e84b113c21f9201fc0dd0366248405e819300aa1c8c492803f122a18a45348c89123a140c26a848503fa30e407c886710ad00fe050892501ba16840c9860d167a015401481b31242198c05e8253086a0e5448f83b1073e00fc45485c307c60f9c2b6884303fa23bc0b541b38326015406e8723124a198c17d80a0832702f401489110326205c49041938052064c2b880dd122a20a449281ed00aa198c290873104b5064e01480bd037a064c49084db0b1d064e05e80290ae203740de8055124a198c290825b11ea22a45338cc302ff1bf426c8121158203b4004417d8eca33e20b8c3a70eed02f605e89110052037405081711b9e249402a878b13a223ec40e866311ea22a40e488ee82e3249402a80dd0f1602844e888fb0fe623bc42180bd1222146c0cd8029086a0e5448f83b100ea0562095c71b0c06247a06ec685005102f64948029017a24ac06e8435123a094c0b88921018e231a06ec0a1017a24ac02a878b124a146c391875111ea22a447d881d11de210c331802901ba07b44148b430b9627046e780550692249206ec0a1017a24ac02a878b0a361c8c3a888ef130600a448a80dd19861bf409589211a7a0ada095c02900aa245405e892b01421e2c492851b0e461d44477898301ba1c6c47a8881099a2afc59f81f70c06373a06ec32100aa1e2c49286630b42037449080c71a7a0e5448f89990a9a135c5738d370962312430487e481bb01543c58c25124902f61d08028814315c4014409f9b72037c11a8e551999023634f87ca805301540148723124a198c48d809f03ea02f412980dd011a2444275834d104e20b449d894d0f5a206c4a088f516861d4c2878523105200ec0f08be5082a09ac46c8d5110d60bdc4028995046e064c1dc817901c204ac0be408d80aa24a448d809f005202f404680dd0e461d1c49281bd03662474050892109b620a40bf41b38cd60efc1d4417f80aa1c8c492866303ea01641bd8dbb142a09c4413882d0a06143c2918819120625344a0859716862f942a68851176a336c509877481bb24943318162817b24a402a80290e4624943a3809f123607d448a80150142248405e80dd08ae37f437885030c4613540c1811308de3c14120846315fa1a32089c0ef18710376492891b013e00a402a872301422484494891506421d1c089808d80aa24940468ab2817b249404f8029122a24a43a38537124a246c02a8723014224841908747022601543a3851b0f290286331808d135900a6050892b1236027c49281f512522484015839b123e02f401480dd1d4224720b1c92503ea2a145bc40dd80aa2c3449240bd92560e6c48f8055086a24a448d89250056009c04f81f50c1a00b2050c92b124a24a4013891b0ae6) (ReplayFast.packedGroup 6 0x27e400842b791c20042152c305002103060608010852b310400842918ade004213bcdbd002109c66df801084b72924008424d9afa0042123cb730021090e68a801084771eec0084237948a004211ac03f0b5508be45d8010844f289c00842178ce20042108c5dd002108061008010841f0844008420d842e0042102c2050021082633f801083ff0fdc00841fb8baa00420fcc5d3002107de1fe801083eb175c00841f18bb200420f6c5df0021079e2f0801083cb16c400841e18b5e00420e4c7f5002106e633c8010836f189400841b38cea00420d3c20f002104460088571065237b45fe8395042e27d43b080f7134a0f2424f408f8e7e17ea03ccba5139e24e465285230c9a01e2023c4870f2500be4958011123600bc2d680471222062c04f808f12ce082410b82051e720a52047c011073a2454012892908ca262c2b840478022246c0178911018e062c0d38967037a044410b8047011e0e54036806b07b20f820d3c011123600bc1ce89110316031c3c5891d072a24542b8851b025639a43aa89290c9229cc44489f50327135c468412b8a36247c1d8871b0f161c8c47788f71086260c43980750eee0e2c41282d713322efc5b1828f025e21a45af812b0cce0fa4221418b8022031c2d68621144e3b94766800882d700442d6861f0cf21abc59786b1048e18020b1c6af04760ea2080c01109ae01745ed8979024226144da80ed048215ba075c0110b5a177c2538c4080ab0044310846706260a1c10683e0805f24ac02a8253123615c4017809f12520e7473a8356805f00442b8891d06fe009412985ad09220e741ca891f005e2d4c26a80eb1bda0d3c1a581010a221e2446d88fb1212239c64b8593133103ae26a891d06de26c428180eb0f12325c2bb88ee81d700442d6892901d6187c1028b02805f004448e802500221e2c28d819b07621c6c391837f01fa16b422a8cad0a9e00bc206861f1cea24a2017c03b0a36066c1bf87d70fda202444b88ef005d04060088ded040a16b4494861f160629cc2ee8527090e12a40db86ed030503ae49480110c3e22344ed8463049900be0178a9911c63a0c3aa8655127d02f6008861f0cf20c6c3ac86f2813f00442d6861f0d621abc22e83b30c021dfc0368acb0ac62c0a02ac01101fa16b448d89150c42289c1078bf906a204046b2403f8b7600460088df10022015404f839d123602f4492801503e200fc06ec3af1565027e48e805501ba246c48c809f124a015405e803f0e461e2c55988ef11f6210c4c1883102c6247c1d882d70eee20941c5863101d5048e05484d701e6110467d835a81ff00cc211403590061ef401a83031019032e1948ad91ace091461e403f819600fc49040cb81fe032c0088123002a0e7422b412381fe2444065801104a60e7466340ff802237c4008839d1236249402a8723024610d448a8015017a14840b1891f02d624a41f5857d099603fc2d0860d0b82270c23f848103ce07e40c5865103f5062e63589ac81ff004402a81bd03260c4c1f080ff0315064e09e846d13bd062e3118a4f08c611bc1ec8189031a2aa20b5c0550762016449287890cae2bdc4b988ef11f6210c4c188310eee0b5c39580ea824700441ce891b140a378429085e70689032e008868700223784008839d123e032c502891b124a256c417882d12a625045a5892b0a420f42065c011073a246c21a8b4b1256378449283410a42209c4ac88430ca2198406540dd80220e72065c0550e5e00441d888c10eee0b540c54079976e2e344ca403f8022378403c81bd09b6032c0088df1024624a418d80ef01ba2494065801100f237c426d839d123606f448e8991104e210c4a68daf00aa1c8c02c8a05105200fc0b5850315ae1944343891f076208fc46b8a470317071c149416b924a264441389831086253402a872300b200442cb854d0d0e247c1d8823f11ae291c3ba81c70c620a4a01fc661007d048e02a8011073a246c5028925075e2bda03cc011102a02f449280cb03e220a402a809f0e4600440918911070200ec1a38827105e20b449d884313061fc43d6894111ea30dc135822105a201e41a98d05123e05ec291850f02d61684410822718de1944783842914f20e320b5c50f0a4624940f8805902d61d2c2e281e10b46293411b417b97ea0c1c0cc8e0882d70154391892514661c94652876f0cc217f203cc0cb124a20a404f8123122200ec1c081f1068e20b43d68c3704d60b4449d88f5128220bc3f888271086253402c80550e46004448e822502c6247c1d88bc30c4e0c1c0cc807908060564149874b1721048e49280cb013e094c02a878909d63b5a075c345025e05ea05cc0b701d602e2065c91501961b1c091801100aa249405485c7102e24645a58da9086a24ac48d878915ee23bc421898302c6247c1d88777174a25cc395812f02f63d0a0b1c0110d0d048e0088df1002200541ce84570245043e230810e8247032c02a892515ee23ec41883411235044e6258de318e9032e065891481bb1d5c56c81230ec9032e49480dd0196102c26d81bd01de004418b83e10d0e02a458789df0226371c0088055031a161c1ec82f1061503fe711816a81bb24a400880dd086a00541ce891b1222357407f81628197188c00884d501962c3c4ef843102d71aa450e41638c46004402a86870682247c41383b1129a)) (q (ReplayFast.packedGroup 6 0x76c22c83c3013e0cfc49d88f504ba39a4494835d0ade1abc11783b30da9097604f81db08b20f0c04c83e7044e10fc1008489022208bc494878f173e22b448f872115e508be1e1856f0d5e12842be409f83b624442338915013e24a43c78d5f042a080c0ed845902220c8c0ec81f9156e140c29e8b2708620a6c48f403f922200bc22c80dd0786097404c83e707a2084432481ff076600fc28d8d4512b224a448f83c50841026648a809f1b7624a42e8882c807f11540178059078612441f3822707a208440ff83b3055224a41c1868b0f1e119467f862d00123ce404c822f066e247c5cf87291ba6078c0f988f511f200fc3d287ff113a138c3e442a987860f9c11386af094233fc088425d89fa24a43c7891108b2097448a8de10a36245a12ec4fd125224441e183e70b4635146f041d988ce0f0c19181f5052a1cf435a81d10551044679c873f0a5e002409d85630a0103764958111005e0f0c06e891d12521e2412e84db037a07646d7891507ce089c2d18a0d11de260c181836d0d22209448f8383040210fc4dd8f39027e0e6463483f500e21adc218438387ce0f0c1e882110c6e07fc345436d87860f9c1138cff001226ec4b5430388ce0c0a0ecc9290f1200bc1b684db12521e246f081d903b6080c384850310d907663c48723060624544e281d913760d040e188271276210c47a8c911baa1a1c48f83b10525076626d83c307320c8c07481ed052a076428181ca83b30f0c4368c4b11960a640ec85f714e10c0e1e183e7062603a41408399047a26ea12ec0dd022200bc12e8daf122a0c0c21f80b709ae3a044bc8ae709de15aa181c3c307ce0f4410881ff07061a2c217863719fe26ec181810087070f9c1898281048208f43d8425d92521e24017836d04b90c0e2a38e8084bb1e246f081cf8a36072e364871481d30844181829481bb1c8c088802f067624740e5878b04ba03a46d781db122a037408041cb837a0e0c05e855b0aee0e0c26d835d078612140608219039e072c629844109e611b22bbc4db064210fc3ab80b71e620ea22adc53514550e0e1ae83c3069210a4196c13d08d9097601787230f1603a40ed814182ba1c22074c33b09fa15dc47d88311b762454190834d07860d74113856f0852084414082871e5e08f40218ab10012018c03880b701d204fc0a08121094a0ea40b24111822224aa11fc1e918b1060e1ae81830b2e11d433e4111822200bc22c823f03b624444cd892904ba37f419681fb027a07f2196c35d03b60cfc41687ad07060d7423183c303ea07dc19d839f1346293c21f8f390d5211d414a80710a4e156c0a088bd075109760ed833f105a1eb412e878b0a6a0cb40fd81fc865b0d740ed832d07072454291802500761b64379432d86ba0f0c0fa81f7170214d42b7839f1346293c21f810f0d5211d414a8063056304ec0b2425d83b6247419f893b11ea0d7441383c3141a19240fa82b103ee24ec47a83c3194e227c48f832d04b908fe088802f08b22474488823f1ade24ec47a8ab307063a1c49443839ade20b43d683c306ba0d2409e8383122a00940f4803b0b4b09ac110860109aa1b940c14383869204f41e1835d085210dc26a8942847f00bc22c8111047e24a43c4836d8cba255c50642b18c4e1cd211fc459123a244402c83c306ba0d24108864907c60db448a80251b7607a401d8827105e20b449d894d0f5a23d416f826f141a0bd43c58b8107c222541d5891f11da08fc15887a286db0f0c1ae84290a5e0d242d28cff047a1b9444a891f06da1e2c0c18f3709720e0a2d2c3c306ba10a4297810f112a247c1b6878b06dd0db61ae8723078615dc20688ee822324ac017891d022224a43c4891108b237846b78827127623d455986270e290a9e3a2836c822300bc49584fd017a076c22c8976805f00bc48d8329073a0f0c2428111040a09240ec830d01960e5403682a6802332a400845a38e3e00422d0cec50021164e2e680108b1f2eec008457d946a0042278c4f1002115de4a280108ae7259c008456f8d6200421fac3f50021156637780108a6f19cc00845258ee6004200cc0190021148e3ac801087f70fec00844bd897a004228fc7a90021009601280108a233a44008450994ba004227ecb2f002113e65f5801089cb2e8400844e19e42004201fc03f163112fe589801089772b7c00844b5966a0042256cb470021085610a80108953271c008446788ce0042250c9db0021127e507801089371a0400842138426004224cc993002112562ed80108417082c0084493957a0042241c8cf0021117652f80108407080c0084443916e0042220c88d002110fe676801086db0db4008431d863a0042139c27300210aae1558010887322e400842838506004221bcf23002110a65818010883734ac00844159dca00420e6c1cd00210ff651e801087ef128400843ef977a00421f5cd2300210fa669a801087cf188400843d392fe00421e8c92700210f0e2d68010875f2774008439f939a00421c2c9d700210e0e626801086bf2584008435d8c3e00421adcb3900210d365258010869329cc00843359aaa0042196cda300210c8e6d38010862f385c008430f8e6e0042185ce6f00210c1e2dc8010860b2f24008430394c2004217dc92300210bae550801085bb316c00842d39b0e0042168cd5900210b2e4fa80108593) (q (ReplayFast.packedGroup 6 0x11c01a85e50ab1011e1d08028806b00a401a8047048e0aac1e1809f18a5011e01a8029001e0f0c0504035923a026403c8915008e00a448d802b12520dec3c6800f09ae121401a891f06d6209c6dd40798052091c1e88079087d0266014891b005624a43c68029085e2474023800f09ae00d404c891f122a1cbc1d8837b12ca2b4c41340ad801e0f0c26b848518a603046164087815e02b40b2811f010e018a051c53f1455028624284d70a5a158c05e8a2b12de213c26180f10289027e023802905560f0c3ae8d770a7610c435a8ca3071e191a04cc3e7001e062c01582ab0786314c03c83390402026203cc00f016e135c03c409999fe08f436082e5050101e65738979137100d600784d7090a030401a4047969600a201ac3c3130100a601a8028807f30b45ad402f84820f4a014c03f0052026403c802f0676003c26d8047037a028404f892b123a24a448a891f0cba36ec394893b11ea1d4c28184a7052a31d204fc00f0752040204cc35d013d01e6014803f0786003c26d80bd0e8206f41e28ca313f60da42b0843100e214c44834029808e00fc495891d005e0cec014891f014624a43c78dd311f620c40178dbb122a003c01f807907061aec10087b080f30f9c00783c30c0233fc12087b08053011c495802f0676247401f802900f20262051c00f07861abc1ae856f0c020ecc26b848518a6086c1568339016e2b9c2588563085210c40fd864680f31d041e183e7044e028c1c1820100f100a63a0800f07861abc1ae85ff0c02028c0148487054e02f451284b90f0d028e1e1822719fe01e2023c03f008e003c26d83c3037a0284191849301d6076410181f913761de2023c92b005e00fc343891f014624a402389151b5e37843c7851b0d9102f624388e9054e030400440a3869a05aa050c2db0a4e165a03ccdf718a5011e00783c307ce089c233831301d20a1c14084870e7e010c120823d0e2e26340388ab1001202bc0568567031d00a61e1835d0ade00a201fc0dd006b048c007402595663782007c00f004a0aac48884e5006a0cec015828d169500d600780250142246a012c035001e0d4c017892b086a24441c08047004a00fc5c180c8807f00941a984350702094c19d803f170624a2012c353086a07a41e58381004a01e432480bd014624a205ec35d045e1cfc210407986a610d40f48381004a00ec269807912521974051c2ff0f1e10ea023c035001e0f2c4888353086a0e0401283c3008e023c1918ca3092610c414a8c2d0a62096c0f6803b017a12cc00481db01460d146fc8378808f24440078353086a0e0401a83c3049224a43c78047049224a43c78353086a0e0401283c3092630b401d84d308ca02f438b83b3036e096c0ed8d5f0399092635781b9090615f205ec4871e72096c1248203131e10c201ac00f06a600d4155891109ca10d41d0802b1236331c4948b831695028615584850b2500d60078353005e24ac21a8911070200d40f480a1017a266c064c1e9004a0e041e18929027a0d7401d833f105a1eb42d240bd86a610d41c08253067600fc494865d0f1232ac11f403f87860d74291803f069102861a9843507021c8c3c580a10c921f7c50640a186a610d4012838109a600ec03c8d9f125101e61a9843503d20094129833b07860d741a481f515460f8c19a84071516108a01ac00f06a610d40178911070224ac1e180c9017a24a43c48047125600bc0078911019202f4494878906a610d401283810e4601641e18493185a00ec03c84cb18a600d40ed820300121a1c618891f0a9a0d0443c8827105a260c3d686cb0ed500d606480bd12521e241a98435004a0e0402c83c303da1a1c48f83410d92209c416893b0a06210c4c187ad11ea232c5d2876f1272324401a865b10a2137c65282950c8a028203cc911001e0d4c21a892b005e032405e89290f120e0402c8687123e378461f83410fb2240449d88f500f103261a9843507020f0c3c580c9008f19241918047123e255c49c40c98f160d4c21a802507020f0c2498c2d09a600ec064892908ca06dc0ed82031e721c5c6fe81cd821e073425983e31c05073628184f30a7a2c9c2188743123d06de2328353086a00941e1876703d903261a98435070213f40ed8976807f07d44628aa31ad500a60e68430801f00fc495891101920cec0158b4b051a003c01f892b01920cec1e183e7044e06dc1398029048e200412e8339047a10fc6b2425d815e158c427402985560f9c1c28b4b07860e7c1cd82ad005106de1e183e7044e121c79c8247073d032601f8685123500a615583c31aee1b8c218400f81ba0aac00785331e2206dc123400f81ba0e8406e802b12521e34488891d16960aac1e18457123600a41f3800f03b610fc1a3882718a6103419b891e80530a34488400f89a600ac49484650f1a0aac1e1825307ce0d6c1e8822707c6091c29684870786314c400891f07621cbc20680c9104e216c2038347083e003c0f1803700521ddc1d1828b121220f45d940298e36211c422883712022f0c01441b7890e1354163403f8e8e00fa053c1b71251027e1e1856f0dce16f201fc03f01ba0d5a01fc91d005e116406e833b078600fc0ed809f0042029c1a1882f1276290c47a825d0536043c10c8f391cd20f9c38b89290ade0eca14dc20101310976488846704062454547810e813f) (ReplayFast.packedGroup 6 0x24841e1892906ba020c09b852100f2256209bc029037a14ac2364083923a0ec448a837b001e2484014891106823404413882f01b6038406f894d1486218c2ab848b0992235c11c8407128e004c52a80a1084a020c4fb40879236247448a837b010e02ce2288686810f10ac48d891d122a0dec391800f12420f0c494835d112a0d0449d88f5135a01e632482dc805f246c48e891506f61c8c0078921122235bc3438895104e20bc49d8521129a290c4a988f5135a1954333823910a2217c6f38bb7176a3172016c91b12562474007892107ce00b43c48079010e247c059802f026e25b2017c3b10f12094c391871b005e19746e989f112e623bc47d84e902ea2534421898310621ddc709872b068a07cc3cd809b180e341c11a88070895021e3c4891b0e46021c343865d0e9e04de47d883107ce003c01483c3068a076c26c813712f2090c15b413787ce26d4143835f00863a72043c91d12362444043865d0e9e25546b740878646082a03cc92b005a1e2436383e7001e0f0c215842f010e247c0598079005d02ce48e891b0786244422b8d6f081a209a043c42f08561b1c1f3800f07861a1c03cc68b05b900b61f3802912520c8421b834d010e04dc03c845707c20324016408787ce00a44948321097e10c42508b1480f300a449483e7064212fc00783c300f204f416e4079826e247c217891b005224a41a683e7064212fc21b825309c2050c064875707d601e41ec80b3010e14620a1c91d0762003c4908029122208e458e8d6f1a02116c413882f01b6253442188630aae122c26487771c26101c1458bb307da00c420f41379256246c49483e7123a003c49083c311d210fc03c8211122208e41f18153112904ae0d383c306560e1a091c2ab041210f208fc2ab001e0f0c1f383850246263408f82dd042e10c429482db061600242478b8504e5048e15589fb19460b6c218411f840208ea08cc0e9001e157426c898709da166c2cb809115e2049c217841d0639040604f83e70786069c108844f01d203fe278839c81d7069c1e183e70422003c19082b700360c5a074c35d0131032619084bf0eae0fac0b440bd844a077c13340a187da03fa04cc09907861abc05040998d5e24b2017c3e7001e0f0c189846705ce0ada016c4e107b2063403e402980520e840174029805e24740078921123600ac266892908ca00a448a837b0c3a040428a8b4b03d20bfc5748c99150e20d4405889904de251c0bc81950af500a6064802f123600ac0078921123a040428a84cd093204641048477048e00b4129809908ae1264075805b005226340328e988133247c48d800f124214541a08abb187e209c02d8705106a210c1d5898d19b601cc0d8402d805e0e84017802b12521e3448e871b001e248448d80990192247c1d8872f01d203f4016891506f6259430e8827034225344218983140218141c5402d8192247c48e800f1242133448d802f005624a43c683c307ce040428a80bd0aa2046412380eb00520adc0ed8345005a20bc34e869512a622742358c1282330f9c1e883af03b60f8c4b8834482032d3401740eb891609ca074c0c9123e246c017802b12521e3448e871b0786244422b8d6f104e20bc4a68a4310c610340e083e7122903762008219054903261cd802e817b1e34341899f133102665a5802e8083003c49085130c120d745ce8928805f003c490892b0a2600bc48a804101320e740578929016f1e3c30e8b9c815f003c1e186af06ba10e41d982dd0efe158c2504099808200bc48a800f124224ac289891d0f160e742b8884b072a04aa020c02f122a003c490892b0a2624741e1891b06f6010404c81e91b76052c4138929129a1abc1ae80af0442336c1d58421014310e41d94099925600bc0208915123a246c1bd800f1242144c05689290f1e0322020c02f122a247448d837b001e248449585130f162f3448e892b0f1600bc48a837b001e248428981ca805f003c490892b0a260f0c1f3802f072a069c04f8211123e010432483e30e5224443a984cf11ea22046cb402f801e24844958513123602dc05e89290f1e037422b80e90142197447a88f9110222742668465167e27a42bc816f005e03ac715402f925602dc05e8929001e248406e845701d2028447c889d0cba23dc43984cd0f1e144c23285790a9a047c01780b3013202fa017c02f1562261408c843f01da33bc080411f85ea0f6c4db86dc823300bc55883e7050e0d7c1f58043023208f40048101931a01c409b818e81d721d40f981e318ed03a60178ab100a9037605e89290f1e246c00789210a2603262668ab8817b0f9c35783210de6128439f86d4816f247448d83e7001e248449583c3016e357405e8ab311f623d44188881068a076c266851e817b24ac391878b00b2003c49085131bc2212c47788f511f2210c4c18881113a133459f81b51752225448f83b10a92384c1c5879b07da07cc0268150816f24ac391878b12360f9c00789210a2624741e18b31109623bc2068734815f0f0c357835d0c0102b6357835d03720c6c379402f8d7600ba050c65d17ed010600783fd082a090411e8ab10012030c1f58041136a03c408f409f834e0f4204cc23d052101e61908034808f1d142458b4f035603c42b28143031d00d61f383eb1e4e0a42014c00309cd003e014800f055602b2007c00f0052))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc26c808700da33e2000c00d074200a4006800102460c240148001001a14a416d801305561dfc35d81ad0b32116c348875d0936192448d80e91252247408f891506f60bfc4b2861d16f5004e014800d000203a44888b4b023e0a32006c00f124224ac014800101d224a40068101122a004c1ca839d037a15c448f865d05fe1484394875311ee21cc016861d006a00bc57884d909d900d601480010ab900be000802901d224a401785990766116c23886db131a26da016c00d002615c40148001073a06f41e1873f17de0b2c08c4013805200040068101122a24ac0748929123a003c49083c312220dfc009802d0aba134401a805515e2114c226844303da076c10982ff1d9e306202ac00f12421344014891d00021574290837f01d224a41e1802f0b320ecc2248445088607b413d81db13ca084a01ac1bf1e0a263435d8784805b00a4000800d01d20f0c215873f05b62fbc3bf89fb05960f3c07d848b099217d407f40138ae200360008029001e24ac00981bd001a00b42ae84d90b2e13b4578402d9256246c006800f124214840098059000200a40748929123a137c39f82db13f60f144c6891f00e61ca4016891506f6187474489590d92209c41686d30cba193432d894d10861eb452380bd04c100b61e281bd07520152006c001005200d400685390611003601a8013123a246c0008029001e24840748929005a24541bd861d1bc219740f482ff1b7620bc41687ad1036396c05e826f058608a40198039094e10c4219800d00ae1ee43ce848101c61efc0b988c2805b00a40de800107ce1574016402f800200a43bf89fb005e166201ac029002606f448d800101d224a448e873f05b614ac3bf85990d22116c0458035122a18746f0865d05fe2dec6dd4035805206f400082db0a56166439f89fb131a024404a83e713d600d405f82b080a70b6c29585968027247448d800f124200a400080e91252244422b84d1002614846b7863b187e054c6f38a871276202c1f183e507da1c1423f88f50ea61924369865d0da2193424a893f017a2452009c91b1222115c0098001005203a44948b81112a247c1a0882d0f5a15746f0865d047e256448a850307ce00b62cc8053076611240164053800200a44968541005f1ad44c68471086100b600783c305ba11140fa4013923a0004014800f12421cfc16d89fb07560f144c6891f00e61ca41a08d01104e20bc245894d1086254c66d838907160b540e3812915361404281885e80032474014800f078600040138b4b169a24a409183a11236004c123843107360b74316891f0c120f9c1d8872f122a0dec17f81e912ca0e94413882d044a210c3d6881b071609bc10f80331e0d004e01480010742179448880290002009c4948b4d1696247448d84571ade209c41688430f5a08fc1cd891f07621cbc46080750362066401b846906020212000c91d0e36003c490892b0002004c48a802d072a0e7448f83b10ae2148401780790f12187432e82ff1ba625cc5d8831911de04b4098805280f300a40de800f078624a41ae84a106920b74164820d059612fc37e83de805f003c490892b000215c4290891d072a247c1d8839d0026245438d84df005e1e2430e865d05fe374c4b98bb1063223bc09680538d3a260c466402f8856003c0168029037a0f0c494835d065a0b72016c013122a00040078921125624741e1891106fe00b4041802f013e084c191807903da14841f18052813f24ac3c4891f0762197404f89f109d225ca041c02d0026245448e891106fe000426f8083073a027e30e892b0f12247c1d887230cba0bfc6e98bff12e62ec4477845f08d223cc34a89831745020e215800f12422444268802d123e004c48a891d06fe0004495872300520f0c494835d03920b7432480790a423b3c0ea87530aae122c41a87d910ba036c47d84c914aa098c20380a080f315c400040538c3a134401d837f093a21f444388831a3e1ed443089af176e35fa017c029001e0f0c494835d09420b740fa846308de12fc2268f05163d00b61ca80008027000401483c307ce069c04f821101d6113c1ce868b0c7a04ac0098911037a05fa009c91d00020e5448f83b107ce0f0c0d3839d0ae2003c490892b0a421c8c04f86490ea623bc42188fb0fe6096400582b6800324ac391800f1242247448d802d122a0dec03c802f123e0ec4000878917aa2cc4364894d10860d04285808280032454059891d07620dec391800f124204dc290834111822564413882d127608a4112801310861eb43bb838b0c5e04bc0988143052600041f28053006607bc3d5414383d22bbc33382b31e1e0e9a09bc92909420d74014800f078604dc29c82dc826f00a4494835d0942118c04340b3923a0ec41bd87230e36003c490891106823404413882f01c2037c4a688431486218c4a98a4711ae0e2c00984d114aa388405084090f8a214c5db8bd681431344050878313ed00be48d891d122a0dec059802e820f036c083402f80f200a4494835d094200bc09b843108de12fc43384d9131104de1ae83c30d522bf43a181d0810f3c1426c8182805f246c48e891506f6003c490802f112a11fc11c8de680f3246c48e891506f61c8c007892109be021c48f83b100f21e245ea8b310d922534421834101071474500893b0a1a2c9203cc91d123e10ac48a837b001e) (ReplayFast.packedGroup 6 0x38401b8983113a21cc2e7892f01b23bbc5b040838002134c155840b1252029c0d9858f06421494361839b01061bec48f84a508f20ec403589970ad6036c2634047969a00d602380351256246c48e89150e4e2aca01ac035008e24ac48d891d122a37841bd878b03d2050201ac047011e115c49580351235023e00089111236247448a803b14523782023c9210002025402386990f1a24ac48e87231566119430888ef0122260c1cb8b58808f000404a808f1252029c190892b123a1e2c55988ef1306011c1d4891f0372119c22e88250d9e30aa023cb5309ae011c21f813f066e03b4451896f098613d42b540478002135c4948321014e102c28482870086031426b897518ea079414e8295008e01c204ac001012a378444a891f1256022448e40958002023c49480a7064224ac48e878b112a247c51585030a7a14bc4e786cf094223bc37a898317cd024632e8c1a811f115c48d808f006a24aa047c45704a624ac48e87350762023c44f8050811f00043c58719177e27bc653408b84a6043c02881e5040224ec4f981f08043008406b4087845a2302042c0011da21d82041c2ab03661b0c0fa8617001901e62908395073a247c32e8d2880ef00043098435072a022448f405585de1b12028c911002a1512020c001045a1c74394851b0f16212c1d888ef11f6253442189831c3e2eac40e8d0715860e2c16b812f01ca1f3c3e987d50f321f046ed81eb168500fe32481f0806b255c559402d9a360002015c5130f161c8c3938750805300041e580a9062212da009c867062a01c2007c0010e3a0dfc1168a18801b07842184001801a0e84009892b0002003400a8253001e24842b8839d0052247c01583cb01d2023c61e8ca31252088412584311e0a10cc199832700e600b448883e9007d00b639485210cba1d4c47a888111f6204c3f988ef0c3a0bfc268803b17ea217c54b8b3f0e6609a41d3870703ba39cc28287fc805700a448f892b001a00041ce857100260054391802b07d209f401f8073075600b4494865d05fe18743c48c9517fe0fe4477845f0d2a210c4de402d800200341f4803f065209f41e1835d08ea033409e8035094100ae49587230052247c0068001073a15c400789210a42005448884d1005624a432e82ff0c3a1e2464a88850e9a337c5ff83f910ea23bc38083e5120211a464788430edd00ae0068001073a15c4009801504a60d74015820d05960124536824b1e0a03d423a8325012e12fc032402b801a000400783c317fa0adc011821080530e5400640139256000400680150ae20e7400980af16d624a2009c00d00020ca41ce8571001e24842668513002a0d4c1e1878b1566010447788fb11ea210c3da8881167e147c102820d05961d8424680f707560efc1e4891f1586384c00989110dfa02c2009c4cd033600ec42f8a1102090036009800d0052009c000801512522d3448d82ff03d20aac1cd891f03760d14413882d1086206c015875d0c92091c4d48b4309be014475283b513b100ae000801500260034014802704a60a344888123037a00b412b40299236000400a801303d200340078921005624a417f839b123e00a428a8345104e20bc41684cd1086254c40d8733153a2cfc24b849d043e1c1c1f683a7057e0af41c6864f009e04b47838c1304461f0a014cb4d0019004e5a5800d923624ac014801300aa000400a81e900ee0efc1e5891f001a24a432e878910f100360008ad9037a0d7419284750df604f400640778026246c495802900f20156000801503d2094c007892106a6244427584d100762df41a38827105e20b44218a4312a61eb440d89af0212388411f80db12520d7404c8723010600bc03b826507560efc02a891f0cce1432041c5211c562a1c6ed87d501cd01de0008015001e00bc132822106f20154616864907f5015615f82c305aa01dc57c402f85ee3cd2009c001002a246c4958029001e248428980b7125200bc48880550026058c5ed40558002003c49084cd0a2600540f4878b19e500be0008015001e248478d8aed0f1e02bc4944029805e24ac48d8059001e000400a892100aa1a1c014891f12521ca46f0852100f20eac56c83cb00e61e244e788ef11f6210c4c1883105ae1dbc1c583450f5e04bc6c14079800206f401f807581e6136467b4055805e24ac007891b00020054129892106a6244427584d1007601541e580ad011e24a46518431086637842908c3f150e1f644d781090d0e247c55d895908fe193440780e680af1f8c0d140558002005400789211236094c275892b078637842a5878912520d7411b402f805e003c49084cd1256144c48d8001002a1a1c48f872900aa0f2c056803f1252002c3c7861d19e61b2459b8875152a097c0ef88d309022cb456840559256246c0008687123e1ca400789210a2601643c5884b11de23d4421898311020b5c5d3805507562b643b68a0900e618c46094055805e0004343891f12561e2c48d8059001e2484289884b11de260c5d3884305ae23e444e88f710e623d444080f3022e133400a803f042a13f4494861d08ca37841f08cd108d60bd434b864d182500be495891b005e1c5201ac4f71e6d00be4888001002a003c4908b9b16161e3c0568928805b02a400780f309b233ec67b80dc805306f41ae81b906360f52009c3cb0842128c119400d8152)) (q (ReplayFast.packedGroup 6 0x1e3c23286110816245444a891f1ba61ca447c809115262274348869b05ea0c0401c84cb099a24845a9805d145603045018e6b18d2261429e8431001226341d98b01187500e607e815d15f500de49580370f1e073c4ab8e68806f24ac3c78de1112a247c4ab8dd2806b00ac48d891108aa00d45a58b4d03363bcc1cd891f0063000448d8435002a115c488805106fa2aac41380df006e00c44a685bf1c161e741ac81e30b5100d600089110056184448d892b0f1e00d400a83810072197417f81e9087500e6232891108aa1e3c00a8381175a378201ac02b12561e3c48d84551222119422b8bad005624ac3c789111bc2225448f8dd3006725542a2402b803e00d448d8929006600540158083122100ce000891b006a24a41cd891f0b1e140c5a68b4b08162474025808f122a36bc000891100b236ec5148827105e00cc01c894d1c3e254c045815f148e04bc04e80e301b618cc6098cd31241012e01a891b0106023c48a40358002007c495891b125200d4015891d004a24546328daf045a01ec28d804b03d236ec5148e4b104e20bc49d803300720bdc4a687f111ea057c51b817707761ebc39485a90f3a1d4c09782bb02ad012e000892b003e246c49480350056009448a8c6500f6146c48e822d1b5e03f402c81b906360234413882f105a253442187f10f5a1a1c48f8729148e01fc0ed81ef03be022c0978157071a012c14482cc81171e643e7808a811b24a400f891b006a00ac01289151b5e0d02045c001045a2534730407b800200ac48e822d1b5e378444a81e91b7628a4725891f104e24ec01980390e5216a44a6884311ea057c51b8bf10f3a057404d875305660e3201ac91b1222115420b8035002a00ec6e58001122200d400a803b0c2a0d4c48d841708aa24ac00f8de1112a07a448f833f0e52209c417882d1276210c52187ad11ea0b7c13782f700f61e9c034884d077a0e2414782b30ea6145c283887080f7065c5668bd3021500d600089291236244420b8455003e24ac205891d006a146c0cd8d6f06fa2aac413882f01b600ec018894d113a24540a380a70642016c25086f30a221aac22d84310af611142a6824d099100d6000891d1222246c6f08035053e245201ac0011256246c00f89291bc22474488841708aa029c1908895123e1ca401a807b104e20bc49d894d1486254c47a808d0116248426e83f1012e144c5438c4310be388413a865508fa1c1c37f87cc811b0004488841708aa19240468753028e15d468140978002246c48e84551222102c49084dd1886365c23e841916da1312046c05b0941022e19086f30a221aac045843f0402083c230811108620a542238ab68117079c0f8804703ee0794088407b923624746b78910808f128414a81e6806b1ca4053891b1252244420b8dd71242022c2a2893b11ea1d3c3a886490a061bcc20d8ab70d560a5408881e5040207c2015c001079602a414b40258002029c19080250f661acc55840258002029c19083e10f661aac10e401f800200d400f891b00561e3430880471696009400a8a2d123e06845a64025800213345a5802510fe211449a87ef08ca1e3434c8719123a2d3428a8345167e127424b8a9d171e07cc0f183e50e0e26840b8879d127e15443f3864f011a04d415a8156804b0004308878d1132234c4808024808f00ac01a891b003e0614488402b800200d4266891b003e1c64494858f16962d343fd839b123e1cbc01580470152005463281e9068a209c417884311622eac70f8953167e127424b83e507da1c1c1d3879d071a06741c4812d05b21eba023c0010736247c48e808f122a36bc043402b8002246c2668491081613744888417157611f4062402580021c6434c85cf08ca321c36f8eef0cbe193c1808c73132a2d240b68580803f000401a871912561c8c3c58513099a007c34c861108ca328404889a10cb619342a8854f0056009400a88f71c9e2bd2015c91d00021e2c3918de1072e2ddc559401f806a24ac289878b1236007c42588fb106200ac00a81e9068900ae00085130f16212c47d8831099a24a447a8881167e23bc45887230e3224746dd8915014e0c846798875152a365c0ed81f303c61c1c1f28281127e088434f85f3081e17aa00fc001006a133449585130f161c8c48d8719008e212c47788f51162220459f801f015228b46f0801518ca247c5988bab19e62a546cb825503de077c38383e510f624fa00fc491003e24740158914808f00d4266892b0a261e2c48d8911082e2ae200fc0011252029c190846705f606e4140801f0d4500d64908001006a102c66a8047006a0d4c488891b010610d2023c921000200d42058cd5123601ec000804709d600d44958c6512220d4c21a87230f16134c01d800103d20d1c19e882d1276067c0cb87ad11ea09ac6f2822b0f4d025619782ea80f7011c01a891b09d60d4c48884351bfe3782023c2e1006b000401a8047123601ec48e89151b5e0e6c5a5891f117e288203dc001011e1a643c68921123a18442328b4b01460e6c48f83b10e5e00b403d8909120a197c327884910e60bcc18086de811f000449480a70366163c19086fb088e1b3a023c035008e246c488891501072d345638b4a808f115c01a804712362444490891d0336020c5a580010c2211943c686990336134c38c834106fa2aac413882f105a) (q (ReplayFast.packedGroup 6 0x164494802712561c8c01b8035122a31946d7822d1c9636ec17e82f7104e20bc49d894d0fe223d41b28dc107721ebc0d287a70fa2100c730809b013a055446e850f0b4e21c201bc929123a014448a8daf0e2a021c0004033800224745a6892b006637840448734806700042ad81bd125237840198915014e0c843ab83eb097e0a14200804300c600dc05f8161023a08042cb8281031a19b201bc00106421d5c1428043097e22540de8037087e01340b2813d0a560d8c28884310d5a16341ec8189024101360c3813b00e2128417889a2806f079c140813d09420bb40b2813907b100ce000891d1b76209c4a688951b5e288448f402b9236007c488802b002a00cc495802716963bcc49440339236244401580150702007c0198789006e0134490863b1bc1013600087890d321c8c4888015070201642058c3f12021dac2a685e2806f184c0004033800224440158015123618540178031124208e4000803b070230fc3ec8037021226bc4598521150e0d4c02c8d8515761a841158c9a8063000448d802f122224a400a803b0702102c0198191006207a41a0833d105e132c5218a3b020500c6000801f035e219c20584d5090a25ec06a83f50aae03dc218800d006100ce01789290e8e000400f840b09aa12144bd80d501de03e42ab80f710ce10c40068031012a0ea2018c5570942121429b849f185a389c0f6830706de19040b3402f8002244400a803b12360e0430a801f0062248411c8de103d20cf41a3882f105a290c3d689af005e09ba018c0010a6a2e04494840b09aa12140fe836f12f6044c2ce80ef01f2043c2ab847500e2219c122843109420c3435681f90de500ae00089111236007c205891d08ae00ac495802716962d34494839b123e00041d8872f0c221a6402c83411186209c417893b01b6038406f88431306218c31a838b1c261dd4098854d0aa623fc263888f08be132c213879c80570004488802b122a00ec22b891d123628a43438341123e2324413402b8002246c48e84571222016400f840b005606445c08d6f0062209c4178929129a22c45218033009a015c490823902a6379c0868d0306fa00dc38384190822382c1ac85ee80af135416284c6809b155c2c584a10a2100ce09e85910a2100ae22b891d1222246c0158789012e00cc38a40318f12023a015c0010e46246c48e8457122224a40158d6f104e20bc49d894d1486254c47a8031124208e40a989ad1c4239fc01b83e307da0f9417d8e0b0caa0edc4ca4031800224a400f80a708ae24742058031123e280406d80d48063007c26a8031078211d4288813d0b3900c6000801f09aa0c8425f840b006204f429383630a2210c42c387430c86358c26380ab072500c624284d506de1674168859710ca389c23a82c70abe029415084308057094c391891b123a115c4888059003e37840158921047235bc413882f105a253442189531036388444a891f076228040188bc30716384c06f813300ae1e6c3f5804d010207cc6ed82c2805724a4053802a806700cc74340978fee00b2047c0010e4635bc413893b129a260c47a8b9502f2013a02ec4db00ba14d4160408d8aba1364260870d0a81008600081230556102c0ad855d09b2261476f89131cd6008420e82a4811706f4053892900f620aa041c001075626340a3836100e6282c681407f8aba15043868e0c80f70c844c684750a221be409e85f8802706e4053830f08ce11d44c680130ac227ec38581f080d306f426c80f307e605f2028c001063606e4053830f1bc202a423382e7097e11d414080610d45013e6528c911baa23fa025c4130be100e600086990e4619740488c9508b623bc2ca8983172d00de0cc8bce806b009c05380c880571354242853510ca165c05d855703ca0804214401f800200e41298037003e2d2c15580350056074c1e5858901e6295c1bb83310ff100e601a8435002a245401b801f169a2d2c015839b123e0aac232891b007210b42488515099a014402d83e10096091c0c88ab1112e228444c875d059e210c41887f310fe150c1a281591c362a745c7843303e6078c027812d095d0146000849100b20eac4c683cd0086014443e8887129a20c41a281db04fe08841288367000e001406d80d719dd014600084cd0a2a2cfc54e8b8f092e127423e83ed07ca0e9c1c4884712760d140ed81a904fd012e1f089fb0322296a01cc92100022454155840b16a610b426b8cd31b8e03047358563087e00242d0824716021c5c3ae830504fe075c6ee84ab022a12f435c8984806f000401a802b08ca184448d8059003e102c495878f0072146c01b8e690cba327447788f511f20c6448a8435129a22c4440889d05ea012c26584cd124239ac6e3843f0a9a15fc0c88124806f000449580390a3600dc3c78465081601446d7837b0d7a1a1c48f8ab50e5223bc47d88f711f2210c4188873113a324c2c1846b032a01a43d7884d077a0e2c0978d8306890146000803912561e3c20589150d0e119c189891f156a23bc47a88f91162220444e804b099613344908b53018239ac6e380090ac6096c191843105320ecc166858500c1012e00084350a361e3c23286110b0615e42358195000215343c78dc7124221d454f85550e0e224449887c080730004495878f08ca18446f0803917fe225471d4039800224ac6f0865d17b6) (ReplayFast.packedGroup 6 0x1a14000801f0006004438e80130816244400a8019122a18ac116837f0076056c2ae892105461344290891f0e5220cc06d84c90e2211f424682cb007e2a5a00cc0151252244400f80110002004c0d380030816056c2ae801b1242009c2688541122601e41e781e108fa0e446ec40158002244400f800300221c7420586c7002a2454116837f0076056c2ae892109a2148441980db099211f438684970a8221f41d58e288023003c000801f1222066c269871d00220dfc28d8013004200641ca891f148e28dc60688091016204470f87ef033a0eb2008c0010006004c48a81a7003e0e744888e751252029c13b83210f661acc1288011005a001415b402d8002004c13b800306421ecc3598251034e1424023873f090e12b2013c0010006004c205870f0e1a1cf41a884c90d7e01bc63c401b8002000c2ae8013081624b43c2870f0e1a0f3c1a88c7909910066000803b107220ec3d68a430eb6042a00ac013034e029c1908317002a019c1f0806d0236011400c8350802b0f7403d40038006003e342801280072474001800f00260e74000801300be2e22007c00304a6003c0098015037a0e54494801b041a0d3c16583df0eae010c26c895c8037003c00a84d90026005400785730006094c494801b018602d42d082b70dfa0d2c1ca866f0eae33840c083d880370004009835117f21c4c0de840b09b2358c0938557003612840f640158006004c48e891100420e5401340038026000c00480770739000e000801f0e46004c0018789072a247c48e802d0c22242448089051092254443987771baa0e7432e828f07fe0bca001c00f002624a448a81a7014e142413b8321062e005433d8003002e006427c401580aa0002007c015003e003c48e802101fa094c0098395123e00ac02089208057004c24880c716a6135c13880c103260b2a007c001003e146c00a878b00422474488822d06fe00ac4a5826d0eb60ae4007875480573994405402780020dfc116891f1d6e0ec441a8839080a21143d68777055e09b200ac0010f16009c00f851b002a00260008013122a10540d38929014e0a0c2d082b70012031c254832b0975009e000878b003e146c01380158042005464b4027803e24a40108915123a2444000819b08aa146c3c587230e32004c2058395014e09dc110891f076232b42a680271a0e036c26384dd07ee1322013c00103361c643c587230a360ec46568835107620dc422889d12061ddc16b8b1b06e900861ce8012803f15c400940158cba2f12009c0010816007c0158013002a0f2c04640158002004c00f891b0056005401a8027005e074c48a86c7037a102c2ae84d9011a00c44c383cd004100d60008027037a102c5a58033805e00c62ae84d90b2e13b456d8af0802b000448e840b011624546d78001002a0d02013c0270d8e000401881bd0816157426c808d09da130402983cd076610c4388892d0c6e0b7403e862a806306f402e402780022474205808b122a37846dd8015904e25346e083ab0119004e000801f0056246c2058911002600541e5838100760d044178a4302b62484268807e80270004488801f0056246c48e8457004e00cc490801312560aac5a58341104e20bc4a68541028e07cc0e2401380022444019892109a2009c48d891d08ae004c00f802b0816054c2908c3f1bce0fb4543883511661f6423f81470bd2104403f402f8c960002013c0011236247422b80130d8e244400f802b00b2102c44a891f006624842688d6f104e20bc4a68a430aba2f0c04185410f0a1c3439e86bf09920b3c083401380022444015891b003e24a401384171256004c00a802f0062185401d8921047218ec2908c3f0f222a1c3ec880b121a243c4d78bb71b061f04115826a8027246c00f8929004e24ac48884170056247400980351ade20bc4a98033124208e431d81531c421e441f282071216195442840359236007c494891d1222105c01580591702225448f8033124208e46b7855d104e20bc4a68a431786020c2a083b308de14e42cc4033800200ac00f864a8027000448e891b003e24a4013892b1222105c01580590816004c6f089151ade1a1c1168827105e20b448f894d0fe21eb40ad8a4704da2484290817a8057007c0158033006a00042058cd5000202a4363862b000206f420584d901e63a5403a8c7f09fe0ada01ac02b0066007c01a4037815201a201ac0a900d224a2019c001003e00ac48d891d006a184401b8a51003e00ac0de891d123600cc01a8037007224ac09186c7122a0e6c26c804b08f60e6c09181bd0bca10c44c48f0b07b20bc417484bc80970c7c49b804380da01ac1ec40398002246c308869901fa016439187891d0e197404888ef11ea2ec4234845f1162260c44082f916b21dac1dc81a50f82224401c892116622ebc1aa804a807300043c487231d0e23bc4c18b590772016434c876b11f61fcc26d80390a0614c429384310c5a2e8c2748154806f000434c8033123a01645a5892b0e461e2401b8daf187e25f448083b90ed61c9c0274037969624ac3c480371242148442588ef13061a1c016891e806f000448a846706262d2c49587890e461a6426d8687123e0ec44128909120220f442489510eee324464a8a6f1baa0a2432482d310da0b340e1825b052601841188b2b12bd00d6000801f123600ac019891d01fa)))) (q (q (ReplayFast.packedGroup 4 0xca41ce89111cea24a41a9843504a60f2c61e801107ae38e402d8bfd10ce12841f0814d012601b437b824f0d560014218830503fe034a004c00f0002002400f851b00061e2c20586bd0002004c0018329003e1c8c054840b1c1e03cc51c801119aa0eac1e38921049e0fbc7a3400980261a140008013000624442b8851b0f161c8c2698353086a00ec205801117fa003449084dd001100460018353086a094c0098205041a0214165400d8002121400184d306a610d401d80130ae20ca42058ded03ca032c035827901b6132427b856a80132a5472c8278800700040098011001215c41d08003037a102c0194009923a003c000801100260e5448f87290ae2146c1ce80091252119432e878f1cd2184464e88f511ee23e44408873113a1b5c77784fb0d260052004c001000600440098395123e15c428d839d0e3a102c3638025001200ac1168921099a00641d5898d07b60f74039814f15de0d9c44080db007a2fe400d84c90ac61df43bd84a10dee1c5c239800c803711f454f40198006004400983950ae2016c25080190ad2219c0a483e115621acc3c086f70e161c3c38683b3088a07b453d82ca803300040018011081627ec3c2870d0d66132455880f111bd005648a81a7073a19742328271124213344f48c8102de304a008c91d0026) (ReplayFast.packedGroup 3 0x445fe800912420034003800b002e0074011801916220dc41b988670442036c1f08191020a00543eb4019800a000c56c83db07ba21ba00ac0011162210c2908013073a1c8c38c80150ea62a5c47a8707110217ac24e869f0ec60f942b64015800222c4421871900260e7432486670caa07b42cf85eb0ec615b2003c003002600445fe8353086a094c06980070109003600087231a3a303c4b688750e0e12041f683e511de0e9c70f893f0d3e19543fe40098006004c0088bfd06a610d41298005073a121426a8ded019e03e41fa80cb0092219c03280d0800b004c00180090796383c00986850002002400980030ae2)) (q (ReplayFast.packedGroup 2 0x2e425a82051ad5001e002801300060ca400383cb06e20024000855d0a821e1439e82ef0d7d002600280030796004c194855d07ae1e1443386b300cd001e00f89110016001c26880091241002e000800306a610d430a8013073a315449440078002004c0018395123e0d4c21a89110076185400f8329073a) (q (ReplayFast.packedGroup 1 0xccc0148371103e0b8c31585a11e020ada005c0010006004c003839d0152245400586131251002e0038003000a00da004c0050026000c063857309b6) (ReplayFast.packedGroup 0 0x1e0004002801300060ca400383e9015206f4004800b0796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h25 h32 h36 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3488,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,(R (R Z1760 u97 97) u100 100),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z342 7),Z3710,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1018 u92 92),(R u57 Z2074 57),Z2797⟩,⟨⟨Z564,Z3882,Z564,Z564⟩,Z1198,Z2325,(R u57 Z2921 57)⟩,⟨(R u71 Z739 71),Z1408,Z2460,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u36 Z1841 36),Z2677⟩,⟨⟨(R (R Z410 u10 10) u25 25),Z3764,(R (R Z410 u10 10) u25 25),(R (R Z410 u10 10) u25 25)⟩,Z1064,Z2145,Z2824⟩,⟨⟨(R Z595 u92 92),(R (R Z4137 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 Z1226 96),Z2348,Z3105⟩,⟨(R Z779 u32 32),(R u96 (R u94 Z1539 94) 96),(R u57 Z2490 57),Z3324⟩⟩,⟨⟨⟨Z181,Z3585,Z181,Z181⟩,Z950,(R u37 Z1915 37),(R u101 Z2740 101)⟩,⟨⟨Z479,Z3806,Z479,Z479⟩,(R Z1101 u30 30),(R (R u107 Z2217 107) u123 123),(R Z2856 u103 103)⟩,⟨Z638,(R (R (R (R Z1311 u10 10) u25 25) u30 30) u58 58),Z2376,(R u121 Z3144 121)⟩,⟨Z806,(R u96 Z1581 96),Z2560,Z3386⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3656,(R Z295 u69 69),(R Z295 u69 69)⟩,Z985,Z2025,Z2770⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z2885⟩,⟨(R u94 Z697 94),(R Z1363 u25 25),Z2418,Z3218⟩,⟨Z868,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2593 u122 122),Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3508,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z902,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2647⟩,⟨⟨(R u71 Z362 71),Z3733,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u121 Z2100 121),Z2802⟩,⟨⟨(R Z570 u10 10),Z3886,(R Z570 u10 10),(R Z570 u10 10)⟩,(R u96 Z1210 96),Z2333,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨(R u71 Z748 71),(R (R Z1469 u25 25) u30 30),Z2465,Z3266⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1074 u69 69),Z2158,Z2833⟩,⟨⟨Z599,(R (R Z4162 u60 60) u124 124),Z599,Z599⟩,(R u121 Z1265 121),Z2358,(R u57 Z3112 57)⟩,⟨Z788,(R u94 Z1551 94),(R u57 Z2503 57),Z3333⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3596,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z958,(R u101 Z1934 101),Z2753⟩,⟨⟨Z483,Z3822,Z483,Z483⟩,(R u94 Z1120 94),(R (R u107 Z2222 107) u123 123),Z2862⟩,⟨(R Z649 u69 69),(R u94 Z1319 94),Z2380,Z3161⟩,⟨(R Z833 u25 25),(R u96 Z1585 96),(R Z2566 u58 58),Z3397⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3663,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z993,(R u36 Z2030 36),Z2776⟩,⟨⟨Z520,Z3861,Z520,Z520⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z2897⟩,⟨(R u7 Z707 7),Z1378,(R u107 Z2427 107),Z3231⟩,⟨Z875,(R u36 Z1725 36),Z2615,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3514,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,(R u36 Z1822 36),(R u36 Z2653 36)⟩,⟨⟨(R u71 Z367 71),Z3754,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1038,Z2117,Z2806⟩,⟨⟨Z574,(R (R Z3957 u60 60) u124 124),Z574,Z574⟩,(R u96 Z1217 96),Z2340,(R u121 Z2942 121)⟩,⟨Z758,(R u94 Z1476 94),Z2476,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3570,(R u36 Z156 36),(R u36 Z156 36)⟩,Z935,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z436,Z3784,Z436,Z436⟩,Z1079,(R Z2167 u122 122),Z2839⟩,⟨Z609,(R u121 Z1276 121),Z2366,(R u57 Z3123 57)⟩,⟨Z795,Z1566,(R u121 Z2523 121),Z3337⟩⟩,⟨⟨⟨Z264,Z3620,Z264,Z264⟩,(R Z969 u67 67),(R u101 Z1938 101),Z2758⟩,⟨⟨Z487,Z3826,Z487,Z487⟩,(R u7 Z1135 7),(R u36 Z2238 36),Z2870⟩,⟨Z661,(R (R Z1338 u92 92) u122 122),Z2392,(R (R Z3181 u30 30) u58 58)⟩,⟨(R u65 Z849 65),Z1592,Z2580,Z3425⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3670,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z997,Z2052,Z2784⟩,⟨⟨(R u107 Z526 107),Z3874,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u71 Z1175 71),(R u101 Z2307 101),(R Z2906 u128 128)⟩,⟨(R u7 Z716 7),(R (R Z1389 u92 92) u123 123),Z2445,Z3235⟩,⟨Z879,Z1729,Z2619,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R u36 Z1834 36),Z2660⟩,⟨⟨Z387,Z3759,Z387,Z387⟩,Z1056,(R (R Z2141 u10 10) u58 58),Z2811⟩,⟨⟨Z581,Z4017,Z581,Z581⟩,(R u96 Z1222 96),Z2344,(R u57 Z3010 57)⟩,⟨Z769,(R u96 (R u94 Z1529 94) 96),(R Z2485 u128 128),Z3319⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3577,(R u36 Z160 36),(R u36 Z160 36)⟩,Z944,(R u37 Z1910 37),(R u101 Z2732 101)⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,Z1089,(R u107 Z2201 107),Z2847⟩,⟨Z629,Z1282,Z2370,(R u121 Z3137 121)⟩,⟨(R u96 Z801 96),Z1572,(R Z2537 u97 97),Z3375⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,Z977,Z1957,Z2766⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,(R u7 Z1146 7),(R u107 Z2256 107),Z2881⟩,⟨(R (R Z678 u10 10) u30 30),Z1358,Z2411,(R u94 Z3194 94)⟩,⟨Z859,Z1605,(R Z2589 u122 122),Z3433⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3703,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1003,(R (R Z2059 u100 100) u103 103),Z2792⟩,⟨⟨(R u107 Z538 107),Z3878,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1186,(R u101 Z2316 101),(R Z2910 u128 128)⟩,⟨(R u7 Z723 7),(R Z1393 u123 123),Z2456,Z3252⟩,⟨Z884,Z1756,Z2630,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R (R Z1761 u97 97) u100 100),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z343 7),Z3712,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1020 u92 92),(R (R Z2086 u33 33) u43 43),Z2798⟩,⟨⟨(R Z567 u10 10),Z3883,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1201,Z2329,(R u57 Z2923 57)⟩,⟨(R u71 Z740 71),(R (R Z1420 u32 32) u60 60),Z2461,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,Z918,(R u36 Z1842 36),Z2680⟩,⟨⟨(R u65 Z415 65),Z3774,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1070 u69 69),Z2150,(R Z2829 u39 39)⟩,⟨⟨(R Z596 u92 92),(R (R Z4150 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1227,Z2349,(R u57 Z3106 57)⟩,⟨(R Z782 u32 32),(R u96 (R u94 Z1540 94) 96),(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨Z184,Z3589,Z184,Z184⟩,Z952,Z1931,(R u101 Z2742 101)⟩,⟨⟨Z480,Z3809,Z480,Z480⟩,(R Z1102 u30 30),(R (R u107 Z2219 107) u123 123),(R Z2857 u103 103)⟩,⟨Z641,(R (R (R Z1312 u10 10) u25 25) u58 58),Z2377,(R u121 Z3149 121)⟩,⟨Z811,(R u96 Z1582 96),(R Z2562 u58 58),Z3388⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3658,(R Z296 u69 69),(R Z296 u69 69)⟩,Z988,Z2026,Z2771⟩,⟨⟨Z505,Z3853,Z505,Z505⟩,(R u71 Z1161 71),(R u37 Z2281 37),Z2886⟩,⟨(R u94 Z698 94),(R Z1364 u25 25),(R u107 Z2420 107),Z3220⟩,⟨Z869,Z1712,Z2594,Z3441⟩⟩⟩,⟨⟨⟨⟨Z35,Z3509,Z35,Z35⟩,Z903,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2648⟩,⟨⟨(R u71 Z364 71),Z3746,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1025,(R u121 (R u107 Z2102 107) 121),Z2803⟩,⟨⟨Z571,Z3888,Z571,Z571⟩,Z1212,Z2335,(R u121 Z2939 121)⟩,⟨(R u71 Z749 71),(R (R Z1470 u25 25) u30 30),Z2470,Z3267⟩⟩,⟨⟨⟨Z153,Z3566,Z153,Z153⟩,Z924,(R u101 Z1891 101),(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),Z2161,Z2834⟩,⟨⟨Z600,(R (R Z4165 u60 60) u124 124),Z600,Z600⟩,(R u121 Z1270 121),Z2359,(R u57 Z3116 57)⟩,⟨(R u96 Z790 96),Z1553,(R Z2511 u33 33),Z3334⟩⟩,⟨⟨⟨Z247,Z3610,Z247,Z247⟩,Z961,(R u101 Z1935 101),Z2754⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,(R u94 Z1122 94),Z2223,Z2863⟩,⟨(R Z651 u69 69),(R u94 Z1320 94),Z2381,Z3172⟩,⟨(R u65 Z840 65),(R u96 Z1586 96),(R Z2567 u58 58),Z3401⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,Z994,Z2031,Z2780⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R u71 Z1171 71),(R u37 Z2294 37),Z2898⟩,⟨(R u7 Z710 7),Z1379,(R Z2432 u103 103),Z3232⟩,⟨Z876,(R u36 Z1726 36),Z2616,Z3449⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3515,(R Z61 u10 10),(R Z61 u10 10)⟩,Z908,(R u36 Z1823 36),Z2654⟩,⟨⟨(R u71 Z369 71),Z3756,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z2119,Z2807⟩,⟨⟨Z576,(R (R Z3977 u60 60) u124 124),Z576,Z576⟩,(R u96 Z1219 96),Z2341,(R u121 Z2943 121)⟩,⟨Z759,Z1499,(R Z2482 u128 128),(R (R Z3290 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3572,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z938 u3 3),Z1905,(R u37 Z2719 37)⟩,⟨⟨Z467,Z3786,Z467,Z467⟩,Z1080,(R Z2168 u122 122),Z2841⟩,⟨(R Z621 u5 5),(R u121 Z1277 121),Z2367,(R u57 Z3124 57)⟩,⟨(R u96 Z796 96),Z1568,(R u121 Z2525 121),Z3338⟩⟩,⟨⟨⟨Z265,Z3644,Z265,Z265⟩,Z970,(R u101 Z1939 101),Z2760⟩,⟨⟨Z488,Z3827,Z488,Z488⟩,(R u7 Z1139 7),(R u36 Z2241 36),Z2874⟩,⟨(R (R Z673 u10 10) u30 30),Z1341,(R (R Z2404 u39 39) u43 43),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z851 65),Z1594,Z2583,Z3427⟩⟩,⟨⟨⟨Z334,Z3675,Z334,Z334⟩,Z999,Z2053,Z2786⟩,⟨⟨(R u107 Z529 107),Z3875,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1177,(R u101 Z2310 101),(R Z2907 u128 128)⟩,⟨(R u7 Z719 7),(R (R Z1390 u92 92) u123 123),Z2450,Z3236⟩,⟨Z881,Z1731,Z2620,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,Z912,(R u36 Z1838 36),(R u36 Z2663 36)⟩,⟨⟨(R u1 Z398 1),Z3760,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1058,(R (R Z2142 u10 10) u58 58),Z2813⟩,⟨⟨Z583,(R (R Z4031 u60 60) u124 124),Z583,Z583⟩,(R u96 Z1223 96),Z2345,(R u57 Z3012 57)⟩,⟨Z771,(R u96 (R u94 Z1530 94) 96),(R Z2486 u128 128),Z3321⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3578,(R u36 Z161 36),(R u36 Z161 36)⟩,Z945,(R u37 Z1911 37),(R u101 Z2734 101)⟩,⟨⟨Z473,Z3801,Z473,Z473⟩,Z1092,(R u107 Z2203 107),Z2850⟩,⟨Z632,Z1288,Z2372,(R u121 Z3138 121)⟩,⟨Z802,(R Z1577 u32 32),Z2541,Z3382⟩⟩,⟨⟨⟨Z285,Z3652,Z285,Z285⟩,Z979,Z2011,Z2767⟩,⟨⟨Z493,Z3832,Z493,Z493⟩,(R u7 Z1148 7),Z2262,Z2882⟩,⟨(R u94 Z688 94),Z1359,Z2412,(R u94 Z3204 94)⟩,⟨Z864,(R u96 (R u94 Z1634 94) 96),Z2590,Z3434⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3706,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1006,(R (R Z2060 u100 100) u103 103),Z2793⟩,⟨⟨(R Z540 u67 67),Z3879,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1189,(R u101 Z2317 101),(R Z2911 u128 128)⟩,⟨(R u7 Z725 7),Z1396,Z2457,Z3253⟩,⟨Z887,Z1757,Z2633,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,Z899,(R (R Z1762 u97 97) u100 100),(R Z2645 u123 123)⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,(R Z1021 u92 92),(R u121 (R u107 Z2093 107) 121),Z2800⟩,⟨⟨(R Z568 u10 10),Z3884,(R Z568 u10 10),(R Z568 u10 10)⟩,(R Z1203 u32 32),Z2330,(R u57 Z2924 57)⟩,⟨(R u71 Z742 71),Z1447,Z2462,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,(R u36 Z1843 36),Z2686⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),Z2154,(R Z2830 u39 39)⟩,⟨⟨(R Z597 u92 92),(R (R Z4155 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1228 96),Z2351,(R u57 Z3110 57)⟩,⟨(R Z783 u32 32),(R u96 (R u94 Z1541 94) 96),(R u57 Z2497 57),Z3327⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3591,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z954,(R u101 Z1932 101),(R u101 Z2746 101)⟩,⟨⟨Z481,Z3816,Z481,Z481⟩,(R u94 Z1107 94),(R (R u107 Z2220 107) u123 123),(R Z2858 u103 103)⟩,⟨(R Z646 u69 69),(R (R (R (R Z1313 u10 10) u25 25) u30 30) u58 58),Z2378,(R u121 Z3150 121)⟩,⟨(R u1 Z814 1),(R u96 Z1583 96),(R Z2563 u58 58),Z3390⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3660,(R Z298 u69 69),(R Z298 u69 69)⟩,Z991,(R u36 Z2028 36),Z2772⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3854,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u71 Z1165 71),(R u37 Z2285 37),Z2888⟩,⟨Z700,(R Z1365 u25 25),(R u107 Z2421 107),Z3228⟩,⟨Z871,(R u36 Z1723 36),Z2611,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3510,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R u36 Z1819 36),(R u36 Z2650 36)⟩,⟨⟨(R u71 Z365 71),Z3752,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,(R u121 (R u107 Z2106 107) 121),Z2804⟩,⟨⟨(R Z572 u10 10),Z3889,(R Z572 u10 10),(R Z572 u10 10)⟩,(R u96 Z1213 96),Z2336,(R u121 Z2940 121)⟩,⟨(R u71 Z751 71),(R (R Z1472 u25 25) u30 30),Z2472,Z3272⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3568,(R u36 Z154 36),(R u36 Z154 36)⟩,Z926,(R u101 Z1892 101),Z2700⟩,⟨⟨(R u65 Z427 65),Z3782,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1076,(R Z2164 u122 122),Z2836⟩,⟨⟨Z602,(R (R Z4166 u60 60) u124 124),Z602,Z602⟩,(R u121 Z1271 121),Z2361,(R u57 Z3117 57)⟩,⟨Z791,Z1564,(R u121 Z2516 121),Z3335⟩⟩,⟨⟨⟨Z259,Z3611,Z259,Z259⟩,(R Z964 u67 67),(R u101 Z1936 101),Z2755⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,Z1125,(R u36 Z2234 36),Z2868⟩,⟨Z652,Z1322,Z2382,(R Z3179 u58 58)⟩,⟨(R u65 Z843 65),(R u96 Z1588 96),Z2568,Z3408⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3666,(R u71 Z321 71),(R u71 Z321 71)⟩,Z995,(R Z2035 u39 39),Z2781⟩,⟨⟨(R u107 Z523 107),Z3868,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u71 Z1172 71),Z2299,Z2901⟩,⟨(R u7 Z713 7),Z1381,Z2435,Z3233⟩,⟨Z877,(R u36 Z1727 36),Z2617,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,(R u36 Z1825 36),(R u36 Z2657 36)⟩,⟨⟨(R u71 Z370 71),Z3757,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1053,(R Z2138 u58 58),Z2808⟩,⟨⟨Z577,(R (R Z3996 u60 60) u124 124),Z577,Z577⟩,Z1220,Z2342,(R u121 Z2944 121)⟩,⟨Z762,(R u96 (R u94 Z1527 94) 96),Z2483,Z3317⟩⟩,⟨⟨⟨Z158,Z3574,Z158,Z158⟩,(R Z940 u3 3),(R u37 Z1906 37),Z2722⟩,⟨⟨Z469,Z3787,Z469,Z469⟩,Z1082,(R Z2169 u122 122),Z2843⟩,⟨(R Z625 u5 5),(R u121 Z1279 121),Z2368,(R u121 Z3132 121)⟩,⟨(R u96 Z798 96),Z1569,(R u121 Z2529 121),Z3339⟩⟩,⟨⟨⟨Z267,Z3645,Z267,Z267⟩,Z972,(R u101 Z1940 101),Z2762⟩,⟨⟨Z489,Z3828,Z489,Z489⟩,(R u7 Z1141 7),(R u107 Z2250 107),Z2875⟩,⟨(R (R Z675 u10 10) u30 30),Z1346,(R (R Z2408 u39 39) u43 43),(R (R Z3184 u30 30) u58 58)⟩,⟨(R u65 Z853 65),Z1597,Z2586,Z3430⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3689,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1000,Z2057,Z2790⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,Z1182,(R u101 Z2311 101),Z2908⟩,⟨(R u7 Z720 7),(R (R Z1391 u92 92) u123 123),Z2451,Z3237⟩,⟨Z882,Z1732,Z2626,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,(R u36 Z1839 36),(R u36 Z2666 36)⟩,⟨⟨(R u1 Z402 1),Z3762,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1060,(R (R Z2143 u10 10) u58 58),Z2815⟩,⟨⟨Z587,(R (R Z4047 u60 60) u124 124),Z587,Z587⟩,Z1224,Z2346,(R u57 Z3014 57)⟩,⟨Z773,(R u96 (R u94 Z1537 94) 96),(R Z2487 u128 128),Z3322⟩⟩,⟨⟨⟨Z178,Z3579,Z178,Z178⟩,Z947,(R u37 Z1912 37),(R u101 Z2736 101)⟩,⟨⟨Z476,Z3803,Z476,Z476⟩,(R Z1097 u30 30),(R u107 Z2205 107),(R Z2853 u103 103)⟩,⟨Z635,(R (R (R Z1309 u10 10) u25 25) u30 30),Z2373,(R u121 Z3142 121)⟩,⟨(R u96 Z803 96),(R Z1578 u32 32),Z2544,Z3384⟩⟩,⟨⟨⟨Z286,Z3653,Z286,Z286⟩,Z980,(R u36 Z2022 36),Z2768⟩,⟨⟨Z494,Z3833,Z494,Z494⟩,(R u7 Z1149 7),(R (R Z2275 u100 100) u124 124),Z2883⟩,⟨(R u94 Z690 94),Z1361,(R u107 Z2414 107),(R (R Z3205 u122 122) u128 128)⟩,⟨Z865,(R u96 (R u94 Z1635 94) 96),(R Z2591 u122 122),Z3436⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3707,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1012,Z2064,Z2795⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,Z1194,(R u101 Z2320 101),(R u57 Z2919 57)⟩,⟨Z728,Z1397,Z2458,Z3257⟩,⟨Z891,Z1758,Z2639,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,Z1765,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z361 71),Z3715,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1022 u92 92),(R u121 Z2096 121),Z2801⟩,⟨⟨(R Z569 u10 10),Z3885,(R Z569 u10 10),(R Z569 u10 10)⟩,(R Z1206 u32 32),Z2332,(R u57 Z2926 57)⟩,⟨(R u71 Z745 71),Z1461,Z2463,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z87,Z3563,Z87,Z87⟩,Z921,(R u36 Z1844 36),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u65 Z421 65),Z3776,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1073 u69 69),Z2156,(R Z2832 u39 39)⟩,⟨⟨(R Z598 u92 92),(R (R Z4159 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1231,Z2356,(R u57 Z3111 57)⟩,⟨(R u96 Z787 96),(R u96 (R u94 Z1542 94) 96),(R u57 Z2499 57),Z3328⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3593,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z956,(R u101 Z1933 101),Z2748⟩,⟨⟨Z482,Z3820,Z482,Z482⟩,(R u94 Z1111 94),(R (R u107 Z2221 107) u123 123),Z2859⟩,⟨(R Z647 u69 69),(R (R (R Z1314 u10 10) u30 30) u58 58),Z2379,Z3158⟩,⟨(R u1 Z823 1),(R u96 Z1584 96),(R Z2565 u58 58),Z3395⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3661,(R u7 Z314 7),(R u7 Z314 7)⟩,Z992,(R u36 Z2029 36),Z2773⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3855,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u71 Z1167 71),(R u37 Z2287 37),Z2889⟩,⟨Z705,(R Z1367 u25 25),Z2424,Z3229⟩,⟨Z873,(R u36 Z1724 36),Z2614,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,(R u36 Z1821 36),Z2651⟩,⟨⟨(R u71 Z366 71),Z3753,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1032,(R u121 Z2109 121),Z2805⟩,⟨⟨Z573,Z3890,Z573,Z573⟩,Z1215,Z2339,(R u121 Z2941 121)⟩,⟨Z754,(R u94 Z1475 94),Z2474,Z3278⟩⟩,⟨⟨⟨Z155,Z3569,Z155,Z155⟩,Z932,(R u101 Z1901 101),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z430 65),Z3783,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1077,(R Z2166 u122 122),Z2837⟩,⟨Z605,(R u121 Z1274 121),Z2362,(R u57 Z3118 57)⟩,⟨(R u96 Z794 96),Z1565,(R u121 Z2519 121),Z3336⟩⟩,⟨⟨⟨Z261,Z3613,Z261,Z261⟩,(R Z966 u67 67),(R u101 Z1937 101),Z2757⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,Z1129,Z2236,Z2869⟩,⟨Z654,(R u94 Z1331 94),Z2385,(R (R Z3180 u30 30) u58 58)⟩,⟨(R u65 Z845 65),(R u96 Z1589 96),Z2574,Z3424⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3668,(R u71 Z330 71),(R u71 Z330 71)⟩,Z996,Z2051,Z2783⟩,⟨⟨Z525,Z3873,Z525,Z525⟩,(R u71 Z1174 71),(R u101 Z2304 101),Z2904⟩,⟨(R u7 Z714 7),Z1384,Z2439,Z3234⟩,⟨Z878,(R u36 Z1728 36),Z2618,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3527,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R u36 Z1833 36),(R u36 Z2659 36)⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,Z1054,(R (R Z2140 u10 10) u58 58),Z2810⟩,⟨⟨Z579,(R (R Z4014 u60 60) u124 124),Z579,Z579⟩,Z1221,Z2343,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z765,(R u96 (R u94 Z1528 94) 96),(R Z2484 u128 128),Z3318⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3575,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z943 u3 3),(R u37 Z1907 37),(R u101 Z2729 101)⟩,⟨⟨Z470,Z3789,Z470,Z470⟩,Z1086,(R u107 Z2200 107),Z2845⟩,⟨Z626,(R u121 Z1280 121),Z2369,(R u121 Z3136 121)⟩,⟨(R u96 Z800 96),Z1571,(R u121 Z2532 121),Z3372⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3647,(R Z269 u5 5),(R Z269 u5 5)⟩,Z974,(R u101 Z1941 101),Z2764⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,(R u7 Z1145 7),(R u107 Z2253 107),Z2880⟩,⟨(R (R Z677 u10 10) u30 30),Z1348,(R u107 Z2409 107),(R u94 Z3193 94)⟩,⟨(R u65 Z854 65),Z1598,(R Z2588 u122 122),Z3432⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3701,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1002,(R (R Z2058 u100 100) u103 103),Z2791⟩,⟨⟨(R u107 Z535 107),Z3877,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1183,(R u101 Z2313 101),(R Z2909 u128 128)⟩,⟨(R u7 Z722 7),(R (R Z1392 u92 92) u123 123),Z2455,Z3251⟩,⟨Z883,Z1755,Z2627,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3536,(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,(R u36 Z1840 36),Z2674⟩,⟨⟨(R u1 Z405 1),Z3763,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1062,Z2144,Z2817⟩,⟨⟨(R Z593 u92 92),(R (R Z4062 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1225 96),Z2347,(R (R Z3024 u43 43) u60 60)⟩,⟨Z776,(R u96 (R u94 Z1538 94) 96),Z2488,Z3323⟩⟩,⟨⟨⟨Z179,Z3583,Z179,Z179⟩,Z948,(R u37 Z1913 37),(R u101 Z2738 101)⟩,⟨⟨Z477,Z3805,Z477,Z477⟩,(R Z1098 u30 30),(R u107 Z2214 107),(R Z2855 u103 103)⟩,⟨Z637,(R (R (R Z1310 u25 25) u30 30) u58 58),Z2374,(R u121 Z3143 121)⟩,⟨(R u96 Z804 96),(R u96 Z1580 96),Z2548,Z3385⟩⟩,⟨⟨⟨Z289,Z3654,Z289,Z289⟩,Z981,(R u36 Z2023 36),Z2769⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,Z1151,Z2276,Z2884⟩,⟨Z696,(R Z1362 u25 25),(R u107 Z2415 107),Z3211⟩,⟨Z866,(R u96 (R u94 Z1646 94) 96),(R Z2592 u122 122),Z3437⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3708,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1017 u92 92),(R u57 Z2070 57),Z2796⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,Z1195,(R u101 Z2322 101),(R u57 Z2920 57)⟩,⟨(R u71 Z736 71),Z1402,Z2459,(R (R Z3258 u123 123) u128 128)⟩,⟨Z892,(R (R Z1759 u97 97) u100 100),(R Z2641 u123 123),Z3483⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446505 ok2446505)
