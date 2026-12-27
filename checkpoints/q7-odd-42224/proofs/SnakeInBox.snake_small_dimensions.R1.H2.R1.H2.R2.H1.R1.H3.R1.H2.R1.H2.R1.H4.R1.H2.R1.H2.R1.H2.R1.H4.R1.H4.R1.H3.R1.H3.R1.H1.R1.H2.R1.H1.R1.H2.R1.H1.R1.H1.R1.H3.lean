import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2449577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 5436448781) (lf 62129856929895)) (node (lf 10805715085) (lf 35737416622121) (lf 123159866572952) (lf 1040503)) (node (lf 17593863929864) (lf 135802505339063) (lf 123710025113761) (lf 9408965512754617893054)) (node (lf 35736342700049) (lf 35738356260897) (lf 62129454243913) (lf 3211591))) (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 53331750395977) (lf 140203773452463)) (node (lf 12013707411) (lf 12953460905) (lf 68725987057755) (lf 1144050110474928310)) (node (lf 10671579283) (lf 106115288703145) (lf 15369789603) (lf 3162371)) (node (lf 6644080675) (lf 9445602264933327044768) (lf 128108608659625) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 138552827412566) (lf 40134926016521) (lf 40134926016521)) (lf 1925291) (lf 132505178546321) (lf 132507192074417)) (node (lf 83572884127876) (lf 3691405331) (lf 69825498701911) (lf 2072701)) (node (lf 2214846487) (lf 8389107765) (lf 1062977070778040516) (lf 3211535)) (node (lf 10773348927598900822020) (lf 179227241021511) (lf 16040943843) (lf 98966247473176))) (node (node (lf 13758505101) (lf 7449485359) (lf 531476438915366934) (lf 811091)) (node (lf 118207768879251) (lf 32988905898004) (lf 1144037465621479582) (lf 69826438225983)) (node (lf 12819095703) (lf 17114341567) (lf 128108608413863) (lf 3227943)) (node (lf 125906229436549) (lf 8560262142083443769540) (lf 16175177963) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 1035927981128999074) (lf 14027432133) (lf 69826572574767)) (node (lf 11879456905) (lf 62126769446953) (lf 4501428942933745877018) (lf 8523800679)) (node (lf 119307280507017) (lf 7010591510958326464662) (lf 9445746397716005191840) (lf 141304358904033)) (node (lf 106113677910169) (lf 35738289143840) (lf 57731273269289) (lf 3162443))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 128104984289445) (lf 62128917192777) (lf 62129856946257)) (node (lf 7748434236364146507923) (lf 16174817457) (lf 6510321741) (lf 8389615707)) (node (lf 4093911067) (lf 833265998702641304) (lf 1876069) (lf 3252619)) (node (lf 11476983971) (lf 55530236715013) (lf 132506789388489) (lf 3309933))) (node (node (node (lf 9740205152083120300036) (lf 126459138850916) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15906250923) (lf 1728595) (lf 9445818464107210014928)) (node (lf 1237015) (lf 12148170899) (lf 69825364451359) (lf 68727664771132)) (node (lf 6375596059) (lf 35738356211743) (lf 1062975421309026468) (lf 3326223)) (node (lf 12148056227) (lf 15436677319) (lf 1941613) (lf 1245208))) (node (node (lf 148437157003280) (lf 4058562945784431853606) (lf 122609976533143) (lf 2056439)) (node (lf 118209782145171) (lf 828761849185206420) (lf 53332690051105) (lf 572024230268092478)) (node (lf 2214846489) (lf 140200686117039) (lf 9076870068535266394310) (lf 3211569)) (node (lf 56628003282983) (lf 8560262142083443753096) (lf 139104396091621) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 14832738501) (lf 13503584177088541573166)) (node (lf 14027202705) (lf 11216124826914795094032) (lf 14832853147) (lf 7986798647)) (node (lf 6789122479188201341064) (lf 9076653869361651826838) (lf 1859683) (lf 141304224686273)) (node (lf 123705863905425) (lf 141300197744825) (lf 7047258185) (lf 3293515))) (node (node (node (lf 13221798021) (lf 1867876) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 12396644407632368042000) (lf 62129722499121)) (node (lf 3556941843) (lf 132503030800529) (lf 139103322218701) (lf 16980599019)) (node (lf 6241624097) (lf 137451705614506) (lf 468429893160960036) (lf 3350935)) (node (lf 29139809902627) (lf 125907571875973) (lf 1080992019110461640) (lf 3244399))) (node (node (node (lf 110512261111941) (lf 131956831289446) (lf 110512261111941) (lf 110512261111941)) (lf 96768433094796) (lf 14698602707) (lf 9445818464106941382832)) (node (lf 47830836387863) (lf 1466531) (lf 123710025195735) (lf 1153060609606910172)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 61029808365639) (lf 3195163)) (node (lf 11342749829) (lf 57729796874311) (lf 68727060930661) (lf 131951596797976))) (node (node (lf 11678236816) (lf 11745452199) (lf 9076770979996205891734) (lf 2056419)) (node (lf 963870386419851410) (lf 34638307680279) (lf 53332622934048) (lf 141304358756543)) (node (lf 53328528793625) (lf 17114325175) (lf 9076870068535266164902) (lf 3195197)) (node (lf 10846928735012546469922) (lf 1794253) (lf 16980517101) (lf 1474612)))) (node (node (node (node (lf 2483134469) (lf 131954281152576) (lf 2483134469) (lf 2483134469)) (lf 468396903785332744) (lf 14832738445) (lf 132507192058031)) (node (lf 1812127763) (lf 16174686383) (lf 14698569883) (lf 17114783927)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 7181492323) (lf 1157564759124345024)) (node (lf 1008911880453079192) (lf 869299194036617376) (lf 62129453998121) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 2080894) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 123709085556881) (lf 508967238012370992)) (node (lf 3556941829) (lf 3691421747) (lf 138553499295948) (lf 17114816731)) (node (lf 414364153214615572) (lf 1126004372394033306) (lf 128108474425541) (lf 3326217)) (node (lf 55528894308389) (lf 125358017388676) (lf 7315742819) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 139654889193596) (lf 110512261243017) (lf 110512261243017)) (lf 129753781928076) (lf 1761367) (lf 974899)) (node (lf 10256632915856673923090) (lf 33538661720085) (lf 140202833862815) (lf 140754468831452)) (node (lf 14966595743) (lf 11732696719070564040734) (lf 4353900032388126785574) (lf 3227941)) (node (lf 125905424130181) (lf 468418346611163144) (lf 13429734148749317144652) (lf 105564391079976))) (node (node (lf 5435957257) (lf 16040452263) (lf 123709622509721) (lf 1859763)) (node (lf 144128933447761928) (lf 531458844581576742) (lf 123710025212113) (lf 9445881521099734106302)) (node (lf 6509830169) (lf 140200551833759) (lf 7047274597) (lf 3178821)) (node (lf 127004935774371) (lf 1679437) (lf 15906676941) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 127005875364007) (lf 6241755205) (lf 69826572574827)) (node (lf 11879456909) (lf 62125695688745) (lf 1794139) (lf 974951)) (node (lf 119307280507029) (lf 105015642841255) (lf 123709622460577) (lf 141304359002353)) (node (lf 53328528744465) (lf 35738356162593) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 62127843418185) (lf 1080995317913796782)) (node (lf 14161191059) (lf 11879653521) (lf 6510321755) (lf 2056315)) (node (lf 14698143899) (lf 106115288703129) (lf 15772475619) (lf 3187075)) (node (lf 3615787041520735256611) (lf 1153027619828400288) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 11745452195) (lf 132506252353681) (lf 141303419347177)) (node (lf 98966248267922) (lf 12282405043) (lf 53332690001951) (lf 68726792364093)) (node (lf 4228128799) (lf 1423205656265465908) (lf 1062977070778040484) (lf 3244303)) (node (lf 11342749859) (lf 179227241136199) (lf 16040943787) (lf 100065759117336))) (node (node (lf 13758472325) (lf 4228243495) (lf 531472590289027094) (lf 811059)) (node (lf 100615985504407) (lf 101716973625493) (lf 1144036915530088606) (lf 572024230805094494)) (node (lf 14966579351) (lf 106115691372719) (lf 131407143526567) (lf 3309863)) (node (lf 1368103) (lf 8560226109437932765320) (lf 139104127639781) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 1035927981531652258) (lf 14832771277) (lf 69826438324327)) (node (lf 14026940553) (lf 62125695639569) (lf 14967087323) (lf 8523800663)) (node (lf 119309428007063) (lf 9076653869361651925158) (lf 9445746397716005126304) (lf 141304358904001)) (node (lf 123705863954585) (lf 35738289045536) (lf 7584161893) (lf 3195211))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 128104984289417) (lf 53331750363153) (lf 62129856946225)) (node (lf 1220629) (lf 16174686353) (lf 8389402717) (lf 8523833451)) (node (lf 4093861909) (lf 864792845495894168) (lf 59930162274341) (lf 3260675)) (node (lf 15235113123) (lf 1459208065542299652) (lf 132506789388457) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 11476967565) (lf 6107619411) (lf 9445818464107210014896)) (node (lf 30238247673875) (lf 1499315) (lf 69825364418591) (lf 563017030879117372)) (node (lf 4228112407) (lf 69823350956087) (lf 1062977070777794724) (lf 3195157)) (node (lf 15369281699) (lf 15436792007) (lf 62129722712165) (lf 117657945423896))) (node (node (lf 1302673) (lf 11879702695) (lf 9076798002144061571270) (lf 2023651)) (node (lf 118209782210711) (lf 99517749035156) (lf 53332689952801) (lf 572022031244836926)) (node (lf 4362346527) (lf 140200686117023) (lf 9076870068535266394278) (lf 3244337)) (node (lf 56628540153895) (lf 876621) (lf 132507057823949) (lf 100067638165556)))) (node (node (node (node (lf 2483101701) (lf 117660629778496) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 15906480325) (lf 13503584176538450182190)) (node (lf 7674638256168252833928) (lf 11216124835161333678096) (lf 14967070931) (lf 7986667575)) (node (lf 7969714099905612644488) (lf 9076653868811560468630) (lf 6913040483) (lf 141304224555201)) (node (lf 123708011454617) (lf 141300197744817) (lf 7047258153) (lf 3342667))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 12396716465226405969936) (lf 508967238281003088)) (node (lf 1677893637) (lf 132504104607889) (lf 123160135155916) (lf 16980599003)) (node (lf 6241624085) (lf 137451705614490) (lf 486444291670442020) (lf 3178761)) (node (lf 55528088969251) (lf 125907840311429) (lf 1049465172316979368) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 129754184630436) (lf 14430134419) (lf 9445818463007429755056)) (node (lf 47832447000599) (lf 1466515) (lf 140202833862875) (lf 140754468946156)) (node (lf 10805829787) (lf 69823216672799) (lf 61029808136231) (lf 3277083)) (node (lf 15369314469) (lf 44535120453641) (lf 62129722662989) (lf 138548666662936))) (node (node (lf 1187857) (lf 12819226795) (lf 9076798002144061472918) (lf 2056403)) (node (lf 1253401) (lf 30239992635415) (lf 436900847076114464) (lf 140204310388959)) (node (lf 53330676293663) (lf 17114325167) (lf 9076870067985174806694) (lf 3277119)) (node (lf 10847144907794660253730) (lf 1925325) (lf 16175177933) (lf 117659824472116)))) (node (node (node (node (lf 2483200005) (lf 138551351017536) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 15906480269) (lf 140203907735727)) (node (lf 5570224147) (lf 106114751783081) (lf 16846119067) (lf 16577781975)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 6913024035) (lf 1157564759124213952)) (node (lf 1008911880453079184) (lf 1153027620231119024) (lf 7047028777) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 163834346455083) (lf 132505178579089) (lf 508966138500743216)) (node (lf 10182836929063844724740) (lf 3557187619) (lf 1826911) (lf 2089211)) (node (lf 414364153214615564) (lf 4362575925) (lf 130307497681093) (lf 3195149)) (node (lf 55528088969221) (lf 1630279) (lf 7449960547) (lf 3187075))) (node (node (lf 1155085) (lf 129754184581260) (lf 47834326425623) (lf 1007715)) (node (lf 10256777031044749778962) (lf 32988906012708) (lf 140202699612375) (lf 2089087)) (node (lf 10671579287) (lf 12953575607) (lf 4353927054535982366758) (lf 3309861)) (node (lf 12148056197) (lf 468418346611146760) (lf 13429788191944845590604) (lf 109962437656616))) (node (node (lf 3288604689) (lf 16040583343) (lf 119311441666201) (lf 1728691)) (node (lf 17593863946260) (lf 531458844581576726) (lf 141302345490653) (lf 9445881521099733975230)) (node (lf 4362346513) (lf 9371810785588483047582) (lf 57731273498697) (lf 3195205)) (node (lf 100617059377319) (lf 5436448837) (lf 16980484301) (lf 131953475846196))))) (node (node (node (node (node (lf 141839281831940) (lf 1490998) (lf 141839281831940) (lf 141839281831940)) (lf 819750800968704162) (lf 7315497029) (lf 69826572574823)) (node (lf 14026940557) (lf 62126769446959) (lf 6376104027) (lf 974935)) (node (lf 88520954929289) (lf 105015642742935) (lf 9445746397716005191888) (lf 141304359002337)) (node (lf 53330676293657) (lf 35738221944865) (lf 7047274569) (lf 3260743))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 62128917192781) (lf 1144045712696983726)) (node (lf 10403111059) (lf 16174686377) (lf 8389369947) (lf 8523849851)) (node (lf 14698111123) (lf 101716973658265) (lf 15504007331) (lf 3195139)) (node (lf 11208532131) (lf 1613893) (lf 132506789404841) (lf 3342687))) (node (node (node (lf 9740061028098951421956) (lf 138553498501216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 15772016811) (lf 1080987069898653896) (lf 141303419347121)) (node (lf 98966046916740) (lf 1482931) (lf 69825498701855) (lf 68727664902236)) (node (lf 6375612447) (lf 1564735) (lf 8707908163813707907236) (lf 3260687)) (node (lf 99517145063587) (lf 127008023060679) (lf 15772442795) (lf 105563317338136))) (node (node (lf 112159850864772) (lf 7449468967) (lf 531476438915268630) (lf 679987)) (node (lf 118208171548823) (lf 101167217918116) (lf 1843297) (lf 572024230805094462)) (node (lf 14966841503) (lf 106115691372703) (lf 127008828350631) (lf 3195179)) (node (lf 30239321546787) (lf 8560262138234951729288) (lf 15906726117) (lf 131952670539816)))) (node (node (node (node (lf 10872832132) (lf 138550679928886) (lf 10872832132) (lf 10872832132)) (lf 1384489) (lf 15906513101) (lf 69826438291503)) (node (lf 11879587985) (lf 62126769446929) (lf 14832853203) (lf 8523800631)) (node (lf 101715631349909) (lf 9076653869361651925142) (lf 9445746397715736690848) (lf 141304358772929)) (node (lf 123708011454623) (lf 35738154827808) (lf 62129454227529) (lf 3244363))) (node (node (node (lf 11074183301) (lf 1753174) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 62127843385361) (lf 62129856913489)) (node (lf 1677893651) (lf 106114751733905) (lf 8389369933) (lf 8523833435)) (node (lf 4093911061) (lf 864792845361676440) (lf 486445941139456068) (lf 3285391)) (node (lf 8338730055520019054755) (lf 1459221259950268420) (lf 128108474212521) (lf 3162479))) (node (node (node (lf 92919001325701) (lf 138553766936676) (lf 92919001325701) (lf 92919001325701)) (lf 15906201765) (lf 5839151123) (lf 8892402629997261095088)) (node (lf 47830433718291) (lf 12282388643) (lf 12913153249393756520478) (lf 68726725247036)) (node (lf 6375596055) (lf 69823350956079) (lf 1892455) (lf 3211543)) (node (lf 125906229436579) (lf 1646665) (lf 68727060930667) (lf 123155503644696))) (node (node (lf 1433745) (lf 12819243183) (lf 8191327264458147414166) (lf 2023635)) (node (lf 819742003801809042) (lf 101167217803412) (lf 53332555735073) (lf 141304358953183)) (node (lf 6509830175) (lf 12819292335) (lf 8781695141208057757862) (lf 3309873)) (node (lf 56628540137507) (lf 876635) (lf 16175177957) (lf 105565196386356)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 13758931085) (lf 140203907735787)) (node (lf 1204243) (lf 11879702697) (lf 16846151899) (lf 17114783975)) (node (lf 7969822190145161576596) (lf 106115288719541) (lf 7181475939) (lf 141303419248833)) (node (lf 123708011454609) (lf 106115288670369) (lf 7584161865) (lf 3178833))) (node (node (node (lf 22541129293829) (lf 1966192) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123400) (lf 132505178579145) (lf 508967238281003056)) (node (lf 3556974613) (lf 8855301943827497287824) (lf 138553499295962) (lf 2072827)) (node (lf 270233571573268492) (lf 137451705548954) (lf 486445941139210276) (lf 3211529)) (node (lf 55528894275619) (lf 112163609419908) (lf 1080992019110232232) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280492531852) (lf 14698569875) (lf 1007735)) (node (lf 47832446984211) (lf 1482805) (lf 140202833862871) (lf 140754468946140)) (node (lf 10805829783) (lf 11732417495893667069982) (lf 4353927054535982596166) (lf 3178789)) (node (lf 99517145063557) (lf 468418346611163204) (lf 68727060930637) (lf 98967321215016))) (node (node (lf 2214731785) (lf 16040452267) (lf 9076798001593970114710) (lf 2056371)) (node (lf 18143619768341) (lf 34638307581975) (lf 53332622835744) (lf 140203773386943)) (node (lf 2214797329) (lf 17114325151) (lf 1908841) (lf 3326271)) (node (lf 96218610196643) (lf 1925339) (lf 139104127590605) (lf 123157382692916)))) (node (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 8707854109071898083468) (lf 140203773485287)) (node (lf 10134659219) (lf 132503030849705) (lf 9224371956933029675162) (lf 16577781943)) (node (lf 1269787) (lf 106115288719513) (lf 15504023779) (lf 1157564758318907584)) (node (lf 1008911880453030032) (lf 1153027620231119008) (lf 132506789404901) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 1433771) (lf 132506252353737) (lf 132507192107185)) (node (lf 99516071190675) (lf 3557187603) (lf 53332690034775) (lf 2056427)) (node (lf 414364152811913228) (lf 68723839311925) (lf 125909316706469) (lf 3326221)) (node (lf 55528894275589) (lf 56630687899719) (lf 7449960491) (lf 3219847))) (node (node (lf 1207006482650996740) (lf 3288719399) (lf 52232641372183) (lf 1007699)) (node (lf 10256777044239291965458) (lf 32988906012692) (lf 140202699579551) (lf 69827243663455)) (node (lf 12819095707) (lf 12953575599) (lf 4353927053985891008550) (lf 3326245)) (node (lf 15369412773) (lf 110514274869385) (lf 132507057873125) (lf 1376296))) (node (node (lf 5436088337) (lf 8781505959783715651750) (lf 123709622395033) (lf 1126035161941164210)) (node (lf 13745371906056) (lf 531454995955236886) (lf 123710025212065) (lf 9445881521099197104318)) (node (lf 6509830161) (lf 1581121) (lf 57731273498665) (lf 3227973)) (node (lf 127005338443943) (lf 6241787981) (lf 9298240007368016167116) (lf 138550545711156))))) (node (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 1035923583082487970) (lf 7315628109) (lf 62129856897071)) (node (lf 10805715081) (lf 35737416572945) (lf 6376087579) (lf 974903)) (node (lf 119307817394327) (lf 135802505322663) (lf 8302034753247350751392) (lf 141304359002305)) (node (lf 53330676293649) (lf 35738289143856) (lf 7047274537) (lf 3342663))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (lf 97318121808009) (lf 53331750395921) (lf 1974385)) (node (lf 14161240211) (lf 12953460881) (lf 68725987057741) (lf 8389615723)) (node (lf 119857371898002) (lf 106115288604825) (lf 1053968771944571042) (lf 3227907)) (node (lf 11476967587) (lf 55530505183301) (lf 128108608430249) (lf 3195245))) (node (node (node (lf 9740205143287027277828) (lf 139653010145376) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11879669925) (lf 1008921229187940496) (lf 141303419314353)) (node (lf 98966248267908) (lf 12148170915) (lf 69825364451415) (lf 68727664902204)) (node (lf 2080595991) (lf 35738356211759) (lf 1044961022799544484) (lf 3293455)) (node (lf 125905424130211) (lf 14362935495) (lf 9224444023324234498218) (lf 109961363914776))) (node (node (lf 253969) (lf 7449600047) (lf 122610110881943) (lf 549504032302579762)) (node (lf 118209782161559) (lf 101167217918100) (lf 53332690051153) (lf 572024230804963390)) (node (lf 1318945) (lf 140200686117047) (lf 131407143297191) (lf 3178801)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 16980484331) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 14027432077) (lf 13503521126143666995246)) (node (lf 14027071633) (lf 11215908654132681310224) (lf 16846135515) (lf 7986798679)) (node (lf 119309428007061) (lf 9076626847213796245654) (lf 9445746396616225063072) (lf 141304224686305)) (node (lf 106113677861009) (lf 106115691389105) (lf 62129454227497) (lf 3260747))) (node (node (node (lf 13221666949) (lf 1835104) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 62128917192721) (lf 62129856716849)) (node (lf 29138736029715) (lf 132504104607913) (lf 139103322218715) (lf 17114833147)) (node (lf 6241394709) (lf 104465551409306) (lf 486445941139456036) (lf 3326211)) (node (lf 1351717) (lf 125907840344261) (lf 132506789159081) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 139653278580836) (lf 110511187370117) (lf 110511187370117)) (lf 15906201741) (lf 1522266157846519826) (lf 9445818464107209818288)) (node (lf 30238650343447) (lf 12282388627) (lf 12913288357382577635358) (lf 141304224653533)) (node (lf 6375858207) (lf 69823350956063) (lf 61029942616135) (lf 3277079)) (node (lf 12148088997) (lf 40136939708425) (lf 68726792478821) (lf 125354526933016))) (node (node (lf 1433759) (lf 16040468655) (lf 9076798002144061571222) (lf 2023603)) (node (lf 963857191877664914) (lf 1499191) (lf 53332622934096) (lf 141304358887647)) (node (lf 35736342749209) (lf 12819292319) (lf 9076843046387410583718) (lf 3326257)) (node (lf 56628540203047) (lf 181426532859980) (lf 139104396091597) (lf 109963242962996)))) (node (node (node (node (lf 1409392645) (lf 125357211287616) (lf 1409392645) (lf 1409392645)) (lf 468400752277372964) (lf 15906611405) (lf 140203907735783)) (node (lf 1543675923) (lf 12953460911) (lf 14967070875) (lf 17114783959)) (node (lf 7969822186296669536392) (lf 101717107974313) (lf 6778806307) (lf 1157564759124345056)) (node (lf 1008894837821472912) (lf 141300197695665) (lf 7584161833) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 2064508) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 132506252353741) (lf 508967238280806448)) (node (lf 29138736029701) (lf 1466419) (lf 138553297944780) (lf 17114816747)) (node (lf 414348759649124364) (lf 137450900242586) (lf 130307766132963) (lf 3227913)) (node (lf 29139809902597) (lf 125357748953220) (lf 7449976939) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 139654083887216) (lf 110512261177481) (lf 110512261177481)) (lf 129754184630412) (lf 119861130453138) (lf 974947)) (node (lf 47832447049751) (lf 29140480991253) (lf 123710025162911) (lf 139105000063196)) (node (lf 12819112095) (lf 11732696719620923834398) (lf 4353927054535982596134) (lf 3195173)) (node (lf 125906229469349) (lf 468414498119122952) (lf 68726792429645) (lf 100066832859176))) (node (node (lf 3288473609) (lf 12819226791) (lf 123709622509769) (lf 1859795)) (node (lf 13745439023113) (lf 279253416822489110) (lf 53332488618016) (lf 9445881521099734106334)) (node (lf 4362346521) (lf 140200551833775) (lf 62129454243941) (lf 3350935)) (node (lf 100616656707747) (lf 15705260236) (lf 16980484325) (lf 125356405981236)))) (node (node (node (node (lf 4630814725) (lf 1638472) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 1712209) (lf 131407411994799)) (node (lf 10403094675) (lf 132504104607919) (lf 1810525) (lf 16577650871)) (node (lf 1270064574955216914) (lf 101717107875993) (lf 15772459235) (lf 1157563658807279808)) (node (lf 2617548835) (lf 1153027620231053472) (lf 128108608659657) (lf 3244383))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 1400995) (lf 123709085524113) (lf 141303419363561)) (node (lf 99516071190661) (lf 3691405347) (lf 69825498701915) (lf 2056411)) (node (lf 1302559) (lf 8389140541) (lf 130307766132933) (lf 3162383)) (node (lf 10773348921001831055364) (lf 179226167279687) (lf 16040960235) (lf 92369177608216))) (node (node (lf 9731940485) (lf 4228259887) (lf 531476438915366982) (lf 1007667)) (node (lf 100615582834835) (lf 29140413874196) (lf 1008928926708973726) (lf 69827243663423)) (node (lf 14966579355) (lf 12953575583) (lf 128108608643271) (lf 3211559)) (node (lf 15369281669) (lf 114912455598217) (lf 139104396091627) (lf 117659019165736))) (node (node (lf 5436219409) (lf 1450033) (lf 123159866687688) (lf 2023543)) (node (lf 17593863946248) (lf 531458844581478422) (lf 123710025179297) (lf 9445881518900173848766)) (node (lf 6510092321) (lf 35738356260913) (lf 7584161895) (lf 3342661)) (node (lf 127005875314855) (lf 7315529805) (lf 1957999) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p2449577 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132c26388b0945714742ce854094531c2c30b864a944f07940d1466d8bda074c2a5447383d618142ad446d88da19b423947578f7a1d5a512c69b078a11ca511c59f0a812886141828b143f0d5c3b9c77300d11d163d98744866b11742ac432f866a19d41974a1d8572223250dc48f09220cca50cc6850d0e201a50bc2b905f128562f9864e94270d141cf4a1186c20e7a507c167073d283615c8886941714742a14a0983720b7a503c3410d91281615c834105b9280e070846e9403074c28e85468a8b074c28e854493ff127c4f34917861a0c2c071891693fb07ec18549fb8bfe1b924fcc48d091611aa4fbc0c908c10f86208840b07c127d61b2836300e1234e15688d293e70ddc1bc807093e3039c08c46ff80a6024a37ec6ff0cd21bf24f7c4290c7527b649f82da897316a42a044b589720fc425a495f80a2257a4f5c40b0ca527a632c82dc93cf1a9436449e58a3a27524f1c2af0741278611f81ac93bf015c11a49dd927e0b7225ec44b097a117a4edc6a50dcd27663dd872100091df63dc877c93af097431a40fd81a603f239bc7b90e6d275634a86170ad1237618d88dc93a711c4239845109c12746150839a939f12ac36449cd86420bb23c9c79307dd03e617a80f8939702d416e49c98372163c10e49c785720bf24e2c42b07b12366187830d04ee23624e1c2c505d527060558100937f19a418549bd80b20f924ddc5190a3621ca4dcc0cf01961ca24dbc1b910ed26d621483da9367034c34982fa93630ef42ac49af854e0a5c038486b851e21ac03449ad8bfe193a4d5c0d301f51d063a080689353144c2aa49a78866269603487950f761cfa4d1c1ff061526860bf838c933f075c19082e4933b10542a4499b8b3a150a4ccc42909ed265e074830e8f1b1e341f7499582ee0e224c9c0e708e12646073830c931f0d14185498d82f2262e02181009313039c18f830c930f09fc1cc4985820a08b24c1c5af0ca51e3e0fb830a8e5b0fbc396878e9303010c07e497f8762151a4bec24104b1104e0ec82330a86151c2098025076925ee2cc842907b125e6073830e92ef147434d83c50b3e15ba446c691111925d6297865b0d8d25ce2be81eb042d25c60ad812692df07ac2c4821892db17bc3698411124125ae165835b066525a604f89678922049a4b2c18f055a0c9c1d04963864622721acc06906b21dce3a287b30ee525862e886c692bf0764119495d811a01c24adc3610df12566071807092af0d2c1c34955853a01c247ac61703fe15aa3c4c6af11e90a7e159829f00e109be046826f00e11c8e391878907dd254e07383c508e1254630284c10dd1253e289852e929b0a34217863a92970f2c2d383c6923f0ccc24b870090c71a9436345ef8db21b542ef85ef123d0676346834b0c0a160c4314199833201ac0ce46eb82be125c27046e98dd6195437449498cb2197c3734947906a2516387882e92871c3c43e49418c161b8a49fc65f0d9124ce11e8932927b1814319493b8ce21b5a49cc707115d24de2908542926b1e2c1f7493386da0cc2498c699061924be0e7889c90df0dcc437492d902e17a440c492b89aa1a5c37d4929868a0d2c19986b50d76216246fc35d11bd249e26086e6924b054c199833704e7055c139492386e20c32490c6b1123f1acc1fb491d86d20dac038491b846a069411b491986b60c3248bc1fb00e1245619e87d2922708fc1294911854a074c11b427384e601c2487c1c70465243628e854092170724175490983ba241e2fb8542920b07241724903867e0e32480c5e90a8523fe15285f10ca523f60e782a5046d23ee20984110da123e60ff823291ef1abc36848f58c2e1be2479c47d105d1e163d9878491e31aec19c48ef878a1a6c23845678ace1c02476c30d11d719a419948e9839e0b92473c1f7059a0c3a472c3670d321be2471c5130af214c2470c2c305c9237e1af807091bb07ec46bc8d706c6236e337831084db09b446cc15700e1235e1b1830891ab0a6c0fd823491a70a6c03848d1838a0b92467c3610665233616382e487730f9c1f284090771232e19f86cc91931a5c23747518f7a1d42463c2c9118b02f417348c385420a9440c48c18bee1b4a45fc1d30b5a08c23b2c7bd0ec922f619283270fd922ee21e83e691730c8c19287d8916f0abc32848b582be049a459c6070c0222c603483ef0e821ef43c548af8d5e1b4a456c6b50cf922ae28e85a10ad522a60ad80a501d9229e26084f0914b05dc1c648a389761b8a450c1eb0aad227e0eb889d858a0b92320c413076918f613f86410c7a085c0d78542913701a4024873f0f761cca44cc6910aae198c17e47498f0e1cc603487310e91225e0c4818f00e1225625584f0912706a4105489185520e7a447c18d032a01c2446c1eb05f1222e2f681dd0a8522263488862910f06e416d4885830a0e22441c17f07112206190839a90ff115433e4729800a01a439287bd0e811c9e00287290e4d21f62f886d290f7114423a487985720b7243bc2b905bd21d605582ea90e700141f787270f721e32438c327074521be1ba807090db01a4148886b8e7e1eec3b34869839e07742d94867838a075400648658b4a07fc11a486383d6155c33182f890c307bc303855690bf035c261834910bb118433282fa90b7109425484f690a32144424857f109521462c5857910a1) (q (ReplayFast.packedGroup 6 0x26a2535c57714d52e3e24f86c8971b0f0425e4b8b8cb61b12524ca4906192e261da85f508221b5c3388542970f10a427a4b8586760e225c1ca610cb615525c0c62f15261aac37249d388da11c44e9867b02ca03aa5bfc3bd0ab52db65b6854096f71aac5bd4b7d869a0a141c54ac18b962b025bdc6ad11612de6064846c96ef19842aa4b758d5a1b8a549c42f15252dce06989b30cca11825b8c0b513192dbe1dd846496db00c41da4b6b82fe13ca5b4c3bd0aa92d9e21485990c712d960c2838a96c70da431140c78cba2cd2061c0c3000e031a5b0c5e90da625b4338854096bf10442a54b5d8396077c0064b5b8a3a15ba5acc6b515e12d5e0eb89cc96ab0d245a9c17307112d4617e82f9000a052c3a780da969f1c943c083be969b06f416f47af85a21eba4aac68d16990ac61588954969b0ae41a582fa92330b2c48c4b4b877e2d263c1878c968f155c2aa81e90e920efa5a2c037016604025a1c65f0dc92d0618e89f506160c341018958967f107c3264b3d859a0b3c0064b3b857e0b04392443b81a60bfa155c2ab0876285259cc1eb04352cde1a5868d0dcd2cd634584c10dc52ad6345845f156a1b8a599c2a90745081613c8204966307745174b2f85122292459c63b0c6a10bc21288b2965b0d1437e4b2b8a3a222a594c39d07460a9c48e4b27828205342784b2584ca098410b4b2383820862590c2610f152c7e28a852c963b19842ac4aff93b22bfa58dc78d0a2e1c9a58cc2f504352c5e140834d070d2c5613388b08f5306c439245d98bb20fbc3d44b1380f60402588c18107192c3e13f8634961b05c406780fe9617010c1eb4b098c061b92498c36712612c1e02183d8960b17543624ae38a2e2b8a581c51d0b3e150a580c76705252a0e17c8a8305f52bfe3aa81c095fb06043954afb8b520ed257cc0370376087257bc21d033e086a57ac17901f526964d2843095e70e942a44af18bd21b42577c03d02ea0402567c5f1159d2bb613f839e95d70a24574c18507192b9e34387ea95cb0d4c1a88740949f06e45274ae3836614ba570c2c3062a0b9256fc14b01f52b4601e8ad095bb05f427b4aa78c762a9c217874095b7085c009821a95b3010c10c4ad78a36156256ac2c3062a0b9a569c2eb05da0b0c1954ad183020402567c5f710952b361498216959717dc36b4ac9850e06041c54ac789820372562c143028a1b9a553c63b0c6a1094553493b92761522561c1db05d92b062e9878c957f181434486e2957b172c28a852e95770c3c1c883129573180c2e5863489730ebc25c4a23875e288a15ac06f00d60ad255bc3a3073a0d944d74ab5877617fc2b44ab3869a0d3c395472388661c8c3ca4ab18e5e1e6a557c5bf0c452ab6005800901812aae0ee82e4955310ac2108a9c954f180c3c84aa587760f52493c68b124d29863448a6095471cac3c183c09543021412a4a9f8d2207ac2be85130ab12a7625f84c511612a6e01e818302012a6608080fb007a26e254bc5fb152b179c1fb4a93884a22c2548c4bb077611b2547c67708d52a362e4863a95170a241c54a89808625ea543c6d50db22a1635886b30bf60fda541c1e703ca26e2540c749078519062a386410a8529fe34a861d0ad104e6255817f027129f614285cd116129ee30e85230b8d29de1ad831d14f20e6414b89af01c629da53cc2a1064e0e6253bc2cb06120c34334869d066229d611f820694770b4c51d83f694e711b4237869b079123c6165837111e129c616982d1001929be15d82bd0e4d24d635d833091d7012c04948cf8d76233a3dec5150ccd1eee33788ea8f731b3436384a5095a1a9c3c6457189221afc2b882d1066d1ece15c82fa8ae31afc00687ad05a60cda2b6c56d0cd615c23d6c12500191e9e12083f68f4700ac032479d93b21c9c3aa878d0bae06fa3bbc02f07691cbe3bb872e8eeb1ddc3ba476f8eee1dba3aec7770eb91cf63bb873c8e731ddc39c43ef8f460fba034c7a300d100163d980048ec31ee43b047598f721d623c1c7b90f051e463de89348e4b1ef4392477b8f7a1e9a3b8c7bd0ef51d2e3de87708e8f1ef43a5473b8f7a1cea39fc7bb0e7d1d0e3dd87ac889f1e7422743ef8f220fba034c74700d11cfe39f80688e571d0c03440058e560012397c72f000928861448a20922f0c7c48b485f8d26217a48fc6bf123d23b616588ec90c31a4443045458b4215124bec5e712f9253e2bc894e92670b2c499490b858e242a488c5ab1221235618d88d494cb0dc45324905858e2412449c271112529b61b3870b074129ae3028a698a26155a533c69b078a15a24dec3c513791d163a2806894cb1a6435d87008ee70af415d81b70e4d0d563b983548e4b1c940024a63809608b2530c6050dc9297e0f5821894bb164c2cb884a94b701e410e4a598c6618ec301828b116109b625d8700811b02341364a578a4206b252ac6630a5d294e074830c94a301644074721800a06fc39087bb0ea9159e2b38312949f14bc33182de949b0aac14c8070949703240f182fc8f5f08fc198478b87de183c3c587bd0f5d03ae34f80eb0619292633a86fa948f123c24586fa948b0d6c1cc4a43801e1c9a520c0e708d928fe02c811a947b0b2c51dc6bd04820cc251cc6150df128de35286c4946b17443624a338f7e06e43e74a318ce21522517c5ed0a9528b619483a28997) (ReplayFast.packedGroup 6 0x15ca665c31905cd33260f582f6998f0744013825a939b073c4e64cc588b61562661c1b91761330612e8218997f0c7434f8cbd81ce246265dc1b9043132e618b892e996f025c17e4bdf8b56075c5ef4cb58582032c17e4cb3867e1b1a658c33f10c532be19088d0995b058462a8070995710a431942ff86560b9217bc2ff0cb20bda654c7dd194f164c41846578cc6195c17c4ca58e4a1e5c21849e183f22782651c33d10c532862e88534993f1b4c20b86d4938b01044e24c9d858a0b9a64dc33b071a0e2417082db050e2acc64cc0b914dd325e2d683b4992b01dc0804c938d5a12fc371862909dd24d61b08934984f19d46134a5b80fe296a648c6bb184d323e328840d0c95323637382670dc5322e1d1839d05662472644c6710df528e635b8a3895f715242a1841115f5321e2ee854284a308f41284a0388a6280a642c1b90f3903763a2874f01b9320e19e8bb8976f06e45db81b9067a320632f82da98ff175c63ec4a70d992ede19e82e105b62edc62641b1836e06c43934c7b863a0c3263cc1c903b6003263bc9491119278616885250386278263ac2b90d2207ac17e4c738c36192a638c5f30bc20fda5e7c03d179d31be01f89c496c71ae45b149538d3e254a5d2c28d174929f61bf8a7c97df16945f74c47867626825eec68b188d2e265c483b696c70fd45b1485d8d2621725b9c69316e510ee349843a975716745ee495f8d5a2eaa209c95f0825254e23d8952972b0a0c5ca4139867e04e2531c2a314c501462d68050986f16b461b4c278e16309a1bbc69906ed2f6634b8bd893271a7c4c9499b8a3a266a511c51d144512e62f584b8924b01ac49249978d3e265a628c69f18a128ae2f48a2a94f71adc53d4c6d8e2217ba53fc52314fd1e8e20a87a2979b00f401b8bcc98d7090419b4c69883e13da633c5e70da531960698af48f530b7416d80b90f51318e0f58bca96ef059424984e08b0316041de8b7698c301f403d863696ef2ddc2314c5f8cd6150a518c2ad146131762fb825a98b70d6c62cc2cb0615298e0e88a6282b71a7c0ad4b4b898212fc5a5495f8b5a257a5adc5a116b5315e4fa80eb00e1315616581fb06da0c2a629c5810c0a302a010c00900422e7c01782370a8e09ac28e820a98a3114c0748474989f10ac0c384f6936310ac27a457b8af6144c4d84c4d98022f02625c42b07b531261d383a910e5311e26089270cba117a0b0c30f02c20c2a622c6eb08e9310e35286e298831aec1b886f898630fcc6184c3f82f212ac27b437783f60ddc1854c3d845e008c11a4c3b83a208da3c7c2cd0f1d2c7658e846280a301441d883e282b702940ad4c398d120d3430686e4986f014461ac1d9046d30ce3528a6091a30b1c4684c3187ea12ca617c3450dcd30b635a8c0e9203075c4804c2b8f2a10ca243c487023d30a61ad839a984f0da430d86f8984b17442bb4c238d1a2b943a084c50dcd15de28985770a5d29ae3448a6a9843016411b4a3180ae08da4b6c5e912da28c43694c1f830a262a0adc15b01dd281e35284ab140d30761668201061d306e08a8021023130662b083c8811308bc0448232982f02d43e44c1586820cec40d4c138d4a273a4cbc2cf132d30460ec81c70019303e1628332981b0cf446dc289070d0c2646d830898170ef434584c10aaa196c3714c0982a625724cec5f71271106e20d899c919b07344664c0785920c8c4624c0588aa027c24e4c0383720af405782de98031a9c2e786c697ff128c25f84f0889f1e3422786ab0ccd2ff624f84f697f7078c1164bf9885213ba58dc51516350c4619382ad053627d403880e306212fde2e886cc93bb12ac1a080b513b92f0e2528bc297630d0417082db016202e432f82bb127e1c9c36384a5095a2ec25fac12d026613da5f9c4a3097e13ba5a0c69d16812fc64ec8779075527b61a089ec91f30c7c47c4bef863e07fc11a811b022e05541584bed84be13dc278807f029e1caa5f5c26104ba155a5f4c1ff0d3a0c7c18547898e061a543c448ff8e1e23fa5f1c1b5037a29bc5f14be781620b725f2c1b50e4d2f8e16e80b10e492f860dc8290965716745954bdf855e0c841174bdd8a3a17b40e98542949301dc03c863a84df0d9c34c839d073629241374b638916291c5b186f697b700541d649e58b3a27925ecc4d50e121bda03ac07900ea13d25ebcb1d08bd272e15c89ca97ab0ef422f4bd385720b6a53ec34706921cfc3b38a7d0942129c5d2829094fb1cfc3b386c90d9a1aa414885d514f92f4606980ff028626ca5e7c18301fd058e0f381e50e5103b60b180ec97971a4406983bd17952f3659d874097970bf4332846296332c6407f4bc996760bf25dfc2b9177e0e1a5e3c51d0a42082a5e2c4a117871aa43644bc18d921b1c20384a10f192efe17c820f05b52ef61438187071903c60b180f0977702d41704bb985c20b6c5dbc0b714dd2ed63a0872b0e4a29bc05782dc949305540ac8a4897672e2c2964bb18b9e1e325d7c289175b163c0dc82169757131c34586050dc52ea61a68ba7869e22c25cac58317292e8e2e68ba2974b0a1453e88b117471a9c3634ba18c12180c458477385c21dcc16e4b9f804200b4119493d8852160449e4b9d82f222525cdc1e30ab52e66020842d17252e5e2c08b958c0e18e206cc09701b12e4e2c083bd07b12e462bb86890c0a))) (q (ReplayFast.packedGroup 6 0xc2446b86750cf6078c47289531a7a196416e80ab022200cc4c3821a84df0ddc342811304de0c74234867f197911a61a0884086ef0ddc3e443e3805e151a137cd3902261a1c1378805063a348a137c26f1a72044c38386af0d0e0ddc33f87c306ce18741f18c9f07ed09be69c81130e0e1abc342837714321f2c18e826e82270ddc0898d4308d211e43e4446990220cec40484690676350c089856708f6195432c882f106e207c16d86c70d9206bc2e484a1094e232468f88db19fe27a45d181731629159e28e8d43022634e41bb87cd0902354c1e289d50fa111a64bd8687100a14742948d390d820cec6a181130cb219fc234847b0f120b6c0d785671a2223264cd88348acf196416d81af0d0a1a0c68f88db028620bc40f8cff0bee10a44f4854904ce0e9454083d488d30cec089865905b606bc2fb8b030901044e34384690226201433f8d391a86135407388c908da19ec33983710acd044e408811312f70cec40448fb893e13c2404c6591a811e2669e87031879044e40884691a721a1c34286830cb2350c402882f06761e2441b8687100a039c28e8d390d0a1a0c32c8809103e044c67b859d10691e26073882f0d5e202440f81130f1220d2089c28905ba0e34055816702e6061c46d8b670226099c0198a8112f520261e289530b3e25dc53f820100451e2630b87030bd223ea234c20d06ee11a43e78a3306ee1a1c3e1820d05aa0cb43e28d390cb219fc16d880906e20b2c3c4830b175e1f42234c377041a0b5419687c51a7211a46aa8659182e0b726aac6bb10121c14460446986ee1a1c3e186850f9634e433f87cd1aa61f4430b89e508d2248a46bc31d112e080c46b4d538512311a48ac31f03fe245459e830e9aa30c7c0ff83089a9f2a041ec43e38d720f8a6a6c4dd0df5352e35c84db0e0135260ef854894cf1ae426d86f691f714742ce8a2b14ce192432588fb0122111a483c1d3120d039608a811b01ca014c0384d45868e0a141c34a7b848229ea432c2b110c934de0ff8b2100e219e4698c621129530f635786170b3a17a469b8b3f8c9202443254b2193e6245a487c1f7121d27a61448b66922b013418f81ff06120c3c61e8b9f011a0442209c5a10825223e0268c1b022e0234016822c90a716dc5904809922a1f121f1c4db0df50dde33f83e310a627a434186871a721c3459f8d13101213541b3831b0df61bf433a86b706ee315c311888f055a29b2694c6871009252e2b9894b0ad5214e1f18d390d061a1c4f48b3f10120c6c4298d238e0e1abc1374b3f8d0e19fc1f189e9167e2012655c595195527a669180b513d1348e19d88109523032454845e38bc61522689c6830d0a20f267bc6550cb20b6c69886c6987b07fc61e8b3c967f07fc67b446988d22992495c37105960c4a1f1c3e30fb9187635b861c87c734e435d8b3f07c634e449583671a262862495c6850e1a24ac4164d138e1a0d844954bd98d6a23021f1cd390d760f8a429cbd910a528262cd859310450f8e69c8b3f105e277405a883714121c1c460883080470f142cf851d08a2114c00683f70762288c206854700460f8a5ecc9dd10852396385861711c9187630e88e4967f1f7459f881092470b2c4914b8f8bd21b4a59fcb3f1a72344c691833d171e20d45ec8d289a83221c4184bd989aa1c2434386831066201430b8bd90dfa1adc35c89f305560fda694c6850d0619646948d40971f0cf432a88350e1210f46a184d508ee2e3c2824d41910e20ea691cd13167e34e469188370d0619fc3578d4309aa35026a1c6851059350637b88330c2e20d2694c3c7107a279441f4d238e0a1c2442a4b3f967e20ba5dbc33d05b92cfe40887dd1a862cfc5db8836967f350c0c286850d0634e46a28d231a5220cc4f286170b3a35041dd881f0b36010c1c6827f0bda2cfc1ec4d45867a20da6a1cd391a8635146a3c6831065351669c868701e60b54196867f1062201416583710f120c2c41a8baf83c62eba6a1c6c1030a0cec68f88350e06349a6a0c82d106a0f144f249d58b46275269fc6bb059619f269ec59b0b2e209a69dc70315e134e634088389a6f27cc37d86f909ba186c038426f84de23925dbc7dd176e20c269ac14b01fd34ce12f8bb49a6306bc6904d2f83c634b61a283089a57185c2b54d298c4e348a693c8370d5e2302076c0ed08d5349627b8485099d348e3ee8aeb106934862e485429a3f0a241c64d1d97da0e221d9c5f903be0ecc2a54d1b94360fda68cc08b012208d224ac4950cf9345e1d283da941319645044d158056106c1da458f8b1e14ba689c33b165d344656785ed10a9343e56588309a1b17dc41d4d0b89e20ff427a4d098d6a2b3c36b4d0785960c3a682c2c3133d2ff65fe86d69a07027c0934b11851a2c424c4c69f05962622680c0790c7133fe0c38cfd851a0e3256ec42f15b933ee052812683ab075466f4cf9865e0cc4169812699ef0c6c62d4cf5858a2aaa679c31b061133c60eb82e499df067c3944c7d8baa31f2676c5d5095a1b32675c341177533a619f8b2e99cf04cc09684f099cb05f427a415b8616056c1844ce382f213c264ccc9905c1338632e8abe99bf02fc1764cdd8a2e068a66dc0c908c9336606f830e99970b0c66549918d3e264266bc6b50da5335619d888299a701fc4584cd1808e333e39b872a999b07744e14a8f951e) (q (ReplayFast.packedGroup 6 0x193422980d90abe19f24c3c9410fe20d2c19d8bbe9283021c402490f989e2c9c54083d707aa0844210838b16f613ac37348f9880e14d2102c56f0ad20694102433583d6161c63b8cc90cae0cd2473c2c5115a0bac28881af0a6122b616288ac90cb0d2c0f5888d18ee332444482bf0582053430680db0e9a1d3c432872491cb01ec5d748c983ce1e2a36fc6670dbe155a462c5870696219e0f5888d1992222416089490c1a131406d874d0e9e2cec432c745050e2b6a06cc453188a02a2043c83911ca036404382c3063e2314026831f11a20032423c2a31959040e2ab865b157d036606c88e5063e021c42382c30205211e05e80df022d021e043882e907b33842304087810e20f440d8be70fd920f6043897b10c9021e408883d010d21162d08c1111f120f606c88e5107a21140ff869d063e219c4ea484589820364472831f0d3a20f40ff89b0907b07fc34e831f01ce265c6a888e7111e00323fcc94f0a7b172466b4087810e1a7c4c343e9877a207a043c98711ca0c7c07380d91a0e078c04389d307762c54419408791ca03643fc8087079602343fb8849128220ea046c059063e16b448783e707ca0ec40068b3d01be046404788d8810f0c7c06c8087106216b418f805901ce046416586b513122364046808f186e08dc1f480c50a7a028c33e47f991ca0c7c06c83c913a620f442284c1108e1fe2422c31f041a0b2c26088c901920c341a28cd4907b0c7c43387f3104220f42c289a102fe235c13f8389108a0b2c1a286e1122e0c34039805301be28cc5594a438b0a0ef466d8a4293a7039c4e94c3d82961182472c8e51021307603a821a88af126422b48e58fba30744728c0a983b1f746658c0b8ace1fc25bbcb770665239618c87f4822b235c47240878d3e039c4e98087022e0f240278b3c810f1a7c0738117022a021c46c4be7982a304a5eec40517e12ebe03f84f4974f0a1c3954b538d6a06a616581a8962b144c2bc855881b3036441c4a7f838608b453ac295054601c2433c33b0fe5040e43382e481b320bc08180d9063e332c468898e8207040c4084a4388be197433086e71a5e1562519c7cd035e08b40f181f70aae003428d8a42919323243fc882502fe0cec1c6880907121ea45c3834d10d92326423884508c2197422586e70dc630e40bf833b069e182c1c684f51a16334a422c82102fe0cec3d4880907120d3446441038206211423d89878fe220b44198941898205fc19d8bff071a0e2427a8d0b10120d3403f8b7b128222c2422c0d9108a11fa464cd0b16f61cc45ff86e30c161e4a423c7ef0fe60ef42c2817f1816182c3068bdd097a1ea46858ba6908b1fc40bf833b07120d144c446dd8cb61b742ab40d981b2210e18c87f51995205617387f5817a02fc482800c8fd317b43f0ca4d04b509c61658331061609c453a40d981b21f843f6881d102a281c40d47e181b2040c3f487f5108e210c3f08845067a1a9461c89868fd303644648c1512f61fa442c817f0956268446b88e51a3925ee5038836861f01d410e40d9902225ec41c87dd0fe20bbc18780e701c603cc35a893300e201cc41684c10676202406c430f861e25ee3fa88470fc2159e19d88d711ca2c5c4bd430f861e20e20d4c1a90acd0c3e3ee830f01e60bbc41684c10fe205fc19d838d10120a1c06c487b8716342c27a82870e45104e2f485a90a850c3e1658413020611ec1e4869f061e0c3413b82070d6a002c43d44138596043c081847b0792104c51986b510f71a7c0d4836f047e21ec19b41a9862606a41984a3382061a7c519487b8dd621ec0934a338d6a159c1a2861c9433104436b461d82fe2e143f8456786260cc413882068207159c081861d0acd27de19f88828207040c665461d86321874665898f817a02fc00645679022159c3f8833b131d27560bf8389068a31624d8c9d50cba27dc683498f931e26c423f49d5898207fc34e89270dc60d142ff830b0cf2252a4c7c31f03fe1a7402c85a711f208d40d7827f05b60e1c15b898e93630c7c0ff869d01ce265c6a8830f0c3a0d1415b838905ba059c0558111009a003206cc8d711ca0364646872a8f5305f44d840d991ae197c32e82dd0f5211843a680d88acf20442b3882e930f235c472897b92a60e341c482871565254e0b5817b0e5523960d887cc91af0af45f345678fe2159c23d83cd067620e440487dd162e20b4260817f071a347c68584f5050e269a404c34f16a5159e1778567101223263ff88658ffa20ae255833f13cd202660a88090fd220ac42c817f112a12ac4d08389029e313c14083589013202460987e69013281c0bf8d1f193621540d781b9109a34444cd47cd99320b6a2b3c2cb0ace1fc20b0c41102c1159e41c833b0d6a1f740bf8c9b071206e468783451062286c2b347898f121b522b3c5671596104425947898dae17c438e467f89c211d230ec69d1839159e515871d118111a60b984f082c328ac2f483b50062266a084c31f03fe1a742d2856f0cf20c3c0b0810910c9080e34e820306da0c4a209c45301d202a43758c508227351c0898d2886ef14742d0890684df19e40ff84131679044e69c837106ee09bc08980e71aa21f72137c3771a720dc434281130fbe07fc18f8d390cfe35443c780df01c600345318d3682271a1c4028377022634e433f8367063a09bc6a180e718f6) (ReplayFast.packedGroup 6 0x1f225f4c83106fa353c5f78d4f17d21f241a58345100a20dc3f882cb0d4a1b1c2e88835117722ec2b387dc97d32fa44184bef982a0cfc3fe4be9869620146a783450d021f2440f87f1104a0b2c2b387dd063e26244d1882d1066144c5f74825859615e42c98591104a2fa43ed4d4f8696201442187c897df0ef45f78a429a97073c1954d4782ee1ef25b9c4c116e530ae6858c2b09e9350e2f5854a90a7218c4f38407090a214a3b9c33d0ee535062db85558a321552404c11310111dce64181b1015e1dca651c1b5037a0cf416e8ca318022f0c15e879c9753175c5d44d3f850a2bf2643c51f190d34e635a86d69a6f1ad45654d2f850e3232018c031001922ee23e831f00b226244d188ba97df1b842aa49d38076274a084c69d021207fc5f78053137932b605f81e105d117162c285791045051e0a3809901b9149e2e281ab0a4d2d860e789c288af029c22b4b2185d60f8c320497d82822b1432f82fa821718240f3810a829305240a3894905f50fce4be802707e526c616c89b0932f0cec4cb42f78d220bda36ec69d0db926f61658cac85cf1a4417349a98d322c824c3c5a7137924563888b6092270cec4d443358d160cd243dc68f10f5042623e810882071a2408143f387e6244a470c689130d1b762d089148b031a3c2c0402183b2008232ac31911c115f632a86dc85cf15f417349bd88f626f2694c1b912e5271e08989c699171c2c6454d1d8632231a2bdc68f0af5344634c8d3e9403168450047b382261eca50bc113142d03a634f80e884070b2c1014d078d2e352a533c69714cd24ae34c892a92471a644914cf78a523442678c0530459316662c889c99df0af416e4ce18b2e086a665c6350c720ffc21841a785961ad418c8ccb0662231c44e80bf034e003266fc28d191b05ec1c64b8582ee2e1259dcb3b05f525564aa838910f232345e94a0b8b42282a4bcc69f12f1336e2a18cbd8bf217941fb41818be2335a0b7c16f0301265e1c38389051a0a144cb4ab1896217ec36c45178a2e2ac20ddc1bb0e4d326e0ed89c295fb05bc57e4c998086086a4d2c03d00862692646c1411361042623c83c7021131664638c7891770f2c45d4c4f8846132a622c6a50dc9308e03f807707b122ee2d788ba97cf290c2c283bd0dc2156a4d1c69d134506060c08740926f073449b402b80560ed25f1c1af11392f5e0ef87e888df17b432940e988a603a42374bbf8086166c10e4bb98b9e1b125dacc690c9d2a0e5418bb50cbe308a5dacb3b15052ebe1628330974f17a42d5864c970709d43124b81862e32725bcc65b0dcd2026404881096ef17545d04b4384c6155a58ac7390f352bc603a80fe94571df41d5416195e205845154ac78bce09041294ac38a3e150a554c5fb0dad2a3e2348a55970213da404c82f010e0cec40487c9030a22141c6834d14aa02d416e8101057629a603b8013176929561a5818505b60b845dc82bb057a02dc559872500ee23943a68ac701fd28ce35684bf0dcd23e620188f8944b061427b49b180361ecc04b89b093ab337c00649d38082058a4d8c3870712285c03d825d19dd26a61c68115174d021e0438838932f05ac30e49878c0a2e0a043c087105d250616480bd05d1178e28f85e29227179c120897d04a60a8c03249018b4a240230ec7410e562f8c3e64087810e250440881d506961872480c51d1201243e2bc89a888d3131423448d18fe2075619281d4917b22f43f681d591a2231c0ea800c92130c9467848c983a208c2462c1d318bd094614a8250810f021c41748658696161c19a886490ff0cec5e9487b8b120ef45eb486789822fe242fc44b09110576198815d066d1ef619f83888f172a4c307878b0f6e109c39846eb8762152a081c605020511265d08b7b0dc905760ae812687cb02fc56143b985a621fa043c08710210bde0f585870ab622641dd8b7885cf07ac5344087810e1f72171c25d04c2042e5a182f881b30724489408792820d2c3c48c0b010e25041a5817f01e60b9c22c810b10ce32a4418838b04fe0a24162883501b220542f880bd017e0b8c489800c85cf05fc41684c110be0b9a085c34b02fe1164085886684230ee401883e481b31a6c2a6834b058a0bac0d780d909760bdc40f84c5097e12ec22c834b0f7a0be417d81e704220324627846f08921baa3dec65f0cc60afc1608a550dca14c42db8c488dd713141a582f903ce084448783a7153a2dec3de40d98d6a252437382fb0cb6032429786eb0b92207c36b849f01b1219e462883289d3086c273cadb008d0bde1e28a2501920bda108c4e909ce0e2c14382111a9d0bde34d82f705f6078c32f89490dca12ec2ff8a8e8dd7289447786eb0cf62dda42fc4c1069605fc59b865f05f2217c1c587a91a1609745bd4087810e20ba424c28702f60e2a3fac59f0a3a2422043c087102103663738c7712921ba42778bf90d561ab417c84211191021e3ee808701b21e241a588048f13220c19f883681b3250406c8459098211fc1e6817f05cf0d2c5458b370d561ab443d40d981b220b2085ca8b165620d206cc47b103e25041a580f3130e05fc545859b10ce036408787f481b325041a58987199a05fc1c58281050e09fc48586b5058a270c3c482e7035e076c24f810b09ee13c42628421083e2aa45bd86e50bfe16ec2db852f1092212c567800d0d36)))) (q (q (ReplayFast.packedGroup 6 0x6a2102c20510651fd63fa88328407080c4194d138a9a344a455c8ab106509be137883294f729ec4194023804620ca500ca011065261e4c388328dbb1b74419494b929620ca4f0c9e110652d6e5ad883296572cac4194b638a9a2d8a5d5cbab1065243648688329337266c41949e593ca20ca55acab510652d065a088329447288c4194b03960620ca514ca29106515162a2883292ef25dc41948ef91de20ca2b0c561106507e60fc88328403080441943c5878a20ca30cc6191065188631088328a4b149441941ff83fe20ca34ac69510651a6e34d88328b4b169441945a18b4220ca2d3c5a7106516ce2a685b28d3b1a74419459f8b3e20ca2d1c5a31065224e2a68892840f153410346238a9a188a105c54d041515ce2b988328adb15b4419456b8ad620ca2b7c56f106515a62b4883290a3153442846178c2e20ca2afc55f106515962b288328ac7158c41945238a4620ca28ec51d10650f2e2a683ca8c4b153431242098a9a08222d8c54d0b610f262a683c88b3b167441945b58a9a16d2434c54d10d11a862a686a0919f0b144674d8f855e16ac3294d8d873e0e741508328828305041c44d8b825e03fa6c4c21700ee086252fc04314bd2bc60c18af098e702dc5a64a69819e05c407d48c9867629a2025c04b11910a6614c8c729b0f09ec3124d8580b2039c4f888dd112d360e35a8a771266225a25ac4e5096930c62728c30865b0cb41948d8186b60b2c1984d7f885e0a2c31d4ca388522fcc43384c1095213d43d4816d1742328c31c4d7d850a0e0c4cc8b870942053c4584107912e041c46e4d7b80b20c9c11b4d1795be1e324f8c47b13e10a9e1d1839d054e237a613c0431a2d29b61938d6292cb0c6c157870b14da1a644b28897184e26a261ac04d1869071e0fb81c69af317a43888cd69a670b7415d82e1030a03ec0808389071a052c03b80131a6535de05f82ea9aeb0cfc6b04d738d521284362410b86a2042a1aec38f0c9e0d743124169819e05a407d4c898cd6322263cc90513ab31e44ea4d718d2e1be26b7c3a3073a0d944694d6d95d227da678c31f059a07dc67889a89ad7053417d4d69816a281235ec6bf0d7a0fda6b3c66305b93596551846494d305dc05a8b8505ba0e341a7834d05760b8453481009a7f2b7c641487b95660e2469f83868b1b17442c6852c8077166c34281eb077a21ec63584bd0ab6130c331851b0a32195c17e826701aa00ea057c0af19dd1bae2d686ea938b0a0c145874481c3114c070847080772714458874108421c9401d83d89ac70e8c1cd818f11bd2bee17e82f90296036a0e6c009039a2bea6b0cd4519da32341a48d3a991b2e8c5e18ced11622e946464d5f83c6285a41ec68b1079357630381e90ab5356e0208d598516086a6abc0b518c9230e0d788c3046d2f765ee85309933162464c4d5583d6332417382fd04ce2f326a9c09f06653546145828311612ee63538bb88f331df43cc4d4f88821942429c6a50d02276c372838710c618ac4294d4b898211926a1c15b0f7523c634c88f09a831b1c36484071a821762300c71112d9155630085549a772f0c1c3838902d62e92650c58b194134d62e88c809a631694695c6951a55320664086c6882b027c05084149a231af40ae4cdd88c2117c06b8aa299a718142c181eb1131328e37186e904be2dea64dc1f714fd11be2d5846e91eb1a642d288f495d3061419f84ab15d2097c5e186cd0d922e7427b83ff0d4e053c6694ba98d4a0cfc6978bc317521b1a0fec1fd1a6132560a687b298d71a141de85850ab1308e161831506150ce60a18d348357002c0d5882506712fbe2f58652958717945614a53859e294a5f4c5d110612f960e985e29717147c1fb41c7838e08ba5bcc78d0d522f025b6c6af1a752b7e0de8be495631c0c43e4955971614ba2c7c65b0b1d250e0d98cdc91ff127c49f48f186e20c2a468c57f0aad22ee24f8d38916b10bc27b45c38df21b545238c9f0da616fc1fb42758b8609d431145c18b86170447884571a2121960a18ade909307741294825892e22d240acc9d1a960baa3cdc1e105d5187e2eb86cc847708ec66e457d992a0e32283cb1b0a6107d60fa81ac882b1af4635402b882a00aa23ecb6d0a85069e1d78d428213326c00640878f92069c043847d0fba042419d88d08213141c3ee88310d0207543f88997106a15f40848955100915f62ba859111fe10f440f41098fba0c7c3f88997106a1a041c3838902f605ac436825d04c21b94374865f0afa0b7441980ab0211179e06f800c8a0f20c441b85070fe20cfc1c48bb113ce04bc65145078fba0c9449787dc88fb20c43e481a7010e139434086db06fa164c2b387f11092219441b88bb05120e2c0b3816b058a205418c8805104a042c41987310f36187c2e485fb0bce250c31d83f7103e107c21884af08fa0fec283852d09762de230fc6b50dae12c425787a707ee057419883370a46171c090861f06f5250e2e485fb0bce18d431d83f70846120c5d048bb89ca20d44a3894315622482432c8490d4a0cfc3638c0107122c5c5e185d702d622c2412c68110c9069e1a28be9069620143e481a70fe20b2c418834d069e021c5f7883511760cec16587c9104a207c2b387dd063e262430e89a3105a05ec419838d077a308a5f7c33b19be18725f4cbe9010f1a0436d837d010e) (q (ReplayFast.packedGroup 6 0x231c05f88cd0019324650e834505aa0bbc10682a91b0a20e434b8c9106520e6a648c2a91422324444b4d85943a0d1416a82ef041a2f641cd839f106e0ca450381928a07110c2818d929afb110c3274d6f89a60fda6aec29304392a7e2d78a9e9ab71a5c26a86fa93631c241b08a1117ce094c0c689b09aab015c1184d4b8562194269dc2c5181e1ebc3cd812100193376153839b032a237a455c69d11552bde2038cdc958b1a344ed84850d4a1e344588ac5029a0cfc1a082fb10221fc415f82c103ba258c3938b450f911d7628e852900e62924145821d04362bdc31d81af03c610b41fe807d103e1e4c1c5859f0eba0d04408856b0382237c33487bb18be003c3d787ad1979195e352868d0dca180c4ed810b0b2e189c4188be912c228dc2428657037601cc46f833f1021195e20183fd11f214b431d820f0cad06ee57188b10f1a053417d8663058206ec2974a5783ee295a699c6b5150e327c50d84b297530cfc6008ba89a0b25140c04cff895e12c41fb4cdd8b6e1762657c4af07ed320e2cb88350b0e08346548c830ace2042641cb2b0fe1073629081cc94db1c3c0ca818d14d91e163c287a097cf0654159839e97ab1a546cc477d87561df43c6414593b60e1c1c48485028a0a1c4584b2d8e1209fc526838709b22cb2394c7710755118e1de84291726118c2328039089a130c3944ba58bfe15a2455c1ff11552de64fa8c7a960f1844583449b8c221b62179c66305e6156224ac66305e631aa249c4930929126624c849b0cf92d7e21f81950a192d5e0eb8940960f12c436c4a9f887a194a4cfc321133e2d5c2d08caf1a0a0b24010800c94db01c414f86190ca1297e47981930a1d290e3488d5494570cfc69d49bb8d1a2a7a4c2c68917cd25f62e88a2a91db1a2452148858d1211c2417c69319b9050e0a1897c9013162452f410b8d1a042a0a4c68d02911db619389848e5b1a3c5ea471f8b0635722ccc5991ab51a2e3458d4a82af055c47640e188f6038238ec31d1b091c5e18d8d6e8cdb16ac336455d8e221572272c4e50e2d1c6e272871a88ff139423f448189ca12020cbc4e5032d066e272819a89671394259471589ca1c72389c4e50e3d111e2728446888b1394222419989ca0662270c4e509c1137e27284de8a1b1434417450b8a1620ba284c509105d1416282882e8a1f143c4174191832220ba0cac195105d062e0c5882e831b063441744d189a220ba257c4af105d064e0c9882e89ff13fc417447988f220ba23bc477105d140e281882e887310e44174443888620ba280c501105d10fe21f882e887b10f441744fd89fa20ba27cc4f9105d135e26b882e89b3136441744d389a620ba26ac4d5105d13ee27d882e886f10dc41744b1896220ba384c709105d1c3e38a882e8e0b1c14417470d8e1a20ba308c713105d15be20b8b5e8abb1c0c3878808894317d451144878e220abc53643ef8d360f142b7433983a6282a148c59b160d04be0698464816f04c409782dc80ef21e416d801b037d019e0c2833d071a019c36686c909ee121c35483ff0c621762033c18502260cf469980b7015e0e34442825f094e128419c8b790e5a0fbc43989bb19061e843b687b5033e0a44308806700ee23942ae80ff08ba133a39bcae911090ce619e8cff0942129c0c2838d110a34cc5bc8d7d174a02dc39b80490671345e21084a709ed2026404883899d7345c2ec4a9f8dca1b8c1a884ca92df21bc38048e3837233aa1e7c8e312de0f3c54f458f8b1e1b12640c5d1037232026d3c32307c9322e15483230e16322a4c2c89703f6261446e488185422202476c15502a623b26d2c31f1a61050615c811317a60b740a082fa9a63037c4914c218b5e308266cc2cf19b10ba612085e504b10b1e29281f91a61071616381c506420ba23ccc3fb07561e642184a2b8b161b1c32d852d0a5e33b43dc801f1455368e2d6897e9917322c1cd818f12392d060c78b409b4319d463d48f1859623c26cfc2670c213676290800c9a57167428e8d2a9b371a5430b86f89aef147433e479b83b635da070c3c501c102fe05f879a995b0c641618cac9b33185c37b4d97850a0d1c1c54c0986361ad4614835b12d60e7414d8c0893af0d4430489d7142d310634c8c40967f1a5459f4d958f5a0cca59fc6170b4a1be459f886e9b2727d41d0496586ce25926c8c49f18d91ece06487b29ac70c9c1c988d31737038c18444718c0a15fc1de8b9b08e1316e34e8c5a9abf0d146af4cd1866226c611e8070828305044d8495d873a09ac0aa895c997707ac15c811305fa28740a589731976097c03b8cd096430a9c6b18189135d090e603800c83eb0b4412181f482bb16d4590400b801608fc0ae4d8794e21ad41998a970f5e1eb2696c2750d29321659e80e7063a306a56bc3bf15ad2fa65f4883498e7131456284f095eb02d457a4487980202bc49f86c90d9a0b6c63986a9036a321204cc099090d264e08e8345185919fe34f899301ce11e433f4471877a16143028581019234b447040ed81da11c25c1c275066115362a68d86906715345c1435d8a9a0d72293c54d0a4d09d62a6827483fb07f44194a0b941620ca47ac8f5106534c669888329a5734ac4194aaf8a9a2aba4d1c9a310650dde1bb883282c305844194901920220ca5a9c54d16a509c62a68270908b211441941a98a9a) (ReplayFast.packedGroup 6 0x20da087cba91a8d03a60498839021a05640748cb9100a0d2c19f824681d31a943ee8c3901d20d2c1a78805021e270c32a80ab0f920cfc0bb8bc304120e34697827f0e8a096c06c875300b6009c09a800d012a047a087c1dd175220c2074c6a50fba30e434084390dca182c0878199035e076c0ee81c9001a20c4043894f1592175c2658a9d105a03a462884770791066616282e50632351c3e4410f8fba0df46418681058a201419a888d199220b417980c9077611d4339845108a6002c00681db0f360bfa086c09310720664416869f100a0d2c0ce8835030220dc352810d035e07740e7808719521f740f58c771992223461c814d179a0862086c0931072067441a8181106e0664416869f100a0d2c1be8159058a270c172833f1056279c24f8247065604340878508848f07544ca87c8833b024c41c8199105a1a7c402834b0cd21a040ce8c330fba20dc18981cf03aa1b5424189c30f92127c25780ab02fe29a41c5828514a906663348093058a11643508cb90fba091c19987af033220d412586550f9205dc68f833f106e0c4c69984af0da9092e41a81af03b607743d6883106262fa42bb4247812620e41628345060233d41728831010e06bc4a785c902ee335c3de88368333024c41c84590d4219a449982c506660cc43d78a3d0c4a06644e18655013e1f240068177004e082466b825b106e09fc48142098b9217c465888368333076c12682470f5a193c32583f7086a21a2049c1590d76024c5ea81990df6322437e86990d2e17fc416824b04122042125c1590d76066437d8697105a1a6440286fd0bfe024c5ea888119161f743e4824983d6161c06988988413201434182090fba07ac2c382e70ab620c41de888b0b52207a104c1cf03aa270c3e480ab02ee26aa0ccc6bb012606640ac8bd5068a0dd4437836106e229344088805067e08243ee81cf07120b140b3817702fe1f24221832500a6142c176822d12d2224c19b4209867e1ef40b3817f0886223447f850a83332ac441b4093906a0b140ac824b06c2204443783450d76082441b831319ae1b5424f84af092205fc4cc83370716207c124824f05121f740ea8057033231a4049424b8d761bec1988d2d0df908261b08371102235d440241598412106c35d824b09a6303c437835d1882201425d815905560edc64f441b897608240ac82ab096a0ede40882c5068a0ccc33886bb0d7a20e41a5880519720edc0ee85f90836195412d87c9067e09fc45244b5907210e634089da84970aac10481591022092c35d8c0f068a27da13eca4d0c9d092e40884bb1072092c67a8d6d010d092e408868113b60d2c402831915d21f220acc20909760b1446782ab04fa0ccc35f824b09c205641538323173a1f22125c209055609f4197823d049610760c6819500e1092e155827d11021f7410482c5065e233c41c84bb054e0e7c1918315048e26bc15487c9100a0bac09f84d7106a1a04055882d0496034c1a88aef19a626046b242ab906e0c4c2458a8684fb0824467883906b6201434683450976092e4ed8838841308241ae824b055621bc3f04209892e0c4c25d883904121a943408c2e8413057c24b84e10626340c65784bb041201c413e881110721a941db8b81166e20121dbc8310d021f745d489da862720dc35a8a9484fb26bc0ca839e841320e424b815f1a0612ec162823d066219a4351890b1386076c104800d0bfe09e40528313100a1a343714209858a08f419886b5106e19cc0af849709c2138c65781af03b607240e7800d013e02943ee8839106212ec654868113b62ea440889af073e2b54603827d09fe1f240f1820911de0864021881e8497057c16286bb04960d74155886f19a10d7637a856284971aec0e787dd035e32bc41882c50de20cc4126824b102224e4386870b106e12ac41a8be90b1d092e0af82c50d761bc4198823d00e2093412582410392076c006849714761bb465784bb076e20dc69c835d11f632421dbc6c1096a0cfc03983f910620edc6b687c91a3a284440243b790621c2421c8835083a0edc1e6897c896b12d427d45638d760b14199849702be32bc3d784bb0dde1bcc54a893510221f840ed800d014e029419f85628fc31aec1628333092e057c09386bb058a0ccc24b815f066209041fb823d00e201843f08835152a12ec49a8811013e0cfc6ba8805170219543ee8b2f0f911f8663887e08ac717fc41886bb035e073c3ee8ca90ac620144ba8be905ce366a2b1c6bb058a06a449585630cf92846255833f13ee2d545e18bb9068e22c249ac2c5135e24d4508823d112e01c43e48b9d03290aae24b86bb152a0b140af8c41100a36146b8833109be1e9c15588351aea20444d78195142136166208805092e1aec54a834506c2327e6c28810952b20dc3698c9f1529361619f8d75106a27dc5968c711af932be666809f1049177e41a89470da61b5464f85df195d324635787050b871b5464f8cae86bb1abc2e1817f0e09026e106835d106216cc04d82e70bfe17c4533c2a90c95026e41b835d1062144c10685b3103e07ac2c3868305ce17fc154864b0b9231c4571852d0906299c41c86a50c163124160866701360bf24d8c4430a190d7664887f1103e07ac46687c9101232640d7827f0bda094c67a89c3048202ac4c5898d02ce26c41cf88df08860d72466c2c50646))) (q (ReplayFast.packedGroup 6 0x158c2dcc73f160107ce350804506a20d4c1a584c10d0e034c368846108ca2bc417e865d089a112c1dd8aa30e7e078c59a87670bfe15b42ba81f30086058c4c085b9003635720f9c4c101a61a1c23283bb008a1b4417e81e30d42118432e8b350bfe15b42ba835106a62bc403487b50ec62a8c2258661069607cc0cf86ed10ce2e84203886b154d1bb62ba860f0b6e14bc37687e30b4a212a376c5a10b3a1f92350c04509821a1c35080d30da2118423282fd0cba154c59a46a1808a130434386a10dbf07ac2c385510d7e1b4633282f108c11afe35f82fc8aa31304330855108bd1afe66286de8aa3196c2a88b348d4301141a584c10d4220f42bf82f502051a863ee88110f9219a624388348cab1f043ea86550fd9195e2ba85790afe1fc433486570fcd19a62bc889f10a2205c42684870f9d195e3ec87e5122a1f8a32ac4870ff5186640887dd133e20c2304c5e90dad01165b984c10d0e217449386e91292035c06a865d0d5a1aac2ff82f908be078c13283bb0aa615b43c5857509de182439f8069105e2dec399876308060f6c4e98045000607ca304c4c10d0e249c35686e90d56217406b894905f2099432e845f0aa61e2c67245fd80fa13ba2dcc42917f22e8420183da8b1f13042b18c1c8aef1c3c0c983a08ac71304472454186960502282ca8d1a71140e2ae818089ff0a1c59c41578636184438b8157031a234c1cd44fb86360abc27d870f073513ee387815689c70c6c0ff8c5a89c3034c067872b13721e0c56b44b58e4e2c6c0d982bf144d10d60c98a76883700f46ac40ed8cf60b2407643f58aba1c521f8c3410d8e197c32d86a70d520b7429686cd0162100c6248bf0876f175c2e785d106822f0c46b8cea86f316e42db827286eb30c436b435d8d3e27d44fe8c56866b1c3c281431383ae321a135c26b04150a763878b328467075c1928009009a30d46568233053a082a180c32516ad0bfe5aa8bbd0e560a041a3838685db335c41b42e5982a320201ac28b006a0872155cadf15fa33f439542a78dba037c42242738b0a2da2127c54108121922126c18d09ae1432125c509081614320ddc69f095e122c22889f908ea039c240419789621b420acc4c111d9055e4fa81950e2d04360e7831703fe1694152822e82130de426c86fa81f30a944c140e98a3a2c0c68a85488137096c129808104e5024e1f883f50bf9023e0ac8093107203a4408810d02ae201412687c901f20aa4047809b0fba0c8466e84ab146d026e41c86a510c61b1424f84ab026204cc4c580fb103e034c21e882d08ee1412047c0e9102203e4154824d0f92024c41c8157100a1a3408682c50b9204243ee8197073e023c5f3818d00e2092c11e88491061023e074881101f20aa40498839021a055c402868d049a1f242e481090fba065c1cf81670956229c27b882d083e0ffc329808f165616a404d408f81d2204407c82a90b92042408688310b9e023a0cbc6a5037612ac0cb41098642073c44082a704b6020446f408f906203a44088157100a03e4086809310720aa434686a5058a1f7404784ab0376092c0c6839e811f03a44088157100a09343e480f9021a024c41c82a90c4e1a3435282c5032e0e7c047810902ce06340558a9b131a13dc5ff8722832f0aa41a281bb0dca05e42ff8bb4821303a440880f9055203640868093107209340ab88050d4a0b141cf808f124a05540a9867301520422047c2a9073e059c346824b032e2ffc039808f0f222b944fd827c84972f9c038823d06621af421b827d0bfe0b9c30c41bb868a0d7c46f81758dca057622185ff04f903e6086809301d2204412687c9049e0c843ee8157100a20e441a810b0b2e1a343528159058a06ec0ee8ccd0156092c2e685d502ea0b941a980f90b921f7441a85970d1a2bbc64982ab137620b417681eb05ee155c23b851102b90bb628e8b031502152440f83a516150aae2e486290c0a147458182aa85cb17242cb86a518661b9428e8b030c520aae2a48c27103d05d62ea85cd06421f742cb88390d1a1a9425280f90dca2bbc0b48b7681f31e441a98ae51aa205d401e80f90435092e2cb8863146e12b425584a502620aac1a9824a8557165c51b868d10c61a9461986e50bfe180c3ae8ac4837720d40748811049a1f240dd810c849f20d40748811049a1f2408682c5155606ee5f481ba849b0c8c590415786b6055a0ddc8310b16024c41c810d01d2204451b8863095a12ac2528131026606ec1a288810fba055c40283530216092e52c8247934a04020abc315054e0e6c0ab89ae8377024c41c8681106204342c58863146e04cc25284ab095a1a94074881113b61b943048603048e22043ee8aef174206ec09f8805135e0c546144247821a03a4408809310720d7c1ad89af100a337432b820986421f72086c0e91022024c41c82c5106e0c4c3598cd7150e060450d849112d612bc41a834511be0cdc4028073049a1a3444e832306421f243ee817902162d1454140e9812620e4162868101d220dc18986b30daa06042418a1b093e12bc41a834502fe0e2c1428a8e81d303a40498839021a20c40438d47021e06661a587dd19722012086cb2b106a0cfc104885281d3024c41c810d01d220d40cc833f186608261a6819d869e32320ccc2c5106e0c4c35988c10daa124424683370a4e19f2074c0e90302) (q (ReplayFast.packedGroup 6 0x6ea10fca6319360032028cc37012201420e3cda5107106ee13a8a64834b013461d41058b0a207a022c31f03ee071c15880e306de0c22014c0450052089c18f8221020a06ea014c31f0052235444b81a50452003406f835b0612011410f83c08453074402241a5808a0c7c0d2891b11a6088e1b28b9a805300a42d785ad106a20c402281af09c630940eccd83106d00a602282230452138c18f881f060e0c440ec802d005216c4182896501ce20e44168159032615dc08d89f5066a1bfa188c04503860032183c31f01be0d6c1844305863e237444b81108443011418f822100a627d418440bb80b223cc08c4045808a1c5c05d876c855b0ef42c282258d062c720ddc0530609011602281bb03f6225c18f82ad0232014c112830593ea0e62156c1bb03f6225c18f80e3060a234c1cc41bb863e358c116805313ea0f42083c05317f50116083831f148a011430888f30e1e0c44271831f11a60e4c07183ea808b0c4418f83ef008a0ab41ae847e808b011427183ef0792041c188831f073227d41b2836700a61394116823703ee0c1418385b102221ad4203800d014619f429b8539127611fc0dd867e880f00bc01388eb088a1034205893a808b041c1ad804487df0c7c1f782af18410fbe38e8311080e0ab46b189a903c620b427183ef0afe20d21f7c3ef1071101e083831f1489100e1f7883f14d620ea1f7c4c1020620d21f5c99112620c240f18839106e207c41a882d0d4a26145304311863e0c44150822d0eda0c0c1cc43118cde0fac112831087d7014c4fa831f07a31db41cc43c1863e0e620c5c191031601c2153c3cb054d0c3e5d881bd036a0c3a1dbc49f17d90eb60c8843f0a190d0e4a98912861f0edc1f841f38676272a0d1c1e3138d054e29281f907dd04f606489c682531b1c20283ac823f23cc51f40c781e633d4043407d8696214a022c327025100660228a07003220da022c019008a12ac41b40458d0e00642608045188620da022c04506a6130434387f106a204d439f879509e205e427780c700320d2c09e868b08be12f417a8661023e10cc1f583ff0f1628dc03e855910361f4c1918656827b1304368835106a62a8c2a8854f0aa61afa063c019018e20da094c2af0731031e3528b35008a0d4c1a886a5098212ac44a8c130f5228dc27781290b6e108442f88b081770a6c44b407d808a130434386de803301141a58345098207cc00c807d0176031c3f2813d0a061f5209ec7d90e2231b445c88c7185a259c0a98b32818f13040228345069607cc00c807d0176031c45e85031031031e2608045068a0d2c0f9801900fa19a405dc7c50f7e02ec3e8407d808a1304343807d06a60d4435080c7026a127c21785630a0901f602281f300320d2c03e81af098215d43508345027a1f741a183c103460c3c2c88a5111850f06260804506961a841a281f3003204f43ee8487106a1304022834b0d4201f41a281f3003204f43ee85750b2a162c1e081af10460a846bd43c18d4200641bb87dc86870c9c408430f9032205c496899a8347162c1bb8816827b1f143df80bb0fa2162c1bb87ce81771c44157839f02ce364427840a18142354a03ec6a1008a0d441a984c10d0e01f459a865b0cba1ab4355845f017604d40d183c10f021e446858403080e3184299813c834704d424f85910b2a342205dcaa316f60f4405d407d8d0e130402286a106a20d4c03e81a30b2a0c3c55184bd023d0c3e34384c1008a0d4c1a886a100fa068c3168ce4842b07646d141a38982183c3db873119ca1edc39887b10f061e2c2158b8c826b17f4278407d808a1a1c26086d1003207cc350835106a60d2c1f58603026a13c4277807d0e7e1e5410a84330caa164430c4135808a1a1c26086030da216ec2de86a10aea17fc1a181a30b6e0fac17e80d5068a127c69c81350b222b3a10ac87719ce0b6a09acacf0a662fc40078d8680331a84022835106a6130400c85930b2e166c09a873f00d220bc3ca87b50cba2cd430783eb086613bc09ec49f1a1104d600c859b0d0e1a84022834b0982158c03a813d166a197435686ab08c2117c17a83c1042a1e040d781350f2104f609e8018826b109c277849f026904f626080750ac61a1c02286a10aea17fc1a18215069604f403e84f1093e0c3a1a1c1e305ea2dbc2b6430f835e04d62cb85930aea2b3c09a859314ba31b440b413d8982339209ac51d0a85006634386a1008a0d441a984c10032031c2178ce4818f13046518aa3105e12f4063811f8c062e8454980bb895213ba00cc30f09821a1c0f986a10d8201141a9834b0176163c17a81e508c21194226844b00321e043d483c080331d443a58725023e006c00c81b70686339403e813481771304368835106a60d2c572873f0ece13a405d846108be035417a829315b6086c39283d3034213bc33384a916f502ee03487b50e7e1d9c3a587510e561974226844b166a06c4149811f0c1e0fac2de80bb0436058c00f801b00320f6c1a1813c817711343a8844b023e06c43a587470ee21cec4e9801305fa02ec25a845b17b60d0c02e83d5027b04f4276813489d30d4c1a8873f0ece1ccc1a58aa30d160bd414984e8861f01141a8835306960c3c39f8767159a01141a8835309821a1c18786a105ea1184232844d0dda2a8a187c4c10ac60c3a376c04506a20d4c1a589d3043a) (ReplayFast.packedGroup 6 0x258c3f84413906e0d0407a4249847a225a07ac6d1087e146428d865b0cc614440f5858711120b9c34380cf01e6092443c82db0896006c0d887250e9a2bec01d8bc10d0e21e4225874d15f6006416d81af01ae03d42098855133a2062209c8370c02104c40740f590b22074300885681af1a1c07a825f01ad0926124881085b3263c66642498da2033c094c8cd0fe103d65b3821b0c6a18e403c83ff09ce176c3bd8734819f1f2412484230da207ac2c38687196a226421f855b1112033c288851b0d7e097c36f83bf008620240d781290dd233dc07a8af3189503d612f80cf01ea307c2dc412983d6161c44c87c90d0e0924211855b196a033c21f851b11121afc12f86df077e2024021865b0da214a416c8129136a007c23144238f9218f421186d10a5207ac2c38687196a226421f855b1112196c28d82d98b0e07ac35f825f019e0b641df87810f0e1c94398803700362c4a16cc25f019e07ac2c38809025203d42dc8383131504a6021807b00fe262c1ed801b0e5e27643bf875503820b64094442383d6161c44c843f08361924067865b0a32010c64c88090506118c00f83db084618c445884a50d8918f631e86e98b0e1f240f5841b0c4e1b441068649087e0f3464c88090a2216d414181af0c82003c23146498b0e07ac20d8687196a10fc2ad88990a361afc1df80cf05061d2231ec8370da21ad431e8649128a2e3a324c6d10f92083441385b5101210fc0d7851119ee150a31ec6d103d6161c41a89450bd22d642d4843d0c9212c42578653171618f236fc7810f0e1c94398801b15351b56387808e8da30b9c41846bf99322b6c5a740f581ee03d400d8b1904be26e2359c44b16a106063888180851f144c302868d172221840c383bf0f0e1e0c3b78ac10c6618d4217828e8d531cd4023874119822722350c7030be222ba348cab7031a06544d789f507350c16182826e88e3044c238468b8d161b643458a850da91a2e2588cff1242319a33fc43d0b4629b202fc6bb0666247c09187ad0c4601c402f8bd68c5b0ef431646698b3a093e2f5824e880f101c18646678e1213545ea46578b9207742a4465583c2167c4bf41458d4a30e41a6885280fb129443186a50d020d2c6ba807d12ae1b941c48af7187205ac03d886d0b9e175c340833f028918b6341890e8ac710f42b1461d8b56231230cc5ad03a635ea2c1c5830c0a10a42178425098213145a38519153a2d2c38f460f867a15020a8c3d917b60f520a4c4c506a62c9c0a4814302a117f6159864c8b7b10f452f45bb8ca2323c045c4471a3201b4045858f9236082a137c26f134516360c9870d074115b62618c3c8ac7062c28644a7894e2c122a9c6bb12dd058635a81608aa31aec4ad446383d61a4445088990a3626e20f7c3bd18de1a3c5e580d303da07bc231454f89562daa293c05d0e7a1e4a229c37306610ece33d867308a2114c19887af001a09041d983f6880720fc4cc882082b70a841d140eb8d6a153c604871100520c6c1ad82cb0d6a25ac0ad81e31a46138c42881571b02149c0758403107103ae18d835b05961ad44b5869f01d6294c24c81268a9f2b2c15081d318ba1064165835b158e346a29fc4790d2e135423588350ce60e4a0c3c4bf16e905ce0b981870e8114ee1338b42899f098c0f844a3905a0064402442d885a18ea227c79f02f20ae4343885b0a462e1c251844f099d14e60b182fc8a6f1acc36a44a98b2e181425445338afe18143438a610cbe238417d8a910dd112a60f584a886231a1c188452589762afa274c17106a613a2291c179133110ee21d86d105f9137e5a28a98848b09142e3415f892e057c26f417d82fa05b443545058afe22ca277c17306920e2a11dc2b9138e285c0a587410e561d943928adf047513b60c388b489cf139c6704385870a0e0c0a044e9819e0524262815087570eac00e8015020112f619d899719be35141a4861c860f0c9402c8306896b1ecc08844a9820612ec17b44878c66098443540398b221a1c00c8a9d06a212fc372878d04ca18343c18cb505f20f0c15f8727189200e41eb444f9636113a23fcc490b1911ce099813101f51196195889c88bf172429f853b174a18ca22dc4bb0e59113635386a90f19006e008801b0431112e1608cb687d718d41f58632888b0a7c509420f84fe086a06bc74d0516083c3a08afb01ae0bf221fc6870b0e2282213c6e30dca0d4c26644218b362b62206c6b51aed1016387839d080a0e6a203c95d073510160c6829e860b07fc2d3830487df10141ff83da87d701fc43543d1868233b41a08bc3022a2e8c3c643c1853e0e7a19ac6bb0669022618f869d0b4207fc66c89bd18220222134c371035107a630681e905020d3413441538b4e054a1c9c7091ab505164f38ba9162e051219ac7091b350c462c184728613083c31a43078b5a08da182c31b06ca27d446989de8607148c2e34229854a30820fec1ff0d3a088422c831f135227cc33c830903fa2562110c82d01760c141a282290442220a05dc305105a1a7c073831f08f20c0c59e897903f607fc18388d900e202ec0b283c914810c1e029819102310c0e4168479060a1a7c073831f1836223c0c8830311b10c164c4882c84430884114c02910210886073831f01e608841618909010e248c41c422186761fc20ddc6bb06e20b2c1988333104a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e41df80d3179d00de0f586630ab20afc3328cb5006e084c57f86bf01a61184664814f148508662c381eb0d0e2c9410c8d89042e00dc14984e117921da2107c2ef041a03cc194820e810b20e42f680850e160aa417f80010bfe193c20f8c3e85ff167451440859072021420782ff0fe1103e4ee87ec85ff0cf43b982fe810b0bbc10680f31656077400085ff08ca07742f6870b0552193c325825b081e02142d4844688470d6c44840cd819a02b407d4413886e2fba204c23d04a500fe12f898b0202219401f886c87df02bc69f83e681370e8c04d839a832b237c0ca8b3287cf313463f844c87c717cc1fb43898442201a15ec58916d108d62c7823480f706e40da81bd0a2615e408982bd14de1c943b587b10ebe0f8c1c3838917d601ec5f043e39b3e0f4e267855687830cf430a8b2d0bc2193c22186b710de1be21c7c5ab190d0e162fa84b111ed0e0e0ee85f70a910e0640687d31082318c414437f8d62319a051c67701460f8c00643118d6a0cc217bc32111d10b9e190892e85b3172406c429d8c221a2a12bc4091219083e1b0839a836f02f44e64173845a08bc02c85b08253053c64a404183d601044db40578d3e0b343c781f706ba0d9402b8a7e823310bc31c807b09e5040e302801a81af1aac584407d9aea20d4384883900fa279a06ac70f0976135c22286e6819f1c144a38605107102461918c58807700f44728b188037006c173803b0122033c41c883106962334408401b819e000400d847901a9024604880d70fda040c06780010326024400d847900760d1408c87ff09aa356c284850d0d6e1ae420583f68233033c000801b08f21a1c21f82f70cb6228a081c091019e000400d84790e1e1c343fd84a90ffd035e04880cf0002006c23c803b06961ffc06ac4d505ed027615c8a131119024604880cf0002006c23c845901e607ac343803b068a10fc17b865b0a3612ec26a84d7036e1b8c42b833b103a064c38783c08123033c07981eb0b0e1a1c048803b0692035c2ad4091819e000400d847908b203cc0f5868705ce12a421f82f70a3613540db881d0682024430888588123189c23c8193013a2164426869709aa280c284850d16c6102c1fb85e50d6e2d746ad86f7123a09d40488aa0813b189c35a8bd9109e356c34b8b2909aa24741b4838f0dee14340428275155e095a03ac119013a046a00dc0750b0e07ac06a801b0435035603a8001019e03cc0f585870d0e03542ad81290c720f4c2738b151995035603a801b8512204406780010326006c17380750512011c13f803b068a07ac2c3839f07321844386832310b21ff41888c7508ba040a023c8411026343435a86110da5006e03a81eb0b0e1a1c2ad817301aa006c1de882c803700ec0f585870d0e22640a581290ab6033c0798001041e0a0c39f87330e621e1c109827f03260d1402383bf0036117443b8103073e0e6438683230ffd083e09486350c7217541e98431162a139a094c28b1a01035641686870b0e07ac03a855b04360a0c01d889902960a2c395827f043205cc21f865b068a0b9c00080cf01aa11740d886e302521fdc42783230b1905ce2c381eb019e03cc03a803b0d0e156c44c814b01ae10fc28d865b0002204c5bf80d508ba1b8c0b98a21043505ce51086350c722b6c2ea80791949035e1a382890c72086c03c83d3199e139a03ac83500ea035c000808f10221c2401d834b107101d603a87f081af01d43f88001106a035c067407580ea0f2c0b9883f0002033c07981eb0d0e287421f83450a3606dc19e881303261c3c44841b785720b6c43c81b70d65070621e85a90ca505ce41a843f0a2607040b98830838300040f585870d0e1c2463a843f0ab6196c22e86e3107105ce343858703d62dfc00080cf0bda207c479843d0b520f9c107865280eb01d441b40d783260c8c14e4075906a00046824069811e1fc2020c1b9003632ea01dc587111100060f585870d0e226421f855b1112052c28d80d7068e000401d80d508ba0104144828707061cfc615404195b6086c39380750e5500062c3888901ae10fc28d866303d622640a586870ab60b9c06780f300020d1c1a5814b03d6161c343806900821d1439887a10e9e1e1c07a8afb077e025c1e9887906fe086a034c687070a0e0456d82ff05ba112c3934001868e0d2c0f58001070605cc10b8adb0eae0702000c1eb00821d1403487310f421d3c3ad878701ea2bec1df800107a62c8a020c4ff00f2010407a8785077d03d669284f481af1b4421f86630b0e22240f5889902961a1c06780f301ae06bc0e581df042e108c4e2874f01ea2bec04a800c81eb052c00c8a2081af0b6407a86d1087e146c2888587111207ac44c814b0d0e156c17380cf01e620d41f7801901aa288410b8adb01ae2bfa1f7c587041a104c12f828b0e621e1c1df83cd085216d4690863281af10fc28c865b0b0e22240f5889902961a1c2ad82e7019e03cc06b80d50826097c14582130e62118c3c387ab077e10a431983ef0bb5118e2538a21030e3542209cb670c720efc21787870e72139a06bc1b7087e146428d86630b0e22240f582e7019e03cc392834101ad083e019820e85b31b4421f85110b0e22240f588990296033c31385ed084606bc209860112da150c2ae86470fda094c11f82d88847085c6c4825f0b71104e2098811019e) (q (ReplayFast.packedGroup 6 0x74c56383f519fd031e41b827f00b61f7436d837d0fe201a416281d705d6031c3138715019d031e3f881d7113a0c5c16282eb00d21ad441a89470bd224042d58609062615bc2a58d1b096600bc2a6857117122e9c44983df117d001e02d87dd106e031c0038831010e162c41a8d05030a0e2c27b834b093e201465c80dc800f20dc2fb8837018e016c3ee8007021a341441a857f06ed04363f888370db60df41fa8cd6800f20dc02d87dd1a72075424f8147000d031e02d87dd106e1b6c1be80c7021a20c408782ed07ea1fc469c81d5093e051e51287c8821f17242f4863b10690436063805b0fba20dc2948087030a0e2c27b84f50696127c37088050c7232e441a80dd8fe215742f740c7906e1ad468288350c7618e42e485ff0c0a043a003c1d7011e33fc25886cf018e147c2f18543000e325a067c1d71a6e0fcc67f405b906e1ad436d84e11816023c06e810d0bbe016c31d86390b9217fc067810f8dae33fc120830280b720dc36d84e100b620c40438c0b01ba1ad408685df021e2be40a381af03b607245df821d001a00f404a87990862145c2984147906e1b6c270805b1062021c60580dd0d6a04342ef810f058a0bac055817707162df41a78246821f0b142e9863b07fa100404f81af05d602ac0bb838b132604da086c0dd18160b1441b808f0db6138402d808710621ad41be81850e2a2d943138345069a0d3c1a58c2d06622014087810d07f2342c1fd83ff098214b441685110f4e1a7c24c410f89ee127c2f88d38821b04340d782eb0156307c56889a6821b2efc10e803d134d037660582c5106e023c36d84e10d02016c04388310d6a0a241408287106a251c2f881850dae127c27888a708d213dc39f8795020a027c54e84330a2a0374298834b07522a0a082c1af0426119206ec043131603fc04b80dc813f0fec1ff853480b7302c41b86db06fa023c02d8715013e0412063c2c5018d04161628d37018f33fc25782411a21027e047837d0db6016c38a88371a6e333420a8cfe80b720dc2f486b50c12073404782c51a0a031c006849f041a0df40bf8ccd19ea077459580ab017a028404f832b0f920dbc1b6833705de03ec3f480710472016c03981e9026e229c0a340c7841a0df40f080bf15a6009c017854b0c8e096a03ec91100b2041201fc83500d21c2441c8d05106e1a9401f85c9196500fe3f8883500d21c2441c8d05106e00fc3e480c7067e0c6403e8804807f20d43f881771a0a20dc19f80690e1220e46a3838d06962014086881f007e02ac6668b811062043c3ee410d906a341441b80690e1220e435287f1058610f41e08831010e0cfc36386c910721b0c0bb810f1a8e0e343ee834504fe16bc0e7810d147a1934419825287831a0435288350a520cfc2d4893703ba150c56186c91662069c338812507620fdc1a28d9485af1c2435d81c102122932134c709107101ee03d833d07dd01ee03d80b5176d01ee19e8bbb067a197c363893f0576300405781b9037a0b5c69f879d0906121403d8839028a10e41348ab280f70cf432f86c70b92258441a82b918021b6c384807b0d2a185c1e08b2d0c9e10dc1fb44d589aa20e2287c675137d048635d886f00e20484607425982c6085a041c6bb047e1ebc06c8259010621ba284c23f066d139e0ef854689c3138440885751072166c2c38597194e139c28487f1103e20d468288370d4a1c3c21e867f0a3a0d0428c850f0b7a142c23b8c17097620b450282dd100a199434e8ab48a3334144ff88368a13329c2cb8509106e35e441a450989ce1fc4503883889cf161c2738ca6888311042fe44e78b2e139a27fcd051051139e595883489c320e41be8c8286bb0c6c1ae44d7847a10746c644a987623522233c82d01a620120c5c0b50fe103960c5847901c9046e0c988708223237c44840f18236044423380f08227044c573425183a20942253c60f106d119643a8100807310ac01c4143822604a40a18b86889f0dfc2e140499052314c420400585720b7c0bc810100262bd40658d5714d206d456f8725000a1e7c227873501ea10bc02442a78762261a070c69b01c1097e05a8b85114a219412f8358811b02ec22c88f300b20a9c04644638e4a1aa2230c2410b8d117e2588aa8889b0df419388b90fa9112e4eb886b0c75111e387841d112111161d28aa508bd10fe1a28c32880b1c3c0cac1950809103e39887a484d32bf42be412590c61a943728439090a2bda052ca3d05961aec34c89330f5e0ccc134805f014a25c2030c2d306620ccc11e8125024201c451d8a7500c2096a091c6af02450dd62f6899a82a70a8430c40e182a6038400641238aba17c459f404b82461eb453a804b00e10d8e2fd8b0685ff1c0437d8aaf0c460dd438242bf8b9222ea149c2a5153d09863828bd882131a64084425d8e1e16f210dc6cf043316b42b786eb096629c450d420f8b562452042c31d156e225c1b18297073500ee2158421177e09742dc403794ee0b2c5a04001810a20e438580010c2e1a542a84001855220e4385837d0c4e000401d8037043100ee2ff81eb041a189c1e68043193216cc58682610b7219446478073088d00de343858700020aa441c870b0c4e083c16a85ff03d60df401b888d05fa0d140a58267073e1bf450f8167097600ea01bc1eb196a198c15f8559006e2c3410d82610dbe) (ReplayFast.packedGroup 6 0x35d43f8880506321aec1b88d310f5e275200bc03f0fba20c40038839009a1fc403487030e1220dc00388390d7612ac19f817f1a5e27dc1a28c0f023a04e409d80171786300463f8526809b001c41c81b906762ec441b81151a0a1c0c2f889a102fe33541db86d8807f20c400987c9007e15e40358835009a0c943f8830f0a0620da026c37d106a15e4003883900b601ec15285130d0601340e18229103e1aec11f82d1010220b434b806300da07d41b9861b00dd020616886bb0a261a0c2bd827303c617fc11681ad00a619ac437806f8356154a031c00710721aec0e182a50d2e018c2ff855703c608b411780530c7e01c44378d4c80c708fc003883900de014c031406f854a070c11b800900de0314047864301b101be00388390d2e0a9407286bb00c601bc38086f7068a1c0c3c4406f81e2136c0408c7104a9018e34b807109ba154a026c835054a003402681d1034a08b41148c1903c6224c105881f00da01bc13c82770af620b434b853f1a0e31c412a802700c6066c1fb80f10d6e1c0203dc2a50a260c7c110807b001a01340e8822d0452078c635881e80d720c400987c9007e016c03588050c4e001c0dd883880f71a6418f81c3059a07dc4238cf080d701ec192806a80f7016c63c806a80b7016c41a8087100a12f403d4087800e071a02dc579000e20e402d8da51009016e02d807b8fe20c94043405b80b606bc43f405b800e20e435d830f067620dc0a085f1068a018201fc0130f9220c40038839007e201402d83250fe2022404a84bd00f620d2044c0130f9220c402d83250fe2001c41c803f100a0df40448835054a1694163807b0246003460a804d03a221e411880970345022600987c91062016c19287f1000e20e401f84bd1009016e02d804d00fa001c41c803f100a02540578835011201ee003883906fa048c41b8c1502822f4c1a28adf07ce0cd202dc007107200fc402837d00b607e403d800d015e20d415285a5046e23f40d787f1024630545e940af800e20e401f8805097a02263f88087839e250203dc007107200fc40283e50fe201ec25e883480f70a942d281a480b7016c03d807d93c2003203dc007107200fc40281d1045a0a9441a83e500d712f43f8405b800e20e401f880500d6016c14a82a5106a12f409087f080d70a8c02dc22d035e073c43f87f0807f1a5418f81ff03fa33640358053043d004e4188007107200fc41b86a1106e20d4009800710721c14034833b03e6337c12f4013906e20d42c5805b0fe2004c16283450622090411c800710721abc607807b06fa01f44028cb90fba0a24575808706b2098c13382170c6a06bc2e482eb1a72346c4b48419056a096a043c14f19ce219203ec3450f5e0b140c280f3000e0df41778d970692205439880ab01421e9408080fb18ca003417882f501ea003c21489b91286226a009c05b0fe2001c2c5807b030a2a2c1c587dd050a32e45b08805015629a408080fb0e7e1cc4069885b0ef21e9407a84290c62226c1d580130a69016e4cb807d00b60a14623407d816a219202dc0070676016a03dc4ed057e253202dcb11015e0d641558bd2807f20c401f883500f61fc419f8d75100a32e459787dc807f20c403d8069000e20e46b68708800f001c02d8831010e01ec01f405b800e0cfc02d88c9007f0df400386c10db601a438c8627007d016e3e4808900b620d42ba86db09c21f7405b8541100a0c7c063834500fa09ba063c05b106a1b6c27087dd0aea02dc2a08805063e01141c3827f186a003406f807d0db902de3f88069064a075c05b8233186a19144cd40b78fe2075c1808069001a148449b86410c8a0c1a044c7c900b6001c36086db06fa0224402834b028201a401fc71b007d02263e4805b106a14a400386a50d021b1c0a285c90d92022409282cb068a0d3c255803f0ace1f74436861d00e6245a044c7c901121fc418c8cf481131f240038681070e0e3435286c9028a1b1c177805b0a52159c5e180b712a61f7457b866305761d841e9808880b7001c35286c10db60df4313871900d20cf436384a7028a201402d819d070d016e00385d50b9a1a943408289051a18ac3ee86e309960882003c837021a341441a800700b61f74340814701ba1fc406381d51972073c5b087c9100a033c1f9817710620fdc1c5858b090601fc31786310dca035c32f865b05f20bec297852d0196067c00f8c490f31037641b810d00b61f7435a837d021e20c468781d301ba33fc1518be50f460ba2087c33b05aa20dc0868d05106a001c294808702ee062c1c6807f021d051e41b810d0d6a117a086c10d010e0df436d883700b61f743e48bd903aa0fd43f8410d80b61f7441b86b50db60df407988c90fe201a438a82a51972073c5b085f1155a1b5c12d8253198e1064032823d001a01ac1bd8060818f016c0cc4007821a001c0638087106e1ad436d837d02ee051c38a85f117f9051e00380c7010e051c3f8805b0fba2d840bb80f3155a20dc65c8805015609fc0e78ac710621ad4682883508be33fc2c583f71a7217243198605135620b434d84d108a222b4602849d018222a4013847504a2157c2b2804a828f043400380c7010e20c441b86db06fa0b541fa8947051a0cec0c5810f90f602bc56f82e0821b001c0638087119201a2063c27f00b61f7441b837d018e037636d8bd91a6e))) (q (ReplayFast.packedGroup 6 0x2264798562810f19bc07640838cb20bca03ec31b0609002e168800a80e7147432a406f919a016a035c8f30759019e152846e801f12bc00740638b52069a030c5ed0c39017e18e822280b7000c408405181a610ea017cd05106900962698838802f1c1441c4015817202c44394013862a0b0c2038c22801f184429b40078a362342001c003004a023c1be800f0e26004c41b833f058a001c41c87370bda077466680830f9202f405f800c801f0df40038839004a023c3818835058a004c35d800f0006005c0ee8ccd19ea00542fb8d370106082c24f817f1332207c0178c0f043625a469d832a805f004c0038839068a21bc1c5827f05121f742d68d54804b005c001800f100a1fc40bf80250fba0cec0098c4719aa2d5443c8bd304fe0d1c60b81af005e15fc2c2883510da207c2f6866d00e601643d188bf008b224c12a402f801e201400187f106762f4c0d78879017202c466a8345188e005c0bf80250fba001c41c86bb0d06004c29487210a3607b42ab85ff005e20dc28185f71a6e20d424f82191332207a017c3450fba000c0bf800f100a004c0038839095635d453e86cd106a01fc2e484f30c3a09b2012ca1d06920d1c489400f802e004c0038839001e0dc4052400f800e20e434c801700260b2c1b8800f0f92369448b8989063e08841e588f112461e3c0f180c9001a0ab4028881e801f005c1be800f106a08340018013000e20e401288370e260cfc0348ba300cd00960e9837105961aec34c85f700c20ccc499882505fd003e1528025002616ac00388390006003c01787c9008a35b441b40458bd61c0c4f58b6c805f16ac6d2831f008a30d40064025800e20e435d80130a3e177430a8460801f004c003883906e21aec34c801707ee009401787010c360dc41658699001e017a018c7c913ba1fc2017c00710720dc416586990dde247a012c013000e20e41b886bb0d32000c37d8a4709762db441b846f083e153a001c013000e20e435d805b004a201434c8371000616ac3848a3902121bec15884d308260fda001c025100a016c00988350006003e0e982cb047e295a001c031005e20dc1be8c15002e2e8c2bf800710720094402869900b60834341801319da2f0c515878d0f221d843e68063001e000c05c800d099e0b746d2865f0cc61f2436385570a7605bc315838c80c71d6410686830a5229bc0df82dd033e068460b8559017602341f44025805e20dc02d80170026001c41c82ef00de074c2d587090bda0a9433682930532104c1da8009004a082c118405b8062004c00388390fba016c4028063002e0cfc50e8bd318ea21e41a48347012e06c41a1405b8fba001c41c801300d6016c41b406b86e21a6435d8705070a31046ad86fb0b8235ba02dc00710720dc434c801700621aec3418013067e016c41a83930e1220b451c86fb09a60fdc1fc85eb178604543dc878d06f20b5c40f405b87a200c600b8013000e20e43f880690e121c1441a8837067e33d46b0880506e20c5c052401780b6004c0038839002e00c43f8851d0d2a0b1433e859f03ba333403580a3007f12642844031807e20d400980170b3e016c28e800710721a542f6837500d624340e583b9006100fe00b8013000e20e401f806b997a288c53d83f6807f004c00b859f0a3a00fc53883b109cd00fe00388390d2a004c28e805b077200fc3ee85970512005c2cf849300d617fc31a85c9160624340e5803080d71a54532856b0e02357c402403f807e01f403583f680fb004c00b859f03a62b0a01fc013007e005a035c00710721a5400980170a3a085402d8a710cfa115403e402f8026001c1308838802f001c41c8013005e005c031c261106d005e01780071072004c02d806b106a018c3ee8ce9005e001c41c801300b601ac41a80630fba1f2400b808187a21fc203dc67d08ae0cca00bc0071072004c02d802f00d620d403187dd067e236c1a2869500f62014161801680f7004c01780071072016c035806f9aea20d2035c9e50cce0f1a031c01300c62eac41a406380c6201400983771aea20da031c013103e1474003883911ea22ac0ff88350bfe16542d0851d03a628045058641004a17245878230805f207c00388390d2a004c01787dd00c620d4214859503a628042228a0a80c7004c0178bab0fb900be40f80130a3a01ac031802f0b3a17b423e402f86fa207c035883500de1c4c14480630026147462387f107060ed40178ccc80df016c00388390d2a004c034807b0df101ae00388390bfe185c4f4883480c70fe42cd805b0026147400388390d2a01ac037806300d219a437c883500f70d146068d2680df166c009851d000e20e434a852903c634ac2b98835077610a44f489ef02a209942db87790e86184a035c01304fe0a2441a85ed0b3a095c326406380b6004c28e837d042e06bc03187130bea28642a440638bd6266a02dc007009b1aec41c403f8bf2288a00bc319195a0c2c18682010bcd005611e8452802700fc3ee8017106a32a441880130f9201341448007002a1fc40dc833b17a60e340bd816b132e0d641318bac802b001c41c86af0d820a240478843058a1c143cd880502fe13bc1c5834512520c443d78d3b047a00340388095017a029c03982eb035e25cc10b821d0d2a058c00a88e6809b0df400b8835007e1f7441880130f92001c41c883705ca) (q (ReplayFast.packedGroup 6 0x164c02d80e5010a02fc00981b9100a0ae40ad80df030220d443b8123017202c409282db112e04cc08c415b906206e402d80e50ff104fe02d87dd064e03940ad89d1031e072a00ec10d0552007208cc16b02de0e7c2ff84bb04fe26bc08c8bad027e058a0d8c04d036107863ee80291009068e50f8b3b0e81017e08e831d0242031c44b81f700be01c20b8c0df08a204e41e28474800b02d4002401f8ba235cc2c58bb312aa2ee400f877d027610940c18171090e18ea09dcd7309ee2ee409d8bb2833f051c0df820103e5049609281e0802f21844584013802e004a0cdc8310b1620d20c6c147046d038e06781fe8027004c02d823901c505060cd87f281c709bc009805b028e08dc0a38881064e01340a384d71b1a0cc40c6866f0466051c02684d719f1004e02d8147002608b402d8147002604840a489af040d004e071801300b6051c0a0812302a217fc0ea81a28283203407984bb029213544d7884101a621741a2821a80271f74071805b028e05040cf8013045b01340df401380b6051c0718141033e004c063822d083a091c0a287fa848f20c447180e2845b051c090822c833f016c0a3826f033e05442ff8247083a0e7c154880b0036068e06f81a2848f17fc08e81250036202a0cfc147029200944d7839f083a1404123880b023a09f40cf83e2848f35a40a380688437051c1cf841d009a086c66e84d70659081e026893304bd050602d814700d209dc41840e3848e016c0a3826102821f244068193018e048418e83a1135e0a5c01b805f81c6017c10382cd18f509860a387d70f7e06f60638121063a064c1304141848e016c0a087c304e620c402d814700261f0409081bd11221f420a0c05b1062048c0a08805106a0aa411a41418282051c13b87eb063a1a4213bc1b9068234d2123c05b0456091a0a0c14703260c8c0a042478fba016c418826f048d09ce0c987c8848f0bbc0a382170652064c123806884df048c02d426d82460e7c4d78149034509ae0268bae84cb034c6c580fc84c307cc4d7814901c636840df425f883a0e7a115c14702460b1410d841d088e0e7c115821c845301341144257855228b2128c14702463632123c147009a048c1cf8aed135e34a40a480df02dd06460c889b0846700940b741fb868207ea0dec3410ba2162c69a81b5037a0fc2049c09304a507ee0fd8bb1036a06f45e18c0110e6005467741fb895a187a078c4d5019e01340bb816f0bfe043407881d4835719cc0bb419d809a06aa0a2c04d028a06720fac0ed1641007607685a3003a323c0fa41c9863600a41ad823303921072077c121028e0c6c01480c7031a10740fd88dd0616143c16781bf09aa03ba11cc147063608de1508cdc846b0c742bb414187460e740a089ae84670a8418d8398845b0e7c115c149135d005e05f8017089d08a6091816e81ef00940df400f801e0dfc1b183f6807b03dc01e41098212142a113c183085613da111c0a70b710886458887301962f3a10fc5ff0036043210ec04d02a20cc40b7827501bd086e16281e8843301340a8816b019e057a01ec03d179a14e210bc39b073a0a5c20e41e9809a05140f44215886e2852109c1930e1e1432029c1470326014c0e583a1055e234c14d822b044e05240a88aaf0c46317c06c816e83eb037c0e581bb03e908060a488d283ff13540b741fd808602320fcc56902ee0f1a0fbc2b301da0e820fac10d01da05aa0f9c121028e0e82009c0c70242004a0f4c23d0661075e0048b9f04d630d2070c2a701c1072616581fb1a86315209dc3fb0ef901ae03585c9093e341451b883681130adc1ae406b9a0a01ac0eb883680d709a4035811d02ca04ec2458089091e341440881bf00d220dc0e3c805038735a43e4413b80d616fc20b83f680d7016c0b281e9091e09a424581510386072409d86d50282072c14f806b145904ee20e813b038d07a66828417096d05962f6883104d2105c0f485c50b22282408681bb02ca1f6a0f4c81f1a0a20dc13485c9093e07cc1d3806900b607a429781b518e2120c245848f037e0d0440286cb140a1a9c00a41e98b92127c0f441f38b92127c296806903d3196c1a086ca82ef135406781768357031c0d541c78e1e13f40e3841c83c3037c0b541d78b92127c46541d58fce006c40641cd84f605fc11a80530397050409d8070839316bc21e870f116d05962d280df02ee05ac27c81651a95070e13481c2838f04740a841c3818e05da0dfc0c7024205ba0ddc0dd01b20fda0d8c12302d506b61cd839f112e0ca200ec5a31a9d004600e8011011906ae078816a834f03c45c1804d01e205ea0d1c04d02dd068608584de833f178413e419d823a05aa0cdc5ff0c5a04320ccc6db0e29061636d84e482ff1b6c312417b8e0220e20bbc6f7107105be37d883882d71be441c41518dfa20e20a4c4d91071051e3868838828b0dcc41c414186d620e209dc369107104e626d8838824b188441c412386c220e2090c3671071047630d8838821f185441c410d8c2e20e2084c6f5107103c61b8883881db1c2c41c40e58e0e20e206fc6951071037635c883881b31adc41c40cf8d2e20e2063c699107102fe357883881771a340a44077857201da05bc6890b0502be346842680a31a4c02840a786a20b8a052c68506f1028e3478272812f1a3c15e408d8b2a26d202bc31b00ad) (ReplayFast.packedGroup 6 0x14a4002c0030026016c0028805002a01740ec401590861fc2002c05b002603cc01a80050d0220c400c803b00ba007c2bc8041026e1f7453586270c0a0a3c150832703c607b40c3893d02e6172c2e981af002a21da00fc0130076017441b82b9000a00d400c882d00b61a044188181106a066c01c81b9110e042c4db8abd017202c40968133003e207c23d83c500f213cc212842f047607940b1804b06a628ca03cc035000a12ec25f84c508da04ac09e4039806a016c009803b00ba20dc0c08835000a006441687dd00f2207c21488310336050c5f9803915821e0c1e183d50a5621dc5fa8bd280f3016c23d8059024a0f142d3821080bb004c01a883109560d046618bf7028100ee02d80910fe1007e099812d000a1a0401a88310b2626645fa80bb0856027a009c831006a004c02d87c9182e05e44ee8837003e201407587dd195200ea00fc03502f200145ff8af513ba1a0441882b910ee032c5a6801f026d00ee0dc80be807300d42148005003218cc02e844a803f162c42d807e802700d40028831003e016c3e487f102f20c5401c8ae115aa32e40c08905035e076c05587dd195220d40068b45012a263408c8abd17fe004a01cc7f10f92007c41b805b007204ec3ee40399062001401a84ab187e28dc5dc83ff0075007e01c86c1006a0014418805b0f9220143f88179003e20d40cd84e910b62ffc04787dd168a042c03c86030b9618cc6bf842903e5023664c8421058a041203cc8b10442079420d405d8c06023201cc83700b600d425580050d4a20c40df87c9100a1fc40bc8a3709ee173c2eb8b9d17fe00ec01c87230fba01e44e089cc807720c401a80050d02304c2c984ab037e1a940bc805d168a13dc5ff8c73015a21cc0d9803b012504c617387d6811b292401a842910620f6404683c3074e2d22095c1e5006a20c40b18727158235fa08dc35b16a5027e1118258812700d40028ce717ea12fc52d8722811f0b9c02d40858886044201ac0050d0220c402d811b0b2600d43f88cc3037220dc6828611106a023c60b818b017202c40428805141a042c099812b012614d42978ae30cb61c9c3928131013e0e9c0db863a8263198432d800510622fc458d81890912132439540938c2214f2047c831023600d43f88cc3106e016c0dc859310ee0b7c402866306b614bc51e85c919fe126a01ac00500b6023c30888370e1e2fa441a88310236164c3408a37095a12940d38ae30262064c1918037100a042c0498be30069024e002818901260d141a9839917422c3a049c0051062276c06b8449029a0bec33180928263016c0478611106e1c3c41a80050d4a20c44b08be90236164c57181a7146e1f24098813308e603240d08805062a1a7448c411b823620dc41881f703f61fc20fbc05b02af0b9c3ee411b80b61f74150861102ae01a408d8805182e21dc0d78ac70d6a170a0facaef021605a445841bf837e0012017c02f0ff906fe3528a351061041e19382a114f20d1446f8107142d06d60c98029063a1f9c3088ab6824b0a84092407f906206d40028adf0e4a21cc560860301ae2ae4319807f15c9012e002883110e61c9406b8ab905162b9201ac8310b26001408585d10d02328455e852f0f221df433180350e822b946b5804a836f0a2c2318ae502521b9a0d3c8310b260014302894f061229aa0c4c28b0859055627f8826828320d402d82a90fba001409b81410fe2369c0db800d09560b6451b4141940e001209dc1cf15c104de41a88370302016a04cc1811019024e160847e80971a3457289da803f023c388883680271df428340059062004c02d80050096024c00f8593095605e45a28155028101762c98c3f02f222542558b45131a2a6c07d8b270276175c21987970e761d4402e8099026d050616a883501da01a2093c0cf01ba04e40b7401f8126016c0258005002620c4093883506fa007a093c20901da0aa4093409380b6012c3e48da7009a048c3d78242809720c4002805b0026024c0c484ab02f2012c2c98b45173a12ec02681410ff605562e88999027505060768001037e1faa025c00500260624049805b06fa20c43ea804b003e1fea07cc121018e0a8402689190596138c4b5839902aa069c24b8cfa803f05e42558999003d012e02d80ed000a004c0c480931062012c3f78b9d09760134091816f02a2033c0a0404b80b603b41508013012605e400284ab0b5e007427b841f009a048c3d780f90ca22e741cd85f30bc2047425d831b07ee05bc105804b0f7507ce45887410e522c7a0c4c093000a27740094093812620c40098005095606243f841d183d6223417e814b144214120b5c123009a083407682a9043e06b40b5866f03d106260dc89ec808306e42c980408127001402d8013106212ac0f980930f821efc1a082a117ee20d4076812782460e6a049c0050d82016c009883103ee1f5415081f5024629e444b818903d208f453882d3065e0744049812683ef12ac1a08bf703ea20d20f9c00500b620c40f981fb0f8107ce0fd844c82b70474325413f824629e2002c005106e016c072808e824b169c6bd4119884a23e427b4041879e0102002c837002620c408c80050b261fc43e48c17037205e405fcc03149e0b7c5a28b710cc60aec5ee40058026016c05f80e510621fc43ee87c901d62014002887d106904663f88831027e)))) (q (q (ReplayFast.packedGroup 6 0x3fc059803d0036099c664406383ae128a01bc0030956201c3ef801b0bfe018c091815101da20fc31480370d89018e001810300c620fa034c837002a075c034801480c7077400180bf02820aa4031808f0062096c032806d02fe1102034c7c900062e7425d803b019e048c026822904d605ec07682748077000c1628683173a05e425586a518e6084401d820901560404402800300361b843068bcd1119015e173801480ab0c6c02e82a102a6015c0968a31001a0b3c1ae404b817e01ea01fc31d0d3e039c4f8847b00aa32145bc4039853e056c03840379ae6197c0e840358ce204aa011c14b143d00760a9805d017201e2008c09507ed000e00e80110006016a00fc7db17f220d2001c003006e016c3e4818b0046007400181810d3a1f2411b80e5053a07cc10d801f02f2120424f80fb019213c445384bb080629cc236867b0ac22aea011c01d0006079c34e81db046e0a7410d825900462cf40ff401d800600740eb805a803b016c00e80370005007602d8837000600d43f8801509c6007201ac05b04e6000c01a883706b6138c3f8881f0f9202bc3ee8c17130203241018446806b09cc001883700fa1fc40db807b015d00c605d81d3013d0056018883680171ad42fd81968007000c00a800a804301d40624015853a016a005c0350072005406f81db03ba013416289c30f3602f4006803f001500560108035000600e4115832b002900e641b805b100a000c01a80210fba1a040258835021601bc3e4859705aa01a40ee81db113a270c1c880ab00e6207c0218aef02d200e454080ad05220f5c1fd83a503ea08842528a3680e707744e1806f00e606fc06080b90d7a0282010c03503ca008402d401d80b6007405740358fe2000c01a8085106d035e0478118810b016c057870f034e20140e182a9011e064c0428652815f03843ee4035906e016c3f880350542054c0f281db100a070c19381a5027500d63f88047038d00760d3801d006902b635283ed0b9a180c06b8189015e0d4c20740938e1e095a03dc70f087a0aa40478652806b00d40ed810d04d207ec0dd403581be076c086826903f1008e24684b2803f1ad436b81db03b210440a6401183b6077c11d821b08221ddc01d400380b6024c00180ad100a004406f81db058a013409183310cfa01ec11f82410045004634382d506fa076c03487dd103e01bc0768d3d0f9220d402181fd161a007c1d28035044203f40698d7f0022068a056c09303ca008619082f7139a241416480210019024e00180e5012620da03cc079013d024e00180930fe21f7405680e187a220d201ac42900862a24586801f006902b608681a701da023c5334093900a1fc415c81130006024c0f280df03b602b440f83c704ee06842b485c9106a17fc65540ad854220b4106837d01be076c023801d0f9220d44d9846705fa078c13180f50372252c01983bb07ba17fc5e880ff025e08b40c184eb0b9221ac31b4093834220d415c80df0446172405c80eb07ee037409c8093103e165421486330bfe048c0bd40938366292c0b84003815a061400181db01260662001c0ad030a000c3f688010032204c11b828102c102b60c280ad046e08ec35a86d70da6076c0ee81df01d210443bb8201072e3272056c1850fe208dc4028019030220d425186b5040a038440f8595028608cc3ee810b0dae127c21481db15ba1cac540811507aa2fd41d280ad10ed081625187c904661f741028b71103d03860708204850b02ac01d418584e60b540ed8069030a024e0d380928507281c3f8427782a60a8413b822c8503088c102427b86821fc208cc11904ef00ac12d427392f61fc2102c69b03b606dc1e28205037d05860b08199833207ca0b0c55d02c109b60a3826c815b06bc05640e581ca07ca10bc3290246085a03fc07f106909be6b487d684cb202c6b487d083af0b0c18a8210800b075c0024261978e0012029c053000905860b0800484bf367400240e181c20012031c063000909662548004849f363c0024247871e0012107c20f0009090e209800483bf0e0c00241d383be00120a9c1d3000901f603e8004808f054c00240138026011a11dc7f5000908de2fb800483bb0774002423386ee0012116c54500090186030800484470ce400241c183820012110c6570009086e69b800484232aac002407380e60012103c3b30009080662e800483ff103400241fb849e0012037c06f000907de0098af681d303a400241f397b2001203bc01300ed079e250800483cb168400241db8a3a00120ecc90d000906fe581800483732d6c00241b78b3e0012011c023000906ce4bb8004834f167400241a1975600120cdc6010009061e65e800482e7004c6a0406780ce00120b1c66d0009053623e80048283321c002413d99b6001209dc641000904de483800482672f7c002412d986e0012010c021000904ae25c8004824b004c2ec4119945e001207bc911000903d645f800481d7179400240cb8a8e001205fc5a9000902ee1d88004817317e400240b18a860012056c5490009027e2a58004812b147c002409391160012047c5ed000901fe2d5800480f30ebc002405d8b5a0012028c14701ba03da025cb2b0009010625d805080773334002403981a6099407e80ff025a279a01ac3c315021e0c0c1879f01e9007e0f3828319c1005667a80048027) (q (ReplayFast.packedGroup 6 0x20a41de858111c2156c06480d3068a078c679880c800f000c0048017000a005401586050d4a2afc2638341174633b43c68759000e072400187c3100602d46b380a2800f000c341807703da001a015c0030c0a00143f787d50f82160406987eb0636221200bc003002a00140048835003e00c41a080170fb6279c43180a5094a12b40924017802a13ec0e34009802a1fc40048017032600ac3ef8033071100de0da87e7101a00ce0a981068057000c14e8479032600ac0da87e7101a29e41a285328057064c3ee80298006008e21f8a78802f002431387f1002a0a7400b80af0fcd005e00a829d0fe220dc60b8341009500260018015106a1c3c04782a90012064c01187df00fe054c01483270c96005c1d040238006064c41a870f1a0a1a0c23c80230fce1a9408880d50321008e014802a8013000c3f88835002a0014011882100121f7a018c003106a341400288290fce00262c280088047000c00a8835004616143ee800980060aa4047870f00fe058c03381530c96090c1d2841f08860f6c01980f704620c6c449827904160954004806480471c3c682800510521f1c3ed8341016a019c50282dd08860224401401f803a1f5200bc2470399005601880e5002e00c400f8037003e0054002804f00aa017403483d10fa5007e00b80150c4e00c402b40178062039400a8031000a0df40238063008a01bc01180030afe189c1a084ab07a231f45d18bc5139e007c56e87d70cb604a400b4023800620340ea87e70c0e008c001406f800a20a41e887da808b01140018683085215fc41b8341095631f45d18bc5139e2b7427b865b02da22c45f58b96808b0014414815305420d0425586cd024617240228a7880c7011c031801480d32dc402a402383d631d450e85990045018e00280030afe20dc1a084ab00ba277463e89cf17462f1456e89990f86196c0b68016808f000c00a8031000a0df43fe87ef0fd610a402380f300c61f545ca81eb0b3212ac27b816d0e8a287c3a7888d19920b0424a80da80c700143f78429095613dc0b3813e808f00540028046802b005401880e4802b00c400a8063005200de18e803680c720d4018801500d203b4031808f055201bc406816b0fcd01be0188341095624fc16d81af024610240d6406980d21fea031c00301da0014193807f055e018c2dd811d112d01a607687eb02d611345904063800603b4002832700fe0abc1d085bb021e073202ec82913ba1f1a02ac7e713ba1efa022c24904a500ae0018005064e20d403f82af02a6058c047822f0056011200ec005003900c600180050062207c02a8005103e09cc3e480630436127c291405980061cb4330809680ab0c740ac8cbf1059007641a82af0039013e3fe80478fde1f0401fc429187d00c61398031007e000c19380470c0a0834344800506fa207c4028585085218e410d80a7093e05f44cc40478006001441a807f0e2217c463682af0ca6102c045403184e600c401fc18100b220d2018c20d04e60174001860504e61ad4002837d0afe1fc440f880509021f242518429127a050c29986390b920d4436b849f1332060c435401d82a620d403f80d6800b00740188d83000900c600e800501ca013c0238058803b001414e800501ca00740eb8005030201a441a401d800a0394001801d0d120df401882ef105a1304027857f157e196c35586ad107a25440a5853b06aa2a4c672401d80621f2402780c30006062c0bc80fb01921a7c002821b093e00fc02a801d0235015602a87d480c707cc388883480bb083c41a4031809e1fc406180590f92007602e800515ea032411b81370436007401886770cf2097c25984910151016600187dd02062012027c8350302001201fc00302f2338c05b84f6807b01bc0014035886a0752016c0ef0636067a010c147009a048c07188410fa60724128880d02ce26aa002c837007e024401f8021005a064c53b80350c4e018c001802d032623cc02e8327000900d60018035009d008601f802d032601cc01e400580b2047c002802080e7011c53b80030c4e02bc037c7d502061faa01ec003007a013e1e58835005a23cc12e843d017e0f84109848b096d00f601688f3106a097421e870f007900fe027803f005a08aa01fc03f009d01b620e8395081100fe01f883500d70774570806980061814402801b02ad00f6126806b0079017e31387c90fe2062c1a08879015e201402bc31b01f100d6016814708ee13545af81cb024e038c06c83f7006a20d2027c02d0f921fc40c58341007e02bc025c8790392201201fc02d009500f614f81c0805b00b441b403780060484063804d04e100b601b8091005a00dc01e803f06821fcc1658a7702ce225c44a84c103d100fe00180290956279c3f880af00be03b40ce403d805a0f3401f88050006344c1be84a304f6000c0f5801b0b0e12ac49f86c9007a223417e865b0cba099c2b68559143e117409a403f8fba011c01b402d906e00dc048847b008e015c18e803f0d3e039c0c788d90cf22cf405d804f022e00b406580bf00c702bc3f8405788b20f341be87dd050609ec01ec0030d06161c25586c9127e196c402800303d6223417e85590a76052c1df83570eea1e1a01bc837000600540348d1300ae1f2403181d7000605e425584f7058a01340918333100a2e740af8037019a034c63284c30fba) (ReplayFast.packedGroup 5 0x11e40d5846a80472104682883e804320d468287e6802700540048007002600840118627015d008e001832700a608340c9814705420d041d0834503c221e405584b48043004c402800300460d1450e8020804700140a38021100a000c0f5801b0bfe054401284d50292061c0118827001620fa011c27d088610dc03881bb07ee025412240218fba007e0c9814700fe0c9c41a801f13c5004e0018147000a1fbc3f580110faa07ac00d8123009a17fc071800b0fe50046193818c8017000c2c28683077a089404182f918d60d14330845b02a10026003801500121f24009800b0472031c00280e5105200a43f3400b800600540288147000a1ff435a8d0500162a5c01680110b6a0532009c01500121f24003814701ca1ff405a8021042d0026004800700bd00260028015000e002401180c70fe2004c41387d1005302d44c5816704d9004e0638121028e004a011c005002a001c004820d028e0ca40118147032a0992011c0030fde1f043fd87eb03d6318c10f8c990fe605dc13f82150375007e1578147000a072c221824f0ca205940844009906a00540038147001204840638013828a111a004c015000e20d400487bf04de007a004c08f028e01fc033806102a6110c0e58039029205bc33880b0800f005400380090026000c0118605041a0a7401a4023805e0a7442a82a90e1e0a740c98023086a2032011c09d0005004e0048007002a004c1e88013041a10d401e401380061a942c38683000a004c1a088631786279c0118827022a07dc0b9879f188a1b8c1de814f0999008e43185c90326007600182a90e1e1a0c4488111068a110c4d68c448027000c35281930d061fec1548013004608d2009c003011e1c3c3f5889102220d7c0ae801a8013000c003820d002a0014004801d0c4e16d400180050f92161c302820d0d060f241be829d0ffa20a40ea802900261a7c05a898101920d6c10381a908ea1a8c29240298006010c30283bd172601645cc85550e3e313a00ec015000a055414e8855053a1ff43e4870f041a02d44c581670846024a004c007010200243f88015003a20d2011c08f0e1e0d141b2817513e90076154808f0e1e0d6c66e889100da0d040d78c1705c100263f88007041a0054194840504c9001e00a8009000e064c14e8017003a00dc001857f0c0a1a0c00286a500521f6c1de8a610b02156c17a87d7063a11c200ec0030faa008c3fe4017803a1f72003c003000a0024341801506fa0a7400b86050afe001c3f387db0f7e31141de895f0b02028c2aa855b01a6034428d826303e20fac3af85d50f21001e00180050012005c3418015053a15fc30280070f92))) (q (q (ReplayFast.packedGroup 4 0x1a004c013001a0024002801910061f0c40686b5046e1b5c369849f0a46184200cc00d0012006414e80030206005600a80068033000c0068103003200a4013821b093e148c3e440278006001c0068009000a0f243f38027009100a60018007000a0f243ed8821004f0bdc00ec481010d00360098009001a0264405400d8012007414e88550e1e003200ec01d0006001c0f581dd004200940cd8834804b000c3e981790119008600288290302209a00ec007106a060400ac2e70fcd0026004806b000d00360018007011e07741548253013601b411e8241022205fc6be4009906a0024006808f000e0774036801c8013004c0048007002200543e1801f850a263200ac0030d121a942558c7300361f24001860b0c1a12ac0bc82271a2e2ffc45840138122001a008c157000d003600381dd011e0aa44828211193a096c1648027001900260038091000a1f1c01d8007802a001c0048011028e06f2008c003002a00240c98007028e00141e48013003e189c00885b5004a008426a80cf08f211ac12586770ce611441fb814d0b7e05da012c007002603944064021828e00140728003105207543f388410bfe07ac0054011802a001c0088008803f000c0a380050792055400f8021004a2034682880a804b000c0f5801b0bfe002c01184d5019e) (ReplayFast.packedGroup 3 0x21040018007000a0f2400e82108017000c0008009000e001441a818101da1f9c10481cf00fe04cc15785bb023a098410580b1019607142f98776800300043e1800b002200240064011800e001400f88028017000409880068003000c00480010c4e004400d81eb0bfe00a40a380170016006200bc147000e00143e382c50246013410e8177002d00a60008027007e1f22013c005103d00060048001001900660138003028e07ac4048c9904fe001c1628123141e041200bc041104100060018017003617fc0f58009003220d4076800b0002009e3e580cf036100660038005104e03b41628123009a0864199400d8456)) (q (ReplayFast.packedGroup 2 0x2c0a3868b00060014006820d0012000400587c9001e189c2da801b0bfe051c003838102ee19c406e81dd0279003e001820d028e008441a8c63030203c4011400d8012002c0a3800f00020052005c0030002002400581eb01ca001400380251051002e3e4800901ca000c005857f0002009c0f780070412) (ReplayFast.packedGroup 0 0x5b000e075c00988050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449577 : (runProg 6 (evenMask 217) (s2449577,get4 s2449577 0) p2449577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h42 h44 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u37 Z1909 37),Z2807⟩,⟨(R u71 Z362 71),Z1187,(R (R Z2275 u106 106) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1374,Z2470,Z3263⟩,⟨Z775,Z1609,Z2653,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,Z2022,Z2850⟩,⟨(R u65 Z421 65),(R u86 Z1219 86),Z2332,(R Z3050 u124 124)⟩,⟨(R u93 Z637 93),Z1431,(R u121 Z2523 121),Z3317⟩,⟨(R u1 Z821 1),Z1657,Z2677,Z3754⟩⟩,⟨⟨⟨Z160,Z4145,Z160,Z160⟩,(R u93 (R u86 Z1058 86) 93),Z2056,Z2892⟩,⟨(R (R Z488 u78 78) u106 106),(R u57 Z1251 57),Z2388,Z3158⟩,⟨(R u7 Z710 7),(R u14 Z1519 14),(R Z2588 u122 122),Z3384⟩,⟨(R Z889 u22 22),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2738 101),Z3942⟩⟩,⟨⟨(R u86 Z289 86),(R u7 Z1139 7),(R (R Z2193 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨Z523,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2432 u103 103),Z3231⟩,⟨(R u71 Z748 71),(R u93 Z1583 93),Z2630,Z3501⟩,⟨Z910,Z1865,(R u86 Z2783 86),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z967 u67 67),(R u101 Z1932 101),Z2815⟩,⟨(R u71 Z366 71),Z1200,(R Z2299 u173 173),(R u57 Z3010 57)⟩,⟨Z581,Z1388,Z2484,Z3298⟩,⟨Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2657,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1009,Z2028,Z2862⟩,⟨Z436,(R u86 Z1223 86),(R u14 Z2344 14),(R u57 Z3111 57)⟩,⟨(R u14 Z655 14),(R Z1444 u124 124),Z2541,Z3322⟩,⟨(R u65 Z849 65),Z1728,Z2685,Z3816⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4153,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u86 Z1106 86),Z2064,Z2906⟩,⟨Z493,(R u121 Z1271 121),Z2398,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1559,(R Z2592 u122 122),Z3390⟩,⟨(R u86 Z895 86),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2753,(R (R Z3951 u42 42) u106 106)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1151 u151 151),Z2214,(R u121 Z2935 121)⟩,⟨Z535,(R Z1338 u122 122),Z2439,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z759 14),Z1588,Z2641,Z3546⟩,⟨Z924,Z1870,Z2790,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4070 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,Z976,(R u101 Z1936 101),(R Z2830 u39 39)⟩,⟨(R u71 Z370 71),(R Z1205 u22 22),(R u101 Z2311 101),(R u57 Z3014 57)⟩,⟨Z593,Z1392,Z2488,Z3305⟩,⟨Z802,Z1639,(R u60 Z2661 60),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4134 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R Z2033 u39 39),Z2875⟩,⟨(R u14 Z446 14),Z1227,Z2369,(R u121 Z3136 121)⟩,⟨(R u14 Z668 14),(R (R u93 Z1495 93) u94 94),(R (R Z2565 u58 58) u178 178),Z3328⟩,⟨Z866,Z1754,(R Z2694 u124 124),Z3821⟩⟩,⟨⟨⟨Z183,Z4158,Z183,Z183⟩,(R (R u86 Z1123 86) u94 94),(R u121 Z2102 121),Z2910⟩,⟨Z500,(R u121 (R u93 Z1279 93) 121),Z2409,(R Z3205 u122 122)⟩,⟨(R Z728 u143 143),Z1571,Z2606,Z3443⟩,⟨(R u86 Z902 86),Z1824,Z2764,Z3956⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1167 71),Z2220,(R u121 Z2939 121)⟩,⟨(R Z545 u67 67),Z1353,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3247⟩,⟨Z765,(R u93 Z1592 93),Z2645,Z3599⟩,⟨(R Z938 u3 3),(R u101 Z1891 101),(R u86 Z2794 86),(R (R Z4025 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4075,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1940 101),Z2839⟩,⟨(R u1 Z398 1),(R u86 Z1212 86),(R u101 Z2320 101),(R u121 Z3038 121)⟩,⟨Z597,Z1423,(R u57 Z2499 57),(R Z3312 u124 124)⟩,⟨(R Z807 u78 78),(R Z1653 u94 94),Z2666,Z3691⟩⟩,⟨⟨⟨Z156,(R (R Z4139 u42 42) u106 106),Z156,Z156⟩,Z1023,Z2052,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u14 Z457 14),(R u57 Z1239 57),(R (R Z2381 u78 78) u106 106),(R u121 Z3143 121)⟩,⟨(R (R u14 Z675 14) u142 142),(R u93 Z1499 93),Z2570,Z3359⟩,⟨Z879,(R (R Z1763 u97 97) u106 106),(R u37 Z2706 37),Z3854⟩⟩,⟨⟨⟨Z187,Z4167,Z187,Z187⟩,(R (R u86 Z1127 86) u94 94),Z2170,(R u57 Z2922 57)⟩,⟨(R Z514 u3 3),Z1305,Z2418,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z740 71),(R Z1579 u29 29),(R Z2618 u179 179),Z3491⟩,⟨Z906,(R (R Z1843 u44 44) u164 164),(R Z2776 u22 22),Z3984⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1174 71),Z2256,(R u121 Z2943 121)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1363 u28 28) u155 155),Z2463,Z3259⟩,⟨(R u14 Z771 14),Z1598,(R u60 Z2649 60),Z3632⟩,⟨Z947,Z1905,(R u86 Z2798 86),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,Z961,(R u37 Z1910 37),Z2808⟩,⟨(R u71 Z363 71),Z1189,Z2276,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z576,Z1378,Z2479,Z3292⟩,⟨Z776,Z1614,Z2654,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,Z2023,(R Z2855 u103 103)⟩,⟨(R u65 Z422 65),(R u86 Z1220 86),(R u14 Z2333 14),Z3105⟩,⟨(R u93 Z641 93),Z1432,(R u121 Z2525 121),Z3318⟩,⟨(R Z833 u145 145),(R Z1658 u94 94),Z2679,Z3756⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,(R u93 Z1060 93),Z2057,Z2896⟩,⟨(R (R Z489 u78 78) u106 106),(R u121 Z1265 121),Z2389,Z3178⟩,⟨(R u7 Z713 7),(R (R Z1522 u22 22) u29 29),(R Z2589 u122 122),Z3385⟩,⟨(R u86 Z891 86),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2742 101),Z3943⟩⟩,⟨⟨(R u86 Z292 86),(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨Z525,Z1328,(R Z2434 u103 103),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1584,Z2633,Z3505⟩,⟨Z917,Z1867,Z2784,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u67 67),(R u101 Z1933 101),Z2817⟩,⟨(R u71 Z367 71),Z1201,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨Z582,Z1389,Z2485,Z3299⟩,⟨Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1015,Z2029,Z2863⟩,⟨Z440,(R u86 Z1224 86),(R u14 Z2345 14),(R u57 Z3116 57)⟩,⟨(R u14 Z658 14),(R Z1445 u124 124),Z2560,Z3323⟩,⟨(R u65 Z856 65),(R (R Z1734 u33 33) u42 42),Z2686,Z3817⟩⟩,⟨⟨⟨Z179,Z4154,Z179,Z179⟩,(R u86 Z1108 86),(R u57 Z2076 57),Z2907⟩,⟨Z496,(R u121 (R u93 Z1274 93) 121),Z2401,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u7 Z722 7),Z1560,(R Z2593 u122 122),Z3413⟩,⟨(R u86 Z897 86),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2754,Z3952⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1161 71),Z2217,(R u121 Z2936 121)⟩,⟨Z538,(R (R Z1339 u94 94) u122 122),Z2444,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z761 14),Z1589,Z2642,Z3547⟩,⟨Z926,(R u37 Z1876 37),Z2791,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u101 Z1937 101),(R Z2832 u39 39)⟩,⟨Z386,(R Z1206 u22 22),(R u101 Z2313 101),(R u57 Z3015 57)⟩,⟨Z594,Z1393,(R u57 Z2490 57),Z3306⟩,⟨Z803,Z1641,(R u60 Z2662 60),Z3670⟩⟩,⟨⟨⟨Z141,(R (R Z4135 u42 42) u106 106),Z141,Z141⟩,Z1020,(R Z2034 u39 39),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u14 Z451 14),Z1228,(R (R Z2377 u78 78) u106 106),(R u121 Z3137 121)⟩,⟨(R u14 Z671 14),(R (R u93 Z1496 93) u94 94),(R (R Z2566 u58 58) u178 178),Z3351⟩,⟨Z868,Z1757,(R Z2697 u124 124),Z3823⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R (R u86 Z1124 86) u94 94),(R u121 Z2106 121),Z2911⟩,⟨Z503,(R u121 (R u93 Z1280 93) 121),Z2411,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z733 71),Z1572,Z2613,Z3446⟩,⟨(R u86 Z903 86),Z1825,Z2765,Z3958⟩⟩,⟨⟨Z334,(R u71 Z1169 71),Z2221,(R u121 Z2940 121)⟩,⟨Z546,Z1355,(R (R Z2459 u64 64) u176 176),Z3254⟩,⟨Z768,(R u93 Z1594 93),Z2646,Z3610⟩,⟨(R Z940 u3 3),(R u101 Z1892 101),(R u86 Z2795 86),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4077,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),Z2841⟩,⟨(R u1 Z402 1),Z1213,(R u101 Z2322 101),(R u121 Z3039 121)⟩,⟨Z598,Z1425,(R u57 Z2503 57),(R Z3313 u124 124)⟩,⟨(R Z808 u78 78),(R Z1654 u94 94),(R u60 Z2667 60),Z3696⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2053,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z464 u42 42),(R u57 Z1244 57),Z2382,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R (R u14 Z676 14) u142 142),(R u14 Z1512 14),Z2573,Z3373⟩,⟨Z880,Z1765,(R u37 Z2712 37),Z3866⟩⟩,⟨⟨Z247,(R (R u86 Z1128 86) u94 94),Z2185,(R u57 Z2923 57)⟩,⟨(R Z515 u3 3),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2420,Z3211⟩,⟨(R u71 Z742 71),(R u93 Z1580 93),(R Z2619 u179 179),Z3495⟩,⟨(R u86 Z907 86),(R (R Z1844 u44 44) u164 164),(R Z2778 u22 22),Z3987⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1175 71),Z2258,(R u121 Z2944 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1364 u28 28) u155 155),Z2464,Z3260⟩,⟨(R u14 Z772 14),Z1604,Z2650,Z3633⟩,⟨Z948,(R u37 Z1906 37),(R u86 Z2799 86),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4041 u42 42) u106 106),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z964 u67 67),(R u37 Z1911 37),Z2811⟩,⟨(R u71 Z364 71),Z1191,(R u37 Z2278 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z577,Z1384,Z2482,Z3293⟩,⟨Z777,Z1620,(R u60 Z2655 60),Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4109,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1002,Z2025,(R Z2858 u103 103)⟩,⟨(R u65 Z424 65),(R u86 Z1221 86),(R u14 Z2339 14),(R u57 Z3106 57)⟩,⟨(R u93 Z644 93),Z1434,(R u121 Z2529 121),Z3319⟩,⟨(R u65 Z840 65),Z1712,Z2680,Z3757⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4151,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u93 Z1064 93),(R Z2058 u103 103),Z2900⟩,⟨(R (R Z491 u78 78) u106 106),(R u121 (R u93 Z1268 93) 121),Z2392,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),Z1553,Z2590,Z3386⟩,⟨Z892,Z1799,(R u101 Z2745 101),Z3945⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨Z526,(R (R Z1336 u94 94) u122 122),Z2435,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1585,Z2636,Z3519⟩,⟨Z919,Z1868,(R u86 Z2786 86),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4048,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z970,(R u101 Z1934 101),Z2824⟩,⟨(R u71 Z368 71),Z1202,(R u101 Z2307 101),(R u57 Z3012 57)⟩,⟨Z584,Z1390,Z2486,Z3300⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2659,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4132 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,Z2030,Z2865⟩,⟨(R u14 Z441 14),Z1225,(R u14 Z2349 14),(R u57 Z3117 57)⟩,⟨(R u14 Z664 14),(R Z1446 u124 124),(R (R Z2562 u58 58) u178 178),Z3324⟩,⟨Z859,(R (R Z1737 u33 33) u42 42),Z2689,Z3818⟩⟩,⟨⟨⟨Z181,Z4156,Z181,Z181⟩,(R u86 Z1109 86),(R u57 Z2080 57),Z2908⟩,⟨Z497,(R u121 Z1276 121),(R Z2404 u39 39),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1562,Z2594,Z3424⟩,⟨Z899,Z1818,Z2755,Z3953⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1163 71),Z2218,(R u121 Z2937 121)⟩,⟨(R Z540 u67 67),(R (R Z1340 u94 94) u122 122),Z2450,Z3243⟩,⟨(R u14 Z762 14),(R u93 Z1590 93),Z2643,Z3550⟩,⟨Z932,(R u37 Z1885 37),(R u86 Z2792 86),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1938 101),Z2834⟩,⟨Z387,(R u86 Z1209 86),(R u101 Z2316 101),(R u121 Z3036 121)⟩,⟨Z595,Z1421,(R u57 Z2493 57),Z3310⟩,⟨Z804,Z1649,(R u60 Z2664 60),Z3689⟩⟩,⟨⟨⟨Z153,(R (R Z4136 u42 42) u106 106),Z153,Z153⟩,Z1021,Z2049,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u14 Z452 14),Z1233,(R (R Z2378 u78 78) u106 106),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R (R u14 Z673 14) u142 142),(R (R u93 Z1497 93) u94 94),(R (R Z2567 u58 58) u178 178),Z3352⟩,⟨Z873,(R (R Z1760 u97 97) u106 106),(R Z2698 u124 124),Z3824⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,(R u86 Z1125 86),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨Z509,Z1288,Z2414,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u71 Z736 71),(R Z1574 u29 29),(R Z2615 u179 179),Z3488⟩,⟨Z904,(R (R Z1839 u44 44) u164 164),Z2767,Z3981⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1171 71),Z2222,(R u121 Z2941 121)⟩,⟨Z547,Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3257⟩,⟨(R u14 Z769 14),(R u93 Z1595 93),Z2647,Z3612⟩,⟨Z944,(R u101 Z1901 101),Z2796,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z996 u28 28) u148 148),Z1957,Z2843⟩,⟨(R u65 Z415 65),Z1215,Z2325,(R u121 Z3040 121)⟩,⟨Z599,Z1426,(R u121 Z2516 121),(R Z3315 u124 124)⟩,⟨(R Z810 u78 78),(R Z1655 u94 94),Z2674,Z3703⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,(R u93 (R u86 Z1051 86) 93),Z2054,Z2889⟩,⟨Z469,(R u57 Z1245 57),Z2383,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R u14 Z677 14) u142 142),Z1513,Z2577,Z3380⟩,⟨Z884,Z1773,(R u37 Z2716 37),Z3868⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u7 Z1135 7),Z2188,(R u57 Z2924 57)⟩,⟨(R Z519 u3 3),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2427,Z3225⟩,⟨(R u71 Z745 71),(R u93 Z1581 93),(R Z2620 u179 179),Z3496⟩,⟨(R u86 Z908 86),Z1848,Z2780,(R (R Z3990 u42 42) u106 106)⟩⟩,⟨⟨(R u7 Z343 7),Z1177,Z2267,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),Z2465,Z3261⟩,⟨(R u14 Z773 14),Z1606,Z2651,Z3635⟩,⟨Z950,(R u37 Z1907 37),Z2800,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z966 u67 67),(R u37 Z1913 37),Z2813⟩,⟨(R u71 Z365 71),Z1199,(R u37 Z2291 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z579,Z1385,Z2483,Z3294⟩,⟨Z778,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2656 60),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4110,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1008,Z2026,Z2859⟩,⟨(R u65 Z431 65),(R u86 Z1222 86),Z2343,(R u57 Z3110 57)⟩,⟨(R (R Z647 u69 69) u78 78),Z1437,(R Z2537 u97 97),Z3321⟩,⟨(R u65 Z843 65),Z1724,Z2683,Z3811⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4152,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u86 Z1103 86),(R Z2059 u103 103),Z2903⟩,⟨(R (R Z492 u78 78) u106 106),(R u121 Z1270 121),Z2394,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1558,(R Z2591 u122 122),Z3388⟩,⟨Z894,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2748,Z3948⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1149 7),Z2203,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z529,(R (R Z1337 u94 94) u122 122),Z2437,(R (R Z3234 u64 64) u191 191)⟩,⟨Z758,Z1586,Z2639,Z3545⟩,⟨Z922,Z1869,(R u86 Z2788 86),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z971,(R u101 Z1935 101),(R Z2829 u39 39)⟩,⟨(R u71 Z369 71),(R Z1203 u22 22),(R u101 Z2310 101),(R u57 Z3013 57)⟩,⟨Z588,Z1391,Z2487,Z3304⟩,⟨Z801,Z1637,Z2660,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4133 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,Z2031,Z2869⟩,⟨Z443,Z1226,Z2358,(R u121 Z3132 121)⟩,⟨(R u14 Z665 14),(R (R u93 Z1494 93) u94 94),(R (R Z2563 u58 58) u178 178),Z3327⟩,⟨Z864,Z1750,Z2692,Z3820⟩⟩,⟨⟨⟨Z182,Z4157,Z182,Z182⟩,(R u86 Z1112 86),(R (R Z2086 u33 33) u42 42),Z2909⟩,⟨Z499,(R u121 Z1277 121),(R Z2408 u39 39),Z3198⟩,⟨(R u7 Z725 7),Z1563,Z2600,Z3427⟩,⟨(R u86 Z901 86),Z1822,Z2758,Z3954⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1165 71),Z2219,(R u121 Z2938 121)⟩,⟨(R Z541 u67 67),Z1341,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3245⟩,⟨Z764,(R u93 Z1591 93),Z2644,Z3551⟩,⟨Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2793,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4073,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1939 101),Z2837⟩,⟨(R u1 Z389 1),(R u86 Z1210 86),(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨Z596,Z1422,(R u57 Z2497 57),(R Z3311 u124 124)⟩,⟨(R Z806 u78 78),Z1650,(R u60 Z2665 60),Z3690⟩⟩,⟨⟨⟨Z155,(R (R Z4138 u42 42) u106 106),Z155,Z155⟩,Z1022,Z2051,(R (R Z2883 u64 64) u184 184)⟩,⟨Z454,Z1235,(R (R Z2380 u78 78) u106 106),(R u121 Z3142 121)⟩,⟨(R (R u14 Z674 14) u142 142),(R (R u93 Z1498 93) u94 94),Z2568,Z3353⟩,⟨Z878,(R (R Z1762 u97 97) u106 106),(R u37 Z2703 37),Z3825⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,(R (R u86 Z1126 86) u94 94),(R (R Z2112 u97 97) u106 106),(R u57 Z2920 57)⟩,⟨Z512,Z1296,Z2415,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z739 71),(R Z1577 u29 29),(R Z2616 u179 179),Z3489⟩,⟨Z905,(R (R Z1842 u44 44) u164 164),Z2770,Z3982⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1172 71),Z2254,(R u121 Z2942 121)⟩,⟨Z548,(R (R Z1362 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3258⟩,⟨(R u14 Z770 14),Z1597,Z2648,Z3613⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u86 Z2797 86),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4105 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z997,Z2011,Z2845⟩,⟨(R u65 Z418 65),Z1217,Z2329,(R u121 Z3041 121)⟩,⟨(R (R Z625 u5 5) u29 29),Z1428,(R u121 Z2519 121),(R Z3316 u124 124)⟩,⟨(R u1 Z814 1),(R Z1656 u94 94),Z2676,Z3753⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,(R u93 (R u86 Z1054 86) 93),Z2055,Z2890⟩,⟨Z480,(R u57 Z1250 57),Z2385,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z705,(R u14 Z1516 14),Z2579,Z3382⟩,⟨(R Z887 u22 22),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2729 101),Z3940⟩⟩,⟨⟨(R u86 Z285 86),(R u7 Z1137 7),(R (R Z2191 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨Z522,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2430 u103 103),Z3226⟩,⟨(R u71 Z746 71),(R u93 Z1582 93),Z2623,Z3500⟩,⟨(R u86 Z909 86),Z1857,Z2781,Z3991⟩⟩,⟨⟨(R u7 Z344 7),Z1182,(R (R Z2270 u106 106) u124 124),Z2999⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1366 u28 28) u155 155),Z2468,Z3262⟩,⟨(R u14 Z774 14),Z1608,(R u60 Z2652 60),Z3641⟩,⟨Z952,(R u37 Z1908 37),Z2806,Z4033⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449577 ok2449577)
