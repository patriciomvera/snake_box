import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956087) (lf 121510330736797)) (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (lf 127005338443943) (lf 954875284611965060) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 130304007577765) (lf 53331750363153) (lf 130307900350637)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 20669825044) (lf 53332287332425) (lf 16980599019))) (node (node (node (lf 4630814725) (lf 3473689) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 123710025195735)) (node (node (lf 9731940489) (lf 3342663) (lf 9731940489) (lf 9731940489)) (lf 10920688686960707141640) (lf 44535120453641) (lf 127008828350631)) (node (node (lf 118209782145171) (lf 3342703) (lf 118209782145171) (lf 118209782145171)) (lf 7449468967) (lf 14698602707) (lf 1648386740300103726)) (node (node (lf 8117414157133615939732) (lf 100067101294636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855785096552530086) (lf 14564368537) (lf 16980484317))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 40133852274697) (lf 40133852274697)) (lf 2751766533) (lf 1441187619047604256) (lf 12986944727638820388896)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 84122774184073) (lf 3473789) (lf 84122774184073) (lf 84122774184073)) (lf 35737416605713) (lf 119311307530389) (lf 811059)) (node (node (lf 10805829787) (lf 1490998) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 14832853147) (lf 17114718399))) (node (node (node (lf 900803498022609028) (lf 3309873) (lf 900803498022609028) (lf 900803498022609028)) (lf 1026915284114751620) (lf 55530236715013) (lf 15504007331)) (node (node (lf 1946329093) (lf 3359067) (lf 1946329093) (lf 1946329093)) (lf 1053937981860438178) (lf 5167947789) (lf 16846266603)) (node (node (lf 17044376608787) (lf 117657945423896) (lf 17044376608787) (lf 17044376608787)) (lf 450611) (lf 103367511432038939215052822) (lf 13798732086115580952630)) (node (node (lf 53328528777241) (lf 139650862661696) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 53332555702301) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 9298167940976811278492)) (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 1630279) (lf 1892455)) (node (node (lf 47832446984211) (lf 3408231) (lf 47832446984211) (lf 47832446984211)) (lf 8707655931444491223180) (lf 123159329734856) (lf 130307497500845)) (node (node (lf 10477894764999764770828) (lf 94569274638376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11437512784544503578662) (lf 123709622509781) (lf 17114816699))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 1008928926708973726)) (node (node (lf 11879456905) (lf 3457353) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331913224) (lf 99135164195684672269221896) (lf 1071984270166769830)) (node (node (lf 963870386419851410) (lf 3506547) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040468655) (lf 1744981) (lf 139654017663206)) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (lf 855784546461073558) (lf 14564270233) (lf 2089087))) (node (node (node (lf 9740205152083120300036) (lf 3309863) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6778363941) (lf 12953575609) (lf 15101206689)) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (lf 58827831861283) (lf 181426532859980) (lf 128108474212521)) (node (node (lf 101715631349911) (lf 3383707) (lf 101715631349911) (lf 101715631349911)) (lf 106114751783085) (lf 119311307415701) (lf 2056403)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 14698569883) (lf 2089185))) (node (node (node (lf 24740957888517) (lf 3473717) (lf 24740957888517) (lf 24740957888517)) (lf 56628003282983) (lf 11953940561512800755716) (lf 59930162520133)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 59926672416805) (lf 14832771277) (lf 16040943787)) (node (node (lf 10404368998033204142098) (lf 1245208) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959873587) (lf 999917878962176198) (lf 15638143161)) (node (node (lf 35736342700049) (lf 125357748158536) (lf 35736342700049) (lf 35736342700049)) (lf 106115557073053) (lf 68725718491165) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 1835104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 53332690034719)) (node (node (lf 3288473613) (lf 3506497) (lf 3288473613) (lf 3288473613)) (lf 1035927981531652258) (lf 179227241136199) (lf 108203214782563847118798918)) (node (node (lf 10256777044239291965458) (lf 3539303) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1433647) (lf 6107603027) (lf 1067481769849749676)) (node (node (lf 88521223397525) (lf 116559507521576) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730988573316399126) (lf 15101272279) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (lf 8338730055520019054755) (lf 9371810785588751548590) (lf 1843297)) (node (node (lf 14027202705) (lf 3195211) (lf 14027202705) (lf 14027202705)) (lf 101716705222823) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 48929945346069) (lf 3309943) (lf 48929945346069) (lf 48929945346069)) (lf 12819226791) (lf 51132995510293) (lf 1007735)) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 6241869907) (lf 14093884496544902529118))) (node (node (node (lf 92919001325701) (lf 3457321) (lf 92919001325701) (lf 92919001325701)) (lf 125905424130211) (lf 12953559201) (lf 6778806307)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (lf 96218878664867) (lf 15705260236) (lf 7449976939)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 106114751766673) (lf 972894631594852500) (lf 1728691)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 138001260044443) (lf 68725987057755) (lf 1843393))) (node (node (node (lf 86321394720901) (lf 3408183) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 125908377215173) (lf 13134568224772871192612)) (node (node (lf 117108525703317) (lf 3440993) (lf 117108525703317) (lf 117108525703317)) (lf 97318390292645) (lf 13758931085) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (lf 12282388643) (lf 999917328870719638) (lf 8389615723)) (node (node (lf 87045020344130017658339344) (lf 139651399532616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1135012671898730652) (lf 139103053766869) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3326231) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 1867876) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 69825364451415)) (node (node (lf 3288604689) (lf 3195205) (lf 3288604689) (lf 3288604689)) (lf 57727112241189) (lf 15436792007) (lf 128108608643239)) (node (node (lf 100615985504407) (lf 3211631) (lf 100615985504407) (lf 100615985504407)) (lf 7449485359) (lf 12470404365078758055954) (lf 69826438324327)) (node (node (lf 121508719763613) (lf 126455112319016) (lf 121508719763613) (lf 121508719763613)) (lf 105015642841255) (lf 14564384921) (lf 1711436586065690716))) (node (node (node (lf 22541666164741) (lf 3178785) (lf 22541666164741) (lf 22541666164741)) (lf 3020202019) (lf 1581121) (lf 12986944728738600517712)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (lf 128104447385737) (lf 128106595147913) (lf 15638257893)) (node (node (lf 10330573011789929414664) (lf 3375485) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1450033) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 12953526441) (lf 104576584825608357357961242) (lf 14093884494345342271550))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130181) (lf 46734412161093) (lf 15504023779)) (node (node (lf 1946361877) (lf 3424599) (lf 1946361877) (lf 1946361877)) (lf 129205167038635) (lf 7315529805) (lf 7449960491)) (node (node (lf 7969822190145161576596) (lf 100065759117336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864788446912544912) (lf 52232641470487) (lf 8523800631)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150619963546) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 112710479093893) (lf 3522871) (lf 112710479093893) (lf 112710479093893)) (lf 96218610196643) (lf 117111747289221) (lf 130307766132933)) (node (node (lf 954846693886673028) (lf 3228003) (lf 954846693886673028) (lf 954846693886673028)) (lf 103915460059301) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 116558702215196) (lf 120409073901723) (lf 120409073901723)) (lf 20669939748) (lf 48934106603545) (lf 8523833435)) (node (node (lf 123705863954589) (lf 126458065109076) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244511) (lf 139103322218709) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956079) (lf 139103053717661)) (node (node (lf 148437157003280) (lf 3211583) (lf 148437157003280) (lf 148437157003280)) (lf 127005875314855) (lf 1026932878649892996) (lf 1044961022799544484)) (node (node (lf 30238650343447) (lf 3506533) (lf 30238650343447) (lf 30238650343447)) (lf 130303739076749) (lf 1513254010118275088) (lf 139104127639725)) (node (node (lf 18143888236565) (lf 1277980) (lf 18143888236565) (lf 18143888236565)) (lf 1499191) (lf 53332287332377) (lf 16980598971))) (node (node (node (lf 9463472261) (lf 3490073) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 123710025162911)) (node (node (lf 10805715085) (lf 3375433) (lf 10805715085) (lf 10805715085)) (lf 10920940892388331929636) (lf 44535120437257) (lf 1071984270166999238)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (lf 7449600047) (lf 14430134419) (lf 140203773485287)) (node (node (lf 8117414157133615939724) (lf 116559775957036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 855785096552530070) (lf 15101272265) (lf 16980484285))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 40134926016521) (lf 40134926016521)) (lf 6778331173) (lf 1441187619047604256) (lf 15101321437)) (node (node (lf 10134659219) (lf 3195219) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 35737416572945) (lf 121510330785989) (lf 679987)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 11585104751532957909034) (lf 14967070931) (lf 17114587327))) (node (node (node (lf 900812294115631236) (lf 3375413) (lf 900812294115631236) (lf 900812294115631236)) (lf 1368103) (lf 55531042086981) (lf 15772442787)) (node (node (lf 5704491029) (lf 3277149) (lf 5704491029) (lf 5704491029)) (lf 1053944579064430763) (lf 7315628109) (lf 15906726059)) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (lf 483379) (lf 122610110881943) (lf 1908953)) (node (node (lf 35736342732817) (lf 116561655005256) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 68725987057693) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 139652339056726) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705583) (lf 1826911)) (node (node (lf 11678236816) (lf 3408193) (lf 11678236816) (lf 11678236816)) (lf 819750800968704162) (lf 56630687899719) (lf 61029942616103)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 8707709976289488486540) (lf 123159329734800) (lf 139104127393965)) (node (node (lf 10478164982626875818004) (lf 100066832859176) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11437512784544503578646) (lf 119311441764553) (lf 16846250171))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 140200551866527) (lf 1144037465621479582)) (node (node (lf 14026940553) (lf 3490121) (lf 14026940553) (lf 14026940553)) (lf 101716168335525) (lf 99135754527523827993837576) (lf 1071983720075411622)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 11745452199) (lf 51132995624981) (lf 131407344877742)) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 8265118743802991411352) (lf 69827243663455))) (node (node (node (lf 84122371432581) (lf 3375401) (lf 84122371432581) (lf 84122371432581)) (lf 6778298373) (lf 12953575601) (lf 8302034753247350751392)) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (lf 10994736874783114616866) (lf 1794253) (lf 15638012073)) (node (node (lf 119307817394327) (lf 3408255) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 121510330671253) (lf 2056371)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 9224371956933029675162) (lf 2089153))) (node (node (node (lf 9887797112474236461060) (lf 3506485) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540153895) (lf 117111747322053) (lf 13134568226422340206660)) (node (node (lf 117108257235091) (lf 3342687) (lf 117108257235091) (lf 117108257235091)) (lf 11068262641749675245580) (lf 15906513101) (lf 15772442795)) (node (node (lf 10404369013426501148690) (lf 138548666662936) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691405347) (lf 999917878962176150) (lf 15571026104)) (node (node (lf 53328528744465) (lf 126457259802696) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472861) (lf 105180088500219139439820828) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 3211543) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 138553498501216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96111964126363120197550110) (lf 69825498701911)) (node (node (lf 2214731785) (lf 3522881) (lf 2214731785) (lf 2214731785)) (lf 1384489) (lf 127008023060679) (lf 108203214782563847118798886)) (node (node (lf 87421443301523) (lf 3228009) (lf 87421443301523) (lf 87421443301523)) (lf 3288719403) (lf 5704933395) (lf 1135037413930401964)) (node (node (lf 88521223397517) (lf 117659019165736) (lf 88521223397517) (lf 88521223397517)) (lf 105015777091751) (lf 123709622509721) (lf 1711436586065690716))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 9371810785588751548574) (lf 53332690051153)) (node (node (lf 7674638256168252833928) (lf 3244363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104984289447) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 48930482233365) (lf 3449251) (lf 48930482233365) (lf 48930482233365)) (lf 16040452263) (lf 12544200349672429731908) (lf 974947)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 12416639145) (lf 6241869851) (lf 14093884496544902529086))) (node (node (node (lf 110511187370117) (lf 3522857) (lf 110511187370117) (lf 110511187370117)) (lf 125905692565667) (lf 12953526433) (lf 7181492323)) (node (node (lf 1677893651) (lf 3539285) (lf 1677893651) (lf 1677893651)) (lf 102816082665643) (lf 1679437) (lf 7315742819)) (node (node (lf 119309428072601) (lf 3539327) (lf 119309428072601) (lf 119309428072601)) (lf 106114751733905) (lf 990909030104334484) (lf 137454121795762)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 53332555816989) (lf 139654889996480))) (node (node (node (lf 95117487743109) (lf 3424567) (lf 95117487743109) (lf 95117487743109)) (lf 10846928735012546469922) (lf 117111478853765) (lf 13134568226422339960868)) (node (node (lf 117108257235077) (lf 3490145) (lf 117108257235077) (lf 117108257235077)) (lf 103915728511147) (lf 15906611405) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (lf 12282388627) (lf 1777753) (lf 8389615707)) (node (node (lf 87046200935750735069642768) (lf 117661971955796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 121510733455517) (lf 3383707)))) (node (node (node (node (lf 2483134469) (lf 3375385) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 69825364418591)) (node (node (lf 5436088337) (lf 3227973) (lf 5436088337) (lf 5436088337)) (lf 26940786663433) (lf 1646665) (lf 131407277777095)) (node (node (lf 118208171548823) (lf 3244399) (lf 118208171548823) (lf 118208171548823)) (lf 4228243499) (lf 14430150867) (lf 69826438324271)) (node (node (lf 103914386137229) (lf 1376296) (lf 103914386137229) (lf 103914386137229)) (lf 100617327796375) (lf 15101272277) (lf 208915598770268))) (node (node (node (lf 40133852209157) (lf 3359011) (lf 40133852209157) (lf 40133852209157)) (lf 6778298403) (lf 35738356162593) (lf 12986944728738600517664)) (node (node (lf 3422724115) (lf 3178833) (lf 3422724115) (lf 3422724115)) (lf 6789194545579406164104) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 10330573015638421454856) (lf 3391869) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35737416622125) (lf 12544200349672429617172) (lf 1007699)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 12953526425) (lf 14967087323) (lf 17114816751))) (node (node (node (lf 110512261177481) (lf 3457325) (lf 110512261177481) (lf 110512261177481)) (lf 125905692565637) (lf 55530505183301) (lf 15772459235)) (node (node (lf 1677893637) (lf 3473751) (lf 1677893637) (lf 1677893637)) (lf 102816082649251) (lf 5436448781) (lf 7181459499)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864788446912512144) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 9224218816401005428890) (lf 68725987057749) (lf 3227907))) (node (node (node (lf 112711552966797) (lf 3359035) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 125907840311429) (lf 130307766132901)) (node (node (lf 954848892909928580) (lf 3375461) (lf 954848892909928580) (lf 954848892909928580)) (lf 130303739125925) (lf 1712209) (lf 68726792233005)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (lf 20669939732) (lf 53332287348809) (lf 8523833403)) (node (node (lf 106113677910169) (lf 1736788) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 123709890928797) (lf 3178765))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956063) (lf 139103053652125)) (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (lf 100617059360931) (lf 1026937276696404100) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3539301) (lf 47830836387863) (lf 47830836387863)) (lf 6936768500368374268044) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 51129237069845) (lf 138548935098396) (lf 51129237069845) (lf 51129237069845)) (lf 65425170161687) (lf 48933972287513) (lf 17114816747))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 2064508) (lf 12013838499) (lf 12013838499)) (lf 105015911309471) (lf 140202699612375)) (node (node (lf 11879456909) (lf 3408201) (lf 11879456909) (lf 11879456909)) (lf 10920940888539839889416) (lf 57729796874249) (lf 1071984270166999206)) (node (node (lf 819742003801809042) (lf 3359091) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879702695) (lf 14698569875) (lf 140203773485231)) (node (node (lf 8117414155484147122316) (lf 117659287601196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 828762948696850582) (lf 123709622395033) (lf 16980353213))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (lf 55528088969221) (lf 175926222913568) (lf 15101321425)) (node (node (lf 10403094675) (lf 3227987) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 11215841098488869093392) (lf 117112149942421) (lf 13651140118577370775602)) (node (node (lf 12819112095) (lf 139650191573046) (lf 12819112095) (lf 12819112095)) (lf 11585104751532957909018) (lf 16846151899) (lf 1148555359906676926))) (node (node (node (lf 900812294652502148) (lf 3391797) (lf 900812294652502148) (lf 900812294652502148)) (lf 30239321546787) (lf 55531042021381) (lf 1053968771944571042)) (node (node (lf 5704425477) (lf 3211615) (lf 5704425477) (lf 5704425477)) (lf 1053944579064422562) (lf 7315496973) (lf 16040943843)) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (lf 417827) (lf 119311441649815) (lf 1908921)) (node (node (lf 53328528777233) (lf 117661166649416) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021037) (lf 68725718556749) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 125359358771296) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705567) (lf 53332690034775)) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (lf 1035923583082487970) (lf 179226167279687) (lf 61029808365607)) (node (node (lf 10256632915856673923090) (lf 3457383) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 8707709974640019669132) (lf 1728595) (lf 1135037413930598604)) (node (node (lf 10478164982626875817996) (lf 105564391079976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11437512780695877238806) (lf 14564384981) (lf 16846119099))) (node (node (node (lf 13221601413) (lf 3326235) (lf 13221601413) (lf 13221601413)) (lf 15235080355) (lf 140200551833775) (lf 1144037465621446814)) (node (node (lf 11879587985) (lf 3539273) (lf 11879587985) (lf 11879587985)) (lf 92919941079177) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 12819226795) (lf 46734814781461) (lf 139654017663150)) (node (node (lf 2214846487) (lf 1409068) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 1794139) (lf 69826975096895))) (node (node (node (lf 92918464454789) (lf 3408169) (lf 92918464454789) (lf 92918464454789)) (lf 88255274378863047984037892) (lf 12953575585) (lf 6913040483)) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (lf 10994736881380318609451) (lf 1925325) (lf 1049465172316979368)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766697) (lf 990910679573217476) (lf 1859795)) (node (node (lf 14966579355) (lf 1523770) (lf 14966579355) (lf 14966579355)) (lf 138001528610971) (lf 1810525) (lf 2072801))) (node (node (node (lf 9887797121270329483268) (lf 3522869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239724199971) (lf 125907840344261) (lf 13134568226422340206628)) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 11068532859376786292772) (lf 14832738501) (lf 9224444023324234498218)) (node (node (lf 87421711769747) (lf 139648178307096) (lf 87421711769747) (lf 87421711769747)) (lf 3691405331) (lf 972895731106496662) (lf 2056315)) (node (node (lf 53330676293657) (lf 1638472) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 105181121517887267174711324) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 3227927) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 139653010145376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96114251522628260181950494) (lf 53332690001951)) (node (node (lf 3288473609) (lf 3547567) (lf 3288473609) (lf 3288473609)) (lf 26940786663461) (lf 14362935495) (lf 108203214755541699262988326)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (lf 3288719399) (lf 6107619411) (lf 1135037413527748780)) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (lf 105015777091735) (lf 14564384969) (lf 208915598884972))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751766563) (lf 9371810785588751483038) (lf 53332690051105)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 101716168335497) (lf 128107132035271) (lf 57731139051561)) (node (node (lf 10330320810210796666888) (lf 3187075) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16040583343) (lf 12544200349672429731860) (lf 974931)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 12416639129) (lf 6376087635) (lf 14093884496544902398014))) (node (node (node (lf 110512261111941) (lf 3195179) (lf 110512261111941) (lf 110512261111941)) (lf 95119098552453) (lf 7121298999747529801888) (lf 6913024035)) (node (node (lf 1946329107) (lf 3359063) (lf 1946329107) (lf 1946329107)) (lf 102815948431523) (lf 5436448837) (lf 7315742763)) (node (node (lf 6789122479188201341064) (lf 85772107743256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912544936) (lf 990910679573102740) (lf 8523800679)) (node (node (lf 1318945) (lf 117660629778496) (lf 1318945) (lf 1318945)) (lf 9224227824150620029098) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 95118293082253) (lf 3473719) (lf 95118293082253) (lf 95118293082253)) (lf 10847144907794660253730) (lf 125907571875973) (lf 128108474425541)) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (lf 97318390292621) (lf 14832738445) (lf 68726792478765)) (node (node (lf 120409073885339) (lf 105563585773596) (lf 120409073885339) (lf 120409073885339)) (lf 12550824099) (lf 53332287348821) (lf 8389615675)) (node (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244535) (lf 139103053766813) (lf 3178761)))) (node (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 12913153249393756520478)) (node (node (lf 5436219409) (lf 3227975) (lf 5436219409) (lf 5436219409)) (lf 57727649128487) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (lf 7449468971) (lf 14698586323) (lf 69826438291503)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015642742935) (lf 14564368585) (lf 16980599005))) (node (node (node (lf 40134925950981) (lf 3457315) (lf 40134925950981) (lf 40134925950981)) (lf 3020234789) (lf 175926223028272) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (lf 8560118009301034123428) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 10330573015638421438472) (lf 3416479) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35737416622121) (lf 121510599237843) (lf 1007667)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (lf 12416524441) (lf 14832853203) (lf 17114816735))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 110512261243017) (lf 110512261243017)) (lf 774711505958748292) (lf 55531042054213) (lf 15369789603)) (node (node (lf 46730922074117) (lf 3490135) (lf 46730922074117) (lf 46730922074117)) (lf 129205167055019) (lf 6241755205) (lf 16040960235)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864788446778294416) (lf 103367511432038939215151126) (lf 7986798647)) (node (node (lf 53330676293663) (lf 1572928) (lf 53330676293663) (lf 53330676293663)) (lf 9224227823600260169882) (lf 53332555767837) (lf 3252619))) (node (node (node (lf 918828891648401540) (lf 3391803) (lf 918828891648401540) (lf 918828891648401540)) (lf 127004935774371) (lf 125908377182341) (lf 128108474179749)) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (lf 103915460059277) (lf 53331750395977) (lf 13429720636300764741676)) (node (node (lf 981871590655615122) (lf 123155772080156) (lf 981871590655615122) (lf 981871590655615122)) (lf 169328146415636) (lf 53332287348761) (lf 8255266875)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 123709890863261) (lf 3195149))))) (node (node (node (node (node (lf 141839281831940) (lf 3244303) (lf 141839281831940) (lf 141839281831940)) (node (lf 123705863938193) (lf 1753174) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 9298167940976811344076)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 1026937276964839556) (lf 1062977070777794724)) (node (node (lf 47832447000599) (lf 3359079) (lf 47832447000599) (lf 47832447000599)) (lf 8707709976289488486564) (lf 123709085524113) (lf 139104127590573)) (node (node (lf 51129505521685) (lf 139648446742556) (lf 51129505521685) (lf 51129505521685)) (lf 11437260579116744491030) (lf 53332287234073) (lf 17114816731))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 2080894) (lf 15235063971) (lf 15235063971)) (lf 140200551866551) (lf 140202699579551)) (node (node (lf 10805715081) (lf 3424585) (lf 10805715081) (lf 10805715081)) (lf 10920940892388331929608) (lf 99135754527527676485877828) (lf 1044962122311188646)) (node (node (lf 963857191877664914) (lf 3391859) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819243183) (lf 981902380739747986) (lf 140203773452463)) (node (node (lf 8117414157133615890572) (lf 123156845821996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 855785096552431766) (lf 15101272217) (lf 1139548160517701820))) (node (node (node (lf 9740205143287027277828) (lf 3260711) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3020201989) (lf 106115691389089) (lf 15101321377)) (node (node (lf 12013707411) (lf 3277139) (lf 12013707411) (lf 12013707411)) (lf 1400875) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (lf 97318524526761) (lf 121510599237829) (lf 2056419)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 11585104749883086422042) (lf 14967070875) (lf 2089213))) (node (node (node (lf 42333143965709) (lf 3424565) (lf 42333143965709) (lf 42333143965709)) (lf 30239724216359) (lf 11953868503918762827780) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3244383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1417261) (lf 14027432133) (lf 16846282987)) (node (node (lf 10404224882845128286226) (lf 126454038577176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 417811) (lf 122609976533143) (lf 1777849)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 68725718556701) (lf 3350935)))) (node (node (node (node (lf 10872832132) (lf 3457297) (lf 10872832132) (lf 10872832132)) (node (lf 8265006124671624773784) (lf 126458870415456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 2214731789) (lf 3473729) (lf 2214731789) (lf 2214731789)) (lf 1035927981128999074) (lf 179227241021511) (lf 61029808136231)) (node (node (lf 10256777031044749778962) (lf 3506535) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8707709976289488437388) (lf 5839167571) (lf 1135037413930598572)) (node (node (lf 10478164982626875768844) (lf 109962437656616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11437512784544503480342) (lf 119311441764505) (lf 9372081034554964132026))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (lf 15235113123) (lf 140200551833759) (lf 1144036915530088606)) (node (node (lf 14027071633) (lf 3162443) (lf 14027071633) (lf 14027071633)) (lf 128104447402149) (lf 99135754527527676485861384) (lf 57731273498697)) (node (node (lf 13745439023113) (lf 3277175) (lf 13745439023113) (lf 13745439023113)) (lf 16040452267) (lf 48933972254741) (lf 139654017630382)) (node (node (lf 4228128799) (lf 138550008840236) (lf 4228128799) (lf 4228128799)) (lf 12953526455) (lf 6376104027) (lf 69826438225983))) (node (node (node (lf 110510650499205) (lf 3424553) (lf 110510650499205) (lf 110510650499205)) (lf 95119098552483) (lf 12953559225) (lf 7181475939)) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10994736881380318601250) (lf 1925339) (lf 1925227)) (node (node (lf 88520954912905) (lf 3473791) (lf 88520954912905) (lf 88520954912905)) (lf 97318390276241) (lf 990910679573217428) (lf 1859763)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 53332555817045) (lf 2072769))) (node (node (node (lf 9887797121271134789636) (lf 3359031) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 56628540137507) (lf 112713432342661) (lf 13134550210374361710628)) (node (node (lf 86321931657349) (lf 3408225) (lf 86321931657349) (lf 86321931657349)) (lf 11068532859376786243596) (lf 15906480325) (lf 1941613)) (node (node (lf 102815008792731) (lf 92369446043676) (lf 102815008792731) (lf 102815008792731)) (lf 12550856883) (lf 999917878962077846) (lf 8523849851)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 1135012671898730668) (lf 123709890978005) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3277079) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 69825498701855)) (node (node (lf 5435957257) (lf 3178821) (lf 5435957257) (lf 5435957257)) (lf 22542605918217) (lf 15436677319) (lf 108203214782563297027211302)) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (lf 4228259887) (lf 5839151123) (lf 1957999)) (node (node (lf 121506572230805) (lf 125355600674856) (lf 121506572230805) (lf 121506572230805)) (lf 101717107859607) (lf 119311441666201) (lf 208915598884956))) (node (node (node (lf 1122313) (lf 3522847) (lf 1122313) (lf 1122313)) (lf 55528088969251) (lf 9371810785588483047582) (lf 53332689952801)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (lf 128104447402121) (lf 119310502125705) (lf 1621353597059760200)) (node (node (lf 10330573015638421454868) (lf 3219847) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 974899)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 6376087579) (lf 14093884496544365527102))) (node (node (node (lf 92919001391241) (lf 3260715) (lf 92919001391241) (lf 92919001391241)) (lf 125905692598437) (lf 1613893) (lf 13060772241828668530722)) (node (node (lf 5704425491) (lf 3408215) (lf 5704425491) (lf 5704425491)) (lf 129204227498147) (lf 6241787981) (lf 7449960547)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 797232803100295312) (lf 1761367) (lf 8523800663)) (node (node (lf 35736342749213) (lf 123158187999296) (lf 35736342749213) (lf 35736342749213)) (lf 9224227824150620029082) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 3506487) (lf 95118293049477) (lf 95118293049477)) (lf 10847144912193109418018) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 702645114753925252) (lf 3539297) (lf 702645114753925252) (lf 702645114753925252)) (lf 130304007577771) (lf 15906480269) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 109961632350236) (lf 102815008776339) (lf 102815008776339)) (lf 12550824083) (lf 48934106603593) (lf 8523833451)) (node (node (lf 106113677910173) (lf 125358553464916) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244527) (lf 123709890928845) (lf 3211529)))) (node (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 87650737709102135901454371) (lf 1884262) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372719) (lf 12913288357382577635358)) (node (node (lf 82209907429036952849055752) (lf 3293511) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786647049) (lf 40136939708425) (lf 131407143526599)) (node (node (lf 100615985488019) (lf 3309935) (lf 100615985488019) (lf 100615985488019)) (lf 4228243495) (lf 14295916691) (lf 1648378493627318318)) (node (node (lf 8117288054694580748428) (lf 139649252048936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7010591510958326464662) (lf 119311307448473) (lf 16980598973))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 22541666230281) (lf 22541666230281)) (lf 55528357437477) (lf 175926223028256) (lf 12986944728738332016672)) (node (node (lf 3422773267) (lf 3244369) (lf 3422773267) (lf 3422773267)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 35737416605737) (lf 119311307530437) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 126456051843126) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 864792845495894168) (lf 16846135515) (lf 17114718431))) (node (node (node (lf 756688309946753156) (lf 3178801) (lf 756688309946753156) (lf 756688309946753156)) (lf 1026913085091496068) (lf 46734143692805) (lf 15772475619)) (node (node (lf 5704458261) (lf 3539287) (lf 5704458261) (lf 5704458261)) (lf 129205167022243) (lf 7315497029) (lf 15906726115)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1466419) (lf 103367511405016791359471638) (lf 7986667575)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 68725987057741) (lf 3260675))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 1026937276964864197) (lf 1062977070778040516)) (node (node (lf 30238247673875) (lf 3424613) (lf 30238247673875) (lf 30238247673875)) (lf 130303739125901) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 169328146415636) (lf 48934106505241) (lf 17114833147)) (node (node (lf 88521223381137) (lf 139652204838996) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 139103053717709) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb63c9890196022402412c587175d208e5768822903f24cc40f47f18fe22092402c80501052f7e1e588a490df29dc09e47f390de1fcc444843e97bb01ec18647ed8fda21425edc503010622ec49a880297b31c2c5d04bd785060e825eaca410551213e499884e97a70fcc1d14bd18f9a2852520ca41109d2f3e09083a4916722cc2644bcd94ea232a5e5c8fd10992f26326866a8eff1e043bf874717571a8c5d586a6978f04742b64bc58c6a04da5e1c26305452f062c181ed026d2e760648b9c977f0ef42cc876a977b038c5ddc5dd17692ee6337873f0a6d2ed62c08bb4976f117456a4bb588ba14ea5d9c11d07452ebe0f08bae976316145d7c04502792eb61d883a297570ccc3964ba98d7a1a025d3c0df0a6d051e0a382ba974b09ec1d04ba388ee1a1245ac8e30fc313243f088b4974301ec187440784ce101c1c44b9f865608a41724b9d839205fa5cdc8f510452e66520881e972f0f9416c830c972b0d8c52f4a6b96de096416086810d0613bc014848083fb07f45354b93823a0e925c8c65909261aec3534b8f8eba09ac1c44b8d8eea0fd43ca8a4b08792e2e3368b898e721e525c3c6b104d60a8a54cc73d0e6e2a625c1c75307ba14745c14b8587aa0f4c3c68b83839205f25c0c26b0d660a925bfc1ed15561e525bec0df070123564a488d496f70dbc20b83d696f303145bbc5c102f910560418415110b202448e888496eb1b1c5b9c25905812046056808a81cf001c07387d5126a20425b8c65908e21aec3414b6f84b211f43414b6d8c4214842b44b6b8232022a5b4c1d5087d2d9e119837896cb29545ae4947928e25244314b63948624e25b0c6e70ea522be07985508faf1f5c45784c884e30d8c1bc426f87160e24084827104de28fa5afc9370fb12d763b7879496b70d8c1bf8a550f292d66499893e842b1b743968335065e0f52107c20f010a08525abc1cd0b8e18aa5aac50f0ab92d4e2558097094d1ee606f858506f61d0c29b47b78f721cc43db4b518ef60f0a5a7c7370e7a1ed25a6c7390e7a2d2e3378a3b94760de2583c5db0a7123461998329058514e63f5837f0e7a1d0c3cb8539119b24fc3f7c93311991fae433886b0fd61fbc49f88d1160d19260e1864896931d64204838a968f1cf43cb4b45967a022c5a1c16f084a0f5a59ec2d3167920c641887eb10ce0e025a0c4710cfd2cfe45884c8967b108c1ea48338fde20ca59dc4290856022a59cc2d507b52cde0788b358c06146c2a74af188322bc2599c6130f692cc60e08b1d87ae0f6c0e28b1c965f0d1c0454b2d884e0e8a1cfc27f08460e7a177c59f01e2055a167c2eb05de1b541674b2b8e9a153a594c2c304420b12593c41707452c9613f808a964316845904b2394e214da590c0f102b52c7e1bb8375001d2c76196808a963719bc48087ed10d20e0258cc6590cfd2c5e3838680905f24f44174b15888a2c4e56583808fd321943f48a9c962310bc1d14b0f8f120f72586c4930ad92c2e3b786f90f292c263ba8796960f14e439d87968c9319241084b0591de18fa581c59d0ed52b8e1778ae30f292c06491894095ff11c43414afd849e0d1c13c82be95f709ec1b883a495f316a457bc6cb0ed52bd61be8af3947619ba578c41b01152bbe13f841f074d2bb647a894295d70c9c574c1c501152b9e2d4876a95cb1fb443448358fe220d2571c94110b7248c42d4ae18696022a47ec93d11f92b7e28e854e95bb131426184e7090d2b6e3f588f095b316a456bc3bb0ed52b263a6865d1592154256ac50f0a6d2b4e2d48acc95a3204c413c937104d2a7e54f88ca959f26b41a689dc959b1b143b54acb8796222a42ac93710a92b26075800e958f147c06748ff926623fa42bc82b123a215a562c9f50f9227fa346c68d0f65211e48e884695332a6421e4ac3952223b2560ca4310952afe0e6817c957b10243da4abb826e2ae6437894910352ade04184c9100a24dc4584ab5899e1822559c3a1074a073c0934ab188ae1542557c74d0a7e1a0a556c5fb0a9d2aae5258444955318ec553c89111e723d44794aa58ec619f42a84aa38b421daa550c63b127724ec54fc93d11dd2a7644584449537146c2b64a998f6629ee53d8946921724cc4854a9788fa154a43cc7f110f12a563638680952717740f3863a952325244a34a8f8f061d4a546c6590d7a1a92545c6130fe623542ae4a898c2618ea543c94d10e724cc4394a858aba2a0e4a68a819266236253fc51d0ea529f6135869294f72524444486d8fe221b253cc51b0ad129de4328a75927a2072539c6ef0f2924963a28797124a252449c4a7194a621aa537c0eb0a3e153a536c5e70f2d29ae106808a94d31fcc2868a67924a1d12532c0830092200c49a87f4901b22843f3c0830fce2032531c075011529862f1863a94bf08f41bc4a5d84920de252dc24306f129662cc89e494af07b421f4a55946224fa529c7ef11a129461b1837a949f292c21f4a4d8f2e292e4458a49927a24ea523c5250ea5241e4a48906948b2224521c94910dd2906499888c947f001c04187d9126e20123eec0070fb71f743ed4a3d8cda28ee4348a399246240251bc36106f5224e3f88892946b24f44654a33800e13243ed892d116528c63f58866945f1dd43ca43cb927a2192103c3e307960c2a0fcc20703f2022a516c5d30c1a18ea515c4710a99) (ReplayFast.packedGroup 6 0x2ee2675c6bf0d4933a659f837c99cf183c30b8ab699cb144c29a4ce3950e1eca670c88b0796297a66fc0d906f5337606f837a90af05a442b82ca99b707b45084cd58ade15b43df8cd499b3020c48f871e99af22a44104cd58e9a1a8a669c6d9000e21641654cd1817a2b460b48ad1021d333e19f843c999b124c2604ccb998e2892664c8771186157a663c7cf13b920364068490998b1ae432c8cc38d061a04277848099832e6409e4357810a0d5a65fc759071132f639186a29977178c0f3818a997307240648128996f0f8c03a8304996b1d242a74cb38e46197c376439f86de093c13d83a507420464211808b00ae0d3c15d411381d604540898155073e32c602b808a995f105c1ef83ad08aa2c0408c8ca8995b0d341db8454995711f4019870d061d328616a8c8109a12d6e1bb8c570c0205c4268878b07ad141e28380b2968b0d8447a837b167f0f2c4384b0f8f1a172a4a4c65b0ea524f61b78427161d24de17f82fb006924d61b283670fb924ce4978c75061624c62788552925f13cc2778552925b05bc21283d292570dbc21389298f120f521a4c04d016505de1ef834906a2249a089c3770a3e044c0bb80ce924f2bc4491c08b02de0f4a41fc5c10f1a20fc48ec37507b5244e3a48550921b057c0aa858f025123e63a8855291eb0d841c548e986c20e2241fc78d001e05ec1bb83da82f705ec007424d8faa1f7441f88b30dee0932470c3e3168923763ba8b5a918f1d7c6504887866a32aa3f2c8870fc920b6443882c9033221c40c4801910e2002264c8e90991020e4748082800f23a4003489f91d2227a3efc91d0fbd195e49686568a3324b428c48c5925a244a422c92d108920564968814913b24b444e480b926e202a44cc937167d1f6649b87d8912b24dc44c47fd926e1ff2401c9351005210649a8840837f22540df4853912a214a42ec89510b9229e49988a6906f24f441b487d927a21f2461c8f511b922ae47a88aa900f248c403409f9246027a45bc923121922a649188a88b7325242dc421f9292087a3b0c9310ec120f649787608e8b24a43a2483b92561d1241bc9270e89195e47c86568b7323842dc4519918a1462407c8c70a31202e4618518899322dc264421f9076087a403c83d043d06fe41b81be813f203c04f40839016020a401c80301051f8e4038082800f1f8c00347df8fbe001a3f2c7e5000d32ae3e086dd0e5909be3ad826e893b15ec24e4c4d876231325a2c36f168932862bc8ca099530dbc1d14c5383ea314a5cbc703172d2cf61b78b3c873f0dbc1cf4649815e19225a4c369169132762138c9c96f3065c5bc4ca78c9a1a4a652cbf50f2d328e24986a29943143c083855c993f205c1ecc3d901052d7e0038b5f102530d62f38c34993b1e243e24c9b86ce0d9412087dc9013202420947d98fb2001a64cc04d0575325e16b8306992b1c5c19b4c93947219ca648c3c511032254440487b929221ea575c0ad15d5323e32e8230991b1d043364c8b82420e8a644c34f0115299e4a48a66990f05a41e34c8581ae28fa641c2d507a932063c583d498ff115c299482985ae08c23edc0e5086705a400387db105110c62198089086122c6264871f116224dc48c4c7d8ad61d343524c7b927e1e5a63cc60b0ad131de09183a297d32fa41bd4c7589e613d41854c7394aa0e025f3cbe70f2d31c608e856e98df0dbc635c3e318d531b61b78c6b8f160b641ea4c6992ae090c4b24c6784862862632c61b0c322ada631c52d0a6520e641c8082893b18e424e855a83e3020c0f88839900624d441c4c3581c630d2630c409144d317e3b78796910b124c2b74809910a020a1ecc91d10110f4e1ec874b07a5317638b86a898b7090c4d44c5986c22e3a62bc5bf0b820f5a62ac0750339314e074811302b131461be8851054514b639f852d0cdd313e2878534989b0e8c1d081191649312e13f83a090cf1dbc4334a8b951624e2624c7170f6516f62de85bb0ad1311e07e83a6988b03bc0af4c438842107c0454c41849208f44cb4c3f86c2297a570c35315c110be216842f011530f608e815c98771e5c39d85329873143c2af4c378df228625b9c05516e530d6433837a96b303f42b5486790ce2d643cb4c3381fa182c2b54c31849e0b541824c2f85aa08c2616c05b058530ae1b1837e98531454306855a984f1dbc3da4c2580ea07fc0d347d5926a1f54003489b925a226a611c0fd0abd1fe649687f895b7235445148d995b62362610c1a1033a16f427a860695df0eac5774c1f8ada15bc290862a983b282c3af89c4983716342b54c1986f6305e5388534982b1dd4609c5e30f2d304606c8c0a917322e42644c0f86f629dc09a4a758b06037c60548658b06037c2ed813d14ea2192606c26307512f2e32686b1170e2f2c3364c0b827a29dc1bd4c098dde1e9a603c36107193016301854e856b0e8c15a83a8980714042564ae9874a0e8c1988ae8919b2fdc466879698031e2c5bd4bff8e7a1d043cc8bfd920219b25fdc5a90d9601742614bf98ca619545194bf78bb614d25fac73b0a692fce1b0837897e3040c07f8a3e97df090c5f6c36106f92f2613183a4919711745e4486590ca232c5f5c37d17d31d0c29a4ae591aa212a428cae510a12f9e466853497cb09ec5594be3820e1d7c1c54be18d8e1a0a5d7c48b0d292c061a883490115)) (q (ReplayFast.packedGroup 6 0x1d4a70ece1d11dd39d62ca8af699370dec64d83809ce724ec3cd4e7191161cf41e583789cdf29245ae4e6d816e0432735c8f3093a14ca734c11d178e15bc3a887c30745399e3c9893b0c71399646c855a9cc720540864e618ad60e9419881d3086904ce49c89451522224c4368d771b0a398c120823502660dec39b89350fc634746a1843e8267034c09987dd1cc1398e1c0837901b604cc49a8e619a3a10fa72fc5cd0f2d397630986150829396e076800e9cb32d742008a4e9caf0dc414383a89cab19346e04e5389021c1427687a70e8e1a0255dcabb11e939462b6856903a2393e061812498932a446244e219c42295a67dc87710e6230c4a68cfa954f2a9c31f4c1f8ade15b460f875103a631da54fca9f0c7539361d083a507e603f454287b69c9712642ca84969c9333fc715ce2b0cfd391e2b286a69c8b2a7c2994bc986be2f2271ec7771c79390e287855a9c8303f40ae4e3f8a36153271ec779156d38ee32f87529c7303cc2a88e378052056a71ac5f10a9d38ce23988ae9c631cfc3384bb181be2ec2412c0d91049346e1218d1a9c5f15f452b888911aa2a4467dc55d0e762cca2e7c5cf0bb233ea716c6a7044236da715c033090138a60f3863c9c4f122c3484e258886291447a4e2383ce038c2228e2195960dea70fc36114b5387651a8534921f1a44487890b118625342ad873b1b79386e1c68ab9027138662ee8e178a1e14d42ad8e15946a235a709c8c310d5384606f8b449927324c4344bc38fda2f0a695c0df1a55383e53388629bd7041c06f8dea9c1b11f401786869c17146c3a94dc989163722704c25304b6003a703c6590d4d2f565ea84449c0b1d442a74e0387ba0f541f0817c9c030ffc6ffc1dd087d37f61c683890fbe06e440b810e9bf705740ad81ff01f537e6538837a94eb07b453a4df794961e526fac43f1596351a6f9c58d14f1330606d8b15088a005c6604ded865637b26f2c01700323792641c375190537c61bb817107ad37be5f18dad118d37b611482e09bd710045a24de986c210041c54de7879628d43dc4b2786de2c9a6bfc2411afd34ae1218d2b0e821cfc6f2cb2306f9378e0c5818f036a01b43fe88049bc3123444e88b29a57090c6954ddf90d637765cd88f3026e30cc31d4ddb916e21d26ecc0310905375e48984ed196937561d68c4307420e8c1448b6a9ba7145428b8a329ba30dc46e7c373001d37360828101147d372e1b5836d0fb137263ae86b31b921d0439f8b8f1b5a156a6e4c75d04d61a54488890f10f2230c5c787430ab5371e23886831b8b1d342a84dc395561e6a6e0cd130df236fe51c89410f2936f63ab86130f6136ce52a83789a471d5c46a8a910ab6348c3d84d418b02176c3cb893f11fe1fbc49c845d0d6a2ed46d98daf0a661bdc37887430e6a144c29688b91a8209143f24dbb9a8e36e652a8b089a271be46894db78d4e1a8c6dac33305152f365e681389b67117435a866b0e7e14ca6d8c3c5017a20b61e183c50daa05a441688b89b5f14442ea8d9f0f2d36b646188769b57037c29a4da98242148c5864ad58af22b5229dc5830bb614ec3c94da78af2313a6d2c40906d234045438be29b47229c49f4da18b062fda29dc93f0fde14ea6cfc93f0fde14ca6cec9e7092628026cdc33f16fd366628985369b0f35dc6c34d978c16309a6cac1ad037618ea0d5c3f9035610fa6c9c32106320a8a6c8c77514d906ae0d583c49b1f0c64458427784ee0a926c6c9ed140e2e4450f440786d2101a6c5c73f0d29362645986510fb9361e6c28ab703b2101421f4d85867a100c21e4d8390aa20126c0c661050e1a926bfc8051afb08d43ec4d7b822204ea6bcc369171d245637e84c9122935de1a181e9088922d622a8c77160117ae45a85ea836706cc1e24d75808a12b26b9c6590d761a026b8c5210ea535be0f487e29adb19740074d6b8cba1a126b4c0770069359e0ec843e9acb182c3da4d619ac228626b1c70b09a1358638284d09abf104420788049abb24d44594d5b86ca0d9c1208d58981b0fcc6064d598fba34726abc03f03d204f26aac1e7087d354e1fd8cce9aa31c1c50c44dd8a6a137429b4d4f83b20fe421f4d4d822204e26a5c33d07ee10f26a4c7070f4d351e06f8a509a8b2d7c0884d43835e06c43da4d338ef6185c6994d41846e19442968a669a7f115c01a4d3d8e2e1a9269dc0df1a5134e61fd87b49a6f168c6784d358d8a16543b54d33881a1ed2698c46d0d7619fa697c7810dfe1e9a696cacb06f134ae3378905120621b4529837d0e862e9a5d8cb7d14ee2ec2694ca5107f63492693cacb0879316e11e8c5a90a3214415447e98fd22942692cacb087d3416682856c988f0fcc1318c469a47122438b86a29a4322dc4344d1f847a2c5268ec403080a1f8a68dc64d0d6219b268cc5030fae22ea68bc8cf147219ba68ac77b07f62cca689c23f0cd9344607e81389a1f030c0934d0d83da077c4be4d0b94820a8a684c55d1a0f235440d4d05824618ac2b44d0386620a32680c77b166533fe32c86b90d0133f622b866e99f7035c0728a3299f31ec4541855a99ef11743374cf58b9e176445c4c8583de08d41208c8496671d5c5994cf38b2a33c635f876a99df1d7413586b119d92f16083850f0b06218c43588d51736294c5e24ced8c9a1a525e2c8c7178a14d25dcc6b508ba) (ReplayFast.packedGroup 6 0x22c49381c918020b827adc21d04e53d663aa84030e3a1eca7abc4eb0a1538760f385dd1c393d565128f538f8e289a7a8c4ef090d3d3e1f08efd08a93d363a18f469e973cd44ee4f498fa227727a3cc8906fd3d1622a83371df93d0e37b88b89e8323545aa4f3f8bb6322279ec9cd10da30aa79dc7591abe201479cc6170f69387670e863a9e6f2ca41484f358f96289a799c76b0b461f4a1c8c36908120e4230fc6cb00ba0b12189c7d90fba239430f83fb0786110418980910fc53cc60f7843b0786086c1898a3e9e5f07b47894f2d8392049a795c0f10b3e1552794c0db007604f2793c369171e3c965b187969e370dc414383a49cf3018c0ae4d2b81e23bba692c159004a0572652c69d092d32264358a3114a624fc65249559a4a0e02468c5850d6a34aa2b2c6a71e361aa225bc2bd01520b02130c2830d821dac2b9856504c2322473c83a1074e1d3c1af837106de1a9c00789cd0912125425b85a91d1234dc16082c311a2049c1198255010a0d643e787cb1e4a25ec4aa897d12f2261c4c287570c26037c2ed8e169e4b2844791837f10d628c4529893f182a27f450485dd189d3c8e07180d912bd39e6360876b19120a0c19a8f210d4e125425b85a905820b0c73c8ab29e430a0c78d4c8985061b0473d86a5092a1d3c2d48ab284c31594360876b050600240068373074a0e840e78f211cf61a9425b865905820b0c130832719113c8614180ca9e3f079c78ec76f1c5f178c5504bcf8ede304a5b0c7570c2638ba065c37307420cd43e083a501963c6c5b0872c8acb0a0c2b2895d86e62f3a2b2c6c10ed637d4141895d05820b0c46882831e361a9c2b283a5074e39e61b8836f0896003c73c8255010a0d6278dc74f0cbe0e843e0872c9beb0a0c3608e7b0d4a15943a783a499bf0964128800e92bb33cc360876b0b2216642c68283006e3c6c2b283a5074e1d3c1af837106de0fcc00789cd14d6009c02682bd18860ce466f895d12aa25d453a897899bf258c4eb89f51a1a37d24aec9dd03ce110444583cb146a337c4af895d177a259278dc2830d8239ec353874f0cc20e941d0800f039e0cd4026808a896f12dc24a477f8f4e1d8c3bf4f199c8a18e278bc36f0cb21ae43538bab0d460a1c3c586dd0dd21d4c67f867f07ba033478ac033001d243e24587570af6184c48787390e7e33e2408c1c110213c4e022858702793c463c684d09e1f0cb419882309ae31e1c6b84edd9dba0e32786c24306ce034c1be4f0b8ee21bc43ca4eb78ba6183c31d4d898c9e36221a5c3b706a60d2c621808b02320e9a74ac11d0b1e2a6a5fecbfd1615175e2eb8eb68bd30e041bc80d501c21cf41b28b470fba1e542eb85e91d291836306849c88cf137c3ea889708cd3c261d8811902b93c1e0af81c302b52c6e2a7854d01a2115c58d4f05862e190431d809d037a1f8a18cc319062a1a4a781c0d506f53c061bc87410cdd3bfe11d87dc9dfb08140fb808a89eb06840ce84f500f936d632c8b911b6a328a77dc097012618fa77ccd8b0ab53bde4448a569deb16343b54ef390e2290c524888910be10fa777c51b0b1a153a42fc3fd07fe1f9c401885f1dde17442ef88b9068a3bc63b886f50f293bbe401885f0f2e1e6c3b88773156e1bec1a24eed83da1112775c5db0b06305a774c90116b93b9e083836117c62d1443880db07963a626cbca911b2d3b961b087590ede041c5f18b4510e221cc06c8a49129a2d743cb8c270f6616bc27186d10bd53b8e04380609a13309c53dca7b14ad076e0ed86151a1204ea770c5d10bbe226276fc26704ca28fa76ec29702713b6e0e881249d3f0dec74f87969db308cc3414ed79486241c1c6869501fa12242b64ddb8eba041c2bf848b1daa157c3a1873f071a376c34a4ed58eba237c46d8879116e0e343a0869499ab124c66a4ed39ca2190c2a74ac38f6a2b0c31d4ed18a3616346f98a9b1ca207442a78ecf8b7618aa766c5d5156d08de1ff83fd10f2214c15282a7048a08dc1a18bf1100a3b2e6e5838c9d930a544a287969d8f09ac20087590ede0d84474829510e225144a983cb0f2a1e5c3d98c271c3e297c27187190b5e245214ac361112621b443c82950879338e3ac86a70d46098c38b8ce311d13b1607885549d87090c5e54ea58ee630a475287969d831b1c3b54ebf8d821daa75ec2011d7703c40ac4eb98ba23ade3b987969d6b1e5c3ca84e30ba222ca14ac389052a0de2759c6ef19fd3ac63ae826b1702127c34a4eaf8d6a090c22e8b4d1a813ab61f981d508a93aae21e84451c020ff40f78ab69d531ae43b54ea7868607bc2224ea59492235a732ce650c713a8e30a860d156d3a8645b88ce90df03640ef886f07013a7e06885cd0a9d3a761c083791d37036c49a4e99900a1f8c3ec893501a60dea646cc8d06f13a5e39c8792982f037c60b8945127e21b43f78be8982f037c5a3879719ba1cec60b4e958de222ca695c45d1a553a4e1218673169a36fa591cb2307013a4611983809d1f03441c04e8d8a7e37443a94e8b8806101455b4e898d962c0a743c50f119b176c4664e858f5218c4741c4390fa52b6e56d84aa9d031bbc6e14aa195421e5a73fca91184d2e6621f8b99027524ee49d87969cfb095403b830f060a1b8c1724a6183c2298273dc6c10d5139e63e08335086937766ee89429cef132c26686610f1e))) (q (q (ReplayFast.packedGroup 6 0x3ffc26886630f161d4a805c9bd142e3b1c4ec4a63864e298a804c99b1432375e3588a1e9a43286c4e18a210ce60d846908b8e94c705dc21b41978a9a065c2a8485185aa002c59c83e306ea21446eb82530cba3c3c804847709a21c0448e830d0396298a804c65d04a615343428601200f1c042684dd790a20b540058b3907c63d846eb854d0c02065c802c91d09a1375e16a83e306ea002c24184ef09da13c45ee830b044e2bac0d183cd0ea5214616a800b16720f8c6418b731bae180403d80d101e21534277847717ba0c2c119824f0672266c428900394321ad44f6485192d227b40228851070140066c28fbc9fff11ac300854c9ffb11cc07a85509ff703640ef8b149ff316642d484949fef10f45658e1e9feb27143e489ba9807010c6014ff383420694051807c9fe3102465f4fef879629245a3837a956b133455a4fed81c224d259cc3e302ea1e3458f8b38925310744944feb88320f4a6ddc5db1b753fa612389349fcf28c449f8b0a9fcb176c7eb4fe3927e2d727f0c7b506461ec27efc1eb007e04ea7eec083123d3f6e3a786ec9fb328d45f54fd78df209247eb491d8f1624727ebc775185629543cc4fd585a60c127e9c78d02ea0f5a640c6e319013f461028071034d3f3e2ce8a2a9f9b18c43e94fcb943a10044de4fc98f523a0a7e3c36f0a362a6c6f98d0516ae1e3453f85bb07ba08bc7434fc5800200e406d811102693f0e4368e9c9f831bdc7dfc5df0f353ef63b78f0b16ba1e5c37b85d1156d3eee1e58a4907020de474d8f769f73073c1d08231065a10d27dbc241046a1f7241cc3ad074507ce41c81f2921719343ac826b0d621a54488890b10f225347dacb4f171d3ece1ba8661049e30ba55ccf690a9d0a9e09d8ab9071d08de135875d008a08dc1534fb18a3629e472881d11ec200240924eb1848619341b0875d04d60e34438887511fa1fb445b8eb10cdd37a61f183d686d71ac41b54d2190f224125f8c7591bd10dae326875d04d62fbc6908694854f09ac3ae804510f2214c5c7838f17020a9c1b5824506860cf45f84d3d84c634f27d7c361080238827d6c17503493e7e2ee80e30a1e15d460c4f9d82ea2c3a7b9c74d0cfd32ae23c8caa9beb01047b94bdb8d8237d238ac7850f0e134224ec5db0ede1e5c49c8a911b7a15d446a850f0eae184c49f87ef0a66250c479849d16660c8c5aa81b90c7618e404d84d517b51c3e45d850286bb1c3c266871486ab0d54043835c9c9b1d5c7264d8b8ebe362a306c5150c193ac63598eb0995700b46554f858eb63e7a7b9c5871f393d8e3ab8f729ca71abc7b144859ca612126f2c0e51bc933e63ab8cf882270ec40894e878e9a3e121a9c3ab06a539f62ba8e869943002c73e439f87620e7a493c3e1124d2dce1ba8ca094d72dcc5354df5876637d26dac6bb1b6936be3b98dae992f1c0464b4c99869e3262465c6af11953eae1d98ebe87231d641c842618766098230fc3bd0c3d34c632c8d30966302145984fa99e9228427d3c7031ac535466a889ac99671e146594cbd8cbe32f2788c78b1e21325e1298c969f4b069c0d0807702e2003a7d1c1ef0fc5141e03a85069f4308a41464ce986c2037c674838c9d431934287848b0aee117434a8ea10a6d3e7e2bb848b0a1e1934357845d0cde23ec48188d51156294c2af84ab0a6e03f401b80d102b52dd63198532852301445ba82c5064a0a427cec50103d612b466bccd702753e6e78381289f33029c0314ab181a22ac27cbc2d907b5097e4cf8a1d0466097c1b08217071a21c41e588fd17de3c34337866d01b6119a771c4710aa13b561fa8b44857f3b8c15f464980ba057c262864902b5362e1c68ed510ea157c45b8d8a9f2b0dec1bc80e11af91fce3f988e89e4f1dd41fa8f268acf09ac2b34f9394aa1e6a7c8c08500ae04a40ae4f8f8bde17dc2684ddb88c2092c33745678d66376a17cc5db182d0bc632686af0cd901ce03980090066009c17c82f105f60f5c05984f9032a05f22b1c5670ac613022e1c1d30b8618aa6f7c6131bdd381e1418e069f1b105c1b783a09933095464c4de18c26183c6f04b738d922dca703c6bd1c0d3e2e6e88a7e8ae31d441cd85709f13078471742e585ca0c22746c6a70d521d3c0658ab29c9319643518bab099a1b7472445ab8cb216ac24a86a317561b9c36e867f08fa3a3263bc4570dde14ea25bcc4318ee022a160c4b700c20b027c3c36f04fe108c1d04f858a9a153c01880c3001d3e0e6f98d051f03132c2dd8dd99dde37642a64f7f8cc209f43524ced8d5e33b25f2c00d17c933de357864d19ed37d66fa876a9efb14040f786409ef7140431f4f7987c605c40d24baf8d5e19345d74f779e163ad27bac45b08c228ca7b9c61316661cec2ad41cf874a073c1d047458abe230c3a24f7180520aea7b7c8c312053db6124837e9ed71cc43ca4f638bb63d8c4654e738bc6079c7394c3b946a292461d4f4d96de11f47a6865b1ed318047b3c5f309a13d962a8854f08ae17343358f6392021e6a7b0c5510a9e13b42414e739ce61902216c27f085a0e827afc2bd004e0b0a7aec6a90d4e1c9c7904be586e22f927a7c25505892e961b88ba49e9b2dbc07a874d0aa53d1e377867e9e5b3d345f34c018b060d8c60040c981923cb2600c0df0bb63d1a1a9c36f082e0f841d183a104fe09ec7a7834d06a6) (ReplayFast.packedGroup 6 0xbbe1a78b2e84bf319c4cd41db8c0213e2030c3e306ea0b54030859d201a1d241ed874d07aa21441108303202e072c787830b083a0bbc0ca81910aaa115c0ed800b16723b9c80486ef04660fcc809825f084e266c6908e931431097e030837520260b541f1859d201a1d241ea874d0606076c4288221202e0f6c0e58f0f061610741778541089a06540c8855508ae002c59c8ee720121bbc11983f3093614a43e982031c4a266c690825f1d26402a2a0c44d0a821f4c10181f908460efa2a0cb3b084e07fc1df441d8d7e221c35242ef85aa0dd41f180610b3a40343a483d50606405c1ed81cb1e1e0c2c377874d03b6002c59c8ee707e60bbc20e842720450bbe1ba80610b3a40343a482d507c60f54181874d03b6266c030859d00162ce41ba9013202e40343a482d507c60f541ed81cb06063b9c3a681db10a23c3c185854505de3d5c317902520121bbc1f9849b0a52150420b8af100b24082812c5fb0c953d5e0558f568a8315045129011944e407c4ee42ef87c601842ce900d06ea0b543a483d50606151480b83db03963c3c18586ef10a208843a681db00162ce4773901317be13ac26886dd2022130c35586ad1eae141c2a083f3093614a465c82ef20421074811c99b143e281c4ee8a191382346c3ad8295120940864cd825f2042289212fc9c5143a282c4b68a230ebe09ac326810704bd40865038a110ede2ccc4a9894b10da23f452487930b9a069c06890211a362862810ca1717de26fa7abc3f30a522cec7ab88e1140e18c42fd8f2b1e9240844ce899f13163b944ab5021944e289480fca1f203b3b1c4e05011896a1a9424c4f0f8b3a2bac193808b015202c42a28bdf898e130435f849890a30f8c030859d201a1d341ba82d50e920f5418181db07b6072c80b83051e1e08c45758177011602a4058885116061afc24c84c10a8b15142a181a690a30e4c65c82ef077d076e16a83751d12093c61882b10461018616a83e306ea01842cd88510e9a1d241ea83db0606072c0ed824f18620d3c787808a83b70f8c0058b3905aa0dd4030859b10a21d241ea83031dce0f6c0e5874d0bf6405c80987c917be076a773c253088e0c325efc37505aa0f541ed81cb0c5e2f7c57583270c9602c40454bdf85aa0dd4185830504422bf20edc5fb0b361b3480487c90ed618bc7a4899b144e28944f68a071432287c763848b048627041da842312d207e42bf80450c96069c27d80d1095a2f7c1c04061a02e404c1ba82d500162ce41f1806101e21684428874d0e920f541ed83030396076c499830b060a1bbc2238233044215047738b3b184a173430084d12022402451290198f362514436837906c22ffc4de4ee78b422bf4366876b07761f4a499c1cb15d60c9c04580a902ae057c1ca8cb883b70c0c16a83e318620e7c1a78b3b14c501861f1800b167201845b98c8306ea405c16a83d301921d240b7900d03b601ec3c4876d202627744998ee720312e8e1298709174540665088a272032406e20089c0a03310f44448a91201f2ccc5034ee78752088418686ef142228945bf89689267404c03083e319060b541e98749201a002c59c8b7302de076c4ee807b0eda0ce44998c3106160c1406884470466284451289691432403c7dd881c83b72c0449981910ece1152030c2d500c205dc4ee83e306060b540ed830d0466018419c83f3202e404c7738427087a222c1e58379202b0d844e04ee787e6284421e88891522281c687ca27054e28920edc06105aa05dc80983e303b624ac3e942a78ede2cca0edc00b1672111c030830315d6343c0e5832701160d3c16a817706720fcc80b82a701a23b9c80a81da9dcf275c77389d4a02f146c2c6900ca02b10f4446881f201f266c4b48f2f13d93b9e4b489c113ba041c2be81ed0ebe2aea687c2d500162ce41f181a3123a19ee30084d0888f1c0480742a785aa01841938aeb06720c0c1f9800b16720f8c0d3819d0c02072c2688a6301161c043d4834f133628644e08ff71e95076e506899513763fdc4eb406586c22f8a030c30307e60dd416a800b16720f8c10b8061088e019418583050cf6088411386cd2022134430084ef202a13ac043808501663bf468783db0ea62bf40c8850d0a36109c2aa8a070ae60754046899b142225a44f689c1020e01143af82a703b6099c7734d0f86ea1d243c4900d0aa610dc2c687691a1e0e9280acaf116762bf41e681a3038a084a57ec753042a2bf2808c78b0dba1d4c57ec6ab0a361252181c2d500162ce41f1837500f601d42688af11676198c48e878b0396238421b8f0f066a0c0c376444785aa002c59c83e306ea093c6188cb700f61344331891d1e1e4042030c2d500162ce41f18447049e30c465b807b00c2134457e891d2023072c0454447a0260b541f184470a8324ac20b87d2888f002c032901305aa0f8c2a083bf088e4042809c00b16720f8c3c186031f4e1e9a779c70309a1389616a83e306ea00344968ab30846088465b808a8a833bd424a876b001601941f9837505aa0f8c80987d30f122cec0468075196e088411386a70ea614f42a081a703aa40544ca8993133a262c4ab898d06c21d7c0838be31de6389280ac075034e07545038a1f13da27043ad856704d61fcc4ad501387c61134808caf100ea02cc18584eb0a11403e38484d0a01b002c59c837510a2)) (q (ReplayFast.packedGroup 6 0xe3248ec2431476346a2a2c65d0a891db619a872e8a8b094454a45319dea2c0c24a44d3839e3e1c04544b58b46164424a441d8bb6370a181c43d14962c2a180c6bf1945085611380f882a306e409b40f9890e0f8c16a84b512560c0c10a892d099a1ca40a8891d0a8a0fcc641876d00162ce4773841d09a601841ba80f90a6217f4279830d04420e841da8b7281f30b541f1800b16720c0c77384b5125624b420e8215123a0184266872902a215141f98c830e8e0dd40068233061a0c047a884f309d602a405681a701f20ed4654811d028a1dac5ef86cc8a630ce4804899b13ba085c50c89fb144e100c202853117962c542228bd501a2005406b888b034e1f7452482031eee28425e5c1d5034e03441c0886914620f343f6893f0de20aa43cb80931d9914c6005800d01f214c40ea81a68a63277458a844511160f2c47e8a4906f21e5c3a08b8b0cde14c44fd4b8b93ee037c4b2491d87c60b541818215096a24b42a283f3099a24ac394848700c20dd41828c7504420e841d48337011624740d38c2503f22dce4fd896912533bac508491d801600340a180f88a8b0f8c18182d5096a24b420e892b042a134c266848700c2002c59c8ee70e5205441f1825f123a1bbc185833913ba28644fd85450de21754459843d11160f2c1bc89278702039449a491d9336286450f8a270acf3ba468d4151882e054225ac215099a01841f1800b16720b541818ee706ea003425a8177125230c4185830518ea1bbc27582330e5205441f98af1040a02cc0d380d101f201644e0899b201228645f7886310d2290c51c8c590ce627e422e89ea82a30b541f1830302ee0c141108215061613ac63a8061001600347a28337124e3bf405981a702a203e225ac21507c60b5418184b50ace24745758b73049e1074186816f1c492dce25a899a949b2b2c51b491d9862266a2b3c4b507c60b5418183d302de2e2a25ac48707c612d42b38c830f12404225ac293090e01841f1800b16720b541818ee706160c143778233201212d450c456785260f8c0058b3905aa0c0c77383390ace0c343778a19143e270412f8bca8acf0ce41f983e300162ce416a83031dce08cc48e45418ace27b210ac3e300162ce416a83031dce13445b986630f160fcc2a0830d06161bb41198339064e333410a872f1256247650f89c1149a286210ac54105aa0f8c0058b3909a224740b782151f65333616a83e300162ce4268891d02de0c0c5c5c41d133515060058b3909a20f8c18182d5123a05bc20e899b0a82121c7738a190dde01841139009143e12d468d892b11fe3f8c513454180162ce426883e306060b5448e816f083a3b9c12f438f8486285a1c3c38f0e6e0e1a180c30504620c941ad422787c6002c59c82d506063b9c50c8061090e085418082270dde27ec4e08e1f146224fc3cd8b5d0bb614e651385078f92284225ad0191d260f3470f83810a6226da1e6c869146228e449f8b8a844f0c0c16a83e3061a088411343018a82266a10ac3e305aa08541ba8661050e08c4180800b16720c0c77385411336089c50c4215896a08540ea82d506060f8c0058b3906ea0a1c0308ee7079a2cbc4fd854105aa0dd43308287046208cc4cd8ccd12ca2ec44f444b587c60b54330828706060c2c496892b090e1e4479943cd842a12d41ba82d50cc20f8c49680610606002c59c800d0a4e1d4c2838423079a022c0d281ff01f1141e143800d1cae0e840a48126896b0b540058b3907c631d40ca9004842b0b5418183e306160a1c33084870f2201840058b39042a31d47ab84d10f161b744708d810d5612d425c8506896b0dd41f1800b16720b541818541050e198403084870f2208547ab8c7509a21e2c470830b0dba1aac25a85392016264406f8956a0170c0c1f1800b16720b54773806106ea19841438c750616134436e900a8a7315041f1800b16720b541818ee70616085463a84d10dba0dd433082870462018424385cd046614e4805ca19201627ea29cc9971322263c22e8538896b12d45978494896b0164283421587c6002c16a83750cc20a1c181830b125a24ac030800d0346069c07c901308460f3404582151b021aac1da83a5023a050424a84b50165404e1438e5702860e82806c94b0f653d5e63a860697d7037c2ed85830f26251449f886d0fde2faa53bca77026d3cce787800d0d7e1a9435386dd09261cb419a8f331cae0ed4093422780c20f8c16a8303044e08cc18581771eae0b54495833906ea27ec4ee8a2720161c5c4288c6d07e610f454c8d2ca017360435586bf092a27b459788d112d13d5e16a830307c60c2c0bb833906ea27744e08f570f120f541f98ff69f670b5418183e30616002c59c84d116e632cc5314f5793ba270451384011fed31266248862890f002c59c84871f4e2892787c3af1f19389627981a2890f121c5124d2194862a445f88b5f98661ed2428c3290e59121e16a830307c60c2c0bb830d049e0dd43c183d5064e0d6c05880a907b6072c113822100c2002c59c8ee7001a21444fd899b0f4e1f1c3028437090e134437687530e5e149c5978b5f199b25a446889ec96bf16546664b2f876a2e4a560c0d70fb129365c38ac118b121461f1800b16720b541818ee7143118be5af8e6c8a8b289c3b78a4d08790c0e0058b3907c601ec1818b728a8309f47d9441d9862) (ReplayFast.packedGroup 6 0x146c2c68ef51a6a27ac24b85871be6341430585c50b763e24816854d130203d433a8f8a8b571ae47548ef5160616aa37ec7591381188e31183af0f9e270a311c6230d723bd43e78a088c471f3c510462184663aca26dc13313ba1d5450f87590eae1f3c14987350e6e27041d78a25140e27ec06f84db1d52286412f88d106fa27b4435804f14a6368450844db8eae281c51283af0b22165450889ed0bb636ec02284db139a03f4593446f9c8e0e921caca7106f90e3e50c87fd13d9029605281a6826729d41ca87570eb21d5439b846f0936011431185290c4228144df8a0f092e164428d8b6d153603f4090838f0cce04cc815902d1c7e0dec607803108ee003c51881e903b2374432e84d1111a24fc3a986cf0f1636145ae8c5f139a1f9c2718d53122e1bf2099c755072a1884507862308de011453a87310e6e17342fd8797130204cc0ef8c10871f1d5c3aa8a050a361ccc39b838f142e0de435a8a31163624fc7734621872a188435c8c6714211886311846f093629d421c82930eae04ac3d6859b0ed60efc63386591b3a36a4518888d127e2d7462f86ef09c633fc33f803308ee281c28d8eef0c42003c1b88d8104a61d4c37389ad09a23bc42d68d868c43146c09080ed0ad6260c31085d709a21b3c6c34da98cb21d5c3d4873706f20dec52f823301a233fc7778495134a1c045d54d9d8e621cdc2e685fb0bee17bc3cb894510da0de41bd8a5f046603644b8900719fd319e311859b0e6e36745188c6706f13676237849b2006188c53a8757127e317c2e68a190dcb1ccc1218fc71635191651885cd18f5188e31187fd08dd188e50c850508de29d432c86b913f61cd439b80df19ba16144358a3114a624fc29b8b5d08ae3d1a282c755143d11be3aa8a1f0eae281c3ac83951b3a284421c829302561644237804f13d911be1df8ea91379013e35f85910ed616446d4846f0d7e013a237c59109262db435f86a90d4e1b94330800f09a211bc28284be809f124c6d4828705120e5c00788850c461914045804f0989367653a83950eae1d643d4873704860de4518888d127e2d7462f8f0b0dee40bc50089bb13ce36746c385950b5a1754682851b13e940be3ab8a070b22317c3ac89c113da361c6d486bf092617542eb89fb1306146c7fe8a9b1dea003c1cb86610d4d3c5e2498ea917220e4e1c98f16a057034406f902ca0471d5c50350198f9a28027e2c7cd137536ae69d89cc979b11d40074a758f5a22fe3e68a2491771afc4f647fd91a227ea3d6c3951421136e39a80df0b0a2f346d543959176160c4fd8a751176160c2c385730c621d5c3ac87550f520e542e684db0ffa1eb428d8a090c0625ea3fec4cf0be2408a3d6d02f2056180c5048a21203227ba26dc1ed0e6e036471087ad0ffa0dec201823d048221ac518883311e622340c7863d1aee136c6f147fd8e6e036471087ad080a22ec2c381ed0eae1d641be8d2d10d60cfc1a18b9b106623cc0c7863d09b6140c45f88bd102a1ff47e2806ca05740bc4c0897b12ee40662498d04872b1d543ac8631117615cc2c38a7503da04ac39990190a9e0e5406889b513d627bc69489cd06de1e0c3a9865913d2400c1218b1aa0331d5c7e3c51b140d0e563ab87550f523f3c2a6854f08ae034469489cd2032281c586849319e63b441ca8fc6a0331ccc39b838f142e0df44348a391bae19ba742cf0b156d35ee7778b8b81da03d40074a758f223a1245dc1ed0eae1d5409587310e6e22ec11982431af629d4815901916fe1114377888b07960dec0688b8b19fe40b280cca751af622ec11e824303da1d5c3aa9031144226ac81680d11a5227341f29018a06322ec149825f047a090c1198cff1aa33544512502b917635ec53a829f205603443ab8a071dde27ea816ca051dde27e25c5c0d117163bbc501502b83da1cdc6054a7591761cdc815829f14e940ae39b8eed11160f2c66e4d7b917607b439a85cd205a40ac06f8dab11a61fbc44987f111e204f431d829f1af540b645d81ed0e6e0364816502b83da1734815873115421e5c3d68a4ea05b302c1bd829f205922ee0f688bb1a5940ae8158a24a05f270c4db860312e540b64358a3111e6223431d8d7b8f5a110a696c737100734b4222470f9006135c387863e917735ec45d502b93f640a630189829af707b439b837910d628c4479888d14ae1eb426bc63b09ae18fa45dc343067a07b43ab87590e6e0de44358a31173623cc4468a57080a1eb468e88030c7e205445d85031e2601140698d7aa04f1e0c3d3502393fa3da44c250218bfe134280cc7831aa21e9a80bc3fb087d404e1b783a494f319843a684930b162c3453c8d050b763a1a76cc4571db1404622e8ba6a0171b041de8aa299f7184c67d500587661daa7f8c4590a653fb61008cac9fc716647604e11820e3842158c2b106093ece2ce8dc69eaf122c2ad4b6987e62da27a8cde712953d1603b81a4981317346044f33875a080422a4ee99fda0e02773c5cd18bd087e328821e9d5b08a41454a999532338421e4e5781fa15823fcc23d0701011e02387f90fc5389619f8eec999b07bc3f34cbf84d60e1a618c3691fe12f7e7db8eb49797184c5998ead0c752ce612182a4952b02dc1c642b5806e3b042b9813b01fa0ad251dc361080232fa496c89906760d0440242bd87660af2495c36d01fe)))) (q (q (q (ReplayFast.packedGroup 6 0x29d61b78b2c900f0f341bc47ad8f120dbc3a94621801a0492229c2ab06f106f67dd888a82671eb40998a751fea1d7450f8f470e621cdc53a8133037a18843d68453158a3374518893f0f2a1bbc4358a530e6a1b043b5857318f22e9c22b8b191432201c4f644539fea1d742298edb0f921dac3608a0e94eb3d1c095863116e61eb431081bd1b3a270477a875d138b1b0450f483d837204ea3d6c1331e962f6c3e4812b1e8e2dcc7a38bdb0f9218840de812b1d1220f424b8a1113da3e2c0f685870b1a146c54d87ad1f8e03f440e80d1026d26fe5e88a2288a727143ae875f1446114c505483d9f561b041418a748c4304cc29c8f470c423bac4fd46219e8e18840de899b1b3a270477a875d0d5a287c32286b914311886310850717b518867a389bf026618847a5899b0f2218c479f81ed0d5a06f439b89ed008a161c60580d10f5a1ae441e825f10d621a45188b9b0fda223409d82a5188e10fa411c26307e60e9a3d6c731092e3e2c6f988231ddd18860998f4b1e8e26fc4cd81bd0f2218c479f8ef50a621dac2b9838302563e2c50389ed14ea01141318621200620f412f87ac97a31d6c50549bf837a04cc09589bf1ed614a45e88a270f922dca5e8d01117a228a27b5c133158a2c0c35686c50d7e3d1c5ed87c9132a3dac3228a0ca0231f1c3e48a12a00f03241eb49bf9e8e401c35686c50d7e1e4431889bf1e7d401e3c88631037a2c0c79f4c798b2a168c63c4d2d84420a2a403c58520211d862e685548c4307b439b8c0b01a6036c09986670cb218843538343067e0cf41318807046608d47db80070ec21f8a403c7371816036c399873106f221ac4348a31173624fc09d87950f2e37342ef85d1100e1b5448a46458e621cdc1218644937f1cc439b8a1904be3e2c322c3790c8a26fa310c73103da2dfc3108d2c9f8f1cc439b8fb18796292474f4f8b943e3e263ad8a069ed7283c3ad8a00954f07b4553843e9dcf27043ae8a1e9db716342cd8c7994021d7c4dd43858a363ec42b642ab9882316c4c441bd97b604ac3e387c91dce04cc7a58bdb0f9228440de83b305261d9c398873703da3d1c15589c114321d743af8a1f140e146c1c2837b06f23a7c06880db01a608ec4a289431dde1f643ee889311e61734776843f1c023c1418b88050b0e02744f6863d092631e21c2c9c10ebe281c28d875d143e04ac3988a31070a24fc4f6879709261734759ce511ddd3a3676d856885573d1c0f681bd07660a4c3b287670e6e27043ae875f140e0aac2c3838506f60de47468eb301a2036c4a289431dde224c47985cd087e38047be831701063a64430823906890aae50f89ed1b1a0aac5b84f4797b61f1c51241bd97b61f243e381bd1e7f04ac773cb73144906f60998f4b037a266a643c827190d06f65ed87c9037a2842759c73706f208cc3988e9f0f2a391e3a686ef0d0106f65ed87cb02560efc1c187c70e6207b47238a25107a21ac51881bd1736223449f80450b0e35dc222843f0f2e04ec19e85df0ba206e47428a18907b1cdc372c25f06f106f65ed87c703da28943b381330e6221ac51888f3111a24fc6bb8445087e1e5c19e85cd0bbe174450c8f0b0fc2226455b88bd037a140c31f857d107a1ac43724e4783da0e0c5ed87650ece1f1c09987310e6e391c1bd837901a2036c0698233046a371c51289ed008a161c746833d0686001c74c8761092e287c3ad8a070a363bbc2b488238b9a182c55047618d1233fc3b086ef020a3dac411813a9d1b1cdc1bc82330e622dfc77686ef11161a04524874d1d3d391e33381ed0e6221ac5188b9b111a24fc222833f1eaa1e543cb86ef0b9a177c2e889150d9e36a44f68f1301a2153c2aa851d1b5711dc2684da988e23dcc7e743858b0e07b44358a311736223449f8eed087e0e1442f8041027536861f686030f4e11bc2a6870b0905304e3988c128ffb146c3fe4a73927e29ca51eca3d06f10ac6391865f05b20ac4352417f833a069c2e0817e9b3b27043af8a069b0f2d5c2b54c7580f60c1463a802f034d319e28d8196981f1c246074c1181ea11e42aa4c0f84b611ec3434bdb8266289a57acc5709a129e663684d09457115c2aa48cd9e1608ec12646238d7a29e2237c54d0062153a099c6fd0eaa287c31181330eae04ac2378591096a264c1d986c105063a32237cc0f01be2f6c14186c1076628ac3118573025623342ca846f12ba273453c8af51f52332c79f8a50919b037c31185730eae1cd43988a01119a2822607c623204616344fd4bdb9456188c2b981330eae1cd43988993132a26742c6899101be2332515c6230eae04ac3c88a2b07661b041418a7513f6281c5088ccb08de07b46d54af581be1cd439b83fb14a2388443589e7141a294c808446f85060ecc5ed86c106de3e1c790846e94f3196466f8a6b058129d62c685311d1928ae099899a944302ac05882c28c471d644e08755143e04cc26dcfab1335114e3608ef48267188c26d81330526114c4ee875913821d5c50383af1dea2864356825f137e173439b886790ce0de24dfc58d0a361ccc39b8eef0a9a034422b8af4872f29e42498396922f1afc58144538266332a226c453089a0e8a3fec58b1455188e311813313b91eb643487ed05490e5e54d83970d4d188e26d85290eae1d643aa87a902561cc431186fd0fa20ebc2d58a05141e) (ReplayFast.packedGroup 6 0x33c6d88c209fc7278c7628e4913ed3f1e4f289f31d5e280c724c6b91c913e8e0f3833f047a111458a8889111622440708a91079623cc52f863f169e24d42808d1c9f3b143c6584f8b8a3a3e726acc171033902ee11e833f10c6222452f8381087a02ec1b280e51ab13d765848b5d04861b542e88ee78bbe2452762c23d0d6a37066e086f90e82201a01ec03d1269347e19f8d1e97cf038c3b78c350e862f9a71dc23d1c7511ee23d80349cd31dbc2ed8797128a21b449c8a9106f20e0405d836501ca1f643ee88051a3a185c6134e3b84e22b2c6a94e1d834e00d4302847e9b7f0a2421183a89b6b1dec1b183fb078a21fc43d887d146222244a583791b0a10fc6998fb71f4536c60a98d8783fe2ba20d9c1b31b6135a61b985230242361c06747818f0238ea4abc66112ad1a76090869d12b934ae0b880ce99ab04742c78e39001d29ae3a7828314d63742658c0e31c3931fe05c8ed898271c2c1874bcd8b9a31fa5dfc0ef009607fc0ab4b1787620a0c1d348af88fa22ba555c80d095925b6141834a8e630a0c1a582c28cdb1e1c31287c48b571e246f8450588fa096c342444d841607ec04541339b7e19b2011c0230266141479a405990721134621805902b904ce09980230f9616ac555902a8b57008c2d581330f9625b43e787d10e622c5c79a8969144a284450c875913823eac8088cf3133627ec6a089ec9723057c2a880291ec12e3608e8b26962f408c79a45ab82661f2c4b687d11d5216ac555c59912d116ae75486b9165e3fd42d58fc692db0eec1d7896c8e6f03bc6b446bd84ae2c5a229c6bd0b2e124c02e8b9119aa130c13e81171799008e2298ee70046114c6ce86c1177e3ffa38ac15902be046c65846fd877a3f8a322c3bd12d111b60ff808a8047114c773846d0e66008a236c46d0046114c4cd85071ffe36743e386fd0e62286451289ed200619146a089fa8dfb1cdc35c86590f92284451289c118262514449886d1c020dec1bc8a5f01a208cc4d686810d061c0438a8343067a1f8c4028fb70dfa03544fd8db513051c5639b8a5f135a1ae432c837904661a0438486ef0d0638045558b8d087a11144c189cd0e2a0fcc1fe81ef044e0f8c4028df10dfa003c23e89fa98271cc46954aab83ce2aac6094db59dde35f62f98daa88db114c773802308a63ffc6ce846d09261afc2cc86a70d521d343df856888db008c2298d9d1ffe141c23687a90e621cdc7aa825f06f228c449f8d2b98261e5c4c185cd0bb634ac4fd446d8d7e124c65e86591b6a08ac1108d710d0611b42684c698c063b125a5c7871b55259e077800e92af0a1c35344538046114c4ab8fff0b3240bc4b2495792ae3e2a217c42f1899258e12c80710069255e7ff82830d820ecc7d58ff91eb9114e01187c900461ea42298f4b1f161f1c6be895712ca258c24b49658b320ed473449638f8e3e2c6be8957076a04742cc87370ed639a425c815b02ba03440ea837b1462223421f83f307460e9c3a883711ba215ac14680ef0c4e0846043821092af04cc398873712ae258c4b3896b12ca31a435883790c8a28c45a5895e9afb3e2c7ff83b50b3234d424b8e6898f725246d54b4b8bb631ea399c7a91e951bf639b837b06f2007406b8d7c88a71bf435c8b4b1ffe1afc01187a908a61d8c35c86ad14221cc439b8f551432097c399837908ae28c449f8c130f2e260c2e68ec496971f1c01147338e661cdc5a55035a06a15d42c089e4a06b27cc2bd89e2a06703bc798c04b02bd2b9e02c8ae69db307747984c1d80b2022a573c1ff02bd1bf601187c715ce1bf47ff83b51546114e50884531336286439ac9fb1d5e27b2229c45313391bf63d48fff076a3aa455185730cb21cd439887371eaa284437e89fa95cf3ffc1da8ae68dfb176c3cb8945127e21b43f783791db214ca011c0230dfa289a597cc1d0eb21d5c4dc496d92da1d644ac4023965e008a535c6bd14d53dae0288d2502b62bac01782ba965f3dac7ff90330c8f169c7d5811d076639d48028497178e15bc3a88647165e0adc0ae50338b4e3eac4df4f6b876604cc7b58fff0b3240c608e8c1f205f4014816c6c10d96125a7b5c3b3137e1b041418ff51f563fe462ec6a70d521d3c1d083351e41303621e8c0d0541013e131848918b9008e5138755143e266c0118f6b1ffe169c3ab8a071d52013c80887330e6e400c816824306f227ec4348a390cde11744f6502d80463dac7ff85a71d522862808c11d20223bd27fac96d0eae258234ec69d183d008e01187d288a71ccc39b89fd143627bc121845d0d6a2d2a011c023143e1d5451340239fea1e447b58fff2056166408e876b183e1a7459783a720261d446e889cd0ad62d5c0e984350c56021c2dd8d250422332c513873701de05640ad81d50046405c0d2888b07da0f2c229502b940e1d5c51350118a363a5471c869d1ba22cba7facf6b02663fd475486b90b563f1c7ffc13312d13fd67fa89bf0b32047469a8497183d26fe4df87550eae28127fac96d0eaa259a7e3c5a91ff239222d5cea90b4216aa6d0c51b1b413dae09983b512d13d7e0ec8e988d571c8c32f86aa9e8f0a0c7af8dd09e7f1e144a44edb8f0e36ac3414c79834206940e180a3042530461f383d697b7146c2c58ffe8b1316246d58e3e97a3140c31c4b738cba1d4a596c4770e121a1a562c6011821)) (q (ReplayFast.packedGroup 6 0x39f2572c57301f2271c07e8115028a053461c800f11ae01dc12d8d3f1875271e1b790131a060e8a4d1c36f067e08f47368ccf07e60e8c1d080fd04c62b9461c403d97a616a42b9838302560ed42cc85a1184a26444fc89fd13c6184c24586b31e3e243c4bc87190e3a00f44d1903f0b9a30844e68d1512a6224c4368881138d30861b78d87184140fe3b7861318be2a84752894303ba07bc734c8f3156e13f431c403d8c261dbc19f823d124e101401e855b0ac21d0c28b810d06f22054518893f1d6900f611e88df11ae21b44298a4914be0aa401e8eb495cb2b941514bd38a5216645e985730b3216a4734849d144939a64f28a09140a1dbc2ed8c5f1272251449f89431522224c3f788f31eb232147be8e69100a1f8c11a82411f6e2b042898bf6817702ec5134e6d9112223446a884f18720a8c07e8263202502ee4cd877f017641342b983b50b323fd44bd8e6d03ce038c7ffcd2913993fd63098f418a1e32c44c14e6d8f0625ec0f385dd01c62fa4445843f207e0fcc726c3e520a12fa61e58a3517d102ee05d904c984b16844f940bb8b321dfc05d4927867e3ffa05dc573070604ac05d89cd140e14a473640bb876a0dbc1f3878316864144211808b011a0fcc2b98927140a30943098f411fea02ea493c3b506de0f9c3c18b4320a2108c045808d07e63934173833f087a2a64444888b0e3a2a441e58a5f0e7a2d3c5998617124d41461b783d50742413e1958fa09c9b0f9c726504d8b4227ea612c52906de1e0c5a18573135628141da85a901f22cf4309850f13d60a3404583a501fa04540a28b55184a235c2e685f50c0a28d429384d10a661d4c22e865b142d412e16c86ec9c9b1e0c1da8a07135a143c309836f0ae603e459e88e1051a02341d083a51c9a0fcc07e81450e3a2d5461288d711aa2a042e68a3511da253431c863b0a662ccc26a81dd1c7941267f0863b0c72350c04d81f0a08f10f421f834303e5398e28b8e631a3930861f18c20a08b07d40ce4fe38ef60d8c80b8d4b035607cc1fd809908793f1e7f18fc6a08726042458976a07f25ec4d281e71f3940be21183a706560f52807c44309ae18fc1a18d1898ab05c462a808a9fc70ea411483d49f8f0ea41ea832b051938be0f38e2e9f3b0cfc2224f7b887a10fc19f81e712e12f4e5e9899c9ebb184c5044c4f8bba038c62740a587620dbc8098d8709a605140524d8390f6299c1e283c70c9e0fdc6c182ca9dd307947bd4e45868634720ebc1d703c61f8a3c0cfb70f01390e1f28d489ab303943ee489f913e2122642c4051bfd31fe3098e42924f26943f1823d124e297a631c36702191e0677483788a7b17c42ff853d0f01308610a8db11842069c03b800e938f271c1b1877b07f6405c1388a51078a10f41208c7e8b9f117447e8a350486173a62ecc8514a12ee676c843c8b9f19bc5918bb90c9e19442e74b2388ba23f451a8c6317692a0e212808b009602846ac800e930b184c287849d130a27bc50d81e70bba1174722863a93eb184c6808a8316a91dfe4d7877e90a31a9c354865f10a126be1d882831ff21b0462e477f8b3226bc4ee85a11ff216a42b9877f133e282c4f889ff130e143c0718b23207d1dfe2d08ff90b5215cc3bf8a01132a279c4fa897d0a1e038c5918e4914192c8e121845d16451dfe2d08ff90b5215cc7ae877f1f8e184c24e8f1f12f11dfe2b985a11eba16a41c1812b208640bc3bf89cd07ca3f8c4f989e312f23e744d14fe39fc6403a821ca09208627f23bfc5a11ff216a472489fb0b5215cc807877f1412410e5b38984a01f27945b389768eff04ac1c185730b5216847ae902f139a41048018fe30efe0fcc22e824320762d34807477f8f060ed41b785a11ff216a464183a307aa0f5c08a8119028a05340be8b77001e132c3bf847f126d41065018b6712fd3f8e4d68a0713063e763098fa29ebb264c4c8896f16cf184c7ce49af8b423fe42d483b50ae604ac5b389dd144e28444d7876f17a63f1c24e8fe313460f8c4e6836307f634544a9894b10da220452483791eba2d425e9c993093a26424d7c383133640dc1b783e707c628245e989ae96cf2d9c513503f9c9228725b3cb671421364e4588d851482364a81ecfe111621ec281dc953129621b447e8f00a0732b2c1384b6796ce2772735c50f1296254451a88c31cd52d9e4cd85a10ae60e0c0958b67206f2734817ca071cdb0d8c3bd86131a2a254c4a8889310da22044618d85202e06ac0f789fb07b22d5440b8e6d14a1361e0a58d8696cf0ed42d0857316ce281c72f8a25135a408e3c1836f042a23846d8807503fe30940ce85f50c0a05c429387818f02134272fc61306de0b9c19f8bd31cbe0fcc7ffc43d11123fd64458a9107962d3c52f4bd38c2627f47a088891116235454883cb16aa297c07e8bd3169d3d0619f8613087a11141f981ef074602ec07e8f409cbf1e0c1b78df118220e841ea81751bda149c3c04b6786de16847fc85a9076a1e443b78fc7093a3f8c4d182151b6230845b3800f1112222c03b8a9114920a9c3cb83f30b9a0e8c0a581a69b6303a44b34b67842a16843b7879106de0ed4610800f002201dc6d883f307460e8408c814b029a0a2404581a7011a173462b8d1d0f2e181c49a894509da21b45b380349b631dbc153843f129607545248e5f034d30861b7811502e2) (ReplayFast.packedGroup 6 0x397c4d642118d7e0ed401e811d0d3a2c944e88ca51a4a0e9c1d2901307e61d444e6856b0ef6182c3da895311262da200dc425143e0ed410884b9003627ec2ba8ff480371e0c4bd89f303ce038c2ee8d1f003639344d24211939a27ec1088a0689731e0c1da83e720a20fcc25c80d101de03a44ea8a83958626b225cc3b506de1e0c1f38b4320a2108c04581ff0ed61ab4541815f152626b401b888d067e08f442782a8884b0ed43b5811d084a1af459289cd01a2125c25c815d03aa34a2592c3b51627047460f497590da224c4ba897a958708540074a8387da0dbc3c1821516862cf4828808b03fe2a0c0af4a93935a354c4e6878307ce41441f98cce93ef21b4747855093e30b1c11845c983721572293c5c90a4d276e4cf894493ab08f45898cce93a3047478d800e9363267c4a28bce933f21b44498974930b170c1eb498182de41124bac1d70f031e041b38f0283af36140eb843f1c8a11124b1c5e31fdd20be26b8a2d156d1af608e8c1f095e056c35e84969033047428d8dd11cc20e8a3bfc36f023a146c809800f045a2a3a36dc64d0d62344a212c36f023a307c4e390130746125c006800b050a10940458c1d1bf51af60298dd08ba70dbc0ad8159205e029c04544af823a056c0ac80a715d1110630183ed196a1e9a21ac11d0869019e2bd8066886b2a6c28d84970ad6153c2a885bb096618ac0e38156813b027431f435988e600d2193c3430fc50b0e1b78fc68037079c1f98425084610fc045888911160234548882f0796063c1bd838100361cf45a789351eb2185c3f142119a2a254c449886d202e36146428c5d04e1058e81c9016807b00f4513414581de03a457d800e816b145c05b855e814b093c17782ba807b28442d085a90b3200f41d8877f0ae602940a28afb016a276c4ea89d113a6184c6d8848b02c625d205ac5a10ae604346d8814a814b277405a85a10b3200f43bf8573014a084407e85a10b520a4c2b9810d1fea278c0b0897882973fd44fd40a58efe287c05a85a1007a04344fd8613029a052c08c811501fa16a41d8857316aa235c46d8a81146a22dc4a68d15139a0dbc7c3808b014a2e941d08263093a27b42878baf001e289450c83e700e2258c5e681a6814b04641d8857301fa184c5aa8a81129a34544e68f870116023446f88930a1e05342d483f3073a2ccc3db87770ef21c743b182c30672343c4f683e70916029422085cd03ba3994189c4fd156d02d605a89dc82c7038c70c40b5807a1dfc0b180b507620dcc1d183f30b4215cc4d8810d8b32281a05ac3b106e60e8c1f983a504fe02d400485a10b5216642b9838302562b940c2808b02aa06a4212816d006e0ab415b89cd019e1dec3a6850d19860c4c4fc89eb140a0d8c4fa86131a2a04344a9894b1cd62064440883719ea1b6c1e14313939a16a42cc83630ef615cc18986131a2a252c4a88837118619342ad848b13d10c4e2b98c2513ca280c32686af08ba20dc53388a5129623242578b750f69058e01e83b115f616842cc877f0ae60c9c007805102c608464fc8a0516ce26020b1c327007a0ec457d838302aa261410883a7074609fc3a7835f001e27341fd877b03aa16842d485990ae604ac00889f106b2272432683131a2a252c41b850f13c6058c4bc43138ae616642d089c90c9a27343bd85a9184a27942e9897b0c1e185c07185dd133e2ef411d88c911a621ec5338893106a144c189818e86b31b1c16280ad0fa61af41ac4211838a084421a4985807a0ec40aa832715f61dfc1b783a315d22bac051800f07e616842d485990ae627c401a82c50d8e11fc26584cd0a4e19943a98783140e26144fd49f18b4215cc1198259133e26c64fd86131362260a4e4d04113ed267e2d48599184a27944bd8a030d5e11745de864d1a2d0c9e01e83b115f60c9c421c051001d0c9e01e83b115ca05546c381f513e21d8c1934823887e10f404c833b03e5061657281848e7f1f644218272837f2a440df45e181d2003a2e9c5d31392267c47645d393e62a4c4bd41bf91aa241c2ad873b0e7e1ed44118694830b07d404541618916184c2b08a81129a05820b1c1e70c26122c3bd83fb1a2a0d8c561895312a2253c2f085d31126220446188f3116e11041e285610ab63ba40b180bd0e7e0434409881711320f6438c83150d2d05860f386130916158446f88d511da3adc774863b09ae05842028b2482c321b444987b5169e1edc22087770e3a132455b88b310c206fc0b08345030a0dfc11c82470fb9019e0f386130916019c4a989511126230c479843f190a15842ad8ee91cc5019e0f3861309162f9c2b08c290ab63d8c39d8517080a100c6de810d0e32204c40b882711320f640b585e100ce135c0c6883511ed2f9e0f3861311be235444988ed087e321475b8ee909ae2c962018ab71c7a1c646de4ae580ae07fc0aa499f9522267a236c1f508d9288e4a5864d106d27c659283a6864f0dbc1cc8435064e0b0a3d5c7390f561a4a4d8c5dd03ce2b0c39d8cb0933f1dec69c403d93ba00f450849878ca61c6441b900c924b179c5f340bb9c1e09c201ec77f0ae602ec01e899f1452288c1da85990b52168450589f113fe143c24586b31d5e176c50e8ea517a6261c4d889cd0eea0d8c5848e7d124a24fc07280d70fde3fc45fc49b1933e15cc4d18ae513612f4e0718f9f0e7a))) (q (q (ReplayFast.packedGroup 6 0x17d4007852f86ee05c47cb84d082931004493878307ce259c65387030b0226b410a89ed04be003c50c852f02911c0e4b38ca70aae1e0c1f384011876085465889ed04be003c50c8693029303bc0a48a1e87171e0c1f3838b0b9a1e9c610870b0e0605d4268438b80a601dc07783e70c7618e40ea84fb034e057c30285f5165613420a4ccf3130a052403b878307ce069c0ce86050bea2d5c0b784d10e060b6432f830b0dda298c38b83d50f6e2a1c1c54cb18802126c8018a1908ba173c4458871114a23bc4a58c5917e223a43da87b704ce1ddc3bc8b0d0c6d329665289ac994f30ec652c215001e31763c183e71a9217d4302807704b62e5c2684c3b8802249c4d64b5980362702595cb9700661d942634aab8a263062430c26b194d0d160418861068929360718a23949a10fa221cadd0066130a122c24514450e2e1af875116b20e2a14dc6350c66110c1a1829b15552a4e1b0840117e203f40858159152607541a18442961b1764458452f8d6231643268871079623f45f7852f0cdd1a4e200826b0d623164326887110ea21dc5218873146a23f445b88f31112253468d866f0d2a1a4c59586d108c637824c2c885161a2d5c3a88984984303bc7a2414b80a6052a04bc0970c81259e074896696571ed43db873b0eee1de438e900f03ba2caa60fc34303c6110a602cd5511160f2c5f3c0e3146d2f360ee8ccc96cf16845b34b759b56154a5b4c02d09052d9e508899b00362d9c4ee4ae38d722b8a5b3c9c11ff216a42cc89fb140e15cc5b389ed0802184c2b98dc9143e28643b18a8496cf39244f684010c26372450f496786ee045c4b3480d8ede176c76446379efa365440684ab094e0a6c27e84431c7a18dc3da4b5599c2333a21bc1c5086d2cae0f787e71c7a33d431c84d50a652c962458c591b5a31fa57ec3e713992a1635a85cf10e2252c4748a850f6d2b8e32c8db70d4e002c1108cc4813b026404e4a9387120e2c0848ede950b1c5c13186a8947b01dc70e4a2388ca19ba4fcca4315223ed24fac40107f626ca4b3c5231a551cde7b080330aa11af677088048c930b4c7d0462f9f0a287229bc7750175006e00d8a2682c3352c6bf414b88ea096c39b414581a22eda00dc01b13b900f624586af0256143c2bb845d1f0a12ac11d824b1146229446a8a351872156c29b81bb016e18ba00dc03d00363eac508801b076200f4760816100a2015c02e814515460adc15c814b022a04640a0808b1ec23e1c3a687511f72003a0a5cafb1b9e0e920a2c03d0036058402e8497164a051481a814a82c3051400d83b1007a05843248e890d7a281c34ec57b13d919261d88ec10d3a1264324903482c3051400d83b1007a259c74486bd13ea281c07e8a1f0526260c0b089ec93eb0ec40ad8afb13a303ac4e4c0f3001d19263658bfb0c9200c456e4967803600f40a2869d0297052c503469d876240c234cd02d0ed5051600d803d0d320514028805700ba259c81a869c92cf017402b805107623b0455180f112ea3d8415b82b9022a1d343a8800f09a63ee234ec03d00361a641d8869d01fa04644e4808a8d3b0ec457d8db102b2373c5744145807a006c34c83b11d82051434e8e8901e23c1c0af8a190fa607fc3bf808b0a1a3e1c50389cd0af61dec1b18d15144627aa34ec3b115ee40d20a2c03d00360ec434c814501e225d4783815f01fa1f4c0ff877f011614347c38a07139a184c5428d14828b00f400d83b115ee00f400d83b10d32051408c80fd1d82272404581ff02be281c50f861301a20ec46d8869d04f62e9405288df15020fcc4d6886d129a2864124896693933e1c4e683fb140e184c68a89f512a227e4461869d96aa1a720a2c3b1028a056a35ec3b1023a1af428d8afb01d633524bcca49161125d607883b102b6056457280511ba22ba24b3cb4f06fd1a661d886bd01d21a6240cc4710d92130a3bfc0f118091a762b0848b13c51a661d8811d0d7a2bec4b341f384e2218c518887b111a3f8a047c76f067e2c2c37c8ae30606251420284031126111404781f28ba7179c4cf894518bd02ee1b180ba8037006c50844258e7a1ce451e442392f2410c63f41bf91aa395c0df401b8fa6331c3e9801b1335019e32f904a803700f41da801b084a019c754869d076a006c551803d084a019c754836f0f06281c3098423130622ec12f81e70af611047d183f3135a0e841d183e50ba5108e1f384228ba70f5c34c8115023229fc0be4423876a0dbc3c18aa30d7e03c43018c691686153c59590270ba614742778afd073a32042684067876a2a8c03386c508461a764e683fb140e34044a9886d0973097c1384423876a2a8c03386c50d5a281c21183b50f06184c1b7825f1306079c22083f30742414413183e5135a0cfc6858f9c888310fc444888b15220f2c5a7837888470dbc3c180f107ce2d0c57390510846022a033c791076a2a8c1c186cd0cce281c03389cd07f634044a988931aa635544d68d51130610d6078844080cf04ac1e0843513da287c0338982886b1e0c1f3860318d219e43d34425876a047428d9011086a38e4075877f1031084649a8f7680371f4c4cd803d076a006c3b586bf070604ac1089035206e0ed43b586bf206a3aa421289c9097227ec30990351e8112e64f989e512ea25ec4698bbc884b0ed43b586bf206a1e441f39023140e) (ReplayFast.packedGroup 6 0x2d6400d840102a62d642008c05021a2d6405e812b00fe2bf423f40bd809e2d6408681ef00360ef43b580bd07ce260a05ec3610aae10041de812b017907be09585990b523fe4200807f139a0f9c1f2897b12e2261446a87b71c92108a03fc40106c201fa086cb590802013c1de801b021a054e2b98ebf180a16042ba83bd02a625dc73a897a82a716040a98573077a40d424c843682a70ef473a89ec821b2d642008c0516b2013c00d810d16b21004095836103de11fc218815288ff3fd44bd4431809e0ef475f849916b2006c218843780ba1b2c5fd84c509ce246c2854431886212542428a0688631e444d68487086e11fa0f7cb5906c2100402783bd003604ac2ab876b03de02f621889cd0ef602f4431888914a2405c21e80d103aa0ce40af8159056e03f438a88f510e221cc43e894d07861ecc1638c9483df013c5ac801b13060ef43b5902d1d8210040f780fd11ea21c41e585c3135a2fcc1248a188b8722ec3c8848708ff003c12a88a483df1e0c2b6856f0ea22d5c2e18c10821b10040958361021a054e4e6807f80fe18d468a810912a6224c436888114a2039423f407f8ef610041b080bd10c622244768a5104e2405c700843d01ca035c0f78ed910fe21f4439894b17e201fc51d410d9ff216a4086848502a6260a242c4010c6a042c084848512ce1ede20086350216184c2878a4311aa2a4451d8c7f16661edc13187770ef21c5c190868f1cf613fc4f58a1708ba2c3478c4485880218d408581091c92259c2008613148623545488a3b18fe1edc3478a1e82a7100431a80fd0b521e444d68487086e12140a9800e890b1b1c383825718ba1214343415381de054a37fc65b0dfe1a024d5c21904e902f63bd83610802290c43d8a9117e20f1469987b5017a16dc568498590c6222451b8e0101ae259a3efc36114d21b6223fc77b202e2ee4138426d81ae2aaa03fc07f021e09b464f415384aa014403b803502a628f2040c0d71b3101fe3f287df0fb2205c087808100fe365479d877719e9054e0a9818508fe0d1c5ec496790c6222451b8bf3087a039411c8341067628fa499c3bd1d81246e0ff8ae701d23e4245dc3bd0a46045c3b5902d0ad922c613e86a6914b0fb41de8ec100a203bc03b8f0702be056c01a81ff0252022c73a8347182611fa43ac3471fa9013e0278a1090af25444a788c3116e18f2409cb47171d1eae52a8a368ec33bbc2a88471092e37cc2b681d11d9d195e1bb87528c7b15ec359848b1df1013e02789dc8967290c5488b5f11e910d649c879680c301841f180f10ea21d2428e851f00fa003c562807709a20b641ed8933040e0c1437780330ec21e4a027c04f0fa501f603083e30ea21d2428e851f001e0f5456282d909a1013e027899a80cf0fb4278807c809f12cc0278b6700362d6403389cd08020a544a98d15140d019e21a878306c2100409586571306079c6aa87f3052a2224445826704d623dc4a98a4307962fc451b80b701a21eac2a785cd0be217fc31e8ef300cd18f630b8613021e3e5440940678f6a1edc31e87770ef21c5c033810b09fd019e268806714091eae1f287830ea2147428f81cb05b21eac6b187a68f57147481041cb87aa072c1ed465786c210045aa89711ef626940f388890c2627e422089ab04660aac5b884950cad10d61b08401086a1eaa406c4d11a5e26a23d5cb5513591c0e2778710886b1dfc21a851d1f4d1b662008d208967006c5b3804f13822cdc4c184010a36079c21f88891116290c1e58bf1146e03f4068856d0ad63bbc2a885bb0c5602140e38157005212cc03146d78cc219ca349c6c5168119ce1ba8a8e89ff1c7c458892109fe1f9a027c04f13b9195e35c86591c5a2eac37f8cfe8c6f21c44a588f511d21ecc07e82630e2e31f231accfb11e9013e027899a8717035c672404f809e2d644fd84011809072e0e5817c809f260c5ac8401009e18dc4fe876f0716309c3d9860f13fa10047638295128a2d7462f86d10bbe18d444c87f31232099c38f438b88020e2a31bc04f16b22894200880c8beb21c41e58e1e8b9f0ddc523440788020a544a98c26853716042e7404f93f6013c30986170c1e2d64200812b06c20a6c4e6877b052a254c3d985f5169230c42038b8f04ca18dc41d851315a236d231bc6d70e3e246c4908657179a090c0b145f58ef610041b08b5510e2290c1e5887d111229445f983c50786361406b82350db2215a14dc61316ce006c503878307ce10041b08b550c16259c6528a190536126c2fa8a1f1176124c4d68569042a1d346db45f584860d841358c590d6219344388875079623f445b8bef0f5614b441b429b93da090c2c0845d0d6a0a6c43888fd16463024339429b8d6a11742c084010bea184c30b8bf111d2099c2e7888b114a23bc4a5829b0c6d17d61b0860b0d1209ac62c849710e221d42b488b70a1a1ac432687ab106d013e5ac8401009e27343bd87b507170a544a9404f809e2d620a4c49515c5013e5b3801b02921c0c0278575140d013e2008c3b042a10dc12f8a19140e003c00880ef0bea126c1c5869311da287c52188d5152222ec4748c7f009e1eda2faca071432100424a900313da2c9450f85cf150a222c4388765152510de3c183e701d20ddc0b88df107b60b641698437033a068403d85f509a11c0e1f38783187608546a48c5d0c0a)) (q (ReplayFast.packedGroup 6 0x100c3b780bf0a5e07a468e8e8b0fce194c47580390a27090411a8fb7126a3a642898e0e8073037c3b7891b0c620e04431886b10d228c44368a9117361fb444687b10c3a143c2bc883b126a00e46888c0c8a5f14442ea84050806037c3b7891b0c62111458a888911162234120823515220f2c40f8e990f6233746ab89350af2239c30e40bf8a22179438c87af017d144606f876f0f2e3fbc4a2888b02cf21b46bb8cdd1ab62df205fc40508060fec06f85d30ede14bc0f48e8b100a175428888270f2e24e44a285b910da059c05f8cdc8a5f111458a888b0482208a1adc2d306b5117e297878b09a103e6512899b01f2407a0d8cd85087e06c482340f99336287c325891b144a288433389a313da1acc07c89cd1a8e0fec38540f98b0a305c2ea85e5008a174c4c180df0ede0dbc51e89ad01f2271c07e81391036207440f8a91079629246f3888d06f62d7422f8d77122a24d42ac4a2181be1dbc8048a1904be0e0451883cd0e16223449f86f10dee100c2028d771d9a1e5a4d1c5a31599192e4cd8a25143e1dbc5108667123618c44b485a70ba61dac4c186ad0d8a080c4f68a3f02b2057c07e811d006e281c2878577091630e446f88d711b6224c4408a4911523f8c5ae8797095a27342e685e50baa13ec4d189150c961b443058cf8947f174c4c18969123618c406880ef01d2003c1b88a3d135a05b410a89cd14a20fec431889110f63f8a51ec33f13aa08f41f9838107422f0c4344a219336289450f876f2012246c31889691432097c2d385d31b82260c4d6820302da05640af8115144204745034a218c9a143c7c2853713da27340298ac282db260c4b480d101de03a41c0800f10c628c410a887b111a3f8c4e6411f80a63112067c11f02da033a4ebc0910689211e58586f9127e23fc465481780ae057a139c64d0916143c1c189071522299c4eb8ced1eb20d9440b884704e5285e483864d19da2f2453349d78a1e0e0c46a81bf14ce30e430d8c6293a7169c75449878b4e3b024c2ca19130611742f38d9f14d912d628785771ead032e14186c11f56164425a8e7b10a2032c7a38ab292e317543cb49678d5e3a824adc32b170924b66268057041a057a48dc7a90a5210e408848e383d2201243eca43152230c469e87b28a4b05c463c8f79019e01ec3a485250a5d037606e887c911f148c090856a817b117405e879290cb30e4683813885f300545324111803604444ad89d713a6160c44782f913bd025e06f85830bb61c6c47781eb012e2192460c7e719ce23045e846ff8d8e1bfa447ccc7022304444fd409f9df604ea037c76f03da3a741c087ff1a3a036c6bb8343007e2224445888f16fe2a445248c5f1d6a177c77886d100de1ec4319809e916328c449f8fbc914b093449a80d31c412256121823d122904460888a1091231dbc444888b152229247f787b316ba17542f28719122a092c411470b8ede218c5188a91111a24fc3d9843f1b0a35dc5ae8c5f03b2201427186d10baa2262088c1110e1621fe7758a2490fb00e409e482387963fbc1bd85d51ab9208645b8820822304444fd47d3820e18d22f6c89111e6222454884d70bda18ea088c11114211ede66e8fe916f91de6365900482231c2c06f858303da34ec4e68779080210143db83e702211ede3bc840508020fcc38581ed1a7627342c180df0f6e04463e98be91116207447784451782044431d47d38bba260a3dbc1ed0b06037c3bf8d1f0f6e20745e080fd13820dbc1d183b313351ede3c180df07962fa466e8b7d0b9a0d7c12487a7182232040ba8d608eff27044d686058f0618141b78c1102ea29e23bcc70b03da160c06f843f1c422224445888d0e7a1d0c1b0836506ce2a441e58a35103e2ccc3da8ba716fa2f0430b80211a890af6360828305791dde32d86808e17006c4b446058c0a1c2c3d3471b87963f6234ec88915222d3a088cf050c262054088826d86ce09b234cc5af0f6917b62e185ed11c61f843bb87b50f66185c38d83d88d1b225423445c38ef2183c3da45599a3a1b443d944859c021212243c6c50d0e1a0423a8d6c890b24b4755447f94ba1be47c944378e921e343c58b7488630cf455b442381e62b22193c0d71bf20202163caf317e50a4636086611161006e00d8a2684f3224c43684450f020c9a0f7c76f0802290c548818511ea1564613407f801601fa084c76f06c230d42008987030a218c444893917e628dc0848b5d18be007406b85d50bca09345fc8219107621e451d418586c210045218a9114ce1a3451d4109880210fc41181ad1a862a1c5f8407f8d8e0ef4148401b9422006c4ee40679fce2972027c51d1c69006e3e9807f009e006c2d083bd20161a640a981ef138210041b080671306079c6aa87f31112222c4488a4315220f2c4798bf1140e184c59981090eee1de42208a370432038434e84d71465019e1de85a101e21dfc6348603030a147c65c8129010a07d478381a1033e01440334185877a1684078877f164205643a687510a3e01440ea81851546003c21f8279057208c444482c705b621ec5a889cc83df0ef42d080b180ba1b2c5fd84c508d602c20a9c6990a3639d46f98a9b1d82074431584cb0be23762086c2390fb102f605e893e80ff01fc3e940bd91fe1fbc718853280ff01fc4fd40b18a16021c0588f37144101fe4ee804f077a) (ReplayFast.packedGroup 6 0x17342fd879713b6260a030c76f11ce26b432680230f5210e400d86310a1a146c29b8a07139a28fc4c180f900c128fe3b78023133e24144a289531a363c2c2f48c271eb21bdc5188c65111a307a51ec7a908721934344802300360fcc1fd89cd06de0e8c1d08119022a413c51d8b1b0bef17bc2fb85fb16ee13443c583dc94771d343a4807d170506ee3b784010046387c14a8863128a254c5218f0b037613c2510c023142f00e44fd49c78b4e008c00d49af86c21dbc431893917e63a7c5ae82331c8d10d63b7851b135e1b642e68434935f1dbc011851b1dde04260688108934b1bbc29549878e2e098c67549858a4a259e300892d8be6117a48dc9531296224c5248ea71c02400247ac6f70b5e2ada475c05d00a23d82416c4e3105923a6358864d0cde24043cb48e78d623952335c6f70cd51386270818e8a4f033429341f983f2069a471c9af1f5501ce2658072919b039456048bb87663c8229bc0230a6d01fe12c807e89a70dbc26947af8eba1eba44dc575189d1d162ba87448e170ed438546c18d823b9236cc0230db108de35a823680e70214039429b8d6a0a6a15ac3b305690616011818480b30eb402c43978b160e5a448c3711f7121862e88ea490af0ec4496463d8eb618f205dc02301751cc61d587308fe7008c3f9429580460a523bfc3e70efd211e3ad885682a716340a941ef8eae07ba411c3e318a91f7e19f8a988f73008c55d47b780462d12302c3e70c090c9e1b383268f5f1ac443047458eae31fa385c59920211b063af8e108d1f008c76a464b8d663ac2324c75b12cd19160118ce8819f0dcc06746378b3222ea25ac75b096917d61b78b428bab167c71945d38eb62eba22fc3e308bd16163c18c108aef0eb45c6452b8d8a36a2288c65d174513c601188f48967008c474443b86de36fa203c4f116d10e1e1958eac83c7035c0a2c36706f5032e091808a807b078c222403992361f34512843b01be051401e80390ede032c4e08401146e218c5218a9114761ecc131871703e72a3450f40cb887604ac0a2803912361ea4065414592361f3401c803d0d8e246c21d80df028a16448028a2513821dbc0848a370a1a061443141458876051401c891b13da281c2d187791bd627020a2c039123610ec06f8145076628944e0876f0802384451b8a0703e6218a0a2c43b0b0a00e401e86c70cce246c1c38407140e28943b78c170bca1754288814516ba26b4377891504ae1b4434387b308ae3d42203c91b007a00e436383870876161406f83f307f6100420189cd1382281c1b7850f09160e8c07e855f11be235c43687f11bce337409c81370032101a21dc0390c8a246c01e8039130e25a21c3c5910ed500f648d87cd007909ce12489a48197032c50f41f3830a164428684b2828b1dbc778889911661edc4318a31152222347ac8559087d042620081f3146d020624588d51846285a01ec03912361ea45128a190ede00f409580df0102287c36080cb138210047088a37140e218c1e585911b2e18da040c0df0ede246c3268081138210047088a37140e218c2c887de8103193401c829312360ecc2dc838713da1614357845d1b5e10ec3dc808110d228c451c893f1196376c466866e807b1dbc50c8039123625a42d383bd1d7e287c32681091382191c2dc8145140e27b44e6850f091615dc01e8363130a1d1401b82031c81042648d89690b4e1dbc01c82930c6204242878a070fbe218c49c8a370a56317a0a2c039123625a42d383bd1d7e287c14983831f0e191c2dc900503fa281c4f686ad0aee00f4139803711920512065c3b3019516e62d187788ab30764471452f8aee2eda1c3cb0b1272290c46a8a910ede00e448d884713da168c73a8779140e27042bc810708020e1c61c868f0f6500e648d87cd0071144e2fa8c588377387c4318a431476099c2008ff70f6a1ecc1a181bb19b1144649c894511aa2a4444984b51eb21ecc21f871903d2319221dc8d30fde21b449f8cdd16fa2d745858f0b06ca0d9c125824c828b05140af4407926a02fa113c939128a2a444498c271aee361430d87e283e712cc43141b18ede219c3cb8741127e23fc337416d8dee1bc46c7416790f203f465f40dd86de0e8482883d30f1619246f640398072289205fc1d91add00e601c891b133603740b3870b19ba2df41b2823304be090467f86ef16ba251444980be82cf037c4cd87a907f6100420184050a2227344e085e50baa05b435c816711a625145ae86ef19fe2c64119845716fa2b544358a31140e2e6c44685911e2e35dc4f68d1d0b0a011440a80811a99059e449816682db266c50c825f16fa28c4446893f1aee3a1206ec99b0ede246c31889690b4e174c4c1820301ba03e45ae87970dde17340478cff13a608cc1da89c1080e2fcc56581b0811f260c4cd8a1904be023c4d6816d03e627341f182271f4903e649c89451522224c0d88c2681bb0fcc1fd8401139a27041b783b507420e8c1448287023204540459033001d00e6512899b01f2287c76389c1076a25a451080df0cce00e438589d519ba2df41b28241112202fe21f8d851aee3d7a01cc76f123618c41fd8403080a27341b785110bca175401c83430876347474587e711361c6432988eb0a26037c3b783811762218c4358a911736294c3d8861d0af22b5406e8468807314442ea85e5080a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31943d841f98b3618c4294864d0d5e108c0b6886f03b326b44c185fb03f105b6357864d0846100c202876f007601041a28d1d1ff63a742d882770799001e51080430f5207640038a03137a3f2c11b86c0800f14a4121884b108a001c0b68567846e1b044dd4237804616ba0b6c6b5008a08dc0b64007808a090c2ad886f0a2e008c2008567137226ec344806f000e174439f484b837626d2422ca07203618c436089c083b3076450c473f8c261dbc011886314622a4449f8dbd207a1b445ae41d7903e24d444681d68e5f2f5415480bf109a0f2c74e41d98ede010c011824303b21cfc4f289e71f76184c4d8888b1a1235dc6c28c850e5d1cfe121876f00861cfc50887df837a295a39fc043008a090c2ad886f0d6a1cfc5084567808a090c2ad886f0d6a159c39fc1ed17aa0d0c20184050486008c397c8b100dd159e2ad8a010ace283a0ecc1d913d919467fd899f068625142eb8e8a83b328842cd863104860e0c3b78043004614a428b8ec5008a1ad439f876d0e5e1a2407c89ad1306001c2d681f9139a0d8c0b1816504e207640f4864f0ca2218c6c185b30bd507e61f182150c8e1d2428f8b3d001e03d403b81f88e5f010c31885290e5e281a3b6c1df01b2255239fc043008a1dbc762859b04860fcc1fd89cd140e03e44d6857f10de260c10a807d0c8f191c2a7472f8afe159c50f47298b0e011440f88a71e5e2ac4255467d867e2f52241c1ed090519d67c0862a8cd717ec556864788de396a30dc401020e2d82241cd0918662e620b6c7a9165e26e40b68a0085e3146c2fd8aad1c7e11bc076800f0906374410a8e76846f01143b789b908022e0411b861b109624144a2895303b207a44fc82f11e161e5c7ac88f48c3710045c08a41087d17de2c6851b1f0516be3098d088ab7161c2bf8a0088c316bc28a855a84ef1bdc2d640818ede008c4338c5f0e86020449c41bb9d8e06ea003c6b50486219c0d88c5f06ca0d9c2308945000e224c42988491b0a09da2d8c0231d3a24d4707456784861ad428b804510de16b42b386f10046122c2d885eb0b5e156c46f8a81112621b44a68d771d3a347461345b18d6a090c0d8802310ce317c1b2836712723dd446a86190ab516b63a1880710ce1bc42d885ea8a2f1ad422d86f71d2505b620081ed0ede246c6848e5917aa1ecc307816c8a231be46cd44238df22ff21f8caff0846371a183c7831c8507f623e81fc807b0d0c01e41fd81e615520f7c6af03f902ee3b78023133e25144a98b5d0f2e175c3d984e30da222cc3c08a31111a333c48a40618ef602ea021c7a9087225a44e380611266018451084390f5225a44e380230036010c0f783071316266420086b90cb21f344ce876f135e10d46718a431522125425989870f650c1e21c80230f52006c3e6843900461ea400d89c7143e28944e080f90d7219643b78401086a0a546718945092a26945ae41ef80461ea421c801b076a274c50f404392d2008c3d4843900361f34512899b12d22884030901d0d12008c3d484390036271c1da89a31546125c3568e9513da281c24581ef008626b407c8a6f0a2e273418383f10e9a144470487010d0a11f40078891050a0b5c39786ec860f10e428b8cb5060e034419c8d2714a1145e537836f08ee145c26987290eda1ba451d83a281f31dbc07c43f1915e3744269430794de1d1c3a48cb5115e1534078800f0cf219f41f88891209e0c1a28bca6f06de11dc269874d0a221c0482545118a3a36ac2aa80f3001e144426844d38a9a19d43a944778e921e2c3c68dab0a99010e19f8ccf047a249c3ef888b111a186430d87190e3a29244278b5d05521bec0218ab683df1ab43d484390d12008c00d83f307f627341b783a30742046408a8263209e0e7c4d68a3b0bee07ba1cfc023067e08f4151884b109a241c1e586950e820de20f7c54f0a9a03c423b86751e222e0a0c3ca911fc1023e5658bf280c30184047896882cb02ec089c50d1635023e01187a9087222fc00d4061943225a451080612016287c3d48439077a271c04789c1080210d450381ef10c6222449c8a37087e317c06881d5030e17342aa8e8902b2260c2038cb9033d023e01187a90872006c14983bd0ede18c429483830b72191c80289ed140e1ab40478113139a07f45ae8c5f1e161bdc2e68165130617ac10180f112ea16b42aa8b9d080e067a0b2c76f03fa317c2e68b5d0dee3c2c58583630c9a008c2eb88b3108a0e7c47d8ddb09a608ec1268dd302ca324441d44d391f6218c615866f01a228aa1cfc87b120e2a441e185d31eb23d6a0fec3630c9a008c49c893f10f6241c5488a6711fe0f0c2e98f590a2e376c10e873e8227008c3d484390036023c7c381fd0226134c58589ad073e003c02880f302bd134e245864d0ede24e449f8907152223fc2e986911eb2309c13187190c361864269808d156e116c335408f87e60fec5d289cd06de0e8c42b81151391018650c8969144201844cd80230f5210e400d89c7143e06ec4e083b51a6e400c47389db130617ec04749db84861dbc011899f128a254c5ae85d70f661bdc7858d92811f18c44c18203011d239e1f983fb139a0dbc1d183a1023204541438289001e07f4045853781e63cc2030c96914421934344876f00461ea421c801b138e40244cd825f1d8e239c4e089ad076a28f40308b1b01f3) (ReplayFast.packedGroup 6 0x1e5108007008604ac3d4859b01761b1c80280ff0cb22dbc0c289cd13ea04b40fc851b086a25cc0b4866b087a151413e8f7f0672094436e82bf0e5907e6363865916de166c8028631092a0b5c14885fb0337003c28f8646830b1b1c32c8b6f0b361ea40c28495163e0bc20c2c2911756003c3c581f881ff001c510859b01761b1c80280430256125c0cd859b0d8e008c31885290ede0aac17c8361135e290c54884f117c6309c08180ff140a06142da861d1016239217cc59b0d8e40144e042d792e61b044bd42ab8b361b1c802901a8337166c28d8ed31be502ee510859b000e010c09584390556273417c812d07f6008c2cd876f0f5202ec35c899b130638ec07c89ad0336125428d8eef0cd603446c08c4914a1066e32c86b90b36255c5d5866b0e02147c7048cfe825b077c06c8d288177166c1fd8667092e266c50f89ed1c7626b407c80bb130605a421e8339025a281c28d8b6d1dde19ac2c48253088e0b5c64b819b061104b6359848b025905a61b183fb00461dbc444888b10f62a441e58a49078a309c5288b5d161206dc2db80d3105904b62bf804507f6008c6c2843f1a9e07542ac882702d2309c4a9895110da230c528812d0ac105a62bf83630ede182c30c902509f612b445188ad10f621b41e28a5101a605a2155ca210b36001c021812b08720aac17cc3bf1d52407c4cd42ab8b361ea41b782ab0d72196475482f1092a0e4c35342f18a361d4c3c58f8f08ed0aae2cd836f0086125c4cd8a1f13da03e402286b308ee0844503857f091604f40ec823d067e0e7c134872e8423146c5b689490b1107e628f865683d31d6443e41d7804604420d8c89310da35dc68e816d9d3a3edc0698c9a827b077c06c886f181604f412081d681bb032406e416580461f4a047c401011e295a037c1df01b2288a003c0071449018607a81a6800f286451080070b1a10d44e08a21000e163428d876f00861ea4030816d00de17dc24b8fab131e265452b8165111600ec1e58a4904223a7a037ca21000e018428d858d036201bc4f641b19442001c0b680610a3616343b7802300861ea40d887b50c1637cc24b8fab05560bc42eb896e836309243b7804312a6252c449886d149210fc74f81df06c61cfc4e6416d80c2010c2c6851b0f520fcc1fd8405080627341b7816d0bee125c3448fab03d2263c0f68587036225bc0fc82ab18de08541f18d7b04ef3f4c33d41f98b1a146c0f68587036225bc3b78fbb111623bc77681ef13120d1410a8f7d0b9a35ea0f7cb0b068225147e187e2836303642f18ddd179d05b64f6858d0a3601bc124873f0b6203640ef858d0a3601bc1248403080a1a2424b8a9b01fa05b4445881d088a04d4020834482db08ec12582490ba501be2d8864d0d5e2c6c2e681b118be115c4fb894480c31dbc021824300de01840b687df13cd05b603780610086163428d8045142205960118587090501864f6858d0086090c35a85170c621db43b780230a5205942d689cd06c6018443388070c9e19a42f5903b0d3101be121858d0ede010c01187a9080a100c0b685f7091207bc4f38fbb1362222c0378d77116107be20184050b1a146c12186b5008a28440f6872917aa24fc1a18fbc82db0fec4e6804313da1ad428b824302ca03641c083cd0de219420b2c76f1d8a0762040c5cd1635001e50c800700860204422816513ca26d44f38401046d05960b28567109e07ba0b2c55b0ede10042028403137226ec0f686131542177c2e88165049608ec410416582da07e413b4081800e1dbc021802314420594040898f13ca279c1d981ed0afa184c11b8aa107e60fec20284030bbe27341b78bd7074627ac07e864d05f229247dd8f771e16092c11d89351ba620da17cc1ed111620744778eed027604dc04e82f88103010c040824b0476212c230884f8476092c124876f0046280452b8d091116183c5248b5d1eee3c2c452484b8086156c1fd89cd140e0dbc201840507e61dbc42581e903da184c55085df0ba220864108f0b0de225144a18b7f10da23cc04e8e9890971dbc011848b0d5e28440f6861310c2243c55087190bbe20864598e8b126a1f7402080d318150206021808103de118611b8a1083df1dbc3ef8a008103010c1fd89cd06de100c20283f30ab607bc04081e902da09da0f4c995141e0ecc5eb416d83d21dbc7dd86130a022c12040c6af0c9a108c1f9840508060dbc0f7855b0a5204ac21c81f9132a269c0b683b3174a21bc04083a312fa173406483e3171631e20fcc6af09161dbc01181ed1f76184c487886111de135c31f87190a023a2a0f7c55b0ede264c50083b303da3eec1d18bd71116207407e8a051dda04ec32686af0082108c1a24165800e28844f68a0702ca07e4021824b047616c4245864d049215fc31883830ede008c29485d70e7e27341b181ef16ba1e5c78586f71ba617ac41b88d708c1175e11d824b0492077c06c843f1116174e1e58a4906f62d7478585d706ce09320fcc24900860fcc1fd89cd0b620dbc2bf859b133607641d981df01b20e841d1826301fa174c410813682cb166c3b780430b621934357842303f21db439f89cd06c605942e688668e7f166c0ec41f980860fec4e68a070afe07e42d8c59b0b5f266c7d58a1e84ef100c202876f004634740418e9d123e218c5188a91127e2d7478586f70e3e)) (q (ReplayFast.packedGroup 6 0x3644378ffb070202544358a65100a20cc479800100d2209c516816b0311023e50189b908020f3404783ed04e5089e50089bb141a10040838227167e13c2113cbf3146e092406c89a707da25f2108c00703b207e605d87790b3a03e20f7c7a30f4a14aa0ecc1690376266c02181ed0082273401c8a0680830f941f389ad0082260a0ddc0bb142106c64cf803f11ee1c3a0b4c7a901763a0a0a9c6bf072d04f65e780d918e504265658f9c81f31ea421c81d681771f3405d406f80de270205fc0d1146d02ee5128007144200ec2dc8043000e168c31889c104fa10d4503403b9442010c0118007007628944cd80bb01f225143fe886d0362281c0b6822681772d7462f86ef0b9a14aa01dc007008628842d18a251336286412f876f007627341fd836302d2116c4338d771b0a353c4318a310fce21ec49f83c516ba3c2c2d98f42807706ec4e0803b0eda07bc0ec403b837627040d880bf128a07645ae8f0b0dee194201cc3fb08c1001e003804302561ea401c80bb007604f42c6851b0f9a054c1d98ed1092e40b4084865916de08444e6877b03f22842108c6d7060504260218007017600ec09e87cd0b1a1ea40a983b30a3600e410889cd0ef604240fcca5711121b644e041098046146c4dd81f902122cd2108c9c105f201be037898283f326ec037897c827b02ec01c804303f204f4183818504210c1e0c284951c0e281c4f68a11143e295c245888911aa2a447b141f9807602ec01c8007008604f40fc8307139904b61d483cd020e0594096897c879b01bc4bd43a9937226ec1d4897283f3061424a81f904221e0c1d9836f050609847d58bd70a7a39ec1f388870f4d07e60c281f9042327045038165142107e650c83b3030a008c4f68a071422287c30986af091606fc77b412d83be03643dc41018dc60f6a05dc99b020202ec01c8007008604ac3d484390076163428d87cd042207e44e683cd13ce0d8c0968e2112ee034459a43cd8ef601140118a1103da161c80b8b99111203f45488d650ad508462c683bf04210e3e7548496807700ec00341018202266a088c0230221040602180bb0072001c09e810102c7058c4e64101871e163417c8423020104f63e68006817700e40038043017604f44e687cd060f281c2308a10827b266c01d89ed008a1f340c28023140e284430983cd047a26b4183813d20510f362948791079a26b4183876d20510f360f68f9d154e1db428085ec817700e4003804301760f344e6446194f63452088c7a90221116e1218270879b1f340b1ca1104be07b40b143a98c2603646aa869d1c4104064f4897704861db205dca210f9a06144f687830f52266c5038a11008a184c0b283cd124e270430183e70bea26b43d3862d1f163e9a01cc007008604ac3d483f307f610044e6803901761b1c080803b0f9a146c0fc8ed1092e196436b8b6f06072a3c1bb800e8203270421c802306061b1c3c1812b07660dbc1558ba51f0e40141d187cd1a1a04042b9898301fa032417380d9026e0f7440e82e107963a4437f43038f520c0a05dc043000e0fec4e6803902561ea421c80bb007616340fc83bf0f9a084675484971da107e628d858d0f060dbc5478659092e07e42fc82108177010c00383fb139a10044e083f30046285c09582ab0f9a06144cd80bb13d9010606c8d1e807310043d48039008200ec3e6815307662702020c9ed07e61004510812b00820aac4e04041880200e401187cd140e28444e083b306de09840208a1e82031e0c1d9836f074603241eb83e5135900e64f6803908020fcc01d858d0f520be408083a885f3146c3c186031b420be21d4c7cd0752108e02283cd9422097c4c1858710dd0ea63c1858d0a361f344c5898906de17dc1f28c83151e0f5c24b86a116ae0ea4447812307272ddc74341018b1a146c3c182e70202180c17cc3e70c8e1e9c71f86730cc61c0a080cc4113360cfc7fd898280771ea421c8023060500e620083f3007227b43bf803b1336161c05dc0bb130500ee80c857f020202ec01d42ab8c0a0e4a080c7cd132900ee3e6897c8073100401c89bd131626d435a8045055607b47e2403985ce008c01c83f3025600ec4c789e3067e316c1c98ffb12ed00ee09583f305ce008c17c857f142e0e4c2018405079a07b43098c410846265c4b780d91ff621bc1c08341007621ac4348b9b11e628e409b84d70c7e3adc41781011b12128c37986708847011419f886f17aa1ad44bf43cd82560fcc1738023142e0e4c3e68a0d132a1ad40228d0d05550e4e1b787830c060f9c2c287a707aa03246408ded07510c0e3e6811085f3280c4c986b5008a0aac0f6901885e3174416bc6fb0dea22e20f7cb0b04920c0c4a2833b03de224c6b342bf8492108a05fc403080a2c2c124894503de224c43684451d3a02fa155c23f0cf90a4622d86f70956368c3ca40dd86de03741d140418916184c2c381ed07e60e841d1826301fa158446f88db11aa1fc445b88ed027604dc794863f0082034c2528d1d0d2a19543ee4007800e289211bc1ed0f522cbc3b7823714ae26e4444888b06c2023c72c87f315222924710801d04321ecc06987dd0da23ad213ec4010d81001e0038fc882d304b40b441f98a360dbc24b8761153637cc68280c30b761e342378d6d0ea506162ad89e70ab615f44f240ff8f1a36aa05dc0450279) (ReplayFast.packedGroup 6 0x32841d382b3050615c4725900486b30dcc64543038f120dbc2138a7507c6401a174c3f505c90b8e043834f1941093653b8a3684370d8c3ba843f1112222c43d83cb14920f0c1e28a5104e22c243ca821b0daa02e42d980db0499054e1fc83f706c61fa40a98c0a83bf01541ac410d87ea30545258d548103266c171834106060e0c04087c70f5228942838a07130604344d640818766163476087c70f52289428389ad186e0202086c0d903be15f42f1810d1fde0ba454e43e5961229545284397a08615821a4c4f30e250be63a38eda85c71f1c4d682e313350ba60f682e9072d0b8e18182e305f230dc51242f98dde0ecc363854506823d3417c87470f0e1e146d5867e85f310e41f342e386060d0417187a90a0e02061d98383144a28641a482490b1a146c77a85af0d5a0be4326808117fd0b8e1d9843902561b1c7a68ef517ca2e2c00783e70a3e0dcc06787890f0e1e14216808b05c6134430083e486932894503810d821a0d221f3cb8b001e147c1b980cf129210b404582e11ed20f9628f85531b5605cc49e83ef05550d060f789fa85d31bec37a83630eea0d0419d82e91d4609c455088631462174443d888d03562ada1e6c8b30ee63ad202fc93500bd0e5e37d86f50afa07b4011834106760ba4751839710c621ac51888d5173623cc446863f0c7610fc2e88415113206e445e856102761284281439783da0de474e873d1166174455043498afa07b41a483971dd90d262be81ed00460d0419d83cd0692218c51888d5111a24fc21f87951cba105439d85c8879b15f40f680230e7a1d0c3ca8939128a2354449843f1cba172420a434980460dec1bc80db01a608e46e68e990faa18543fa83cd06921e521e6c57d127225144a188d50fe223cc2b0813b0c7e1284024410d86c61dd43ca8b7f127225141a0833b10f6224c43681ab14a209c440280db01a60432181c7c706050cbe0f6832e875309245f94303860627021a4c7731de21e543cd873d0bbe0d221cbc88b1b862dfc66083cb0bbe174439e8771069322cc02fc37b01a6017a181c9ad0a0e0c0c512432f820e0b92181c32f03da10fc4448a4311160f2c2788bf30692040c11c834106760c0a197c32f069307b4776888b079629245f98a371de208e412380d30fba1f9475a877305ae28cc2ef8dc2865f0ffc1fe834110be2954183cbf304720c0e5f982471d310be635686c7144a286461b8249100d07660ec8a3685cb10fc52284f08497092c77f42cd869e32da155c1a50146068213ec1070f7109ce29086250ad501360268255006908de3058aa9087d08be1b083631365089e66b84aa8447109c1d0421f949e1e520f7c00103de3d52108c6e9065e1caa0bfc21302fd07be00081ef144d05460d7815083f314bc70a84b483df1f2449441d9820e29da0ddc00b1cea10b4065834f0692142427584cd05c906c62e38abe8313179437d879a82d305947858ab70bca1bdc3cd4167859a087a0b2c77312e104063c5810082c71e2c7cb4153812a0d12088cf7900f6117a07cce2b0d0103de02f80e5048e0e0202fc7dd126a08e41bc404f9b96299a01cc0e30701001e2be8a888003001c00080430b2a28840b4805f03763ebc06880d9166a260a000c0390f9a1ea40008b2f0086017c2008a110076281a01cc0430002017c027803880d315f40b2405f80022702027c7a9165e100411b8a090077041c2be86348073289413e8a068003001c0fc899b000e00e4021812b022203e43d480011da2124c244851b0b3a10e41df8d351382100450c89c100d2287a000c0f90072001c08887a90002054c679400181f200e428d80070b3a044401d87a900021b143fe87610bfe17c43d0879d1c1a13446e889488003010c0888007007600e407c859d000204ac3d481630a360dbc547804f0c062f6c81386470dbe0854388404f86de1e0c02f8665001a002c11780f7009e072a02fc36f099e1bac0e583db018a35a201cc00701f21674021812b087200e41df8cf1000e03e4021812b0072044424c812d203606c201cc039000e03e42ce84db02cd00e607c800702ce1afc01d859d000200e402f866708e22c643d087050e0e3f3c2aa851d01a22754406405f8072010c0c48111142100e600381670d7e03e401d8001008604ac1f983fb139a1e0c02f847116e200e458c405f8086044407c803b02560fcc1fd89cd055628442018405140e097c4c1857d0c26017a0b3c111000e00ec07c8043000204ac24c812d02ce06c60218a11031307b4503825f0c2611020b3c04302560fcc1fd89cd0f060dbc1eb80c9058504b62ce86c5004903e607c81118f9a00ea05dc54d08d6134201dc7a900763a0a048cfd309a1023e048818e80d3242c677860b1222059c2b5405f808607b4003849b036221ba012c471098612fc055805f004e00946e340418a3e003a01cc36f19020f5c1ea80c904460bec21d82e08003001c021812b0f5210e405d81690002165401c86cb200a1e7c3d187a5022214ac7778e3f0a363b440688473092628440f68fff07ce03dc0068377018a030c3a9856b0cca133c375862b03a60f7201cc00702d202ec21c811103de05a405d81bb0086058c02181ed0082266a000c1690176001c24d804303b20a4c10880f903de089c0f6808f007215f430d89cd137a0f941f389a1025a25cc12484050806))) (q (q (ReplayFast.packedGroup 6 0x281c8158613054e15ec4a589511492230c1f680fd0aba14342008983080703c41008b90880328945e78a2687f710e47d48f4913da1f2c51385a113360eec50f875507f6281c30982a70af6122c423894b12a2098c1358a49118627041798f0f01fa273475e8c1513050fee24b85a11dea146c54d8b130d9a1d8407e89c101a21eda1f7c3bb087227ec2d087cb2016287c6658f491f520fbc50386fd1dea146c73a902d153615a408d867487df10e42d083bb1e961d548058557054e12644a589511492230c05889ed0af6122c1f782f28163402c2d0877901610fbe07e83ed9d7a2f3c4c143b3871a0e240dc810e816f0ad400e8409169230c45a887b3016e086466943978cde193450f4297852e26aa1acc01d1d3104ce40384250e8204ca1a7c3b5023a29d21a3c64d04d60d1a0ebc7cd0f8e075a1a3c83b10f20e321a0cbef10d228e43f686b5048619341b58b81093e19ba0ebc1d713c10c1e011803b081e1044083857d0c260d843b7848b0ac2237c540886d10f22534183838d1b7a1a2c6fa433b92021b6a197c1e11e390c7653f8daa81ff1e2c07f43039f5212747a542fd805208ea17cc7710de21e4a179c6130ac10b961b4888110f20e241e1826313e106de20683c5036e1ed205ec6f901790b8e5788c8085bf0f8c77e82d31fd50b360f3844485830b7c1ea42b588160f0c18e87b28563163471f42918f16072a13bc3611869091e7788eb4814b09ec052423b9f36056a117c3f51af1086e11f86f90a22389439c888b11fa19c20dec5531e7e2d2c3a941bb867e266a0bfc51d0be605fa0c2c1c3024d05fe3c385ca82a7109c20b8a290002277a098c58f18cd04be106844d0035048e3e287c90c5104860d7883c819f3f74390405f80be091c74e40cb87fa0cec21e40818f8e0202061c53f1ee502ce1b7821507c631bc13b86468103266c037c34100de02cc0658a2507663a243e48185139a02041738507019e0ac404082e70766273474487c9030a04ac5f285070186048406780d301b607b43ba849506c6281c4f68a1904360fcc1fb83f90ec6048c0988a1f09161abc0978df482630a0c5eb874f0d4d048e0f68122825f1abc326848b01b6008c07e812f074e0a4413182cd19d9048606780d301b604ac1d98be51d12401435681ed0eea281c4f685af1432086c24583f307ee0fe409080fd1bea048e3f183450fba111411d81bc8243008c1d383a304c61d44676817f0c8d033e0f68a51146222340a9843e8187030c1d98e8904ae1b1c5968f4d1d820f9c0c782c1155e0dcc06784d105f22e7c13f87530be6022c2a9834f00ea19dc18440cb81660d040378a2507663bd48168df30f862e94305858d1536048428d89cd1d121f24040843902561dd40658d0d1422048c1f28aa101b2161c4bb41238b9a11bc00740cb87663bd48168df30f862e942c68a9b0a363b0474487c90c8e17341f280d10e6e15447b084070052048c0cc81bb0736326415d8347019502ce1a0806f07663a243e48023010210e4095878906de109c7c38a7517ae2e9407e8131030a0c0c064820f1a1a24f41eb82d905e60bf43958c9d0c1607440458629099629fc284866501660ad440d881f11aa23c4508863b045e178c512422f872e25ea098c3b3084e2e941b78bd714ea1f242c6851b1d821eb4743866518de2ad2037c08105ce01bc09889cd0f9227041fa82e319b608ba171ca13065e2822166c90914923eec41b8f0b0476374a117c3f5043504c6098806f0f92284411782b181b2260a126c7510e9a30ba117c9c1045e15f450341318f120d040408439025608541f181310b362e2c126800f04aa01dc43a81df0562134416c8305069e2cec49142b187c6095403b887508f2180402688f9034e2cc4045424d87c60ddc4c241df8be63eb2098c341010208545c581df026228920efc24d04aa01dc0ef424d842a010410a85510a9e13b4496800e82630d04040821502621f245088b8b03da0ac412a8ac5049a147403e84d116760b64166424d80ee0f8c2a8854f157200a42e682d9049a0c3419c8e80856301047b0424d87c601dc01a8cab05b20c12098c4390256095c3638b2d1e9a1f2409842378aa235f42a7422f83da09340838a0682630f8c10a8b8b001e0ddc496852480df0d043e4806f139a08bc50881ed0a36163417180d11dde173415889c307ea0b9407e8131046e15aa158cb09128a224c15842e383da0dec518888d056310fc1fa89c0831f1c043bb40c38eea1b1c06880ed14a20f9c5188a730a8901be09583410f92020417382b11a1a28441ac80c3031e01bc512418f8f12146c2c68eef0aa22ad427684730c12189413985c1163e29fc6f982e3092610ac310866480df03444e0898300de28dc2f183fd07fe21ac5188833111a063c4eb844481871b2c15887c90b1a146c12b8b2d1f9e2bfc6e38609156a1d3c72882730b82030c171842b02490d6609583410b1a1f2404082b114223434512851b06b10b8e3c482e30cd90d664e0898313da03642f185871bbe28da158c51b0b1a08543238601125a0ac47fe800e856316341ac851b0b1a08543238601125a17cc1f1876507ce0e14007849704aa134403b82b087cf3d3400743599dea3b04816838485c71d4c1ee869f05a61caa0bfc5cd12f22422091c07707660d643e482e302fe022431381231622) (ReplayFast.packedGroup 6 0xec066875280771b8c37085090a522c7c64083f304122894171808d1382289c377800f042e0d843b7875916ba24e44a28a43152221b427884b30f660de451b810306420d62015c9dd009a00ac26786e10a1201c41ed83d30ea2106c1f989c1001214a44ee8209025604947d48a270eb218c4315803b1836281a038c9dd009a00ac66386e10a122704377836100e2115c23e8033005a11cc50c835d060a0d344cd825f2006324c1bc40718dde1b8428489c1144a1a8c513876f0d9e002403881790b9a17ec50887931272250c46a8a9111e605f43a88197144e1d64512876f0ae6185c2c6859d0b42281c4f68969020e343c30982f31b7a103c2ae86390916145427f417d944a1b7c3708c8107e60a9c7058a0682f323e47e882e280e3133c148875111f215442cd8ab4805701344ee87cf00e20f4c170802b005e05f42658179030a1c4a0bec04d13ba1f3c03883d305c203d4004817d0392129451286ef0d490b861e982e105ee1d4447c892f0b82134217bc3d50e921a82038c3f315e2105c17b898301ea01c47e881df09e6134217bc9c1144a14a451386ef041203645b28a36841301644b4418596020c12026c9dd0f9e1b8c4ee8185009a08242798f66841303d4513818513821d6437182e1144a1bbc7e888f90aaa2bc47e9857309a213dc0d38201041225a450885530a1a146c5038b5d020e2a2a0c2c6e305c20dbc20b869d03090b8623e84ef0e19061600482e10aaa16840c242e1801203cc0c2c4170dc60ebc7878b271bda0ac40c282f708a9013651286e30016002437789dd1382013423e82fb06921c4c17084cb01120cb40be84370d4b2704351ca27017f2d9405f4437886e23e41eb42fb88fa2704513876f0dc61bbc17d82f70e120f44268851d16ba24e44a28943152221b447980bf0d36154c2a885cd0bde15cc2c685a11422281c28983b91795013651286e3144e1bbc50c835d0e1a0b4c17b82ff19562d942798e1f13360ee405f88f9125e01343a48af101162cc422a46a1925e13443868c57152d1a7e49784d08d3b13cc57a43d18a4a1614341407387c613a4279807702de06545808c75061e081c16983d1079e01cc04541db88f2076a30bc6171a8618ea34dc59d0aa11a663b185fe8d17162c2b446899d1a15b227dc68909f508463448210827304e450f40dd8d1203720f4c1e9143d19fe4718a1e8cfb2f5c50f467b9d7e287a33bce07143d0af615e8a1e80ff1a2403f467390a2287a336c68920a10b0e34482c28cd738b450f41498292287a334ce49143d19965718a1e8cc325b450f445388a6287a32fca6b143d19667a38a1e8caf1a244df4655962e287a328c6ab143d193e4ab8a1e8c8f1cc450f46358e16287a180c301143d188e8058a1e8c431a24827461d910a287a30dc623143d18663448dd68c0b22ec50f45658aca287a130c261143d180e6518a1e8bff2eac50f45f99632287a2face7b143d17c67548a1e8bdb348c50f45eb9b6e287a2f2cdd5143d175e6988a1e8ba735cc50f45c999fe287a2dcccb3143d16de65e8a1e8b6b2dc450f42898512287a140c281143d0a1e1438a1e8927124c50f45b38e4e287a2d8c723143d16be3308a1e85070a0c50f45ad8d121b322c4c69b143d161635c8a1e8ae31b0c50f45678d7e287a2adc6bb143d0a36344828c8ab31a2439545418d52287a29fc6a5143d14f63538a1e8a5f1a8c50f452b8cbe287a292c659143d12663448498851f1a2414744978d12125a291c36101c63062247c19507a51186309846084eb123c44f8274813f07ac04f4517828a2f7a289c9691336281c2a089c08a23017408e84ad15de1132284c41706de0f52281c61311aa2a442ae82a701fa0fcc41c44fb87763c3c593841706de32bc1ef904f022a08045c244eb991228da26dc5db16110fde1fc83f70d7a2c2226bc24b116512b62cb8c3c8323064416f41d983c20762252c417075e32a2251c9670341128674d8380893f0f8420b8f328913146c2c7854e89070d8c1e3424780be091a1f8c4710b3e0fc20b0cea702c111de1a2816d0fc511863bd8abc88bf0ec408a837315ca10ba030c07700c111061f182df034510ee2ed847e886b1b147d944258af6140431c41878ede317c0c389388847111c6b542f18f2e0bc43ca418d836a06320c4c24b1d390596300846b1e5505160698144827319645d440839de206240b288b28037008c290856916da189400d4065820e037c1b080231192234c52188d510da1fc4032838d18720df409c813702a20c7c76e801701262994041848b10920a5a202c02306c61dec53343ef8a46045c2b64397872e1b6a02cc3ef00b10fb66928e78872f1be457642fd9ec2154400482fc80b30eec4fd83ed122e0fb42d083bb143e0e5c28d8d350baa01644e08a190a26266a02cc11d1ba201621cbc3fb0f96289c21c8a07072e03c44c18ccb08070a9c4a5840194922f3a1cbca070f96289c4cd83ed07f6184c50f87550b420eec21c840118b227045818ccb0d5a1b146138a1904be252c32688fd1492344c1cb89ad08ae244c2aa85cd16122734657841708a24142200ca0707f61f2c513843910e625341538cca87f710e47d443ed8f9e28943e58a270b420eec21c8fa907f63aa41f6851b0e16270420189830bc6097c1b0886687db289421c8fa913da1f2c51385a10776)) (q (ReplayFast.packedGroup 6 0x2c477a902d0b1a3b0451385f700023d22058c29307720ef44ee896900020204513409f8b1a146c77a81031d8240b41c28df30236027c51380011e9219d204fc58d1dea40b476083850c6e040c08d867b143219346f980fd0d5a270428d87a90f921f1c3de86250f863d2c7aa809f1dde11bc58d80d101e2003c124868f036202c44d6409f943227041b085cd08fe26b404f80d101e62de4347800f0163273416a8b1f07b9027e4e088eb0aa21cdc7b0890d08f2101c0ea860905d206642368875139902561dc852901fa025408185a10b3a25a44f684950ec60ee407e8103140e041c4e08b27139a2bbc21c80250506159204ac9fb077203f4081867b1f12281c21c876b1d121ab44f68ccb1e963d247d4848b0af6184c0588983012a027c0df81128207163477a902d153502c62ab8499020616740588779022725a408389c08207184c3aa876f13da122c0898a911fc21ec438c8102822724e45e74095927223b44f6848b1e963ea4309875519961dbc4ee80951eae12d41798c290e86317c3ca85df02f6253c45b817913361acc31e890f04d2044a0bcc0fd13f606041dc809f12d2041c0bc89c106a6273204fc5a11d7902567a58ccb0ede1d547d48613150225343d8871913ba155c47687b5012a24e44f6848b09320c0c4fd87970c261dbc540894d1fc223b445185cd0ba2177c04f8ab712d23bec28085a101e228ac254402589163ea42be855709323d2c309875519961dbc4ee832f06c60c0c43089fb004a23b449c8b090f2a177c0bc82f311be2a04440894d036e0ad43d88719013d05e64c1848b0c261d5407e810713820ebc0bd8953129e220445b81b307e6102c1d3817904c61c64369869682f7184c3aa8fe10f62044e38c8178804b332c18189fb1e963ea4309857d065e260c24587550ede235454882f30f6a118407e83f3004a27041d381bf022609ec35686af074628641b983e682270d8c095855709321d543b7899b02f627b42ce8b03025a1ab450c825f09721934433886314ce1734089417b8afa184c3aa876f09161acc48781bf0e32218c49c851706f10096095855709323d2c3aa8ccb0ede27741dc83af0eca1d9c4cd89c10a260094135810706c228641c6834710e214347d8409f8ede184c540894d0f6a235447688df0fe217442ef8899156e220c0f5863f0a0227b404f859d02562a044a688df10da11844e08779025a12e204fc413020e027a04ac3f30eaa1dbc208840d0c2e27044e685db075e0d4c1f089fb012a04ac06e4179913227ec2bd81790c7e140455b8105037208220bcc0fd03aa06b440281eb12d20eec2d08eba8207178c2bd86131e3a100c5e78861035e07947348942817f182c3098df3140d02561d78b271e1e105c1b789690b42045405f809504f63134066c537001d02fe228820112b6113204ac3af12d23cd421c8ccb164e046408a85a1154614a41048f0f082e0dbc3e88a11012a0a14195800f01e6057c01489131b8a29fc70140958aee281c309876f164e046408a802307820e0c21c808b011a14dc0078287045a08a404a80d101e2260c2f18bcf030e24e44a28809152220d46a181b50315025659381190116045420b836f02be02a460e849f0b5a2e0c07f8912809b332c5fb8fa8808f07bc6658eeb1f5100ee333825f1336186402388d10075011e4cd86190c9a199c12f804d17da0d04431886914861fb451c8245008d01364cd8e1f10c60134434404784d60d84011838d18b206e45c38b39062e0254023404d9336290c62c89070f5e0c8c135836100460e340dc86190c9a199c12f87ed14722e1c59c8d1b0cde14b404a86d109be299c71e80ce807709ac32683610046037c3228bed06d63144083810310c621a424689070fda228418c8b39007e1f9a015c733139a331c4ee802b019a0134512803b144e0ebc1dd83b9138202fc0bc858d0b3a1da424a85130b5e17fa05fc6ef017d05e60bc851d09a213cc277855482f324bc2a784d10e260b5441f404d80762c7c007851f009a05e4268878d08920f5a0bcc51f09e613bc497854d01a203b40758573130625a41d782b10b36270450381d91421049600682d5042a072a066c9dd0056289401d8b1f144e1bbc066800f024a134438687130f1a197412982d51906142411883f31382098c2598e6f10e10496512802b13ba0334007803b144e13cc277812502f215cc158859d0b42166c50389ed092a25a40648a110c260cbc4c18215135a0d7432e8a27164e2704183869882f313bc2798a2500562c7c4ee80cd001e289c377854d1c7e15543a48a0701a227747d48b5d12722514548886d054e28dc1f989c107aa08a4787412589de13dc2798a25144e1bbc1588a0716ba24e44a28943152221b447981250ae616842cd896914220a9c30983f314c20f4c4c182db1dfa068a092c54d0aaa1d240688b7b020328dc4e040cd963e00ec513800d0a3e013428f8a250a5203341f984170412270408084d10e261e341ed82ff024a17cc2f78983142203643d58bce824b008c58784410c16260c06c8a371cfe218a080c51f09e613bc49782b10a9a03440768a070ae6166c4c1827d03c22842066c51f0d3a0f5c3c687d109a22844277892f0562153407680eb140e15cc4c18969018b184c197407185ce0d72026c00f02f6031434f403b8f9e2c7c08086e10dbe) (ReplayFast.packedGroup 6 0x2e4c1418af7092d00be50383b102aa0534257814f027e2bac01782c5016640b463840b3827e053450381c5016605745e3852112ca0d220aec13f029a2bac1d88a0702aa12bc0a7802f205a0b120aac13f140e04741d883991ed637420a6c13f140e04741d8815d1a4a017402b8dd1172609fc141817d011502ce09f8a07023a0ec4197814d1ba22e4c13f828302aa2ba404580b302fb074c24b8c7082ab015c0be815c829b281c197813f023a0ec46928f6b02fa0e64574413f940e0ec42cc8e75023a0ec45d986550ea2125c5e340fb84221f1464e8785173d027e0288f4e80b31dbc796404d809a01644f6404d809a077c1d8805d075a1b2c7448ad30b52126422140598762016408e8aef03c611340a6405982aa04540268cdf02aa01640ef87cb0cae16842b980fd009a08cc04f8a1913f6122c61c8f6f19ed027e02c815502322b8418e804d0466077c6128a0308ba1934357866f120623fc529893f177a25ec24f87cf139a136c504405982aa126c026823303be0ec407d8059013e04fc7608737140e28647c289fa81f7013415c900480b30fec02683b102be00bc068815502322b8408a823303be3b043e58249055e3c3c02c80f10f9e178412780fb141618bc4ff40fb83f2184c5034059876201340178155022a03ec294800f174a0fcc02c424987622ca455185e101f507e61ad8a0703f227ea0aac3b115de11340f1815d0ae6078c2d081550639078e02683b1055a015c62183a682ab2bbc22683b102aa013401787cb07622bec2f0824904c6078c4fd4249874a0dcc07d41e381a20ec457d81df0492282c32481e3143909260ef804d005e17844c185dd0cae0344503848b0c26385a0a6c59902b903ce2d48a5881670174196815c809b10e47a583fb0872332c0ef814d049209ec13f82b301e611340598a070eb6034421c89d113f615d4287804d0a062322059c3b1023a02cc23942b3889a0ec40ec8b6b02b109261d8834b0576015c62180f3189905361d8814d1886112c02b82b2829b0ec41248119029a2b84159c763058909260798bac828f16ec1a340f387620af407982bb058a051c1cd876302b903ce3e580f2806300c46e840f395c207ec15e83b1023205540688f0906960acc3a781df1ba203cc07780310d06289c3aa836f06be077c21c89cd159e27ec4c18a190ef60924326837f10c621ac5338a530a1e281c1d6832f177627b215ec37306e2210a0efc661057a19841d881df00ae0ae432c85e486b7286c4e589a9186e23720efc9c50c8d076e10a83e3015616ac00741bd8dde17e207bc0ed0a3e0dcc0de4083949203dc04140ab87c611f403b803503be07ac268870903b62f745d080ab06b50fc63c483e301d237c459d8429085607fc411434587e211c4129831593a215420f8c2ff0c3a098c07e84a282171d442ea8b1e813328c44468863148613c4259810b087a10fc18a80990689065e4c189ad032e273204dc09b03e218ea003c8d9000d026e04d863a89af149434044c780ba167c0af409b813618e2254c6f9095112e61d582831f1912de12080db17d906560ca82de872b160c2ed80df17d61cf41ca8bf48953092409944a58b0a149429f44a38046301a246c6c915fd11ce6218c4b096d0ef637c879a825f12b408e812f15d1078e1de8ec11e6a271a010c021003e0e0207bc1e301ed11be3fe84988867380475387e3067a0ff421e422f845e2cfc13843f9898a139c26142d785ae3efa1e1caf107a902e61fc8dfe803b007411a88950daa120c1e181b5017210ca230c78911c1114e5f98869146228e449f8b890ce111462f1886686330bec18c84948883138c368891484631e340ba8230886f171c1a4441f9fe624c40d243e78a360f9a20dc00113b90a36110828c801b0024006825c882719dc141895d0929075e3e781d686af02241ab440d8926114c2ad85250b6e15a433586810d06148427784d08817146c6ec44038ab614945a043e789261a2a13ec56704f90f763e58698856b1dec15a41b78ef606da0a3c3b7028d0f063ad8f5685e71d5c17941d9876e0762089c59702250eb61d68510871f17cc7c5412f810e04ba109c63104250dae318860886bb18c430343598c62142a107c631041d0d26318862a868f18c4314420d8c6218b20bec20d02f90cbe2c9817c865b16940be432b8c8605f2192c5fd02f90c8e2fd817c8407080c0be431d8b4e05f218cc59102f90c1e2cd817c85ff124c29e413984ae04e217dc5a302f90bde4ee82f58002289a174c1751bd10b8e27e85df0c8105460a88f3885c3135c48a41e9881207a216dc4710b3e2b22155c6ef0b910a461ef8177060909f624985eb001a1a22134c6691ff217c20a3c44d04fe051c577424582e2128a05bc3630eea008c58483e510ce24e4521887b152202da118c2ab163a0682116c11514e908ae06a824a83d70b64380830c83b3082c40b41cb864a34b20e4c3b50b320e3c4b241bf86de088a0d8c5670ed506b627684e9098d065e0bb8b0105ea05bc220418b8be23fe4332417d9f52141c0be41858b5e29fc092417d800228520bdc5250b0a14bc33585b70a7a17ac3dd868304560c720bcc2930101044e24983ee82073c547b840b380ae057204fc751089a082c20f8c4c80fb01f4059406f81623bd48168293013e3a544b481030f521f1c0378f4a8207)))) (q (q (q (ReplayFast.packedGroup 6 0x28944b4804d1382060421c8f35036e0fea04fc43907f6332c3e58a270ede045c0748969009a27041b08201030210e405885db036e273404f849d0f2e281c4a285990dfa21b450c8f6d01a207ec0ec8ae115e2115204fc0b1087226b456782151fda003c57880ef013e1d8c0ec41b78bb61dbc1b089690046102426d849d1272251449f8a07148621ec548886d0fde1bf41e28369036e170c50c8cd10722087413b81f106fe2ed456782330c3e27b213bc0d70fb507c67f2849d14321bf4503411792d2013410080b113f6082407885a1098e0fcc0ec815902be01bc6568cb900a213d2074c3fb0872332c3e58a27016212745038eeb12d208040748599022e05620aec96903de27741fd85831996249479a403b93ba00ec4e08ccb1e6a1dbc13b403b93ba0fec01d8a19002a1fbc49f808f99962f3c79a403b93ba01344cd83fb01c6090c6658f35179e12744a28a0710da15dc0ae40158076038c21c800103de0bdc4b48f550bce141c047889b002a281c4f681c90b02044e27589c08077332c01d8047808e25a201dc9dd07761f2c513803b13da34d41818a0680770fec2c08924802b266c071843900020bdc00a8ad3076a141c7aa89c104ee17740f38361146e1dc43b98a4d1c4621ac3f583fd07fe0d0c41984e1156d005621c82f70b52038c12f838110c6290c01d8567002a0eb450340158926044c00d85b709a20fe40298015001e14bc29e864f0666270460e862703e100ee071825f070228c449f8a1908720bdc01d89c10f8e28941d68a07069e36444e643ad9136141a047c29303de25a42f380e30a0e226c0f3802f13820d845f38a4d10d628c47118833127e023c42f41d783de14a40eb43a7807627020fdc3b7011207ec38a42d385a626b2190c5dd0c260eb2182c30513590c5671b82c0855f0d84157823506f10abe1b08379146e09041574253888e094a16dc74d0baa0b6a129c6850a0a094c020831485e3108c4d642af855e37f2175c31f082905360a683a68457178c0f38e730c821bdc37888f711de21b45248fef0bd208ac1e642df8bc6079c717863b0e7623b4148c8d5078106562f18320832308540ca82051dfa0b7c0c882d302e2064c1488f1511f2154c3a483c2853b0d846658f4b1432019c05bc299016d05a670081688367143c0838be30af2332205bc271016e17440d9429986c211420d9ca31127e218c43d8a4306c21dbc2048b09145e2d242ef81b28417141c14e820b0e661ea414c826b04c627ec2ba85811b190b3612989ac85333d5414c826504ce2fcc518888d1d4e380440289fb0bb62334644429d8d5a09ac131820b0a4a14fc14983830a7a1ccc21c85b1053a0a642988767077e2fcc518888d08660b3446282eb092a260c28d80f1046d0bae333849b0d6d0b5e6dc8270859f041c06f857910c9082e149838304c609ac3568a190d6a27b43d487cb13ba141c7aa82cf0a7e16c43df820b053a0a641338bf31fee28c41ff83f5111a24fc4e682cd1d4e260c0b489fb02ca0e3c26842cf8f523d5428389dd052609ac35a89ed053a0a64133874d0b5e0b3c5f98ff714620ffc1fa888d127e273422282cd1d4e2f344c1816900d627ec4d685d507e2003a167c9dd0706082e4b481ef13f60efc0f1406b9de2082a00ac5af001d004e19f8893088a0774753843d10da2e5461f84148007000c19f8ea7087a0b3411e831b002625044348ef10ff20de400a836706ca2d1c2e885df1465004e11e885b05d60bb400984e50dea01ac3ff87fb100224d46d987d70ee60bc2001c33f088a0774753843d047a20143f18855000624d41bc8a31127e000421e844503ba2f3477883f7082a082e178877305ae3aaa001c003002a004c1c088691462216c49f82cf1de20fda075c75d1dad01762ce86cb17f6017423584c506b2082c7c880eb03b10eb654f889a84af095c4d641ad89da06b42c484c0874f197c33e436986d210245a843a58f122cec3e2439b88260a0c30d43998dba14ba1b9c7590822357c76f8eca86db24ec31c435b8a4a1614297434b884e01f219ac3df13590cc62f18e28841b0cbc1068349099616ec205432f810a07ec0e883ec865b030428c43219aaa22244458a431492204a170c525081a1efc180423f88520f5205ec76f0b02176c11f80bc8587260c7cf89fa820b122c1e085610a2a041455b40cf8c9a33b4348832119ce1c8406789190c222262160c1591f32056a0fcc25103f10af62ce80ba82070c1c2aa400b8016040a0f4c77b03d1092e3c58375058104a628f851b0251059e5218361094612cc0dc88050fc621543ec824b02cd07360e68436857719741ba8752809f185475188050ee2013a159c7710ee622ca157c36d15290ab660e84ac8387070c045414d850615c40a6427f86e22dca01ec3631272251443d889310da06ac6a5803d0f021f8a127cd771d3100861bc8f01191a0d941b3802108cd0926238851b0ffa15442e680d107c9084621382c283f3197424641e38b3a06c20efc26b0945074e2c285f882fb143c2ba86130bd904be08e858f1d2a146c24b8e390ad637445d98b93025e0cc40e98c1c82bb30ac4e641558de2053e37b82e0818b15f4062414d875610846218ae1185904fe29586ec816709fc2a08659066a0e82017ca070b320ec4503811d15f600bc05983ef001d02ce50383b102aa) (ReplayFast.packedGroup 6 0x16a40d8416d859a0bc209ac1b9036a04d465d829f106105161e5814502d9045e08b802d0121034e0f68eed162a222c069816d879629240c48f771f820aca09dca571dda0c5c0f680451aee05b4431886b146221ec5cd88f3127e20947948f13027604841718eb9126a034c0838dcd156e201420a82c90efa321a065c33f1f3a032c035cbcd00d509ee26d8a5508b509de6f18d5483e305d412a802d039e07c4007426f84e208463ba83630046218c518887b120e223449f80b91a963a9c5848a2f0fc61f9c2ef85d111721b4432986d50422299c19683c6844f08f419f837910d228c43f6888d0193000c154401d81b20d8c44583cb003a09c203ec4270f1201f4016858d01910586245822681af176c26d83e5128a035c449886d02c209c2130c0d912c508463598e2681930dbc1eb80c90421027e310828d013d0976003899a84631d8c3dd852e822308c4088425384a626b212dc34b135909561f889ac84a314144d641db83b626b2126c3451359044608889ac815702ac4d6424588c226b211dc2e706ad07ae0f589ac830b06144d64125824a26b211cc2e9135901f603e89ac84570bbc4d64223848a26b2006c2e7001904e609c89ac843b31ac4d6421789f626b2030c061135901ce03989ac842b37a44d6401f803e26b2103c875135907ee4b389ac831f063c4d6416382c626b20a5c14b135907c661089ac83b331d44d641cf842a26b20dbcc0f1359064622389ac83030b9c1aa41799c1226b20bbc8b51359057649b89ac82b72c044d6415582ee26b20a7ccaf1359050663689ac822f31bc4d64113972e26b203ac075135903ee16889ac81d30b644d640e58e0226b203bc0771359033e16a89ac81670d344d640b185ce0972052c30d1359027e18489ac81330c2c4d6407b80f626b204ac7091359023e18789ac80df081c4d6405d84aa26b202bc25b135901461a889ac809f0fa44d6402d87c626b2012ca190ede176c003899b017a30dc4f687930676159a00fc6631051002e4368bf2800f009400389dd05ee05e44b480b105262be44f6801f13f601bc5518a070a0e1ab4363857b1432002c06889d101e2260c0f385e3005a27041b084a904563fbc1bd8501111628c404c8445127e217a016c0d104f62bec1b881cf044605044e680a51fae26b2005c00713ba009405882f702f225a457c801f13f601bc55186c70c46286432686ad0a0e16840278f651ec20bf42a888eb0a9e1cdc3778c37001238e40168f07028e26b4177830900160e7407d404f8162001c4ee82f702f225a457c801f13f601bc55186c70c4628643268025140e27b4283857b09161ab47c485a10ea2143402789c1085a10bc046805702be056c0ea846d01fa260c2af85e305be235c46d88d5149222dc47682f905c6033a027c51f0a1a1d443a686ad07060d8411d84a900a20adc15c89ad008209344e683f50eea0b9441d401f803e02c400382f713ba05e44b48af913da141c33f89c10cf61664503850f009e149433389c50b0200942ed8523130613ac06880e500ba14cc22b84590d06025452a809e80bb009446987ef10da24fc04f82ab0f35013e2c080250bb6286422e853311a61fbc436893f05f22fcc1d48daf0f360c9c0a7401f800e0bdc28380b113ba05e44b48af913da009424b801f12ca166437e89c10ed62864356864d08ba16042ed836104da394c6d782c70876055200fcf89000e0bdc2838a070aea27b4245802500ba023c28785db0a6a0344299801f08ae116404a893911aa30a405a8bf90abe03f425a861513ba250c4798f7d128a21b45218a190d8e05e44b480b11136260c572809f0d061d3c21789c1009e0d841fe826e813f001c4ee82f702f225a4119825104b22fcc007845f1381025650c86c7004a001c17b85070bb627740bc896901621e5c3b987710eea27341c5879b14661bbc48a82170d0e08e412c800f045a27045f98acb0909023e012800705ee141c5038f8913da017450c848b0aea143c2ed89dd02f225a405888c911a61fbc46a886d127e157c07e87970eea273453a807f004a001c17b85070bb61e5c3ba89cd163e02c453a89c10e7a1b1c2948be713061e6c5f9837b0dde08cc06885451986003c3a68d2a80bb122c2ba850f0bb6117435785331192233c3f788d5120e22a451c893f096a2d4c25388cb05f213640674025800e27740008f54800f10e4003802512d2027c01d8982804b04ac003815d13060fec21c8ccb004a27346dd8006809b176c1f24025800e160c06f84391996176c1a98112800f10e405889fb00de281c01289cd000e27041b08ccb1e6a0fec0268069018a0fcc4c183e100560174173806714321b1c2a28f4d001e0104076817116b6107a02ec3e1087226b4567819108a9013679a89fb00de281c1fd8613016210e40038d9d012a25a404f862313061264047805d127227b446a848b0af61582003c025139a27ec1a98007130500964fd80e9138201344b484391e6a1ea403780b11d1212544f68a07004a271414186730bea02cc302853c800f01344b4806f140e02c474489ed0afe025421c818104c2122c6658f3507f6178c17981e1000d03a64fd806f012a10e479a8409169221cc4a680e9199501be0588e7500dd03a650382a707f5027e4b4804d1382027c1f089cd01d208243e58c6081d3027c1f089cd07d6)) (q (ReplayFast.packedGroup 6 0x289c283808b00ee03bc0d3819d0b820d7426684e90142156450c80bf04ba1cd451240bf89d216a40d640a18002289c3a5874f0f8a048c2cc903301422efa048c09b004e0dd41bb8f1500ae00b403b80ef00e2069c0ce85c1079e260402e836f0e9e021c04884d1064a076427481cb065200941d281470b32057c0ab80a18eca03f42b1853f04ba28644f6864b1381024601680ef00ee260403881a7033a0dd41bb809b1e2a00942668087079e17043a5874f0e4a024405086ed028e1e84098835c8143021c1958090813703bc03b802d00e206741e780a5034e170427984d1022628940778077005a01c40ce83cf014a069c2e084f309a203944c0805d0dde0d7c2e6879b128a21b4372405d845601741824071800e01c203cc07908f501c6054820100e2277203fc10914bd01c601281ff08da07541af8b3b00e2026c05f82d280e301fc038846d03aa0d7c05080bf8376111444583cb14be0972050c02d00ee0b4c02b81f1014a0254268407f83fe11b40ea835f05ea2cec03f82d3013607c417a807101de134403c820308da07d40ff8b3b06be0dbc0ea807f05a6026c01683110e960284091848904ba286412183791462223449f8ea7138228940b489fa81430ca42d980990dde097448e8a1880ff06ec222888b079631041bc4071815201fc23682dd0e961d3c05086ed017e0a040f98071005a01dc07040bf815201fc23682dd0e961d3c05086ed099e07fc10181f504020754077802516760e9404d834709120c044ee86ef06be02fc072825d2006289412f8133143102fe0dd844511160f2c52f899d083a2642054c7c7004901fe0548a270f8e11b416e81ff0152289c59d809b01de080c0fa84cf01420e941a384890e961d3c37686ef040207541ba836f017e01fc038802d00ee038414780d5066e27644c683391d85038602e820681ab0a3c19b833901aa286c761899c81ab370c2ed89fa80ff01fc072828f03020cda05fc36f138102a63d48024814311b439280248137066424740918e4a0e92028c0ed0445013e0fd81108053146c2c58ee2804b289c00080290122199c12e800713ba0eec12f87cf144a1dbc7d485db004a013c05e8303072e27b407981b0809f00047d489dd0076260c10083bb0cce013c028808b02b6115420c8c43139a0a744e040518002277401d87cf144a3ea42ed876f0046097409581a900a215cc2d4859913da281c14d861311de252c04d40518002277401d89830f9e28947d485db0776314c028811b0141014600089dd04020eec0ac8d2501a2003c62f81cf1e7a2512012ca2700022774014803b130608041dd8091004a013c0288a2700520244042808700023ea44ee803b13061f3c512876f04020eec003825d07e602fc05483031a82281c4f68567055a0e9a05fca2700023ea4014809113ba1f3c12e85a90b3227b4503829b1296343a054ca2700022b5c4ee4025810a021c00089dd0076260c3e78a251f52176c3b78201077609743338529004a02f4181839713da281c0798493023e307456e409b9fc2026a048c091138e0eec18e85990b5215cc0148529144e0004095802313da2864503803b04d2122c309874511aa2a04476894d0f9e28943b785db2091024617b809107762b4c50c4091944e00047d48a27000227741dd80290a5202441348a188123125c5138029012202841dd85db0ede0974003828301fa04744e08f2503bd028624e8a06805300a4048ca2700c700046654029a09a289c014803780023ea2014c9fb0f223f341dd8a270ede04ac0038063006e199c12e820907e602840f1864d0052273462f8939128a097c202886d185623a42868ab080530eec0f1864d04ba1ac40038a27057e00a410b89c08053289c12e83bb03c61ac432682bf066a001c333825f021600a40e6829902c6260c0b2809081430fcc33387911f9a001c1dd8a27041a02844e08409139a00a612e80630776090c1b0847f05320cd44c1820100520e3c300845509a203a40aa40a184ba199c80189ed0f223f3400380630776289c55185ad0c6a097c24a8023140e02fc05088ef14920a7c5e78b0913062734100814e814315ec1c1876f000204ac212863b035e317c0c38939128a202404d87e70fc621ec548886d185624846de80e101aa060c38f87dd0592120a01bc7911f9a001c01b851b077604ac5138209143217c469a88af0eaa04bc24b89c11be60fbc204832f001e27341a4878d057500de3c88fcd000e018c1dd8a270256281c1048a19006e260c2f880a115a627b2050c25d0eae184c3b786b30af6122c487871d0e3202841798c2903723c741b681e50625028620088d6806f0eec2f8861300c603c41008ebd02be03f401b80a10aa214345698c5f13da24e42bd82908143097422b847113da1acc2bd848b15b60bca014c0f100521552031c5cd055600a42f1898280530eec07882011d7a057c2a78adf00522a8c25e8063010a02a40508129033e127c5ce42ab8b9a178c2aa80f113050a16027898284e324e44a28a4310da0aba07dc28501f6323a128c2cb090505b62a88dc50a3a147c1b5816d012a0944007424f84e2090411a8d4b1a9e093a153c6ef145d017e02f87e280a3014422a429f949223f468986f91d2d0a3628382fb060e0c6433442838ada15bc290832f069106d629285f107ba0e642e441898776) (ReplayFast.packedGroup 6 0x14940038253032236ac2d885b9070e14fa027c24d08e214741294035804609c200fc7970f2a177c22089150da629f200ec075033d00464b4800b825e00045138081144a04c4008800b1306036413085e3026a222c1f28eed1aee273419e805f027e02a2008c13103da28940008a27013e0202005c01f026228940f789fb0022273401681cf00160184028800e8023289409880110002289c04081ef13f6013c50c847108fa00d43678dab01ee14743c38dd10ea6149400e824f042227b2027c13103da28940008a270212020201ac131144a00d458485df145e3ae43338914803f289409880110002289c0f789fb025610e4107801f038a071c0e0817f009e28646d586cf00de01744e680351d722c247738a2e80df289400881ef13f6013c50c8001144e007c0e38131087204ac10781c102fe36ac36781ed0102389468f807f1116036c39e815480bb00b407483d2809f007c0428131087204ac10781ed144a004422b8001144e0204121821b0212034c4e68343048a01f200fc131087204ac10781ed144a004422b8001144e02040f789fb0426023400f8a19043601f4037804f0212273200fc0a7026210e40958213014602b4043820f03da28940088001144e020414981ef13f611c400f83bf015e27042a385430a9606641b0876b154a01fc33c808e803f289400881ef13f611c423e8001144e1e14267813103da02041498dd118f6147c2a1851b001e125402e801f013f389403f888b0e7a0f2c5248246803f133c0c8809f02f2007a053c131087204ac10781ed144a004422b8001144e02040f789fb014e11c423e8dab0a3a1e1c2f980f71ba209fc3a9819b001e14942b9854902e6172c563862501fa27b40508a07008a058207bca25002207bc4fd84711b5617cc0008a27026207b404080af852604ac4e089ed06c201142c38c0b01a23bbc289849502f5029e09884390256084c04680a7143201f60008a270102289409882430022115c4e081451c3e114c4458a310de224fc03e40a7826210e4095820f03da28940088001144e02040f789fb00de029c02789cd02122862053c131144a004422b8001144e020410d8a18809f0dbc12d802d039e045c2a4804f08f2003a037ca250262000451383f3084e295c00e89cc80bb196c23e86510b6e19e42dc8229070e03dc007401180de0174008814703de27ec06c83e50b9a040a037c05d028e07bc4fd89830646040a02ec01100ba007601a8b090bbe28bc75c87750002289c0408889111621ec1e5801d14a101760f789fb028e004401a8b090b9a15542b98001144e02046bb8d4f1a960ac42ce8a0713da04ec3f140358002289c0408945112621b412740118002289c04089cd002203644c1813103da00d42e6800b1c4a017403f400b83de27ec2f9860109a217340f68001144e00b40e781fb01d2044c007807700160264052833904663bb4401805d911629245a3400b8002289c04082930dde06443cd89451382097c0054035828e07bc4fd85530022036c09881ef13f6051c02e8001144e273447c878901b2260c016811b039e07b409584390a3a010403b8061034a20445988213014e02bc01a823300de1bbc0ae83d507e6295c738821e80df01bc27c821d09a101760f68001144e020419f8e2500fe0174445873d0dea055652489351d69004600080110a710386785807d9c020382008c9cd03da000451380811a3e051c14981ef13f604ac011843902aa04fc4c1802d00fa073c02789c1001e28dc13580110156218c51887f31432290c446893f07fa3c2c4958d7702cd05560008a2701020a4c0ab41478002289c040829301a204c40a38155139a055e054838104660f4412f40a98002289c0f680811a3e07bc4fd8293025610e44358a311736223449f8f131dda35dc75c89ed067a167405481e314320efc7858fc104b62adc09a898282ab04c40a381ed01a20004513808114a204245188a19127e0a9c0e9414783da03440008a2701020a4c0f789fb0256051c528810907ca084450c85cd13da11bc096414781a207b40008a270102347c0f789fb139a04fc4c180f501da2a0a09fc1ed0002289c040802304c2222c4388eed14ae35dc19e813504f2017c20a83d9128a21ac135882b1d7220cc495816b197504d6130888b14ae3bb440e81ed0002289c09a80808263000429c412f80023d4a055c0570155013e1bb804e825304344e640e19f823ae4070412387ea0e2208fc02d1305047637784d682370b4c11f4113884e0502088c1d503ce05644c181cf1b61042e074813e80bf017c23b410988b628c449f888d1e163a9c1fb843e81e73f4c4c140e5834e260a070c4311d55035646989450a661e6422b81bc81970cd41ea40bf89be135473340a988e214942da8403059a015c04a80e50082003c2688fcf0d36031c2df8a7e81431acc4f6409b81c6179c7f740918be6260a041c9fd133a28244b589c301be08f44638e1317d901ce1d083a30512070a038c3cb0105017603f84450e7a37da013c37706ea003c0548027004a1f2c28389dd04ba0dbc1af8a5f1462223449f89c101962892013c05d0152009a02ec0ef0136015c3a885d50b421cda013c02d00ee03bc4c08071033a0f3c02e836f06ea0244145809b004e0ddc78a8057034e17041e480a1017e0d7403989dc817f141c01240a18002))) (q (q (ReplayFast.packedGroup 6 0x1bc42548eb90bd21e5c45c886b10d228c45a6880110661fb444682a3054a3a9c6aa833d003201b40c68ab68073036403080cd0091004e12e80db13ba004c29c8a19144a27ec0ea80530bb60044121827b139a0dbc01c8061814e0122029c33f0df21072009c25d01c227744fd85391432289412185db00a60cfc37c83bd00e22514445885d002610f418d82ec80a73abc4f682430bb60b5c4e68053002100e6071803901362c1c58a886b1116118c232833d068620cc13b405386de01841da801b0b5201ac503811517a6014c043800e81c3097406dc53913ba2864512804f9382387c518888d127e3a9c070403b807625a2024c11f009e01240454039848600e206cc061010d035e03d809881271b7c36e8602810f0dd4043408581be00f46d3406f811a01ec072406b80ca0e8a027c06100d6013a024c06100de0122027c11f010a0f5a024c2d307a9005e08384a310ee2e6c4388a3507960d844f78a1b1c362fb409b8233002e024c57f804913fa1fdc2878ba709ba1a32025c0df0a1e041c0278c390096237c6f2886d10f211a45f6838d112e0c7c420829681ab0d8c1b089cf0972270a069c5850732074a064c48b0afe12aa02dc4c3097e016c1ac4087823e033c00e808707b502fe24b838480f315b40e88078815b01fc0b1405380a602b40af40b98346260a05ac1a1130502be0fb898280ef01dc4c140ad81de260a055c0f5130502a61028982814f07fc4c140a38402260a04fc3e11305023e076898280f701ec4c1408d8c02260a043c175130502160b789828103064c4c1407f82e2260a03ec7a90f1d01e63d4834880eb1ea4396406f8852289a035c42b144d01962138a2680c31e24513405f8bbe02fa02ec59504f901462ba8320809f1d7c0d9404b80460b3a021c3750309002e005839a807b15e403240358b0a06d2017c0070a2500b61818cca804f1e342e740258f16042a00fc3ab029900761ba812480370d3c01240158f960092005c02f0cee155c24a400984ae2f82001c12f026200443338023000e0974512804f003a27041358009000627343ba810d045e0fd4793805d130608cc14a85d113f603c421a8911128a028400f4003826204bc003825d144a00744e08009009e00440058043144e199c01184390f12000c4fd80151306079c2f1819507e60ff41ff827911ee24444a28eb90f361e5c37787390ee2245426c83310c161f1438b8a7d01420b6c3494015800e03c4055801a80130d840dd8c3f16aa01fc51883fd111a24fc0354003805a1d9c3b2801d13820d84027812f144a097400381310022002c0218a270872000c00480151306006e12a8a82802b2f9c53880148007000c11340098012176c294825d04d60d8402b81b7031e134400d814b090e0b0c37780350f35006e294878904ba09ac1b089ed0142125c2c0801b140e122c6c582c301fa009c11c8bbf167500b60058043144e1e2400e89c106c2013c12e812f144a04c40088ad313da0284113803d0bb6160427580d101c6260c013802d04aa073c08d800f08da01dc02b8981033a07ac045817509a2012c03c403d809e002c021801115a6125c513878913f6168401e8a0707de146c45782bb001d00f600889fb0b4204c412e812f144a00744e08361009e002c0218ad30142089c4f6826b000e289c33380230872122c2bd8d8b10c203f408887f307e600f41bc837b046603440ed82c1062a05b40fe403d84d6218c5188907127e1a5439c801e803b013c12e812f144a001c09880110016010c51383b515a627b40e480a1140e122c02f801d047a0e7c1378050803b00440058043144e04c4097800704ba289402783b515a602840e48a0713da122c02f89fb0b4201844e6826f042200f41198a510b9a178c15580d114de2b7c0fe8e051306003c18a8b9d01f60464236801d011501863c4836f04b6109c0df8a75045a188408c8b83127a19741c9403d8af6122c00580230eea2c2413783e5127200f4120823501ce235405a405f8bb62f4c4c1805f00c2273426d80d7128a224c05c40618f12109c016866c80bf08f41cf82d700a3098c0df89cc809f09740978a25000e04c402789fb00c2017c4e08051037608f4038888b109a032202fc061025e2894098804f13f6176c2c2825d0022002c0218a2707060d8402f8227111621c4700843301ae20544e6807513da01bc2c0826504da356427540758b520b8450382c3039e09540a5800e80df0d841c18007004627b40a485810aae09b41d94061825e2894098804f13f6176c2c2825d000e002c0218a270cce000c02889c106c2082c02f888b10e2380421984a3102a231435b849b0b0205241368557021d017e1e58a4906f21e6c119811c80bb0d84011812316c6136a028c12f144a04c402789fb0bb614942c2825d0022002c0218a27076a2b4c3b581c90ae63fe41188a0706b62f4c28787c1130601444e6877501ae02e444980d480a30dbc3d685270429000e2ed800b0086289c0dd823d00e20b5c445884d087a000c7538f9d0542077410582ea809f16140978a2504ba001c09880110016010c5138aa3076a27041b0804f037608f41138a5f041621a451887ed111a000c150404f8016010c51380070022161455183b502f627042d08525025e2894098804f092a146c4578051099e35c41398b1f0252050c11b898280a3) (ReplayFast.packedGroup 6 0x126c05283b9007225a403780a507721dac2b98293004601dc06f8eeb1386282406a8def010a00f45e2801115aa103c2ec837d043209d4025402b800627ea00fc06d006a12c43b54009814a01bc03b8017003e0a1401b8027139a0024003896901be0134015400980de01dc1dc8009016602743b584bb058900de03b806f003e005c00189b713fa009c4e680a7016e1bbc1198070804f01dc7888087001e0ddc056802709a1007e00f8057006d00ee1b78417013e03ca019c00300ee026401d4017803601aa003c00700ee159c030400780ee159c249866b00e5000e00180150149000e05287cf014a000c0378077075e14c43b58f35006a14bc1ee8017099e1b74000805d006637440314003814a3cd40018007144a1bbc3b7879500d32514436825d187e2702003c00300de01dc0498071012e00cc00380b10cd608841128531092a02043b3851b1c1601a4373807d00ea16fc2e28adf0112393c2b5402b9386369450440038136289437780a50006270405389cd066a00aa053c06f00ee28bc0f48938813701bc05283fb00ee024c038809b012e08cc04c866b1e2a14c424a8767014e382c03489cd144a02dc4e040a7818e0ddc70289cd0b9a0b5c51240a58006277200bc0770a7a14bc14486e700e9000606980008023004400b404b8022012a004c0090001000e001800081470a340004035806a0002014c0290001015e02b8000813b095c000409b8272000204cc2cd0001025e0e98000812b07e4000409388060002045c24900010206252800080f3062c00040778a4a0002039c5d3000101c62e4800080df1614000406d87a20002035c5d7000101a607f800080c731ec000405d81860002029c0f90001012609680008087134c000403f9032000201dccc3000100e669a8000806f1a0c000402584b2000200fc4750001006e04a8000803311c400040138d8a0002005c001003e0eac00540118cce0006008841b0f9e004420d801512d22864008825d0486000401b813d14490006008841b0f9e00045124005875e054c1b780528003006401c8a1904ba006c000824305ae273421c803b052604ac00982850056105c1b78285003a0ebc0bb80dc8003286412e824300361ac40998013003200dc2ef85d10b9a286412e801b0d6200443aa864d0ede00e414286ef0de200044e68197082e00741d7845480032864459804310d21fb443588f310c62a4443d84c910b21f841218001006e004c0088d3306c60ad42028ab7000a203c01f8613055215f404e401b800227ec012825d1432006412182d7139a004c14284390056004c142841702820074787801b050e0122012c019006e00e401d80250b0e01744f6405388aa02a4039402594320974121803900a60094099405d875e078a012c0370bbe174450c80110de2017445980430c2618cc012889d10d627b424888ab1ae9014e00c825d00021ab4801805313f5017601180370bbe1744008876f14321bc4459903d128e010e12184a114b5009600089fb006e0044305861307ce281a00cc01904b900861dc8e888033289401d80211382286412180370022004c1b080b7139a006406880ab011e0d0400789ed10ce021c2ce85cd00d900660098037002228641218039016e10e4142802b003a09ac1b086b10256006c0128a070b1a006405f4025802603a43c58037002201a403183f30e2e3f6c0654021806e004401c803b00260a1421c8a190486270480a80b7139a00ac00e80210156023c00788670086033c2e6878d0f16065c06b84d08043009400d401d850a02bc054815b15e2022c16980210131006e009801d00de006a012c2930256004c29580e9004a1c5c0318a070b1a146c02e85510e6e01c2031c03700221dbc50c857d00d2041c6de895310da1fc443c84b71e1a3f7c1b9401d802601ac05a80e50b3a01fc03b8407001e00742a94005800a0304128403b800227ea01cc01512d1000601c8011000200dc0098a190ede176c12e89dd0046090c01d8dbb0b06037c4688097072a273438d80790de20cd443888ef1296018c7f086130c1e281c44c8d190c82075404089c1075e0dbc20b81768103357c13384b280770044000803b12d2004400089dd0146286412e8013048600dc2ed82d7139a053c80a886680f300dc008876f14321bdc231853a806f00dc008406d8f1601b200ec7490a3a0072020c041057901c620380a480d732d4043806a80db1d243c680ba80d7039405a807700fe003a018ce05006238fa033c5bd00cb01e42b440638b06176c3b780970e362074477894b02a22302030c60301260bfc1998074809f00544ee4013802200044ee825d0072013c4fd8a190f22004400980670d5a400c80a8053875e2c0a027c03904ba004400089dd07f600443b7800113ba286477585db017a25a41cb818913d90126055808f001d00e60318010804302041e9401b8122134200cc59d0c9a146c075869b11f633f2009c4a91449004679a8f5304ba28944ee80130a72286402780110a7228641218019139a0d8c3ba845b05ae218c51885df0ba221ec446893f03563a9c6a58e848033286429c836f00ca090c01185290b420ed400d876b07420e8c50386ad04c6045425481330de200e42f180191272251449f894311aa21b447f88f314b63c04010836506ce18347ba401983ce178c12181330dee)) (q (ReplayFast.packedGroup 4 0xc00980190b3a012401f805b012a015426584cd011a0102002c039089e1124002804713f500162ca8019056200a4045808d012202ac04789cd09a2092c007400393f600b45034001814a1f3c052806f000601dc00083af0ed6002c0378001075e1dac2b98f35014600140018189007200447918233000e177402c896b141207840284007800a000c4fe813d12bd00060158a2507f600040044005800e01bc0018077014a0ebc3b580050017002c7fc852f07ba133436e8052801702941fd802b00122892002c0a5000e01bc1fd8f3500160ebc03b81890072004400b800d005600744cd8a09000a27343bd8b9502fa218a002c00700160ebc04f8b27000a08ec093401d893a006e7758960802f029400383af002208cc01c818900de0fec79a8077002e00ac00d89cd06c600743bd896b1412037c0be886306f90076600849d12c1006e142841700760504268401180de007a003c0a50002001c1fd400180de000c03b818907761dac03c8ff907ba00d42668001004a1202003c0a5000e3cd2004ceeb12d1001e003802b144a176c3b780690f2d001e003802b12d2289405280df0ede01344e6800900ae01b463b807080130a1403780270066006c03d800f012e007403f84ed0171001e00180090056004400389691dd63d7404140118056) (q (ReplayFast.packedGroup 3 0x9744b489ed140e0284000848b0c26161c12e80450706008c512890f0ede1c7438c80091036228c49c8c030192017c0828a81129a2ccc0908809156e174458440098002122c30988d5120e2a4431e8561188e2cca003cdf30a36163477a806500ce17140188042800b00040018497005e146c2c680671d65000e3e783fb0872013c5128003000e0014004800b1e6900160038f230bc600e479a83af18be25144368a370009002e5e980c512bd002600d89f2800f00042f18013000e12642988029075e3cd40688c5f128a21b4080400780420122001c01315b2000c1fd400592b23bac4db4003944a000421c80050932) (ReplayFast.packedGroup 1 0xa51e6a00541fd800113f625a40eb887e80031f3c0008003092e00141d780070872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h28 h30 h56 h58 h64 h90 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,Z4140,Z796,Z796⟩,Z1560,Z2373⟩,⟨⟨(R u7 Z314 7),Z3596,(R u7 Z314 7),(R u7 Z314 7)⟩,Z950,(R Z1760 u97 97),(R Z2589 u122 122)⟩,⟨⟨Z497,Z3780,Z497,Z497⟩,Z1115,Z2029,Z2786⟩,⟨⟨Z652,Z3975,Z652,Z652⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2234,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z4160,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1585,Z2409⟩,⟨⟨(R u71 Z361 71),Z3651,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z991 u28 28),Z1825,Z2636⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z701,Z4000,Z701,Z701⟩,(R Z1389 u123 123),(R u124 Z2265 124),(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z159,Z3498,Z159,Z159⟩,(R u26 Z878 26),(R (R Z1630 u30 30) u64 64),(R Z2461 u64 64)⟩,⟨⟨(R u1 Z405 1),Z3696,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1020,Z1866,(R u124 Z2682 124)⟩,⟨⟨Z574,Z3877,Z574,Z574⟩,Z1196,Z2147,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z4046 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1447,(R u101 Z2311 101),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3550,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z915 u90 90),Z1728,(R u121 Z2529 121)⟩,⟨⟨(R u26 Z457 26),Z3733,(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1072 u69 69),(R u37 Z1912 37),(R u101 Z2734 101)⟩,⟨⟨Z600,Z3952,Z600,Z600⟩,(R u57 (R u26 Z1239 26) 57),Z2195,(R Z3024 u60 60)⟩,⟨⟨Z771,Z4078,Z771,Z771⟩,Z1529,Z2344,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z4145,Z800,Z800⟩,Z1566,Z2379⟩,⟨⟨(R u71 Z330 71),Z3614,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,Z1765,Z2594⟩,⟨⟨Z509,Z3786,Z509,Z509⟩,Z1125,(R (R Z2058 u103 103) u120 120),Z2798⟩,⟨⟨(R Z673 u30 30),Z3980,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1363 u28 28),Z2250,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z4167,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1594,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z366 71),Z3656,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z996 u28 28),Z1840,(R Z2645 u123 123)⟩,⟨⟨(R Z545 u67 67),Z3840,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1165 71),Z2117,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z705,Z4011,Z705,Z705⟩,(R Z1393 u123 123),(R u124 Z2269 124),Z3211⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3505,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u26 Z882 26),(R u128 Z1639 128),(R u128 Z2481 128)⟩,⟨⟨(R u65 Z424 65),Z3707,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1041,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2689⟩,⟨⟨Z578,Z3881,Z578,Z578⟩,Z1210,Z2158,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z742 71),Z4057,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1485,(R u101 Z2320 101),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨Z264,Z3568,Z264,Z264⟩,Z924,(R Z1735 u33 33),Z2547⟩,⟨⟨Z467,Z3756,Z467,Z467⟩,Z1089,(R u101 Z1933 101),(R u101 Z2742 101)⟩,⟨⟨(R Z621 u5 5),(R (R Z3956 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1248 57),(R Z2217 u123 123),(R u124 Z3098 124)⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1540,Z2349,Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z808,(R (R Z4149 u56 56) u120 120),Z808,Z808⟩,Z1572,Z2386⟩,⟨⟨(R u7 Z337 7),Z3618,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z969 u67 67),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2615⟩,⟨⟨(R Z519 u3 3),Z3792,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1129,(R u57 Z2070 57),(R Z2802 u120 120)⟩,⟨⟨Z679,Z3990,Z679,Z679⟩,Z1367,(R u124 Z2255 124),Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,Z859,Z1601,Z2435⟩,⟨⟨(R u71 Z370 71),Z3663,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1001,Z1846,Z2651⟩,⟨⟨Z550,Z3856,Z550,Z550⟩,(R u71 Z1172 71),Z2135,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z714 7),Z4016,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1428,(R u37 Z2281 37),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z181,Z3512,Z181,Z181⟩,Z894,(R u128 Z1648 128),(R u57 Z2497 57)⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,Z1050,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2703 37)⟩,⟨⟨Z586,Z3885,Z586,Z586⟩,Z1222,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z749 71),Z4067,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1493,Z2332,(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨Z284,Z3574,Z284,Z284⟩,Z935,Z1752,(R Z2566 u58 58)⟩,⟨⟨Z479,Z3760,Z479,Z479⟩,Z1103,(R u101 Z1938 101),Z2758⟩,⟨⟨Z631,Z3961,Z631,Z631⟩,(R u121 Z1276 121),(R Z2222 u123 123),(R u57 Z3110 57)⟩,⟨⟨Z779,Z4113,Z779,Z779⟩,(R Z1549 u90 90),Z2361,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R Z4154 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,Z2394⟩,⟨⟨(R u7 Z342 7),Z3633,(R u7 Z342 7),(R u7 Z342 7)⟩,Z974,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2624⟩,⟨⟨Z525,Z3820,Z525,Z525⟩,(R u7 Z1139 7),(R Z2086 u33 33),Z2817⟩,⟨⟨Z694,Z3994,Z694,Z694⟩,Z1378,(R u124 Z2259 124),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z155,Z3469,Z155,Z155⟩,(R u26 Z869 26),Z1606,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z392 1),Z3670,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1012,Z1854,(R u124 Z2675 124)⟩,⟨⟨(R Z570 u28 28),Z3873,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1182,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z722 7),Z4042,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u124 Z1438 124),Z2299,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z185,Z3524,Z185,Z185⟩,Z906,Z1723,(R u121 Z2516 121)⟩,⟨⟨(R u26 Z452 26),Z3719,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1058,(R u37 Z1908 37),(R u37 Z2716 37)⟩,⟨⟨Z595,Z3943,Z595,Z595⟩,(R Z1232 u120 120),Z2183,(R u57 Z3012 57)⟩,⟨⟨Z764,Z4073,Z764,Z764⟩,Z1497,Z2340,Z3319⟩⟩,⟨⟨⟨Z291,Z3579,Z291,Z291⟩,Z944,Z1756,Z2579⟩,⟨⟨(R Z490 u90 90),Z3769,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1107,Z1957,Z2771⟩,⟨⟨Z641,Z3971,Z641,Z641⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2227,(R u57 Z3117 57)⟩,⟨⟨Z788,Z4135,Z788,Z788⟩,Z1556,Z2367,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z797,Z4141,Z797,Z797⟩,Z1562,Z2374⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3608,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z952,(R Z1761 u97 97),(R Z2591 u122 122)⟩,⟨⟨Z499,Z3782,Z499,Z499⟩,Z1121,(R (R Z2034 u39 39) u56 56),Z2788⟩,⟨⟨Z653,(R (R Z3976 u56 56) u120 120),Z653,Z653⟩,Z1341,Z2236,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4161,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1590,Z2415⟩,⟨⟨(R u71 Z362 71),Z3652,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z992 u28 28),Z1831,(R Z2641 u123 123)⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,(R u7 Z1149 7),(R u121 Z2106 121),Z2843⟩,⟨⟨Z702,Z4008,Z702,Z702⟩,(R Z1390 u123 123),(R u124 Z2266 124),(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z160,Z3500,Z160,Z160⟩,(R u26 Z879 26),(R (R Z1631 u28 28) u64 64),(R u128 Z2464 128)⟩,⟨⟨(R u65 Z415 65),Z3699,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1021,Z1868,Z2683⟩,⟨⟨Z575,Z3878,Z575,Z575⟩,Z1199,Z2148,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z736 71),Z4048,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1469 u30 30),(R u101 Z2313 101),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3563,(R Z190 u67 67),(R Z190 u67 67)⟩,Z917,Z1729,(R u121 Z2532 121)⟩,⟨⟨(R u26 Z459 26),Z3746,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1073 u69 69),(R u37 Z1913 37),(R u101 Z2736 101)⟩,⟨⟨Z602,Z3953,Z602,Z602⟩,(R u57 (R u26 Z1242 26) 57),Z2203,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,Z1534,Z2345,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,Z4146,Z801,Z801⟩,Z1568,Z2382⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3615,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z964 u67 67),Z1773,Z2601⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,Z1126,(R (R Z2061 u103 103) u120 120),Z2799⟩,⟨⟨(R Z675 u30 30),Z3982,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1364 u28 28),Z2251,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),Z1595,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z367 71),Z3658,(R u71 Z367 71),(R u71 Z367 71)⟩,Z998,Z1842,(R Z2646 u123 123)⟩,⟨⟨Z546,Z3841,Z546,Z546⟩,(R u71 Z1167 71),Z2124,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u7 Z707 7),Z4012,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1425,Z2271,Z3225⟩⟩,⟨⟨⟨Z178,Z3508,Z178,Z178⟩,(R u26 Z884 26),(R u128 Z1641 128),Z2483⟩,⟨⟨(R u65 Z428 65),Z3708,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R u124 Z2693 124)⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,Z1213,Z2161,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1487,Z2325,(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3569,(R Z269 u5 5),(R Z269 u5 5)⟩,Z926,Z1749,(R Z2562 u58 58)⟩,⟨⟨Z470,Z3757,Z470,Z470⟩,(R Z1097 u30 30),(R u101 Z1934 101),(R u101 Z2745 101)⟩,⟨⟨(R Z625 u5 5),Z3958,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1250 57),(R Z2219 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z776,Z4109,Z776,Z776⟩,Z1542,Z2351,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4151,Z809,Z809⟩,Z1574,Z2388⟩,⟨⟨(R u7 Z339 7),Z3619,(R u7 Z339 7),(R u7 Z339 7)⟩,Z970,Z1799,Z2616⟩,⟨⟨Z520,Z3795,Z520,Z520⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R Z2803 u120 120)⟩,⟨⟨Z680,Z3991,Z680,Z680⟩,Z1372,Z2256,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,Z1602,Z2437⟩,⟨⟨Z386,Z3665,Z386,Z386⟩,Z1003,Z1848,Z2657⟩,⟨⟨Z559,Z3861,Z559,Z559⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z716 7),Z4034,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u124 Z1429 124),(R u37 Z2285 37),(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z182,Z3515,Z182,Z182⟩,Z897,(R u128 Z1651 128),(R u57 Z2499 57)⟩,⟨⟨(R u26 Z443 26),Z3715,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1051,Z1905,(R u37 Z2706 37)⟩,⟨⟨Z591,Z3886,Z591,Z591⟩,Z1225,(R Z2168 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z751 71),Z4070,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1494,Z2333,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨Z285,Z3575,Z285,Z285⟩,(R Z938 u3 3),Z1753,(R Z2567 u58 58)⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,Z1104,(R u101 Z1939 101),Z2760⟩,⟨⟨Z632,Z3963,Z632,Z632⟩,(R u121 Z1277 121),Z2223,(R u57 Z3111 57)⟩,⟨⟨Z780,Z4132,Z780,Z780⟩,Z1553,Z2362,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z4156,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2401⟩,⟨⟨(R u7 Z343 7),Z3635,(R u7 Z343 7),(R u7 Z343 7)⟩,Z976,Z1818,Z2626⟩,⟨⟨Z526,Z3821,Z526,Z526⟩,(R u7 Z1143 7),(R u121 Z2093 121),Z2821⟩,⟨⟨Z695,(R (R Z3995 u56 56) u120 120),Z695,Z695⟩,Z1381,(R u124 Z2261 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z156,Z3477,Z156,Z156⟩,(R u26 Z873 26),Z1614,(R Z2458 u64 64)⟩,⟨⟨(R u1 Z395 1),Z3689,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1017,Z1859,Z2676⟩,⟨⟨(R Z571 u28 28),Z3874,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1184,(R Z2143 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z723 7),Z4043,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u124 Z1439 124),(R u101 Z2304 101),(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z186,Z3531,Z186,Z186⟩,Z909,Z1724,(R u121 Z2519 121)⟩,⟨⟨(R u26 Z454 26),Z3721,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1060,(R u37 Z1909 37),(R u37 Z2719 37)⟩,⟨⟨Z596,Z3945,Z596,Z596⟩,(R Z1233 u120 120),Z2191,(R u57 Z3013 57)⟩,⟨⟨Z765,Z4074,Z765,Z765⟩,Z1498,Z2341,Z3321⟩⟩,⟨⟨⟨Z293,Z3589,Z293,Z293⟩,Z945,Z1757,Z2580⟩,⟨⟨(R Z491 u90 90),Z3775,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1109,Z2011,Z2773⟩,⟨⟨Z644,Z3972,Z644,Z644⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2228,(R u57 Z3118 57)⟩,⟨⟨Z790,(R (R Z4136 u56 56) u120 120),Z790,Z790⟩,Z1557,Z2368,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,Z4142,Z798,Z798⟩,Z1563,Z2375⟩,⟨⟨(R u71 Z320 71),Z3610,(R u71 Z320 71),(R u71 Z320 71)⟩,Z954,(R Z1762 u97 97),(R Z2592 u122 122)⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,Z1123,Z2048,Z2796⟩,⟨⟨Z659,Z3978,Z659,Z659⟩,Z1360,Z2238,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R (R Z4163 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1591,Z2420⟩,⟨⟨(R u71 Z363 71),Z3653,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z994 u28 28),Z1837,(R Z2642 u123 123)⟩,⟨⟨(R Z540 u67 67),Z3833,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z2847⟩,⟨⟨Z703,Z4009,Z703,Z703⟩,(R Z1391 u123 123),Z2267,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z161,Z3501,Z161,Z161⟩,Z880,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z2469 128)⟩,⟨⟨(R u65 Z418 65),Z3701,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1022,Z1869,(R u124 Z2687 124)⟩,⟨⟨Z576,Z3879,Z576,Z576⟩,(R Z1205 u56 56),Z2152,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z739 71),Z4049,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1470 u30 30),(R u101 Z2316 101),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3564,(R Z191 u67 67),(R Z191 u67 67)⟩,Z919,Z1732,(R Z2537 u97 97)⟩,⟨⟨(R u26 Z460 26),Z3752,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1075 u69 69),(R u37 Z1915 37),(R u101 Z2738 101)⟩,⟨⟨Z605,Z3954,Z605,Z605⟩,(R u57 (R u26 Z1244 26) 57),Z2205,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z773,Z4106,Z773,Z773⟩,Z1535,Z2346,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,Z4147,Z802,Z802⟩,Z1569,Z2383⟩,⟨⟨Z334,Z3616,Z334,Z334⟩,(R Z966 u67 67),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2607⟩,⟨⟨(R Z514 u3 3),Z3789,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1127,Z2064,(R Z2800 u120 120)⟩,⟨⟨(R Z676 u30 30),Z3984,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1365 u28 28),(R u124 Z2252 124),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z853 65),Z1597,(R Z2433 u103 103)⟩,⟨⟨(R u71 Z368 71),Z3660,(R u71 Z368 71),(R u71 Z368 71)⟩,Z999,Z1843,Z2647⟩,⟨⟨Z547,Z3854,Z547,Z547⟩,(R u71 Z1169 71),Z2126,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z4013 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1426,Z2276,Z3230⟩⟩,⟨⟨⟨Z179,Z3509,Z179,Z179⟩,Z887,(R u128 Z1642 128),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1047 u5 5),(R u101 Z1892 101),(R Z2696 u120 120)⟩,⟨⟨Z581,Z3883,Z581,Z581⟩,Z1219,(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z746 71),(R (R Z4061 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1489,Z2329,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3570,(R Z270 u5 5),(R Z270 u5 5)⟩,Z928,Z1750,(R Z2563 u58 58)⟩,⟨⟨Z473,Z3758,Z473,Z473⟩,(R Z1098 u30 30),(R u101 Z1936 101),Z2748⟩,⟨⟨Z626,Z3959,Z626,Z626⟩,(R u57 Z1251 57),(R Z2220 u123 123),Z3105⟩,⟨⟨Z777,(R (R Z4110 u56 56) u120 120),Z777,Z777⟩,Z1546,Z2354,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3425,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z4152,Z810,Z810⟩,Z1579,Z2389⟩,⟨⟨(R u7 Z340 7),Z3620,(R u7 Z340 7),(R u7 Z340 7)⟩,Z971,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2618⟩,⟨⟨Z522,Z3816,Z522,Z522⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R Z2805 u120 120)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,Z1373,(R u124 Z2257 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,(R u26 Z866 26),Z1603,Z2439⟩,⟨⟨Z387,Z3666,Z387,Z387⟩,Z1004,Z1850,Z2663⟩,⟨⟨(R Z567 u28 28),Z3866,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u71 Z1175 71),(R Z2140 u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z719 7),Z4038,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u124 Z1430 124),(R u37 Z2287 37),(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z183,Z3519,Z183,Z183⟩,Z902,Z1653,(R u57 Z2503 57)⟩,⟨⟨(R u26 Z446 26),Z3716,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1054,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z593,Z3939,Z593,Z593⟩,(R Z1230 u120 120),(R Z2169 u122 122),(R u57 Z3010 57)⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,Z1495,Z2335,Z3317⟩⟩,⟨⟨⟨Z287,Z3577,Z287,Z287⟩,(R Z940 u3 3),Z1754,Z2570⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,Z1105,(R u101 Z1940 101),Z2762⟩,⟨⟨Z635,Z3965,Z635,Z635⟩,(R u121 Z1279 121),Z2224,(R u57 Z3112 57)⟩,⟨⟨Z785,Z4133,Z785,Z785⟩,Z1554,Z2365,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4157,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1583,(R Z2404 u39 39)⟩,⟨⟨(R u7 Z344 7),Z3645,(R u7 Z344 7),(R u7 Z344 7)⟩,Z977,Z1819,Z2630⟩,⟨⟨Z529,Z3823,Z529,Z529⟩,(R u7 Z1145 7),(R u121 Z2096 121),Z2824⟩,⟨⟨Z699,Z3997,Z699,Z699⟩,Z1384,(R u124 Z2263 124),(R u128 Z3187 128)⟩⟩,⟨⟨⟨Z157,Z3483,Z157,Z157⟩,(R u26 Z875 26),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3690,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1018,Z1860,Z2677⟩,⟨⟨(R Z572 u28 28),Z3875,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1187,Z2144,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z725 7),Z4044,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u124 Z1440 124),(R u101 Z2307 101),(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z187,Z3534,Z187,Z187⟩,(R Z911 u90 90),Z1726,(R u121 Z2523 121)⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,Z1064,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨Z597,Z3948,Z597,Z597⟩,(R Z1234 u120 120),Z2193,(R u57 Z3014 57)⟩,⟨⟨Z768,(R (R Z4075 u56 56) u120 120),Z768,Z768⟩,Z1499,Z2342,Z3322⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3591,(R Z296 u69 69),(R Z296 u69 69)⟩,Z947,Z1758,Z2583⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,Z1110,Z2022,(R Z2776 u56 56)⟩,⟨⟨(R Z647 u69 69),Z3973,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2230,(R u57 Z3123 57)⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1558,Z2370,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3385,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z799,(R (R Z4143 u56 56) u120 120),Z799,Z799⟩,Z1564,Z2376⟩,⟨⟨(R u71 Z321 71),Z3613,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R Z1763 u97 97),(R Z2593 u122 122)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,Z1124,Z2055,Z2797⟩,⟨⟨Z665,Z3979,Z665,Z665⟩,(R Z1362 u28 28),Z2241,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z4164 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1592,Z2427⟩,⟨⟨(R u71 Z365 71),Z3654,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z995 u28 28),Z1839,(R Z2644 u123 123)⟩,⟨⟨(R Z541 u67 67),Z3835,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1163 71),(R Z2112 u97 97),Z2850⟩,⟨⟨Z704,Z4010,Z704,Z704⟩,(R Z1392 u123 123),(R u124 Z2268 124),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3503,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u26 Z881 26),Z1638,(R u128 Z2471 128)⟩,⟨⟨(R u65 Z421 65),Z3703,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1023,Z1870,(R u124 Z2688 124)⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,Z1209,Z2154,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z740 71),Z4056,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1472 u30 30),(R u101 Z2317 101),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨Z262,Z3566,Z262,Z262⟩,Z922,(R Z1734 u33 33),Z2541⟩,⟨⟨Z462,Z3753,Z462,Z462⟩,Z1076,(R u101 Z1932 101),(R u101 Z2740 101)⟩,⟨⟨(R Z620 u5 5),Z3955,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 (R u26 Z1245 26) 57),Z2214,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z774,Z4107,Z774,Z774⟩,Z1536,Z2348,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3395,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z807,Z4148,Z807,Z807⟩,Z1571,Z2385⟩,⟨⟨(R u7 Z336 7),Z3617,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z967 u67 67),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2613⟩,⟨⟨(R Z515 u3 3),Z3791,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1128,(R u57 Z2067 57),(R Z2801 u120 120)⟩,⟨⟨(R Z678 u30 30),Z3987,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1366 u28 28),Z2253,Z3155⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z856 65),Z1598,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z369 71),Z3661,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1000,Z1844,Z2650⟩,⟨⟨Z548,Z3855,Z548,Z548⟩,(R u71 Z1171 71),Z2132,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u7 Z713 7),Z4015,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u124 Z1427 124),(R u37 Z2278 37),Z3231⟩⟩,⟨⟨⟨Z180,Z3510,Z180,Z180⟩,Z891,(R u128 Z1645 128),(R u57 Z2493 57)⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,(R Z1049 u5 5),(R u101 Z1901 101),Z2700⟩,⟨⟨Z583,Z3884,Z583,Z583⟩,Z1220,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z748 71),Z4063,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1490,Z2330,(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3572,(R Z272 u5 5),(R Z272 u5 5)⟩,Z932,Z1751,(R Z2565 u58 58)⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,(R Z1102 u30 30),(R u101 Z1937 101),Z2753⟩,⟨⟨Z628,Z3960,Z628,Z628⟩,(R u121 Z1274 121),(R Z2221 u123 123),(R u57 Z3106 57)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,(R Z1548 u90 90),Z2356,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z4153,Z811,Z811⟩,Z1580,Z2392⟩,⟨⟨(R u7 Z341 7),Z3632,(R u7 Z341 7),(R u7 Z341 7)⟩,Z973,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2620⟩,⟨⟨Z523,Z3817,Z523,Z523⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z2806⟩,⟨⟨Z685,Z3993,Z685,Z685⟩,Z1375,Z2258,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3467,Z141,Z141⟩,Z868,Z1604,Z2444⟩,⟨⟨(R u1 Z389 1),Z3668,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1006,Z1853,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R Z569 u28 28),Z3868,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1177,(R Z2141 u58 58),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z720 7),Z4041,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1437,(R u37 Z2291 37),(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z184,Z3522,Z184,Z184⟩,Z903,Z1712,(R Z2511 u33 33)⟩,⟨⟨(R u26 Z450 26),Z3718,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1056,(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z594,Z3940,Z594,Z594⟩,(R Z1231 u120 120),Z2170,(R u57 Z3011 57)⟩,⟨⟨Z761,Z4072,Z761,Z761⟩,Z1496,Z2339,Z3318⟩⟩,⟨⟨⟨Z290,Z3578,Z290,Z290⟩,(R Z943 u3 3),Z1755,Z2573⟩,⟨⟨(R Z487 u90 90),Z3764,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1106,(R u101 Z1941 101),Z2770⟩,⟨⟨Z637,Z3968,Z637,Z637⟩,(R u121 Z1280 121),Z2225,(R u57 Z3116 57)⟩,⟨⟨Z787,Z4134,Z787,Z787⟩,Z1555,Z2366,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z833,(R (R Z4158 u56 56) u120 120),Z833,Z833⟩,Z1584,(R Z2408 u39 39)⟩,⟨⟨Z360,Z3649,Z360,Z360⟩,Z982,Z1822,Z2632⟩,⟨⟨Z531,Z3824,Z531,Z531⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z700,Z3998,Z700,Z700⟩,Z1388,Z2264,(R u128 Z3188 128)⟩⟩,⟨⟨⟨Z158,Z3488,Z158,Z158⟩,Z877,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2460 u64 64)⟩,⟨⟨(R u1 Z404 1),Z3691,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1019,Z1865,(R u124 Z2681 124)⟩,⟨⟨Z573,Z3876,Z573,Z573⟩,Z1193,Z2145,(R u57 Z2926 57)⟩,⟨⟨Z728,Z4045,Z728,Z728⟩,(R Z1441 u90 90),(R u101 Z2310 101),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3545,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z914 u90 90),Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u26 Z456 26),Z3724,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1067,(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨⟨Z598,Z3951,Z598,Z598⟩,Z1235,Z2194,(R u57 Z3015 57)⟩,⟨⟨Z770,Z4077,Z770,Z770⟩,Z1528,Z2343,Z3323⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3593,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,(R Z1759 u97 97),(R Z2588 u122 122)⟩,⟨⟨Z496,Z3778,Z496,Z496⟩,Z1112,Z2026,Z2784⟩,⟨⟨(R Z651 u69 69),Z3974,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2232,(R u121 Z3132 121)⟩,⟨⟨Z795,Z4139,Z795,Z795⟩,Z1559,Z2372,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
