import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2443930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959791645) (lf 16846266603) (lf 11543273516)) (node (lf 46730922074117) (lf 972891882211819656) (lf 811091) (lf 136352864600136)) (node (lf 125905692565667) (lf 121510330671253) (lf 3326211) (lf 125905692565667)) (node (lf 16040583343) (lf 69825498701915) (lf 3383707) (lf 16040583343))) (node (node (lf 13221798021) (lf 17114325167) (lf 139104127639781) (lf 109963242962996)) (node (lf 12483526811) (lf 5436448837) (lf 2039992) (lf 17046683727)) (node (lf 8412526040113757855876) (lf 136903762026697) (lf 3391797) (lf 8412526040113757855876)) (node (lf 132503030800529) (lf 1013431976714698912) (lf 12482723864) (lf 132503030800529))) (node (node (lf 95117487743109) (lf 1630403) (lf 9298240007368015970476) (lf 116560715481146)) (node (lf 990878240020267148) (lf 909391) (lf 17114816731) (lf 131956697071716)) (node (lf 828759099802173576) (lf 53332555817045) (lf 3391829) (lf 828759099802173576)) (node (lf 101167217918116) (lf 1062975421309026468) (lf 102265050841116) (lf 101167217918116))) (node (node (lf 5436088337) (lf 117111747289221) (lf 9372026984762365821102) (lf 15302418532)) (node (lf 11476983971) (lf 132505178546321) (lf 14093884496544902529086) (lf 11476983971)) (node (lf 130303739125925) (lf 139103053766813) (lf 3285391) (lf 130303739125925)) (node (lf 136901614280873) (lf 8121016393) (lf 102265856147496) (lf 136901614280873)))) (node (node (node (lf 13020446852) (lf 8389042221) (lf 15772442795) (lf 13892943916)) (node (lf 117108525670533) (lf 745551) (lf 2056403) (lf 14228774996)) (node (lf 125905692598437) (lf 990909030104334484) (lf 3547567) (lf 125905692598437)) (node (lf 132503030849709) (lf 17114603743) (lf 11274616839) (lf 132503030849709))) (node (node (lf 22541666164741) (lf 17114325167) (lf 132507057823949) (lf 123157382692916)) (node (lf 2214830101) (lf 14027432133) (lf 2056315) (lf 126458065109076)) (node (lf 127005338443943) (lf 104576584825608357357961242) (lf 3277119) (lf 127005338443943)) (node (lf 1482931) (lf 15504023779) (lf 1695768) (lf 1482931))) (node (node (lf 112711552966797) (lf 55531042054213) (lf 69826438324271) (lf 131953878499386)) (node (lf 1318945) (lf 1958095) (lf 9372081034554964132026) (lf 131956831289446)) (node (lf 102815948431523) (lf 68725987057749) (lf 3359067) (lf 102815948431523)) (node (lf 101167217803412) (lf 1892455) (lf 10469629980) (lf 101167217803412))) (node (node (lf 10805715081) (lf 7822338331541218279556) (lf 132507192107185) (lf 16643981379)) (node (lf 29139809902627) (lf 6107603027) (lf 140204578824415) (lf 29139809902627)) (node (lf 1062946280693907596) (lf 139103322218701) (lf 3408249) (lf 1062946280693907596)) (node (lf 105015911211163) (lf 7584129097) (lf 11274936360) (lf 105015911211163)))) (node (node (node (lf 4630683653) (lf 69823216705583) (lf 68726792478821) (lf 126455380754476)) (node (lf 116558702747780) (lf 1679555) (lf 1728691) (lf 15435874383)) (node (lf 99517413499013) (lf 15101272277) (lf 3244303) (lf 99517413499013)) (node (lf 11879686313) (lf 1585320401457348688) (lf 15033171975) (lf 11879686313))) (node (node (lf 92918464454789) (lf 12752191648) (lf 132507057627309) (lf 136351522422836)) (node (lf 121506840682651) (lf 15906480325) (lf 8523833451) (lf 139652204838996)) (node (lf 15503581351) (lf 14832853147) (lf 3342661) (lf 15503581351)) (node (lf 1466531) (lf 15504007331) (lf 15435874328) (lf 1466531))) (node (node (lf 647185) (lf 97926681079912863791333380) (lf 140203907735783) (lf 13423370312)) (node (lf 10805813393) (lf 101553901283135817486237712) (lf 139105067180253) (lf 136355548954736)) (node (lf 129205167055019) (lf 68725718556749) (lf 3408225) (lf 129205167055019)) (node (lf 1515701) (lf 127008761233574) (lf 125354795368476) (lf 1515701))) (node (node (lf 14027071633) (lf 1035941177416278210) (lf 1085498367919390896) (lf 17047249022)) (node (lf 29139809902597) (lf 1794259) (lf 140203706269886) (lf 29139809902597)) (node (lf 11879702699) (lf 121510330736797) (lf 3539321) (lf 11879702699)) (node (lf 855786745484361882) (lf 6778593321) (lf 125355600674856) (lf 855786745484361882)))) (node (node (node (lf 10000375941) (lf 12819325103) (lf 110016382146554406048989228) (lf 139649520484396)) (node (lf 153933305774088) (lf 1794243) (lf 8523800679) (lf 16643981391)) (node (lf 6641602578041397330052) (lf 16711950553) (lf 3424537) (lf 6641602578041397330052)) (node (lf 16174686381) (lf 123710025212113) (lf 10469212184) (lf 16174686381))) (node (node (lf 92368641532036) (lf 565315) (lf 139104127393965) (lf 13087752250)) (node (lf 121506572181645) (lf 15906480269) (lf 16980599019) (lf 136354475212896)) (node (lf 6789194545579406164104) (lf 14698569883) (lf 3260747) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 13134568224772871192612) (lf 17046683672) (lf 1387137825643986964))) (node (node (lf 1433745) (lf 125908377215173) (lf 140203773485231) (lf 14228676692)) (node (lf 11208532131) (lf 123709085556881) (lf 139105000063196) (lf 139654620758136)) (node (lf 1417261) (lf 139103322218715) (lf 3391845) (lf 1417261)) (node (lf 2039993) (lf 6913040425) (lf 138548935098396) (lf 2039993))) (node (node (lf 46730922074131) (lf 972891882211819716) (lf 974931) (lf 123158724870216)) (node (lf 95119098552483) (lf 1531270608053633044) (lf 3195139) (lf 95119098552483)) (node (lf 12819226795) (lf 9298167940976811344028) (lf 3416479) (lf 12819226795)) (node (lf 1126002723126591642) (lf 8120770601) (lf 138549740404776) (lf 1126002723126591642))))) (node (node (node (node (lf 1335429) (lf 8389091373) (lf 15906726059) (lf 13087637548)) (node (lf 46732801155093) (lf 972891882211803272) (lf 679987) (lf 138551887888456)) (node (lf 125906229436579) (lf 990910679573217476) (lf 3350935) (lf 125906229436579)) (node (lf 8781505959783715651750) (lf 69825498701855) (lf 3441023) (lf 8781505959783715651750))) (node (node (lf 7231862348606289805445) (lf 12819325103) (lf 130307900350637) (lf 12080242740)) (node (lf 14631010459) (lf 6241787981) (lf 16711876792) (lf 17047347326)) (node (lf 11342766243) (lf 136904298930377) (lf 3506485) (lf 11342766243)) (node (lf 16174686353) (lf 1013431976446263456) (lf 548888) (lf 16174686353))) (node (node (lf 95118293082253) (lf 1728707) (lf 9298240007367613317292) (lf 123157785346106)) (node (lf 990879889489035404) (lf 1712335) (lf 17114816699) (lf 136354743648356)) (node (lf 828759099802157192) (lf 68725987057755) (lf 3424597) (lf 828759099802157192)) (node (lf 101167217918100) (lf 125909249589412) (lf 10469531676) (lf 101167217918100))) (node (node (lf 10805715085) (lf 125907840311429) (lf 9372022478413690945710) (lf 15435874371)) (node (lf 15235113123) (lf 132506252353681) (lf 14093884496544902398014) (lf 15235113123)) (node (lf 130303739125901) (lf 123709890928845) (lf 3359091) (lf 130303739125901)) (node (lf 16711622825) (lf 8121016361) (lf 11274838056) (lf 16711622825)))) (node (node (node (lf 1089541) (lf 8389042205) (lf 9224444023324234498218) (lf 116559775957036)) (node (lf 117110136348821) (lf 876623) (lf 2056371) (lf 15033172047)) (node (lf 99517145063557) (lf 990910679573102740) (lf 3326217) (lf 99517145063557)) (node (lf 11879702697) (lf 17114587355) (lf 11543085063) (lf 11879702697))) (node (node (lf 22541666230281) (lf 12819308721) (lf 132507057823917) (lf 125356405981236)) (node (lf 6241394717) (lf 14832771277) (lf 8523849851) (lf 131955623329876)) (node (lf 15503532199) (lf 14967087323) (lf 3350935) (lf 15503532199)) (node (lf 12550840499) (lf 15772459235) (lf 14227767320) (lf 12550840499))) (node (node (lf 918820095555379332) (lf 46734143692805) (lf 110620845065368920025317422) (lf 136351925076026)) (node (lf 53328528777241) (lf 1712209) (lf 2072701) (lf 136354877866086)) (node (lf 129204227498147) (lf 53332555767837) (lf 3277149) (lf 129204227498147)) (node (lf 1515687) (lf 131407143526599) (lf 13892812828) (lf 1515687))) (node (node (lf 11879456905) (lf 8412634141899923931268) (lf 132507124990160) (lf 16644595832)) (node (lf 55528894275619) (lf 5704933395) (lf 140204511707358) (lf 55528894275619)) (node (lf 1062944631225090188) (lf 123709890863261) (lf 3424633) (lf 1062944631225090188)) (node (lf 138001528610971) (lf 7584129065) (lf 13892911144) (lf 138001528610971)))) (node (node (node (lf 10000343173) (lf 69823216705567) (lf 68727060930637) (lf 131952938975276)) (node (lf 116560313417877) (lf 1794253) (lf 137454121795762) (lf 15436734566)) (node (lf 125906229502117) (lf 14564368585) (lf 3260687) (lf 125906229502117)) (node (lf 97318390276241) (lf 1585320401457348640) (lf 15301640199) (lf 97318390276241))) (node (node (lf 110510650499205) (lf 12752126112) (lf 139104127590605) (lf 138550545711156)) (node (lf 86322065875085) (lf 13758931085) (lf 8523833435) (lf 125359358771296)) (node (lf 1384489) (lf 14967070931) (lf 3162443) (lf 1384489)) (node (lf 12550824099) (lf 15772442787) (lf 16107044888) (lf 12550824099))) (node (node (lf 647199) (lf 117111747322053) (lf 132507192058031) (lf 1597519)) (node (lf 15100813469) (lf 123709085556937) (lf 139105000063196) (lf 138554572243056)) (node (lf 129205167022243) (lf 68725718556701) (lf 3440993) (lf 129205167022243)) (node (lf 12416622761) (lf 130857387475110) (lf 126454307012636) (lf 12416622761))) (node (node (lf 14027202705) (lf 1646665) (lf 132507124760752) (lf 13422420040)) (node (lf 55528894308389) (lf 1744981) (lf 1148555359906676926) (lf 55528894308389)) (node (lf 11879702695) (lf 139103053717661) (lf 3187075) (lf 11879702695)) (node (lf 1126004372998078634) (lf 8121098313) (lf 126455112319016) (lf 1126004372998078634)))) (node (node (node (lf 13221601413) (lf 17114325179) (lf 132507057873125) (lf 102266661453876)) (node (lf 153933775577096) (lf 1925315) (lf 2039929) (lf 16644694136)) (node (lf 8412526040113757855906) (lf 16711885001) (lf 3490073) (lf 8412526040113757855906)) (node (lf 132503030833297) (lf 123710025212065) (lf 11274616856) (lf 132503030833297))) (node (node (lf 109960827576452) (lf 680003) (lf 9298240007368016167116) (lf 109963645616186)) (node (lf 720662262378037388) (lf 8707854109071898083468) (lf 16980599003) (lf 138553498501216)) (node (lf 828759099802173604) (lf 16846119067) (lf 3293515) (lf 828759099802173604)) (node (lf 101716973740181) (lf 130307497435301) (lf 92369446043676) (lf 101716973740181))) (node (node (lf 13825851536) (lf 117111478853765) (lf 140203773452463) (lf 15033172035)) (node (lf 11476967587) (lf 132505178579089) (lf 16980476124) (lf 139654889193596)) (node (lf 97318390292645) (lf 123709890977949) (lf 3424613) (lf 97318390292645)) (node (lf 16711622825) (lf 8121098343) (lf 139648446742556) (lf 16711622825))) (node (node (lf 46732801122323) (lf 7969930299079227113608) (lf 974899) (lf 125357748158536)) (node (lf 99517145063587) (lf 1531274456545656852) (lf 3227907) (lf 99517145063587)) (node (lf 16040452267) (lf 9298154428528259072156) (lf 3441021) (lf 16040452267)) (node (lf 3959857197) (lf 1925227) (lf 139649252048936) (lf 3959857197))))) (node (node (node (node (lf 1597573) (lf 8389091357) (lf 16846282987) (lf 109962706092076)) (node (lf 46732801187861) (lf 647245) (lf 13651140118577370775602) (lf 139651399532616)) (node (lf 99517413531813) (lf 990910679573217428) (lf 3449251) (lf 99517413531813)) (node (lf 97318524526761) (lf 15101321435) (lf 3506559) (lf 97318524526761))) (node (node (lf 73735) (lf 17114325179) (lf 139104127639725) (lf 13893009460)) (node (lf 14631256219) (lf 6241755205) (lf 16711876792) (lf 123159530176596)) (node (lf 127004935774371) (lf 1117015867454554312) (lf 3522869) (lf 127004935774371)) (node (lf 1466419) (lf 1013430876934635680) (lf 1597464) (lf 1466419))) (node (node (lf 112710479126669) (lf 1859779) (lf 1957999) (lf 125356808634426)) (node (lf 4228128799) (lf 1695943) (lf 16846250171) (lf 138553766936676)) (node (lf 96218878664867) (lf 68725718605909) (lf 3490133) (lf 96218878664867)) (node (lf 828761849185206420) (lf 1062975421309026468) (lf 13087506460) (lf 828761849185206420))) (node (node (lf 11879456909) (lf 125908377182341) (lf 1974385) (lf 15436636262)) (node (lf 8338730055520019054755) (lf 8265082710607389065360) (lf 14093884496544365527102) (lf 8338730055520019054755)) (node (lf 792728653582860428) (lf 139103322218709) (lf 3252619) (lf 792728653582860428)) (node (lf 1531963) (lf 6912811049) (lf 13087604776) (lf 1531963)))) (node (node (node (lf 2483101701) (lf 8388976669) (lf 1941613) (lf 123156845821996)) (node (lf 117110136283269) (lf 12175328519692063703106) (lf 1859795) (lf 15301640271)) (node (lf 125906229469349) (lf 1777875) (lf 3162383) (lf 125906229469349)) (node (lf 132503030849705) (lf 1144037465621479630) (lf 12080021511) (lf 132503030849705))) (node (node (lf 40134926082057) (lf 104465954111648) (lf 139104396091597) (lf 126455917625396)) (node (lf 88521223397525) (lf 15906513101) (lf 8389615723) (lf 136353669906516)) (node (lf 11745419427) (lf 14832853203) (lf 3178821) (lf 11745419427)) (node (lf 12148170915) (lf 15369789603) (lf 15033171992) (lf 12148170915))) (node (node (lf 918828891648401540) (lf 55531042086981) (lf 132507192090855) (lf 138550948364346)) (node (lf 53328528744465) (lf 62128917192777) (lf 8389501021) (lf 138553901154406)) (node (lf 129205167038635) (lf 68725987057741) (lf 3318163) (lf 129205167038635)) (node (lf 1564839) (lf 130857387704518) (lf 116558702215196) (lf 1564839))) (node (node (lf 14026940553) (lf 8412670172895966150788) (lf 132507124990128) (lf 16912449603)) (node (lf 29140078370853) (lf 1745107) (lf 140204511707326) (lf 29140078370853)) (node (lf 1062946280693858444) (lf 139103322218653) (lf 3449251) (lf 1062946280693858444)) (node (lf 102816351084699) (lf 8121000009) (lf 116559507521576) (lf 102816351084699)))) (node (node (node (lf 11074084997) (lf 1432179320012783646) (lf 68726792429645) (lf 136350985551916)) (node (lf 116560313360516) (lf 1925325) (lf 8523817079) (lf 16107044943)) (node (lf 125905692565637) (lf 16711885013) (lf 3326223) (lf 125905692565637)) (node (lf 132503030833321) (lf 1585320401457250336) (lf 15435874311) (lf 132503030833321))) (node (node (lf 110512261111941) (lf 104465954111648) (lf 139104127590573) (lf 139650057355316)) (node (lf 121506572230805) (lf 15906611405) (lf 8523833403) (lf 126458870415456)) (node (lf 2751766537) (lf 16846151899) (lf 3195211) (lf 2751766537)) (node (lf 1482805) (lf 8634112179769926238370) (lf 16643981336) (lf 1482805))) (node (node (lf 647215) (lf 125907840344261) (lf 140203907735727) (lf 1695939)) (node (lf 15100813457) (lf 132505178579145) (lf 16980590828) (lf 139654083887216)) (node (lf 1053937981860438178) (lf 105181121531399715726917660) (lf 3490145) (lf 1053937981860438178)) (node (lf 16711622837) (lf 8121016421) (lf 131951865233436) (lf 16711622837))) (node (node (lf 7674638256168252833928) (lf 44535120437257) (lf 132506990543024) (lf 13893173320)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 3162371) (lf 55528894341157)) (node (lf 16040468655) (lf 139103053652125) (lf 3219847) (lf 16040468655)) (node (lf 1126004372998078618) (lf 8121098281) (lf 131952670539816) (lf 1126004372998078618)))) (node (node (node (lf 11074183301) (lf 1564847) (lf 139104396091627) (lf 12080144436)) (node (lf 1261025489527668744) (lf 1925339) (lf 25233924214) (lf 16912449615)) (node (lf 8412490009117514285188) (lf 123709622493385) (lf 3522841) (lf 8412490009117514285188)) (node (lf 11879653521) (lf 1013431976714764496) (lf 11543085080) (lf 11879653521))) (node (node (lf 109962438246537) (lf 811075) (lf 9298240007368016167084) (lf 12482895930)) (node (lf 990879889489084564) (lf 663631) (lf 16980598971) (lf 139653010145376)) (node (lf 792726454291169416) (lf 9224371956933029675162) (lf 3244369) (lf 792726454291169416)) (node (lf 99517816152213) (lf 129757741859012) (lf 94568469331996) (lf 99517816152213))) (node (node (lf 2214731785) (lf 125907571875973) (lf 9372026984762366017742) (lf 15033983072)) (node (lf 12013838499) (lf 132506252353737) (lf 2089087) (lf 12013838499)) (node (lf 130304007577771) (lf 139103053766869) (lf 3309933) (lf 130304007577771)) (node (lf 12416622761) (lf 7584145481) (lf 94569274638376) (lf 12416622761))) (node (node (lf 29139004497941) (lf 936859236700815496) (lf 1007699) (lf 126457259802696)) (node (lf 125905424130211) (lf 121510330785989) (lf 3252619) (lf 125905424130211)) (node (lf 12819226791) (lf 9298167940976408625308) (lf 3539325) (lf 12819226791)) (node (lf 3959857181) (lf 16040960235) (lf 98967589650476) (lf 3959857181))))) (node (node (node (node (lf 1597603) (lf 3557138461) (lf 16040943787) (lf 11543371820)) (node (lf 99516339626117) (lf 876621) (lf 2056419) (lf 14227767375)) (node (lf 95119098552453) (lf 972894631594852500) (lf 3514795) (lf 95119098552453)) (node (lf 11879702701) (lf 140202833862875) (lf 10469212167) (lf 11879702701))) (node (node (lf 1122313) (lf 140200551866543) (lf 139104396091621) (lf 116560312827956)) (node (lf 1286173) (lf 7315497029) (lf 16711876792) (lf 125358553464916)) (node (lf 11745435815) (lf 1794139) (lf 3244351) (lf 11745435815)) (node (lf 3959857203) (lf 7181475939) (lf 13422362648) (lf 3959857203))) (node (node (lf 95118293049477) (lf 1613893) (lf 69826572574767) (lf 126456320278586)) (node (lf 6375612447) (lf 1827023) (lf 16846119099) (lf 139653278580836)) (node (lf 102816082665643) (lf 53332555767885) (lf 3539285) (lf 102816082665643)) (node (lf 99517749035156) (lf 129757741613220) (lf 109961632350236) (lf 99517749035156))) (node (node (lf 14026940557) (lf 8412670172896167502018) (lf 132507192107217) (lf 16107724912)) (node (lf 1351717) (lf 8855446076609906966672) (lf 14093884494345342271550) (lf 1351717)) (node (lf 1062946280693907620) (lf 123709890928797) (lf 3375481) (lf 1062946280693907620)) (node (lf 4228341787) (lf 8121098341) (lf 109962437656616) (lf 4228341787)))) (node (node (node (lf 4630585349) (lf 1564735) (lf 68727060930667) (lf 125355869110316)) (node (lf 98966516703364) (lf 1695949) (lf 1859763) (lf 15302516836)) (node (lf 125905424130181) (lf 122060287918278) (lf 3211535) (lf 125905424130181)) (node (lf 16174686383) (lf 1843297) (lf 12482723847) (lf 16174686383))) (node (node (lf 79791760605864921497911300) (lf 12752191664) (lf 139104396091565) (lf 131953475846196)) (node (lf 88521223397517) (lf 14832738501) (lf 8389615675) (lf 138552693194836)) (node (lf 15503515811) (lf 16846135515) (lf 3227973) (lf 15503515811)) (node (lf 1532083) (lf 15772475619) (lf 15301640216) (lf 1532083))) (node (node (lf 253969) (lf 97926090784102505085681668) (lf 140203907735787) (lf 139650460008506)) (node (lf 10625756950164884652048) (lf 62128917192721) (lf 1711436586065690716) (lf 139653412798566)) (node (lf 102816082649251) (lf 68725987057693) (lf 3375457) (lf 102816082649251)) (node (lf 104465954128038) (lf 130857387704486) (lf 123155772080156) (lf 104465954128038))) (node (node (lf 11879587985) (lf 15503794375) (lf 1085498367919390896) (lf 16913031292)) (node (lf 55528357437477) (lf 14698586323) (lf 140204511576254) (lf 55528357437477)) (node (lf 7449600047) (lf 139103053717709) (lf 3506553) (lf 7449600047)) (node (lf 138001260044443) (lf 8120999977) (lf 123156577386536) (lf 138001260044443)))) (node (node (node (lf 13221568645) (lf 1564859) (lf 68726792429613) (lf 138550008840236)) (node (lf 153933775577108) (lf 1794255) (lf 8121147495) (lf 16107823216)) (node (lf 125906229436549) (lf 15101272265) (lf 3408153) (lf 125906229436549)) (node (lf 11879686289) (lf 1585320401323032608) (lf 16912449543) (lf 11879686289))) (node (node (lf 110512261177481) (lf 12349472928) (lf 130307497500845) (lf 12482797626)) (node (lf 121506840682645) (lf 14832738445) (lf 17114833147) (lf 131956428636256)) (node (lf 97318121824393) (lf 14967070875) (lf 3244363) (lf 97318121824393)) (node (lf 3557072917) (lf 1876069) (lf 16912449560) (lf 3557072917))) (node (node (lf 9961593105864873607174) (lf 112713432342661) (lf 140203773485287) (lf 14227767363)) (node (lf 123156108116112) (lf 132506252353741) (lf 16980590812) (lf 138555109113976)) (node (lf 1053944579064422562) (lf 123709890978005) (lf 3514795) (lf 1053944579064422562)) (node (lf 1515689) (lf 6913040457) (lf 136349911810076) (lf 1515689))) (node (node (lf 1220629) (lf 114912455598217) (lf 1007735) (lf 116561655005256)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 3187075) (lf 55528894275589)) (node (lf 11745452199) (lf 9298167940976811344076) (lf 3391869) (lf 11745452199)) (node (lf 1126004372998013082) (lf 7583899689) (lf 136350717116456) (lf 1126004372998013082)))) (node (node (node (lf 13221666949) (lf 2089151) (lf 132507057873069) (lf 13087703092)) (node (lf 120409073885339) (lf 1053962173398220994) (lf 2040024) (lf 16913129596)) (node (lf 8412526037914533249156) (lf 136904298930389) (lf 3178785) (lf 8412526037914533249156)) (node (lf 16174686377) (lf 1013431976714764448) (lf 12080021528) (lf 16174686377))) (node (node (lf 86321394720901) (lf 1614019) (lf 8855504637150434525356) (lf 13893058618)) (node (lf 990879889489084556) (lf 778319) (lf 17114816747) (lf 126459138850916)) (node (lf 828755251310133384) (lf 1810525) (lf 3342673) (lf 828755251310133384)) (node (lf 101716973625493) (lf 129757741858980) (lf 98966515908636) (lf 101716973625493))) (node (node (lf 5435957257) (lf 125908377247941) (lf 8855513644349823500462) (lf 15301640259)) (node (lf 15235063971) (lf 123709085524113) (lf 14093884496544902529118) (lf 15235063971)) (node (lf 95119232770189) (lf 121510733455517) (lf 3211631) (lf 95119232770189)) (node (lf 16711622837) (lf 7584145449) (lf 98967321215016) (lf 16711622837))) (node (node (lf 46731190542357) (lf 972888033719779464) (lf 1007667) (lf 131954818023496)) (node (lf 99517413499043) (lf 121510599237829) (lf 3285391) (lf 99517413499043)) (node (lf 16040452263) (lf 1826911) (lf 3359103) (lf 16040452263)) (node (lf 8389091381) (lf 15906726115) (lf 102266124582956) (lf 8389091381))))))
set_option maxRecDepth 524288 in
private def p2443930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1034267478f81e6183a3b9c81f06f21dcc3c7884d856a0dda3c7c839103e0de43b98377056e1e3c0b447738662212c05d80470ee5212e197833103e920e6147829706ed20ae4158838909301d415b804306f509b611f826c908f086c11947138c721c4c2e0484588a211ca421c0c904650e6e1cd80d50e0a1dec22a84f0908309bc187483f881a0f1a1e0c10907520f0241ec2c9058a0f4a41dc127039d20e62398475056a0ff414f4837841e20d622284e0865b0cb4195830e8f9312543e44833855e0aac13c4719888a1c62418c21d00b520be10b85e0905b03d407685f0905320a41fc83e10be520ae11f824104f120a62f383e30cf9209e0ce87588deb0a5437a482585920b0c2394823835e07d2410c19d00b5207e148829906ed0df614e837686f30df414983788f6f00d43db481d8752204240dc40702a9206607c814902c9205e0a480e4902b0684409c0370281159625584e289eb15cc27a80008a5f1594297481188a20f32407c4890486135c26a832d0ac1203603480130075202e2b182f690130bb418446f183ba07222bbc5770de21272403c1c509220c1a282c5050ad52016041809c9007049c400c217039d1ffe1a482f68ffb11f417b45218a421504241c1b909060bda3fdc31909451fe60cb818700b514662b685188a3b15c404e85098a121472287c50f00ad1fde24483a505520c0a3fac0490fb51fce21c87be8fe3074c3efc12b039d1c6e08287de8dc31b8424584b70e3617ec372c1dd0ce21b923f6c1d103811c6e25b86e10e361fb436347ef803a02423f6c4b707de1fae37e86d88fc70ab415584da8eff0c6c251471b8dc212dc3f186850ce21a8c3bf84870866095438d83c48fd3122c3f3c10d0fbd1f8e25b86710d461dfc3f186c70866121c26d82af07791f9603f87d08fc71b8425b83ed07e21b6437d85fa8fc3122c0e142cd859a0e5a29bc53705191f7e0e981c08e171c2c2a047dd867e136a3edc0a501811f66042834b0fa51f5e18d849e8fab032c04b47d384920bea0edc1db09411f4606587ca8f9f04241df47cd848e0bea3e5c02d01391f2624b86ce8dc312dc33884b90d4618d425e864f0dc21dfa3e3c0e703711f1604182f8808b011405f47c3833e11d2370c6a30ce207f40fd85db0c321b8421c84da8f83048c0e7453984be0f1227fc28d09fe14e23dfc04902d9155e04b856f0a37155c28d46f7890e0eac37b84d28f7b09741e147bb8f56043c09f83bf07860ac400b82688f730ea43a4477d8efa1354157877e8f5f0d743d74121835e085c0fa411b8236000c0904561856a100c14f452983560702289c5130ac214a23dbc10f027d1ed6037805a8f67045408080088f63097c18147af85de0c223d6c3a90ec11eae087826507851ea620e846a8f4f125424e47a5870a0bc4187418d831a016a3d1c41b07560ef23cfc7a30f3e17523d1c3e707ea0f6c1f985d10b76174c2e383a904de04ac1e8479f8f3e171c24e8495092e176c2e9845104de0f341e983a9025617443d0c3ef0b751e7e1fc83ed07c216ec2e885d3093a0ea424a85db0f3b114409583ce8f37087c1e68799890e13b23cbc4510eb91d9625b87648f2b068c0c7805a8a670b8402d417580de05d402d44f789ee14cc146477d89b6135c20e842d0ef9139e24182f889cb139c23b84e48f2718c407986c28a8715b42a1479180b6088e0a382228f1f051c02d478d84b20ef23c5c48709b1088e11181f28f130e24277478784de18b23c2c14903f11e0e10c805a8ee307d43b881f88f030b4c1d2477f89721df625d829e8ef7088402d4779828203640a1477786920e5a3bac1950212050a3b9c1b300111dc60bc805a8edf0ea41de476d81fe071a3b5c0ff03811da60ca842f08e91d9e15882af09a51d9622884ec8ec7114c237476184b20f0a3afc52503711d7610f84ec8eb7062c09381408eb3062c02d45598af215623abc0fb03811d5610d81f48ea706b40e04751885e13523a7c2ef060914161cb85050aa51d3621581990e970b7423a474984de0f423a3c34b05f515462a885408e8b06440cf86128e8710d426a413d821204f23a0c6f90ad11cfe082860e8cb31964004473d891a0c0a2adc56d0ab51cee31c80088e73067c23944a783aa128a0f0c1e1094d1cde17884928e6b137c2bf854e8e6706a40e04731855e136a397c1a9038d1cb602b828d0a1e15d429a472b86e6135a394c4b709a91c9e1b283048aab155c2aa47258aee15462bc85508e470994184457f8b0215fa372c6e503811c8625e84928e3f15b42b5471d87520f3a38dc103022e002238cc37f09bd1c5e17684928e2b0dcc26c44a5862a1292389c36b06b60a7a292c5090a491c46176830e8e1f0264386c5210e1715e428b45638a0e148a242c56309091456021816c8a07015c28185148e13010c02d470781a2016a382c0d500b515162158113077d141e28385448e0705b40b480db02ad1c062bc85768dff077411746fd83aa128237dc1e1094113f60d0814300da11d227dc00109fa13ea37cc5790a811bde1ac8369053d1bd614e837a8de70b8c0d084728de315e42b446ef8af21482376c10503811bae0f481688dd312fc260829e8dcf034c11946e581f6042c00446e38256050214dc29b00111b861b08375053d1b7e12c83028dbb1b7435f83db0d811b761f383d50d91) (ReplayFast.packedGroup 6 0x23660fe85d691af045408085e491ab025406148d385d20d0417b42138426138a468c1fb0c29233e34d84db09ae107421684bb10fd011626b84b90d3612ec43f81a903a2070c0e0801d008923361c584ea808b011404848cb84aa0ef2022c1d103521a6c44980d9039e20c40528044919312e421084d8918f045c08185e4918b07ec3054881800a2202461c1d911831fe411b48bf863619fa442c00511091e3e076878e917b0b5c23a48bb804a026245cc563115922de28d80968fa71be43e948b583b21282459c43308422256312889491630ff422f48af871a0c3a456c07f06960bda455c3a9077d22a608b87bc8e67075439948a782260702452c3cd07a205fc23048a38dc2135a443c005110d228621784da90ff001443f488d8d362244446489f87020e0c396489d8056033404e48838d122244441489b8c12184c216888f800a223a44cc2eb05ed225e31284db09ae107421684bb112b001c00285c49127021c2f248898c7e2224448c4d709b612e425d84390009223e003853a911b135c26d84b9097610e443f488b800e169213dc26f04f5222626b84db097212ec21c8887800e1cea442c0070ae9220e26b84db097212ec21c8881800e196243fc0070bc9092e12582fa90fb077c317487b87860efc158826890f3077c0e148778d660fbc2f74875808605923aac489060919c61328021087605b2337c1490abe001a335c3ab0925199e0d982988ccb027c26381208cc319741bd816905660c2232ec2b505620c2232ac1af0ca7089426181f28ca3130c3aa42c589220c2214fc23f0611047e0b48165083e10ac0038005023d09c61628270800f001c14f4005800a0a7a004c6670011187e32e80088c0719bc00445a58b4a00222f2c66b0011171630f80088b03199400445758b8a00222b9c6610011153633880088a931794004453b8c060022295c6510011144632a80088a1b194c004429985320022120c2410011090e121800885230a44004423f847e0022122c2450011000629580008a1714ac285428d8a9a0a3227cc57509f1015e2b98056865316042a48328851b14ec14640578a1a015a280c51100ad0006280800090e70ea4249482b904a20aa3ddc0050f751e460d7879088970b04225477d847e1df23fbc3630fed1bde12286f6844706bc111476d835a1db23adc1d70eb50b4615e82d084a308e4128424f8472093a017c025005d05d61648174858f0b1c3da476b835a1daa134c23f04d10b9616182e485cf0b0c173445f8592117a1c6c2c70719099e11f826684d708fc135445d85921172230c2c908c10ed612283b488c70b242314271848209c240dc17b1035218e431886510a521c632383e10c7521be1c4839e90db085c116486b84de0f32431c86310ca07fc31f4863836a0bcc05b886510c608ca289c5130429218e10e8831008602fc0618095014a000c00e829d10c521a619b80a490cf087c1194865842e08ca27cc4f90001218e0ab816490c30fbc1fa86c08297052c0b34577869215da290c3490a41217e1d680e490bb12ac24a85778aee133a42dc389074120e600e8094903f0e2416e8317073912162c084848f6705240f9455f898a07ca29ac14b01c9112e146844b0a6a15d42af47138afe159a1bcc1e902c902de10480b706f21bd610585bc86f318241bc86f5104e177237ac3790dd318243ca856187ea184a1bcc33f06f21674304860305e6132c117823303ae034c05885dd101607fc07380f30bfe183c0d7812103e2212c243856106ee0abc1e24379842e0a3e0ff85fe816f0bcc26580b7051e1fe41bc46e78a2e025a2bcc32f065613ba1bdc2b5056e05a21bcc85306f2132c179833f035e212c1bd82b5056e05b4073880b041616622b6c48b039d0de626582f3051e1bd41bc82170e2502de05b856d033206440c381970af2016a31cc63f00b515b62b686e68af31a5c1fa85ea8adb07fc10b835b067e18fc31c883100861684041852101ce05b42b081648ad706bc2a0c4c5029a07ca05cc44f09d902de05b8197030e132c179883900b502de2a080b7017208bc0eb81ff07ea17822a0c4cb05e620e43fc87b3067e02e442c86e90956125424e81ff0ad615a42f0856d0af215ec2a084cf081a0cfc2d080830a420bec07380f3048e0f1c32246e989960bcc41c881f04660344424805b10b6115427686e908e30aac15a847090b707fc324485983ae08ba05cc4cb05e620e410f883101721254424c1ff0c9d202e04185208f67132c17988390ff202da0fbc0f30d8102de26582f3042e06bc4258377056a0cfc0da87bf01ce02dc11681d703ee01dc29041f7816e0ddc15b82b502d21efc06d82ab103e07dc3d98849023d148629085790ad2127423d8479101606e20c9c1850326016a424c84902d906260cd818900b5215e21583c6909300544244855898a0ff427648478f2a211a429c20b03fe1702428c0a303e902de06880b703ed213e228846c8a3f015c28685730a3d1ece3d9816c902310ac08483c68e2707fc1058712851f0a3c14b837a8173132c179837900b203440cb8043017202ec1988377052a0ad437587028a27144c02b40b9817212723ccc4cf01ce10340b6477388a21e6440841f786f220e43b980b100b6051c0f8c1f7091607c205cc5690af215042b5856d0af60cfc03b80b90a420bdc073847d02da)) (q (ReplayFast.packedGroup 6 0x3863e78973116a192c070864507aa0fbc32385e1027a17fc104820d0c3617040ee8931083104f62b3857f0c7e04f439c82e104de0f4c094805a827b067c222844d08a6114432784ab09be1384107813d06fe193c45a864b0c7e11d4119840d08621c1442e88870c860d2413782f1061e0c4c320413d88a618fc29940e18f9e25cc2b785550ad21be445a864b0596191c1f185e1033e25d42ff842b0212151442b8167080e05ec0ab80e108ea09dc09e4545833e10ac084846f10ae09dc0eb8774859722d4325863f075221c40cc874d08561514321878d0c361904429886306920324068839700b60b2c3b148718bfe0824106861b0b8225d449485e1075222d432587ad07861904123825d12ba071c03b82fb067e0d2402b80d30c851f3e45a864b0c7621c41f683f307f2191432485e10f9e25d42ff47cf875210ac3e749758412083430d85c103ba043420c4973916a12743254971916a192c31f83ed07e625be322877d0c9125b642282e10ef525ae10f8175846205d41174969916a192c1f983c304ba18ea4b3c05f00ba0e524b2c38909e1258e37881c112b225724b0c0d3046d257e07383c292bb06b439d495b83b212924a7c0d11062253a4acc013003a04fa4abc017004204fa4aac107008e05b40b2840302ad25464a885fe8e4b133c392839092a7020c2d049518202045439d494f8ff208ba4a2c9450779253609585e08aa3154417a494b85da0c0a4a4c3af0925120624083b8928f01f43e84945804209a2000c0010a61250e25d835d09ad2506190849e927f22242ff4759927e20c43ac822e927f03440ce8236927b24f426b84db0976201a49ec63f06c20dd44038887127712e426a4939863e242249bc265003a0f1a49ac3130dbd24ce00f8244924b18fc1ae89248efb109c26a877d090e0ef2498c10b01f61cea43cc1a910f1248608081150535201e31f84210866221a0e2c1c5100e06b4490492f87520f42496c491060924ae37089009253045c081873a924f12e4249492586de221a491c313060d2486132823e923f04341e1491385aa0aea487c177121d1ece0d987b2921f03840aa418d83420632484c1d9094523ce1818305003e09aa427c1b1047d154e12c83c3091a0c1a22cc45909d9146628c8552903b066411947fb85f21c2e38580988eef07643fd47358e6a0e42167c117121d024608b8090851b0b3c066877683cf1ccc08880ff0011015e02283ef07f20f8c1fa80570c821684322863b0c8e19240f3861b010620743278495093a15a437c828d0c861d3410485fe851b0d24290820905f6039c12388570bfd079e31f890480af0114484828707020fd448983f507c60fe41f7805703ce080c0ff85fd0c421d3431441e783fe18aa02bc1ff0c4218b40ff862b075223cc24e85690df215c42848567095e15dc10285bf0c4618741a482030bfa0664215884f0c6a015c0f3828d054e0bec03b80c30f72011c09785c491e712544798634922707fc3174909808a0fd41f7890912261a3c48249138406244a484c91f0d2e242248fc2030c252076137881c923b0ea42a24515832e145248dc6450f7218ea48cc01d05351c4e38984e2921307444604907810e19622e1c44f097e13aa2c3c5870b861cb2477c389121115760cc886288930ec409783ce883307040e481ad11dd0e060ff859e8653241c116428783fe189a02bc40d0afe1254109834903fe08142df86250c46080c2fe84af050e1044224862b00ae01dc0618043008e171402d8101028a059a02bc2fb113a015a146c419051a15720f3c57f095e0e0419481e70ac9015e1fc8056922f011c30f44498422112427049158b9e021c30f491383a206a4488c1c10227045c089890f820614ea486c2bd057e0e423e6c23b04720bd2014c7cb013a0bec01482508cbf103426687cd0789164e346865f0b261cb247fc1030a91011646f804511fe17e2485c21f0f1123fe47f83e70be2135c26d88c9097610cc4704909862e0e7a47fc5f509b6135c216841d0976238246fc04511fe19341f783f907c60fd436286830d9a1b4c1d488f30db6125424e85670afe12d434f826f079a1114270820f11bd241e28a8830920b07443ca823692070eb41e248818d3e001c00286028d13045c08186588b531a244404355897612e42d4800506a923fe47f80449203109c26948ff87ea0fbc26d84d7097212ec47bc8fb11ed23f6217843911f123ee213843311f31a5c0038005001123de360868f085a001c002857291eb18bc213862a91e7114443548f1897212ec44a47ed83521fb2477c0870e75222e053809086ab16a425c84bb11150a96152835491db044430f40a589760292475c077054523a6023854c854706a40e881c285430a8c15082fa91cf090c12284928a970af415f839489ff0a9c17d42a585ee0a9417c435589fe152c1aa48e5803a0022055c0ab05ed22ee053851f835207440e187ef0381143e11d823905f1015e45d80570a5a0944014809889f310d426c432985d20d041c0832885d7015c287852d09f20bac17b82f9054a0942063c0c5018e138a067c51f019d238e16082bf09bd084e25a83830425111e25a8211088e13823c5c78b078923862f58005000e1522022c04511bb22d436b4045916a192c02288dc91bf1e54119488d911a185246ec631111a234246dc0cb116d) (q (ReplayFast.packedGroup 6 0x1a5a4b4c10d0251144600e8510904b067c41248d583ba1d5a3c2c80300b5060e0b581828cdf17d443086d0830705244e3866f08ba060a32ac6a7010616ba22ec189086205a20c1c1490caa19bc14a845d042e05244e387f902ca03fc06c866f06f6272c00181830e0e2352337c0030f0a085c337426d8d7e03cc316416b9396271c0a480030f0a1fe40b280ff02d6085c337809506f6030a0c9c16b00061e140a487f9138e059407f89cb0326132c13688d4902f17b42bec6a707de1ab213dc62910c61ae2136c37b06ed05ae001878502921fe440b89c702ca03fc08f80e702d6272c0b4826d0326034c38380d112d200e410c87b3095209ec2be86b307d617ba2bec16501ce05a4206857d0bda177c241859a8afb05940738169081a15f41f585ae8afb15f41f5862a8afb120c1f586a68907020c1a484cf0afa15ec2928543090509ee36086ab0c5e17d435b85b301060fc4290867f04f61b420c9c9c70292000c3c28193132206240b449bf83b226020c9c0030f0a05244e3816b137e27140c986c507d61b4a13dc31b04f5274604185b4932327144c849bf8292271c4df4193832617e24e7c6c5139b0fbc2fc4817824a205a4e5c7f900061e1410b866f029207c43d98489139619820c9c1931031272e05687f9046507de2fa81f70c5d272625e872a82d704044e1816a81cb06cc0a481f3138e000c3c2818901ca047a29cc101086e14e24e1c4231385271e00187850092010c00384c50f2103960a480030f0a06cc07c881910ea012400383b301ca016a4e2c439084a001a08fc1690862047a4e1c437000d27062628492816b0c0c05a8306937f1fe40b449bd93760fac1fb867a93771b041f8867e9373094c1b88302936f096c0448306936b0ef44d9c021047d030626a82b509ad013605e80c100c601321bec29506f926c60d581c2935f10d425d84d88f0b027c26386670f0926b604182f680f301e444c49ab8a8a15a24d4c21903e1269e1b688a2934b130c4a649a388e60ab4236475f8ebe15c24d0c34905f5138e023816c82df138c0b784de82a3131410c815103e502e625f80b88a8b1be43808544933f1be4241499d88360efa4cdc14702c92666263809f03e9157e201855e807f034401f80c2932f107426a499581e203a427d49938852106c440481783660ec407c8816932310c420f8880931f053420f844d0815255624683bc8e4f0d74269467184c219c2287c2ed0e4d110e26184bf098218fa21ec43d052a110a175c50f05d519c600d8670913f0afc44f474983ae1d22499c48d12651eee0eb88208eb3075c3ac45c9800625522c3c5c90b0d19be0d9866e8f6f1edc3dd475b83ae1d6a0a5c4230295232e1d488ca931b10a4465489b91f6226a483c4270edd23f6045890691f7109447e488f884223ea443c609111d18fe31f888690ff1a6c43f4737898a1cda325c8b50c95052e080814a930b23a406146a38d4600144c2498b80da00e24c4c42509a9261e1ab8363000d261635180070a99255e17686ac82b70104010801502b605840fa8075057602c40514929833a24a23e0c69b02560ea43a487c10eb60f3c2f2876308c2255c1fe83c6930702242f242f98106092417c4981842e06bc0e74749904e1d224b1c141027603e42f247498256258c3a447c18f8203f4438883092c7123c095896292ff108426a475b8eb6049c0c5897f002a04ea4bfc05900761d6a09fc871007604fa401c1af100525f604485c492670c0c499830492f70dd426d4031833a00c40a149798216187a4bbc4ab09bd25d6261822509d925ce07d810b0011050609d801502811f060d887c092e325bc31981fb0c2d25be0ff82030bf9258e0e78141006e20c2410c1af042e073c093882112c51c66137886b0e320c3a4b6c035021e050a4b4c2ad05cd1d5e0d6875684db0ac413649638e0e08b24aec217045d2536110845509d924f61c184e292630ff42314929806e050a393c3110e4d246e1c384c109dd222600b826c910b06c41204871827601ac09f47e7814607e23e7c08500fa16aa3b1c3a9021e03f412083d08b97172c44245518aa20e423a9c69b084210cc43f474d8d3610b420e887e8e6f12f4263888082fb193c10285da81cb05e40be80e48e13130439b463982061d4a2abc005011d15163fe84ce8a67122418444e180fa1f5220cc7650f2a25b2165c45b044213b213bc557093903ae07584fa82af10b426c413d889a0ebc4354129833e077409d40e1889a0ebc1e7404b916a192c0258497092a191c32780e10c92114409483a90c8a0fb41f7863b0bc209bc09583d2825322d4325886b079e18ec09583f90bc1038645a864b07ea2534094404b81c2193445a864b0c7e04f42f0804b0c8e0f6c1ea896e827b22d4325863f07ea0fbc4b7404b8256012c30d893103ba258a025c0e10c9a012c2ff82070b8222d43258971127a18ec32283e70c92067c09e847308a618e40eb8814827b18fc170805b08a609bc1e9404b81c2193445a864b0c7e064409e8109020e19141f383ed0c9218ec217876905aa0b84444846d089a114c443870306c2012a09ec19103ae04ea094c8b50c960fcc1f3891a81c3038432488b50c960f9c32283db0c8e1f3c1fa85e112ea17fc0848191075222ac4b484230f7204a4092815702ca04f430d895d0fcd04f631f870910a5) (ReplayFast.packedGroup 6 0x175c21282070c29246626187f884c304e445a86d9043e1ab4189891904c21b5a3cdc26f08a21e6a48cc139116a1b6425b89190d860fac368841907b21b2a130c20b03fe08242eb864b0c2a230c332856b10fe17941b8826093db135c060835d10fd210618b884093d712dc4f4c42709a9279e24b89e587de1afa4f0c4c313c126de1768259062609bc13f8279136e262a4f1c0070a5527860d7849293bf06c42f249dd84be0c2249ac3f907ea19fa48cc2ed0626096449a830706de0d7443f8753075619ac1e281b11231276e1fa86d493b31dec276845500b5275e2fc868307e21b124b5c96b0eb9275646088908fa304e42fd86b10c3203b43e849cb8bb61a8c10384250c3127161b085a8938709541e3482d896e1caa3c7c82d0f1e1772410c2ed126902ae05588208f0b02ac3c241838156060a22ec0ab08b905ae055816a832702ac0c9474981561d224c3c0ab1389253e05589c2823f02ac08f40e581560392482c0ab130d0ca60558328918702ac4e547b581561ed22abc0ab0aad1eee05587ba8eb302ac3ac48c18156253a383c0ab0e0d10660558418912302ac461477d81561df20c6c0ab0319211e0558904906302ac460400581560012413c0ab1121001e0558006901f02ac418477b81561dea1cdc0ab07351fee0558846831302ac0c447c78156203a3cac0ab0f291bde05586f68e0b02ac382477181561dc23c8c0ab0f211e0e055878280b702ac02d47c1875210ac3c6471f8c32082436d4499809205941bd801d0185098e21b826284c30224130830a84c7045413183c685f307ec32542c38ec604ea09cc495116a04e436b82c30ff104e624a88b509321b2c38f85f70256275409c86d10586192c0cf896311a10b0e4ea89d68273125445a84990d961c7c2fb89d50586137423287c10d8602ac0418495116a1264365871f0bee04ac23c847b0e92209c340824905f21fec2a380270a4a1f1c09c49d7892a22d424c86cb0e3e17dc095898093ab125445a871f03ae17da161c495116a1264365871f0bee04ac35681d709ba132c161827313aa1b440cf86e3028200ec034823693ab125445a86ad0e3e17dc0eb84dd0932132c16186cb08ca1f041f486c2935b0c0c00f8304931f02ac413492786ba0dbc43f48d787521d8c3db813e914b0ea446488a48fa311ec041856308f226b23d2c43309b11e2e0fe85e08e3f125438f87a50fa20c4c3c547d1924e1e9424a87d10da21c7c24c86cb131e1e2e340892711ae12543c587a5036a1e4c38f870f00fa07fc10485d70c9618541af8371042e15ac43f498f827a09bc3888833065621fa493c4950f161e94361871f09321b2c17989570fa21b44493895f87e21a02387c02d0e1d249e189813d04de1c441828303003e094c42785e510fe0ec419a849291af1e9424a87d10da21e2c0da87930e3e0bcc24c84dd08f61b5c16188cf0d360d9403e850f0d711f4624a878b0f4a0fac36146f180fa143e37887d085871b5c17989570d961a0418982c306ca143c18148af875e13144c747f983fe192a3c5c4950ff2192c0ff84950ff2192c3d2871f05e61b5c3c581fd0d3520f625c84bb10fd1e2e24a87f90c9612643d286cb07521c7c179895711a210d427c88c9097621fc12f853906121e2c412c01d0bc91fe624c84950f4a1b2c1d4871f05e6255c0d78493097a131426386d710fe1fe41b8820b0bad1fe612f83a90612082c2eb80890bca14e410486148f4b256c38f470b86921c2a38fc8b50e3d1c3e23d870f0371158e2b181b88e3f126424a84dd08f211ec36586ad01061c7c36b87a50c2a03b40dc85230a0e26b43e2833f048e1fe436183eb119e1b423fcc3a91192241c36883f70d0209bc45247a5892a1ab438f86d709321b2c0da87a5092a1ab438f86d7010611e423d81b90a46141c4d687c5067e091c45086d107d61b0c21a88d70f151e960738793075210d41df471f892a07fc10582090c96175c30a871f0f3302ac3fc471f892a1e9410b856b0cca21fc024808308f211dc23d871f0d721ffc2a385430a4a15ec3cc81b88e3f02ac10b856b0cca21fc024818301a60dac06180bf0bca0074009871e8f4b02ac10b856b0cca21fc0248183067e0d2435c80d3018602fc2f2801d00261fe438fc16502da07bc15680750f2100e61378317027a0b743d2871f10fe0a0412b82af0f0201a401c450f8a1e007c13782530bca1e9443f81b10762249a38fc2dd04f11c3625e84f88e1711e4041870b13590b0e36589570d5a1a0413782c30e2222bc19a832b09260c0c182801f109d1bc638681b88d371ab42eb83730dad1a5e35785d906e20d7c440469386e60d741b785ca85870ec4246826f06261c44457832b12650a5e2b486f90ae2149423c847b01061f140dc824712bd02ae055869b052e0f6c1614675835e07ca055c1db015517ae0c8886285870b0c34940ab815617aa161c0ab0bd604ac41e40ab852e0b0c1fa869a815302a4055431b932a14da164c103022e090a161c909063619d41fb8297852e1a5c16182c908d51a7e25e84d489c7041c271468f820a1bc2304c08b0545144628480c9012d0a5e45a869b104a0a5c1f7868e852f1a5c14b842b111e1a7c28886088c4b1c7c24e4511841218940e882a30fda18e428849d3861a124a4e3c217035e12f40f949918486124a412c5eb104a)))) (q (q (ReplayFast.packedGroup 6 0xe2427887890986155c1f589fb007a141c072838909e2116c22889bb0e0a23ba2abc6b10d7d04d648d81b507121e2418884f1097e21bc3aa80d30e1e155a01cc03d0a0e246c07288b50d860e243c48489097e21fc1f883eb0d021b4418b803902691c3e244838906220b6409a845b0e0919fe25f89ca8a0f04e445a86d901ca1c2a23dc8b507de1b62072c0e5043e039428384c1097e130c244847b016a00f40da867f016e1c3c32085a906d61d060fe85cc8e1f0d8c1b3831104be155c183467f807a039428384c1097e130c23d8497016a27ec33f838909e21ac622d870500ad19fe188825f1295141e01e890b01c911ee01e80e5016a098648c890a826b0c3c1ce82d304e1039605a803d116a04e436c80e508f61ac405b820b0bb6034c130870f062e1e0409a447b8272082c2ed847b042e212223dc31101a60d9c16c813481cb02d4072803c84c3085c02b413582720e7c1c286a3099607fc38f856b0c9d039609c88b50db2132c07286b10416176c0ff871f01a6193c43181970f21039609c88b50db21f241d482ed0a0d02d601e813504c2039424b80b50d9a087c1c48789091221044eb42d986221fda14bc3170745039645a80e484c300f409a88b502721c2c36c4135826a125c130890b096e130c25f84c10d9a1934440821f071213c422d8705052e216c1b58a00852f0b6402d426182721b6c4d385db0dc2081c3a18618826b22d409c86d901cb1b5c05ac4b7121500f623c803d016a039409a894d0106082c3ff87410f3d04d601e813510ee00f424b80b501ca04d414b826113fd0a5e04181b508f211ec13685d3117206e2130c84d026b098401e8497026a1ad435d821f096e1d7427784570716030413dc005000e187a09ac03d04c204d424b86cd13d60fd4364413581ca00f405a808308f211ec1d482970f3e032c45685470a4a142440281350371039605a803d0fa2214c13d80e5007a02d43e889f710a5039601e80b50fa2214c072827b84f6130c33f427b90a6125c1fc867d0f2e24d2072c03d016a1f44429849701ca09ec35a879b13870fd435b427b8986020c29081ff01da110c32385ff086e232a072c03d016a1f444298497116a06d407286b5075221ac22d8707041218343cc827a81cb00f405a87d110a6020c24b81b508f211dc29083490ffe07fc07380ed0a8615ec267840d07ea012c1e3825d1386184436480e50b01270e3cd87b9025e0022429c4cb010604e423c84770d7a14841a487ff0e3e07fc1f780e70a86193c363857b042e19942b584cf07f21a8c20689c30d091f4601e87d113ce27fc3e8884d84c227bc01e47d184c200f405a82f3092e1f4425b84c3097e13043668881109a1e4a3e8c03d016a1f4424b86cd0e86135c308833f01da202a3e8c261007a06d41d487d10f2e0fd436947d18e861ca426b80c108420d840028007023208fc1e14261807a04e436d870b016a04e437082f309ae1d0c19f87d0816b098405a84b70986214c4dbc9bd0d5d21363dc88cb02622134383805690a7098405a89b7098612dc4298a02940f173c502c1fd0c85214e261885294071934500c1fd0bb126de01e8497136e27944db8261007a27bc4ffc3f907de19ea4fec1ff0c8926de13080b5098612dc01e8497136e1b344fdc1ff0c8d26de13080b5007a26dc25f84c104be121c0da893507860ef42288429085611244fcc005023119fe1fc867e816b098401e80b5092e1aa43cb89e187ea1aaa4dec1ff0c811d9610585d2816b02d401e849713ca00f405a826113de1e5c4de41f785a20e4205ac1f704c200f405a8764929b082c2e74765892e082c2e982ed07522784429425f84ca097c378c007047d02d601e81f7092e1bc417683f90cfa096418980b503fe048432346f1807a07dc13083a9136e0bb41fc89e10cff07fc31d41f784c200f44a681f707de1b120fbc03d10ee1cac24b81b508f627dc1fa81f70cfa09b437885d283ef1d943cb807d036a11ec33f81f70a1d1d962ea821f0ec927de24b89ef13c927d600380050b0127be3cd8860929b098401e8497129a27bc36685d907520bb44f089f383fa19324f7c03d092e0fd417689ef13d61b224f7c3a90f2e124c2ea81af03fa19224e5c4570eb9253624b872b0d9a26dc3c9c3f90d05098601e81390d620984370870b02721b6c10585db0d621f244db870e84c304e401e82610e1f0fe43424261827200f413086db0416176c3e489b70e170fbc3634507892606bc424426182721cac26b80c109aa0d744e5403d916a04e436c86b9007a1c3c2838681005a0fc436182610e161b5a387c4b70986148e3fc86d68a0f020c09c88b50db206d423c847b0e1e1b0c3c981b90a46141c3ff86d707b20fac33784190d951c3e0418139116a1b6423c847b04c21b5c1a487ff0a8e150c10485250af618540dc80e7116a11dc0ff820b0c96175c2678515881a14543c8426189ae1ca43a187530c2a0d8410385d6807b22d409c86d9036a1ab4130868113de1b5c4f9803d0f261c3c03e85d7123204e445a86d90da227bc36b894d03fe0824325861504361c1c40e49f3916a09844f8c3f70d0100f645a86ad04c227bc01e86d69187097c21b83c6807b082c0ff82090bae192c30a88c30bca09940448115008e2024011837106be00f443f84230a2927be09c88b50db212dc395872913da) (ReplayFast.packedGroup 6 0x12ec4c34a3b803a023a51cc3151295029625e80a4946f1f143f649498f5a040c08b82408ce312fc4a440d981b203740e740c5835207440e7409b818a026a011c047004619c40a681648fa310e43e849ed931227b250dc25f143528d607e813a9467265c4f648fb86e20d7c13d40f7867e2082075c0f701d5226e47d889b083a184a4dcc605087226e2518c2e108e928be17880a106790d1e359867907e217ba126c3470499283e13d841d0d6d1d9e44788f7083a1b0214bc2dd07120a5a372c1a90dc915e63b384330edd117e381804300b5101e27684d70af2030426a83fd03ed05ee203817b08bd237e19f88de85ef0ba417b42db8bb20dac35d419b85b6066c5074a2d818a025a437c86f0c2928ae19b80a2928b021c2a648e3880e243a240c4810d711cde47184ab0d3905e60bc805a8567121c4c6873680370acc00d48bd917a0efe4a283be945312ec1ac8900943f095450f487589ae21d426d4a2784b204341e18553090e0eb401f46f1935a0c0c129c2530de128960c185809447002407f8612944312e428a4a1f88520f1a50ec08d0bc9286e21483bc9433023430f4a17898e124a50ac4c704bd284e1ee83df0bcd284604480c2941f10c423a4a0d8112187a505c08d0ae9282618189ad047d280e0468008940326b404749bd839207040d688fc83cf079c309499d875626723bcc18d0ef1169604485a490eb10b41aa440987c20f5433d41e983d2025400e8874876b125413b40e38812038c1da409d813a17da0fbc005000e239a0adc29302b500ae48681f6804b009401542a589560a924c2c1831309015e09980568af727242bd448183521202499c037126526be1b089ae8a730eb429c49bb826626ea28ac3650a29264e213899289670acc4de44b187ea166a152c4b1096611f415249f7886e108c44a49ef8866221a4f1c00513c526e63028987137127ae25c84bb0b95279e28b809892b307040e1863911c91e460c68791027504fe4ac813e93af109c37b83bc933f044407f85e492cf040c08b800890a3243c14e84c510a11e463c885f6927f16ec085857491ff043447f47c58f8a041407d810b0a751f162ee81110f8912060ea873310f2073c00e80d90c3d09a624085d88037006c134489f9126175a3e2c0ff0a911e9621584748903021c301424984921204267447186f60adc238817b0e051e261ba87a4854b0a943fe4747810e002238dc1a903a6070a04ec1a9013914fe26b84bd127d140e0d4871a813b074c3c4400f8e8e0274007805e872f01fc04b42a186ea09d621684da83ef140c44f853f03ed017e17d8397013a017c150827505a200bc285853e8f6f12f426b45a392ce026a2bdc4bd13ad156e48087b7120d093612682fa8a8710e426c42eb8dde267a015c00d010603cc015802d01d20baa11cc23b0472195c3e285a282730eac09c44818af6156c2a1848105e9139616082bf09c906160c2899a91330d7412f407b80f622624ebc4d7018213541b089cb883a16a228ac35d0a2926f600d826a937720a436583e50d0126e621280050a5525e621a869e91ff045c47f493385c20a02497c0fb12f1246e07d810b0cb121262aa856e853f090c14f47138e261272420c1170206187a412c3750d451fde21688948f6f0abc26fc907084e09a401088aa889705bc22584de8f2303ec08585e48f131d5c0e18825038119fe1d8884883270054010827c807f02344734039807224bc24b85b1126600fc3fb81930072166a161c48f02561edc16142d986de269a0c9c841126600fc4978039043e246c33f821f026616dc4d383890f1213c4261845b0e0a0b642d580b700ad00fe420892f126600e42db821f03fe082c10485a10b3216742618665032615ac11189a70b4a1e44383879910c600fc2d54841926612dc01c821f0cfe210406089a7800a001c2d2406d80da11ba4b5c1ff0b6d24ce4978495007216e2497c039123322d42da484189822102485c1a308e9241613288ef822a0f12466c6150862107c43f48b989822332456c7810bad21be21b842310fd216e00280070ae5214e0c686e280e701cc236484d886a0f12424c12f07a119ae335825e90830e2c27747ff8c9e07f43ac85da8fef0e24095821f03ae15b427747d1884a21fa3e4c3b112651e5e25b896a8f030d841ba887e8e1f081c308413988420f1201cc03902721ac610f81d70d2f263c1174557891e04ac1e88141110911de1d487ab08ed14561b7827a8a0f027c13d447789260b0e0958885125d098617986930d2d05ae12f83c2827300e445a81390db21f2409581d70e921a14130816b0da909860cf82c307da1b1a0b5c139116a1b6401c87c90e920fcc34240e586c2135a01ec2ed062626e201cc139007217ec10f803d0f1212dc26180b5826a17e201ec139007222d42fb803d041616ec05a80e50bd904d60ff85e081cb17ec10f84970be608240ff85dd0bc215ac261866502d6088c2a488e100b600fe0448371007d02d601c88b50bee17bc01e820b0b7604e42fd847908ee020c29083490ffe039c2a181ff041215ec2f085dd099e130c28a403d807204e42fd88b50bee125c2f985f90cfe087c25b84ef071603044704039807a02d42838039043e098405b891b07121e2426184bf137a0d8c1888905000a090438840398a0e087c01e80b501ca141c01c8497026a)) (q (ReplayFast.packedGroup 6 0x1321e6c44d00990f2e1e5804c87630ec4026412b825601321d7c3d300990ea61e7804c86f30f440264345879a0132194c45100990bde1d7804c856f0ea402642a18792118a138c3c904e109b6371804c835706ac32841f5868a0bda066c0cd0b4502ae26184ed09de02ac40d8a2b03e102ae0d98a2b03e9013602685810d510136055804d0c2102ae055853f0d99013602686b5148e18b429986cb01561b3410585d301a607fc32380b705e60ca41bc40ab8a661b2c055826d0d920fd4150426d8a661b2c055826d0d7e0fbc150c1d70be509b60268a570d6902ae523862d0a661b2c01c849d0b021aa429986cb148e18b402686b501561b3410585d301a608244a78610815715a42d885810d52291c3168083015617cc15b826d05420baa2c0c04d0d6a291c3168a4506ca293a10cc4270dee1d2c45e40ab81561b3415b85330d961b7402686b5148e18b40cf8a49046e258438285d3043229a2055ca470c5a082c0ff85d30156191a1bcc379018514ce02687770d690ade02686b5103e293a150c33f149d063e25b821f09dd01362d8804d148e18b429986cb031e0adc366820b03fe082405b85d30c8e184415086a8856f013419f8a470c5a1604354880b01ce29841ba82b70ba6081c0fe86110c8e05b44bc819114a916061b78a60831f013415a818f13ea14cc3658a470c5a1604366820b016e174c1af86a88b03013415a818f13ea14cc3658a470c5a00e424e85710a1216041b087d50ba5063e29986cb148e18b401c849d0ad21c04026833f031e1b3c36684210db9165610b86748a6707642994581948e18b403e80830d520dcc2e94533948e18b42c085d3040e07f430886470a661b3425e804d0d3e03042128a6c8b0314cc366804d067e063c3648a470c5a0dcc35485810c2207ec32380ab0be603b440586cb07ee1dfc33e4581809a0dd41b089f514a62622299c04d148e18b410581ff0412174c323861114b602c44d4404d949e1b3402686cb148e18b410582090ba6275430843298306299a049c10703090136026818f0db90136523862d009a1b343b2804d0d9a0ca43548a470c5a024c104861113f6060c51f858089c70424426404d81260ca43548533009a174c27184f90c2114ce24489dd14a5138e52382070c590136523862d06521aa404988c90a6618440fd8647097a1e244fa84e3013e0132299c8c9135e13e412f85328653291c316870d0ba6024c194864703f6184451888c9135e1fd44fa4329865217cc38685d30b2a1b3446484bd0f1219944fa4595831e1b24523862d0d22198c2ca8a15063700e424e85690df20d2403d88d30a8a1484209840f06350ca6523862d0e1a174c3dd864703f6279430883290d991c3e4c7822c8e1b291c316870f148e18b40fe864704161c321bcc37914651c3638686cc8a7f291c104862c8127024c52786cc812714fc52380930c5a07fc10486470c220de4519804701290de60498a6f016602543cc801d06f208ca537c0ad1351296e11b8231032e1e0a4eac1d913a9293e523862d09ae1edc26d8a530c8e10e40fd86108a7f14fc527864694ab09b42f94a4f948e18b40fe81ff03f6174c36686110112261c2c04a3d875a28960d884928a7f291c316853f0c221edc10486cc8a7f28942e9815903ca296c29f86cc944b022451242a183060dc41af858113ea011c51e418f948e18b40c78647054207f42e94a3183fe1b3250ac0830b610a8650a86cd0542294c52a84d6942b063c32389e5948e07fc316486590ca03443838783149d21961188a71046d063e53788650f0629cc0c7822f03b21b2c51885f3142a0edc4f24a7394de016c432c1a301a22192538c1a30f0529be2e98a470c5a082c36684bd09ae030426a841d14db27d4535c3310241298e1ae889a94ab13541b08a5494631d642e981d7033e291c31681fd12ba191a498c2e100b211cc4988a30942b285435f4a35824628d250aca470c5a2854366842714c61a7c2e98a6983fa191a50aca470c5a082c10481ff0ba618443238183142a299e0238580942b10ac0cc8183142a05b2532c7071352051c057816894c7109c4bd8a6194a6135252fc42709b5297601c849c94b7291c105862c94b3091c09c4a51891207ca42ac01500e91b3e20684cf10ba12bc3238a5110aa1b3a40fc36906b2294c4bf89f48737103442e4297852e0e6c40f4a57884e135426d836914a5295620e89f494a712ec25c89f494a312bc255864704361b3a527c18f045d293604681c89497263c11b4a49845e08c40c78704948f0a8c3f68a47003a1602523c6fd0d9607443ab863913ca17ca522c6cd0412082c0ff86110ba6191c069836703061604508c047142128ce4d480be942b04542c0494f8f32218a271c8c904ca1ebc0024329821206440eb843509c60ca40b38707028a1602493c94f1205004600882509247096449144858072069c25a84848063043c01845578aae1f7a12dc8cf146612e4493425384b6094a22cc4bf08b11d16003800504d708fc12183028497122425d84b906121974002826a8287039c07a8745028501ae035827c8103020412544ad898a2852208c4ad0822133a47ec8fd0b99290e17084729483060c2ce42d985b2135a51fc26510110b661ae82d88493105c1244a3d829a1e640b449a98e0e051c4d4415382a607ca4c3c4db09ae) (q (ReplayFast.packedGroup 6 0x1e64508870714ca005c0a382c514a20c220f4c43d00ba07fc321820b0b9e024c47d81e3829a13142ca41058e0e1e644cd409383d2190c21e8221012604142e782170f322994116410583c61ae437e81050c51024e0f186b90dfa18a402e894d03d2190c0d781e90c8610f410b80930a82266413d8437068e078c35c877f0443078c0ec86b883c7024c2f781e3138507a602e8431012617bc0f186b70dfa0fd435c41e383c6173c21e845f090210f40f186a50b5a173c04985ef06fa032438381e90d7a125424e85710a12025c04183ef0c52174c35941e9887a066411082cb098207a21bec43d03320df443386bc890310f40f185cf0902117e4ea86b8886307fc314437d8d4a0174218843d03c606642e780930bde132c02b855d067e0df4314885d081a0744116821d08bd10c621e81e30332173c352805d0996060c20f855d0c52245421885070176030c04f83768a0f10f40c18916886310f40c1843111da1efa0f1c1050c521bf435c80930bde0f8c0f1448181260f8c2f741e3820a18a437e86b9012610f42e98876820b082c02e40c783221bfa049c0930b9e017406382050c85031e21e80c70c52041424040c780ba2534049c43d0322029c06386430306024c34586290a0e1ae40f1886c8d1710f448a868e812710f40c18707135202bc049861e8a0f017421e81830322218c352861f020e011c5088165029a23ea20fc43d14ca26a4218841f0a0d031e06381ff00b919e60eb822c8c1b0adc3c6440182061fb2055c9a5080202aa094c0fb024a04a221ec43d0c521bf435c860d108224bc43b460d887a1fb4314448183ba14a222cc8510b2910f602e82090c19100638387fa809b04ac0eb819f102a203c02642b98e12097a0f4c45908aa268c13d41bf8b9e1e0c021818301a2030c5198915141a07a202ec05d0c5206fc35c82b903be129428f42b980ba18a40df86bb087a135c26d84bb097209ec15c8481043a0294200443d8d760dd41b0827b037e1ae402e8629097213541ff84a70352274a0dfc6bb087a19e40df837506c209ec507893a8cf31aec21e867909ae136c25d8a0e887b10f41fa85ee837f06fc02e851f0c5106fe02e8629037e1fb233cc2750d6d06fe02e862905461aec33c805d0c5212f4321808b143206fc2e7876b0402183233cc05d0c520a8c02e8629143206b43f680df0e2d10f602e80c78c5224bc3f6405d818e017435d843d0c1919760eb895d042e08c40c587b48cb712e44cb45158a2a1bc223ec795045d11065008304887b07ec220864281f3067c20e83cd08d9033e21980fd1205031e02e86bb019e145426b86bb097a190c32e843d0d721aec02e847d0d6e031c06780f90bde06443f9827b135e0f9c359459187622892063c43d00ba1aec23e80f9018e17ba067c4b9019e109425c8715140d11f621788a11442135207cc9c30d71033e0a68594818f041c07c861e8133060c506405d80ba17bc21e86b90d7602644e140a98ad21f7417540998efa21da02ec05d033e1d640eb85cf12ba281202ec6b70d4a1ac435e81d7087a1ae42d68039093a15a437c85710a12159c2bf8083012e0264054805d018e033c3218217035e0f6c35f40cf8072164434581fd088e033a054c65b0d1611f405482a4887b1aec21e86eb0fae19e2375c27303b60d1a21ec49b087a1bac32584bd0d3e03042108a6b04f51bae0fd81fd0c1a173c21a874312f626bc25c827a887b135c25d84b904f61bac219897b087a1832375c987104e187a32ec1fd0b9d11064e4843d840e173a201c837039d07be10b895d02e708c40b987b4803307fc0f786488007192401180030032100c0e8862e8807100c36941ed8292060c3f340198da6000c00c81ed0c5e100e0f7800888031c1c05f41ef841608242ea81830c2507b60e089671446056421e40238c9207b420084030b2900660d980088007000c00c84010b29006600189c7042e008c00c801d0cba0a4c0f784408cbb000c4e3821703e2008c04480a2804707c4375802309220b1432e833111f1008e0f98489004507be3cc81648007100c00181ed8f6e0dbc1ae88f88007100c3698003035e085c0f781ed0c5e082c10485d50c26051c3838a108dd70994158843a83df074450181c28047197447c843b10961c8a00bc08904ca008400b843d0f32008a0f6c2b5109623e20adc2ab056a011c0588799093205b4375814703de07b40ad805a87070e0c06383928e1b0c84183470586260c3a37bc79504651b8e09583788aaf077411b43c9879224c2071c3c901c505ee1e4817a809b155c02646dd92920132367c79d009919c6338804c8d9b0f2445845798af20132365c7c900991b263f8804c8d7f1f7c026455b8ab6013235ac3c91375137e26f804c8d531c7402642c385860132348c853009911de23b804c8cff1e6c026467d8cfe013233ac8a50099198e3e0804c8ca3235c02646478e920132316c8af0099184638c804c8be71d8c02642cb859601322e9c91d009916c6435804c8b471dcc02645818ede013209ec13d00990386070804c8a7f241c026441988320132299c8cb0099118e455804c88931124026445b879220a222bc87300990f061e0804c88a7211402644518f5a0132226c7b9009904c6098804c824b0494026412f825e0132137c26f00990f4e229804c87a3116c02643cf88ae) (ReplayFast.packedGroup 6 0x1a8419485b0806f028431182190ce603dc0508623014a0864339825901320adc1de840d072a1a7401b82bf057a1c942548716814b0864339809908a2037428682190ce6026422883950d3a045405240a1814206b42478125022e0f0a0d6c1ad0ce606ec04681170626154a0ddc1ad0ce606ec1f185e90626289a0ddc14f08a106b61f083f9056e247c2f440a184ca04dc350812504b219cc1f080a0826f0e542c14125835a1432050c2ed0ce20adc15c4037837e028401b8623043202641be867306461a5201bc1250d1a07841f783ed07aa1a542f4867305ba00dc1e68738806f0b7439c813705ba0c7405083d3079600dc1418253066a0cac199874f092628240dd8778806f00dc02d413785ba0c744998281026e0f4c02d413788e604dc1d7432385ba0c741c2826f027a094c13c4125824a078434a412581420c8c3398125037d0c8e18e82590f46071421883630e7a26320e2c32b06660c0a092c125027f0fe42f441258622049410c81d30c45049610c8623021a09cc0e2808d027e14341f0812481430c8c33982190142188a0a7c1030a19028630f8311093e164c35286a10142170c21840a189820bbc1ab8a09060a181c19e81ad0116028402d814f0ca50c8e191861f0622164c16e8259073a1e8c1ab84308d4b0e54312c4950b071cdc3128582893f127c34c432386220c8c35286990132129c31146a581360c8e30f83110b260c8c16e839d06ae04f4218468f865222e421843238ce61a34188849f06451a2e17688f28b270b5c1b1839c83c3078434683e707d21a644a0867283c30df4311859307b60f7c34c85e9063e07822c9c37d0c46164c33983f707e617a437d86988b270c7436e825908a209fc13c810d022e262a1bec28b05120a1402a805300a222d410c80990d3219cc1fa83e70bd2164c15b837c8c3f1a5407f83110c3e1c42321c2ed04320264339862984de1c1230fc3db07e609bc3394607873e01c41ce454183be07a425143e586d2136a1cac3950132188c1f288d50a1a0e5404c862307ca042c3f643e587ca17a220fc6e109a90f961ca83e307ca1a643eb867288330b7423a43958a820e5433982190c46106420f45ef908e03543ca8481901e08ba20cc41909020e5433982190c46042c07d850c88330e5433982190c460a2c144828500aa014c02885930832150408b8103053115061ca8673043213963f6862288330a2c0288055050a0a240298593056e0e5433982190c4610642f4810d0786118c158842108611066145805100aa0a1414480530b260e54339877d07ee1a521cac3950c46106420fc6fd0d3110661458289050a01540298051083e106434a877d0b25106615f8541057a0e5431185ef09ae0cfc1c8854f0afe0f9c1f786950bd210640ee819f0d4208bc10784e48bdf0afc16082bd095212e425d86e10862125422f87350d1a0cfc26d842d0b9f0f9c34a45418a82173c25d843104de0c5c169836909b60ac413c45cf89ae03041ac84308a8312e426a841d083e1a5218cc31906ca135a20fc3950c460a2c144828500aa014c02883f507ce17a42c9810d11aa0adc3de850c872b22d434c8039083e1a5420c86a10a8216b424e8795072916b616e8317074a152e06a805b0f2a0f4c2394541916a1a6401c833f087a0da416e83590a0e10c220fc8b50d32107c1fa85e887470a4c50d40ab843602aa1c7c1d714950c6618e8318864b0e3c19240d7871e035a1bbc38f06ed0b961c782e485cf0e3c173438d871e0e3200bc3a3002d0e861d08016873f0e7c00b439d873a005a1d2c3a5002d035606a8016870b0e1400b435b86b6005a1acc359002d0d5e1ab801686230c4400b4317862e005a171c2e3002d0b7e16f801685bb0b7400b43998732005a1c3c387002d0e261c4801685af0b5c00b436386c6005a1b5c36b002d0da61b4801685a70b4c00b436786ce005a1b6c36d002d0d961b28016863f0c7c00b40d381a6005a18ec31d002d14563fd89a50e0d141e1e687a889030fbc2f4445f886614ca1bec4510f560df221ec49d10922432218c007000a143220fc0990432191c3394319891212e425d8514859709bc1bc4219916a1a641f98218852f042423142198596005c14b85e901321a5410c86a106521bcc3bd832912c9086634a8039116a1a6404c82970bd20b2c00b849d0ace15fc39b80f90632067c10c89d71452097a165c2970bd222d434c82cb07e61a540cf87a7072b159c2b7857f0aaa13942a5820f10850b2e16586a086fb03f42864347916a0c8e1f68698859722d434c82cb06330fb434642cb81320adc45a8699052e17a404c83f30d9e1a5214bc8b507f21a6213dc34912190886191801683d30c6400b41bf802e24e434c4099813203fe45a8698814b082430340998132026e1ea868c813302641ed8694813300e452e85670afe0f8433980990efa1cda04cca5d0ade155435082970d42005c15f82bd121a0e5419f80c912561a743fd81ff0c7900be017809a80df029402d806f017d024e3d385710a12138202eca2d1279005e00b80ff002e18a4049843d00ba082c0ff85cf0132190a00bc0170d6e10f402e8199054618a410581ff0b9e190c20f82171039005e00b86290546005c31480ff812610f450c80ff0fd9005e2328093087a0174265820b03fe173c3218183141a07a43cc81bf0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c0a381050a9a1a8c22e8115020e1b5436383eb0bf5057e0af82b50cca1a8a0afc15f0f320df20afc217073a07c40af8394873b027c1ce86a2872b1e645328394873b060c0ad854c872b060c05d801d0a990df60c188e902d90d1e1a48083090611fc2b187fc867b0cf420e841e867b228c1b088248677203c41d805a866b04344ce42df86ca134a15fc1e109ad0abe0f0897e85530ef4154846a83ab074415f406380c61a243f641798f0607ca031c0630c1605e40ea81d1041a080c2e688650c8107563578179055e0cd42f6817905be07740cf81d50aae01a43484335866a15f2157c465055d0b7e19a86ad07aa1a9a0eac1dd0aae075406b41a183420f22157c2af097212ec16f83e50b510ce61b484d2866b07bc0bcc1790dfa1ab218dc80f01aa0e3a0eac91b137905e635583e70d4d02661c4830e80c71e6404c86ad03be1dac0ea822f046e0c6c0b6816700c605e204cc0990666190419a82050d5d0cd624d81d509aa028425c84bb0d4e16a43f1881707ce1da435541d5866a1abc21784350d561a9c1f386ad03aa1dac32c86ad02221cca19ac3330c82081404cc5cd03a20262199c21703a21e64117432381aa016a18dc1110cb10c1e050890085bf10b44e542af8d56135426b80c1083a0aba163c0a113d107be0ec81ee8583034c11941ef858207bc320874101322312160c62703be1e541178237043a1ccc43c87070fdd0afe3ca895c857b07ec32041ef83b207bc4df42b983c2156a157c3590b510a9615b83cd133a1e8c20d84c50816036c4d9428b85ba152a142c7a7050a1c2a144c0d3108d0a0616e831704de152c01f83a5050220cc44442858f4e0f8c15b849d00720fe431a8685089a04bc454854c84f7203c02d8131018905ae4ce816a84f30bbc1ab86de84cf1b5437084d5084e1c2a10cc1a9092507a61bf82ed0c51078645a80a0838b07a4484401f803e0c6a0dfc01f0549009600f8024827f007c28940ff803e1cb207ec01f09ed03de00f8536814b007c28040a181fa04fc05083e31079028609f80fd014a028407b80e707ca03fc4bd81bf0f9e166404185cc837f0f8c35685b50bae0d2c0ddc0cb05d61b9a0d5c9d10d5903fe07f8631027e0f8c07e413f81fa03fc050813f0a6606ac31881ad87f218820d5c0a1027e14cc07e80a501fe03dc07384bb097a06b432588d9097612f441c864b035623420d6c1ad07f219da0d6c039093a15c429281ad12a602a20d6c1a703fa07ec0dc8077010616742cc81ab86ea1fd209fc0fd01ee12ec25c8007107a26cc29f83f511f103f607e813e831b04ac354413f814203dc25d84b9090e001c4da40fd81ee04fc08780fd0521062e1ed8612827f03fc2ef85f70dc203dc07380a50bda12f42f081a7027d053e1f985e6827f166c09bc0830ebe1e9a092c0d5101d03fe07b81030142121c4da40a1896e12ec25c83b70866109c47b84d1000e0014120867501420f6c3a940a181ee0eec0ed84a103be028207bc0f70fda12ec25c8487116603fc44a40f7890e03dc21980ff8e620f1207bc4bb097212f42438007000a18fc11f81fb078a10d444340a5814a12e425d825f096e121c1db83bd07860284219842711ee134407b810311c209041ef867481ef12ec25c8489003a0014067c36f0611029625c84bb04be122424380cf078a10cc268800506121fa405288b2819f043c07e810d097212f4067836f124a1a4c0fe88f0819f12e425d825f09120c242e280a5814a023e053808e814b12e425d825f036a028425c84bb04be12243498309090e02944f58433019e0f1400e8574814b12e425d825f09121a4c184848709c612f407b83c50866029440340f7811203f439d81fb0a7502960fd8886814312ec25c8487077a0f0c21984350137001c4fc4099918220c2035c3390676124a029c10d0e7d01460ee8729045e08c40cf818b058e1b34278403785be035400b401f806e007c04c84e4806f007c04c8623116a1a64029809a803f22d434c801f0d1a173c00f868d116a1a6405280a1006e1a1c1ca869d057e0b0416a82dd04f601442a782470afe01ac4bb813d0d1e1a82050c01f0d1a22d434c80370d0e0e5434e80a101ee03fc33983ef0bd2049435087370b0a00fc2aa827a824b063422940ff803e0d1c34640f78142007c34688b50d3201ac05240a1848e0284028c3950d3a00dc34382bf057a0d242a8847900a1028600f80370142099c444831704de0a02050c01f0d1a22d434c82af056211ac23a83d307da19cc18b83a5058e0e72035c8b50d321254350832904de04f445c85a308621dec16a806b1345015616e803f84de0c5c13c401f856e00fc33982190c46014c33982190c4600dc1e1887b003e1cba029c117029d00fe01f88b50d320e5402986250d41014e45a86990cfe0fd434a4051916a1a6401b8687072a1a741a4843c807f191c2f4403781fe0e5434e828b05120a1402a805300a200dc01c8495092e188c35082ed0c12161c01f867304de1c145158205035618f201fc1a9043e1b2409f4037806e1a3405280a1091e123424380370d1a0c4c07b8307024a188c01f83d507610496189848d0606123c24380990c860bdc13781c5106607da07bc0a1006e1a341f3869507aa0c4c365826f027a0cb412940a1806e1a3405080a587da19ca050c0370d1a0f9c34a83d5026e) (ReplayFast.packedGroup 6 0x1d6412586a707d617b2011c0230eb217b40bb81528497078415f8789055e27120bbc1ef07ee1aaa0a9c5ed07f21ab209bc57b057903de0eb8177042e1c3a011c273004604dc0a98373057e136c39584b901ee10fa09bc023026d083e1f9862e826f04dc3ac86090c62062e1fa85de826f09cc09b815386e6225c045811a826f1824317411b86e60afc26d824b0e5503de1588a388047005401181fb0e5612f40f086448047008c0fd83ed0c95008e0f284bd0af61c541f4802281d713140d9815281ab12e426b40cf86ca0a2c1ce4079863a09e203bc2b70785014e1a884fe805300e424e85690df213344058079132900561e5801503ae177401480ce808b039c32f4029802a01dc0e885fd0b3a020c1e58039093a15c417980eb057e185c0ff85ff042e15a437c81f5076e14240eb85dd0c02162c0228053101601e417d80f101d2265415384f501ee14b420780290c26032437b4053899a01161e58077002a07442fe8039093a15a42ce8083041616f40ff85ff03ae085c2ee854506921ba41604015826e085c2ff804501aa01dc17980150bfa03ac24682ad057e046a00ac0150c0a03541e583f907da014a09bc47d0c260f2c117898f093d043e10f80c582e60312022c0d5008a186410f80d9021e0c7c2fe410f8b3a011430c80d501ce01dc1e580830a4211e2029c0530bb9011602285ff1302035409b80d9002a18141e5853b07f21774087812a826f085c2ff8045808a035407381330b3a0a3c1e58077034e04da022c3cb002a10f430240158316083c06a807701b214ec4d9801d002a16741678647008a0a8c1e5826f01ce17f408d80830a4209fc30b830d06ff078422b40458316122c0d48044859f0f2c1f183cb0316035406c853b0bba043e08783d50c1d0a3e3e285fc8317167410f8619079612544078077093a15c4284818b019203441cb85bc8317203c06a83cb046e0a3c0d1818a851f085c1e5807705e6063c2ee8057051e03aa107c2cf101e0c5c01b837f043e186410b85ff096a0f2c24a820f0e250c7e29d801d05450b3e1e5847d055a0c7a06ac2cf0792087c30c880f07960354068859d0b7a1fb404985fc87930f2c11b838f0f2a0c7e2b085dc859f1fb4022848b039e05ce0b9822e808b17f402285bd03fa17fc0d784591301011602285ff059e16520bbc595035e1c1c0bb8800859f08bc11881710e0d01164b781e50bfa00e41e5807705e603ac24e85710a121674041809701921c3c022408d8192201203bc0770bfa0f2c30587ed011a1774147c2cf019f0fbc30740778c1600e40678077093a0f2a03bc2170bfe12342b8852503fa16f418f872b0eb21e3c03b418f82560f22067c18f0c3206d430583cb051e185c20580cf0eb216742de82ed01260d9418e8440819f182c0678613051e185c20583fb0796126c183825906de0d743d1888687f7182c0c78619019e0a3c30b83cb0f1e1e9c2b8852500ee0fec26b440b87961814205843d87f21772203c31308790a3e067860b051e1bd4221860f035e184c1e589990f7617741f1840688870f2c1f783d508fd101e15b82a508e5033e1e583f507b60f9c2ee812b0c1e075c16181ce80ef12e425d888706de121c244848b0e4217fc0d381e103fa06e42de8077019e0c2425987da831f120c0c78407096e1234221440783ae101c2ff849908f31e5c30b4407843e06bc3dd840708f216f20c7c18f0c260f2c24fc3f50bb912360da89708907120c261848d0bfd120e24f85ff031e120c309449f8c16126430b836f09ad12660da896e891b182c0da81fd0b7a20b44b8448387960fd41ed847f822e17720c7c18f0c1511e61058616831f063c30b86f5036a14544b885fe831f119425b818f0eba113c1c5889b110e0dbc26944738746221a22ec3111295114e12983630605033e24484b90976094c067888687f7298c26a424d825e0ec4165408d83a61d5c046871a81d717f430583cb016e185c19f803908a616f41b0837506da221c24e85690df216741e5807b07f618042c580831016234c17d80e7048e04e4307824d01d603da229c60b079600e4229849d0ae21424270859c88a70f2c05b8617067e0da41ac8887010a00e424e8569055a1be417582fb01ce29643c7443d84de0e3438842f785ee2702218c247107d0236046853a88171d6432e85bd03fa17fa1e5c8b50c290c7e0f084d509ae0d8421089ee82830c7c484409d813a0502141c313050505062fb83cb0282102c32e864a881718c409181270bca07940fd86150b9223620a0c5f7013a18c40a0840b042e192c3ac88d8828317dc1e581d70282277a205c1d7039d0f9610b87f88797263c2fb43c983ae203c4c78812877717dc09586d1077606540eb8962877717dc368812b0776074c3c843bb8c2a17dc318811705f10e96291863081330c441768098873b0c7416e83a4872b25ac2cf43938f32184a1c8c5a10b3229042d2437d833e08b218dc8f509a901861c980610721057e3b5815e855b075c18d869683c7075c0cf831b045d057e2ba81111499045e0eb812b1301004e26581ff04161c7c32780130bb5041631c89450a9a045c0e44075832e01040b6401383c6057c3cc810514de004c35184c7013e28cc02180470cce1dc2009c1830092153400e8499002605b40a382ad00ea016a082c15f030626144d48707015e)) (q (ReplayFast.packedGroup 6 0x22d41fa85d685930adc0f087ed05920862144c10d0ba1099e13385bf05e60a242e882a301221fb2133c2670bb2082421888b50bae099c2ec84590b32020c3cf85110ae110c645a85d707c616ea133c4430b7e10c42e0826703f60bc2221c2f30a3d10c613383e983c2085c3db82af0182172c0d7884a851322d41ea85d6850b07ec2df4267916a175c1ea85d083ab0454080857482fb082410583510ba222d42eb827907de21642dd415f87d2179a082c1d102bd004e14282670db605f406585db03aa1b1c00981050c69075613386db08f6110c2fd417d84ce1b6c21882670db60a240ea817c88871b94218440b8202102a218c0130c690cf61c283a0861b004c36d4267916a1b6423282670bf60a1419e85db0196078a142c8b5061a18d437285fb0db20a142b788eb116d04160e88104861b004c36d833d0bb61b8410384fe861303cc0dd42cd88f217d2089c11303ce0f12088c1110cb10ac616281c70611087616685190f95071e24881c70222090a06fc4b90a8101be15882b50605019623f86d10da606d443e84310baa110c0d482a312121ccc3a380d901be203c10e80d1061a08dc249806509a201ba218c2f31175005621880148333066400a42d985b200521a0c3410029153e40e801482b7056c00a411f823e00520acc9f70029008e0ac80228493092400a40f781ee0052238c471002915360ac89708a87150c00a415f82be00522a5c905002901d603a801486670ccc00a40ab82b202aa0f6c1ed0029031e06380148137056404d4297852e00521e0c3c1002915064c480148a7f299400a453b8c5a005229cc55d002914de2e980148a6b198c00a452394b600521d9c3b3002914863d280148a2b27b400a4185830a0052289c7d10029143640880148a0705644714501933e005227fc751002913e6461801484c7098c00a414b8296005227bc7b3002913d629c801489cb224400a44e392420052269c799002912c6441801486f70dec00a44a98cc20052253c8630029128640c8014893f056440d44998ad60052111c223002912463b68014887f1dd400a404380860052020c0410029058e0b18014828b051400a415d82ba00520c3c187002905360a68014884b109400a4423884600520b0c161002910e60ac843e808f011c00a4149829200520c8c191002904760ac811c8233056408c415582b2055221bc703002905a60b480148093012400a4435886e0052217c4390029059e0b3801482db05b400a424b885e00520f3c4350029041e08380148223044400a4115822a00520cac1950029065e0cb8014821f11fc35586d3091a043c36a81e70da2077c248864b03be06a4453824a83cf1b440f386c08923085c29489b101b223920f3c4a7117e11e42fa80ef03cd043e23f86d103be043a246c47f0a821b42245c2030c9111fe23c85f510c206a40e8895888f31d642ea847f0da6122c23c81dd12e614a2245c20b0c5d120e494833a88ff01ac23cc6490eb2175423c81a903fa18ba23cc1d70c921d642ea820103fa0054376862e87670ecc29a447783f61922006c039093a15bc2aa85690df215c428480830a420d24402800d00bd11ce10484598bd60052229c20b0da50bc61788014888725ec26a84b9097623e20a3c147002905960b2801488830b6c2db443d896e13b2218c423086e23e2215c0630c4d102e4938014880f1a0c41086ae833310e40cc847111410b664c482d885b724640d0c407034216cc1ed82da880f068425885b283431df42d784070efa16bc0eb819f0f2e08bc40781a107da169a203c3ef0b350da626e8406834306840264355838a0d541b485b50b5e0f9c2d942c1870a0e7a0c7c18f0581100e1c28a2e85b70fcc16d4369857e0abc201435590ea100c20e836906aa1352201c35908050aa621482a888070da44d340c583a203121fdc2b704310f2e3b580148793228400a439d89f200521cbc2ed08ed0d462158014868315dc3cc840d14ca218a190c31d08a6216a161c35b058507be29f830711320ae20d1c1a308dd060e0f786aa82b706643df8049030617944d9801d1226056c05d431f86b20da443f41018202005217ac007000a0902122c3b104890bc60f087428213042400a42db8c8e169a167c29105320dda161c2c306d20b6a161c88106da172a160c2c30d7d06360c6812b0586100a15ec62b07da1882153c85700290a3e4778014851720c400a427f825619420b9c21702e6260213cc1990029062620e87f682af0dbc0ab411f8312047a0cdc97d0b7d01860cd8014805701840b7802a8493124424482f103e61ecc473814d04c60012077c4ab069203bc12442538a0600520bbc1330eae05da0e7c1cf03b6175a125c2030029073e1f385d082ef24fc526857481ef135c4c48692809707f402540e383ae1e5c37286350ffe01ae0eb81af042e12f42ca81cf01c605dc48783ab00d5038e25e8595022e038c035c1af097a048407b806b014505de27c81af042e048407b884b014504de188871082370d0417a407380720d2424e85210ad2039c37c85450862268201ec07305c9008e09b8023002a00f44e4811b0c76022c0fd8620807b04dc1b98015007a272439582bf09b612e425d8177087e18fc04581fb112d05de24484b90976094c184403d807a04da0a9c3210de104de0a986ab002a018c09b862682a7) (q (ReplayFast.packedGroup 6 0x2fe05f8050817b02f4028436d86da01421b5c36b00a10d6e1ad80508087010c0284047808e0142044c08900a1021e0438050815b02b402840d181a201421b9c37300a10126024805086e30dc4028437586ea014204fc09f00a102c60588050816702cc02840af815e014223dc4dd09910e3626e838c85431374150446189ba1182009c4eb002511c6277801288d713b4009445d89e2004a1e7c3cf0025089e1138012845308a400943d187a2004a10fc21f0025115622a8012889f113c00943298652004a22bc4c10025111e25f8012868f130c00942e9916a0d1a0b3c10102cd0aa615b82a883df22d40f7411b85d2046a1c9c2790725110e45a88ce860f22d418340ab820202aa0b9c1d102e507b60d981ec887b0adc45442f7835e0bda12dc8b504b506560ca8520861b0eac1864431916a2332160c3b705810af615e815488331bf4280401586a20052201c4790cdd100645a874c858727fc16143e988fe18ba1ebc8b50d010efe0fd864c870f0e1c00943ad916a19a2112c22500250e8e1b78542852b0a541d1410783220104083816c873b082c313438b8716004a112c22509310e26112801286cf01ac3224341812616ba182c0390956082c1a08050807b00f423541c7860a24b40e340c3818601421b1c051049a224c151434782aa147c1a386d682b707fc104815b0a76192a1a3c65b0f02233a0adc6c301e607fc104820b068e192c13c8051081a14fc0ad866510fd0d8618b8385002d0d7e0e885ee85c30b844854103875a040c3b0430786ba0c1a19dc60900a106f60aa820b00a219943fc40dd81ba260c0de8a3a861b108c2a542d783fe0552163c20902a90b0e45a868107e21b0a160c76713261b4a14bc2b7131a09643d1845101360bbc10182670c350a3e26984a68513082c3574281892a15da0d1c2e10345035e1ad80d6842b149c0ff821484eb0d84028421985de12ec10c412d825a0142133c1af142d086e1af805083cb075c19d417d86c61ec20bcc25d051d03e61c4801281cb199402840cf80fe01f4313405580aa02861ac84bb01ca1edc2014055916a01543a680a1033e05c423a868105ae21fc41e80f905be0f5c0be86c2814322d402a874d0bee079405086c307e21a0406782808143015445a8307014215e41b2887f02f2137a0f2c8b504361ad202ac46500aa07941ea845b0ece086e3ca841883cb22d4163805503ca086c2f8828113fd086e02a81e507de0fb414085e683cb22d41b28307030a033c4ff85e707da17c20c2c3d507c617c202ac8b508ca01541b28307030a0f841ea876702e219ea0c2c05506ca03e406784db08ca10b40c788f680ab11940c280f903ca10b447b8007000a08fc1f680550a5507960c280f9033e05c423a82b905ae066642d818f87da278a0c2c19f08ca0f841ea876702e211d433d82d713c605f620e829507560efa0bcc2dd0a0d05de45a809c82e3067c20c4155916a18c20a2c17102a904b605382c2823b041c0c24105946e177a070c8b50bed022e04580508133026400940d985da248a03cc25900f2102a06bc20d00a1034e0f0839c80e30d641604023840e008c0284013802601c407185fa818f075c0c7401380260c3431a40b986ce0142055c12d028a217a038c071116a1b62038c3f500e1004e2dc87eb0dca17ec00989da80e7034c02840718daa004c2dc406189a608ca028c8b50bae05e42e8805107ce1752028c0b904f2014403980610b82031c2dd80ab0b7e03640f1811703ae12641be8981024e035c150807102fa11ba06cc061042e1702063c1790862174205cc07300c217040bc82090b7e02ac10b81d10fda0a8c06c801d0239018603080738bb201cc2e680b909aa135c20e82608173176403985cd097227ac1308274815701cc0bb85cc80c307fc2df80730b9a080c082405182f2174445a85d70f42014419488b902560382028c21f0172086c0cc84e9071627642e580510b8202ac0304051818e07ec2df8051040617620ccc5c309de12dc26184c10bb217042e58203018f079406381990b7e07fc2ec421b887a25d42ec85c103fe080c06385be81c3067c4d180e10b9505e610d817907d2176210dc5c1051207ec26981790bb2079c03985cd03c20e7413083ab0a96052c2ba41d586c611720bcc1d50b8e22d42eb840102f20d441f985d482f3100410d85bb03aa171c14b88b507c2175a0b3c903029206cc2568179032e059a10dc1d50b8e22d41fc85d683ab10040ea80730b9a100410d8259078d086e45a85d70f3e15a438080730b9a10341a884350846172c133833f06560cc4197885d099e176c25785c1043607c4279816102f61142200c209051316fc151840100e6282c2e6417783a605da142c40d02cd099e03988210b99073e1a88462812312542234073839e01ca006c00d0192129a039c0730b7617540cf8267022e04ac02681d70b82171c09d88b50bae0a142ec81ff07da0a242df407380e616fc2ea84310ba2099c29b82850bb20bcc0e882030b8214a404889b0886322d41f785d680e7175445a85d707de0fe42e885990b8e22d42eb82850bb2099c04180b700e616b2142c267116a175c14284bd035e045c2ca85bb0f8e115c1f785d0850b073c2ea84310b82110c14244318792037c13c824b08e227ac26a41cf84ce10c42dd81d7039e063e0c7827e8863) (ReplayFast.packedGroup 6 0xa4a010c02101a2016c269806f00d603ec3c1814703e2027c05780ad02d2010c2ca811f09321224254843a808704742508572804301ac36280fb0c5627f4010806f00d61b14291806103661e0c115833f04360dc442d84e500860534361839b02d1008603586c501f618ac4fe806f068e0e2427b806101a2134c02d814703de07c405880af015a15cc162802102c9010602180c300a2027c1bb837b00820524167406f80d61b1407d862b13fa01bc03586c5116a1b0c353834901f618ac01c818701a216bc32a84d300b6202c0cc814701ce0a12037c06b0d8a03ec315806f13f902960c8867880df07ac05286a7017201cc08d814909ee03ac24484c710b60c84269804900de05a208dc11b011215ca0f5c0a50d4e02e403586c500e603ec31589fd03671e0c0d981eb0981029603980a500d61b1407d828f0c55046e08d80c28367010c26080c3013e02240f68572830f148c03586c501f618ac030822b094d0296361807309c9009604182f3113a03c40748025014a201427d80c911be01ea0b1c3ff07fa16c2090c1b303f102fe04f84c1017e1e0c0b181f080d703ec090862b00d607f41b3406b824203ec315806b03ae061c14941218be2048414642b1866e134c260819304650a3645a86c282430484430428b8086016a0eec36d09b5061e0fd8644830b03e40a1412589761c9a085c387028503fe1458125030d03ee07d86fd0d8603fc07d86fd0d86042c3628121830a025a07dc1a903ba03ec0e0410b83a2042a05dc08b024202e4158831d017508d602d80d1046507d61b880490185046e023857281ff21842f84011851a03fc08d801103e905ce4c782348217042c0b940c5843e03120b9c1730c8a0814149c28b01a2134c240428981a2016a0c3c22f0462061c191410b82e6080c32240fb821603ec2b941ef868e089c0f7427d85de2252015c5670afe15bc2aa8383005509b617e8265109e19aa122c329032604f4122404180820ad4155885502d9095e08a843500e90916194846a846b087c11a41ef828e07ca0e6c3f30d05071e28484e10b6d06261f9868307ce1b141ed82b705960fd42fc83db025501be188806e83030dcc26b4121811602e40e340bb8966030a04cc09900aa02ec23282c10d8a0ad444083fd0302063c2fc83ef0241060602a81210176119404c82c103dd026604c8121081a0cfc42e40bb86b6048404c840d067e015405d885d06be07bc319820706a102ee1ad835700aa02ec144842a8177048402a80bb0b6e02dc1af859e8177048404c835b00fe0b7424a8361019209da04cc1cd01760d7c23483fd01320b7409082b500aa22044158895063a035e05b85a88133026405dc0f9043e117204cc0bb06a20154232835f065209c40c080d708360ad40e680990b5106061608633040e0d6a06bc35f0176048420d8351056a035c05b88948177048415a805503de062405d83fd06be216c122862a81770ad40c481810175062609082b508120fb44ff8329027a06242f3424584160d6a0f7c68307da1b120e6c32f03970cac0a1412180aa22d436b835f02aa072c197833103fe048432541cb916a015436b835f02aa08242184199935612720c9c22900b5063e16e87388313004c1cc87388303115c223885a8287087c238413d890e115c22382f50689025e01386e101030ca4034c21f08d5017e325805983f60552019c4950065009e02c826f004e07340e5847c8067141424e4027804e12ec02c805f09aa0ebc233837907620f4c26b8275067e22d402a82db01960a6402d819300661fb413e80cf048e025c28b851b0df215bc17d87a70d59009e013867d04de0162013c06900b2017c02a813d04de001416a842d0992095c13e819308ea009c13c87ed010202a610381548103068406780cb0a3a1e9a034c77d116a0a6c12282410bca0a442b986e307de238202fc05900aa250c1b4405980b2250c02c825b08ca017c2168767083a063a02fc05904b6017c26a84db09720dbc0cc4067912e0dbc1ae88f10312135202fc05503c207bc2138579079a00f202cc05f00d2016412584bb040e020202cc05900be0604034826d0526050c10387cf04f2015401c82b907da1a9c2f887c305ca019c0b680e701521272136c8b508ca0eea034c181116a027415c82bd0302016415c83ed0be2067c034418185720b0a0a1c27509b503d604f812080b30ae402c82c30bcd01660cf80590c4201a60ee85570546203413640598572017c33d867703ae067c02a846505260e3c11780f5069601a402c818105ca1ce2034c3d700b6169c0348143101503d625d808184ea135a02fc65b057222d407a805f10b6063c43f405f836a132c1a082e900c6015424a842d09921f74232849d0ae215a42b785090df2155416d83f900fe032c040805e868310b4264805500c60f5c24a849d0ade0b6c03f88da81eb0ae415e834107ae19ec4f18677085a1f7426880f51016169a268c42d09b90d0615c82bd116a0ae402a846509a21b0c3b3885b06821322268c8b509a20fb443f44d1885a134426ec2790fc611d2268c42d040e13261ba84da89870bbc13344c1808602fa25fc6ef0df2139c0dc44b78112090a257c34705d70e2423541f9829207b404f81f880df0bb4037868a808b1be42a2804505d502ee07c8012814f115423540a3814e028a028c0bb00a1)))) (q (q (ReplayFast.packedGroup 6 0x136a0efc0c30616011c11f41db86ca22320e3c0890c05029e02c8252809b0b3402c8279001e013451b85df041607fc41781ee809b078c166400f838e0b32006c00f059a05dc02c8279009a166c0068104809b05dc01083ed02ee003c0ed82cd00b201341298620809b029c02641db859a016413c8459001a075c10581ff01a21e142d0400f859a005c0bb8021001e1abc1ea802683970cb40e4c38d061d003e0bb800f0bf2005c16680a7004d003e02c801702ee110400781bb83ae0a4a0d2c2171006029614480a4830f0dd40c3406580b6051c0f8405980b201940c1c4650161043e1f5802080cb0164087806508ca076c08f4181844224220b1c5b102c60b2c0bf846082530f7c04e410f8fae0196010805907d6027202cc06503060164246406580b20d7c0c1405980b2019401083ef059903be0f485e680cb03bc106801700b200840878065004e2732087c02100b2005c1f68065004e0134341400f80fe032c1a587a70ae215a42b785090df2155400740ef830603bc08782a300b2060c010808b010e19641ea82030c8207440978980821f005c07784ab0042105c140805881df03bc00b8065004e01640c18269025217e41fc824d0d0503be151818280cb029c02cc065041a03bc02c818280cb060c077806509960cec08740658da2077c0da88dd00ca10ac0c0808b0fc103be0d2820d116a060c077833b0d5903be0bb8183002e069401088b501de1a041ec8362834b060c46e825b1176110c45a822b097222b20c1c183041a0722049c0930b6d060e0c1802107de06ec0e482030c3618bc2ef821703ae06920e4c1bb0c5e060c010863307aa025a0ddc209030600841f781bb059a005c01385f9022e0efa0e3c05503c617e20ddc0a703050696401828906f9060e0aa820702aa08240c141858da2096c3564183916a2374368805f097a08aa07bc4190fd9014620c81c8802f031401080f702aa0fbc07b85df00a206440c1801701ee081430d838910b1060e07b8155004201441f3815507de18bc07181d70bbd03de07b820b002d03de02880f70306038c0584183802e03dc010805107ce060a057c0af03e1060e1f782cd03fe060c068805b08aa075c25785e0830709e410f823281ef014407b818481f702242f240f781ee00841f5805101f6192c0ec81758da209e408e40fb83fe005a07bc05101e6087c269822e81e7076404e40e384f208d2051c45508d902160688172802f031401080a307de028c0108085002e0fb41ea80fb0161038602482ba8147021446e801780a2005c01086e101be03dc1d1894309aa001412582d9011e028c058851481471b8407b80df12860e8c44a807d000e001411f824309aa1c340fb89b9034a038c11380f30a1d02160108175014618cc357808507de005c01085f9038e151c3ec868307aa013405840858d5e005c2db834b010a008407083090bf103860ed86d6814705d401080e107de038c2ef86e10286038c10f878b10460e2c05140e180a21b840ba815501c2060c20f842f084a12c40e585a88307008407987cf002e0d2c0dd82da81c3038c070417580a200840ba818307de17e40c881d7046906162698234830700841f786e100a2029c071821f028607ac0c2818304ea0dd4470418389b6060c0b2418784ea16a20bac05102ea061a0c1c289056105d637080510086037c45684d6815b083419d40598da201940ef84a3062a060a028c0c500b205d4028820d0c65016602c802107de05d402886330bbe080c056861a82eb081c0ba40fb865217e4341819f01f505d6010805907de014410485f90a9a02b4326405180b2014404b80b081830ca4122405982aa030403780590c9607640ba42458f2a03ea11bc4cb046d03060288097018108de34d84d6846b08bc11a823680a30314028423581a2064a118c087053502b61c481d7015905ee3ca811c80a30144053c3d5004101460aa8051116a01ba028c155040e055445a86e1014e11940fd864b00d206bc0bd8050814f1b8436880a7043e01a422788ad09b611a411a4229841217e2060c6e1018201a20bac347071205d4175411d8712047411a40a78dc208a4053422b89aa110c13a840082cb10bc0b24227874613544a18164830b0f442354017802e1b840c240c189aa03041fe84388163126c01083e70805005e0588016843b153432641f9832207ba07cc8690981005e00b80f9139d06ce1f7802081f306cc07c80c50412177a07cc0210366005c10f80f908ba07e41ea832883f3050c1a383eb091506ce10f80c509a607bc10281c5068e088c0d941f389a6082c0f7c073046507ae22383cf08d50716025861a802f005c0e286d7018a06720d9c32304650676105815480df082436b4017818a008403785f707e2005c340406f82aa06640ec806f05f10666039821f00c1061e02186d6806f010c4af85f6802f03e40398317006e005c1cf819305a60d6c238844710fd041e08385c482e707bc02d4165884a23820afc3550b6d05361b684d6823f0084161815f059904761a38227014d03ee52189a3048901ae065807d0439008603586c501f618ac1058020823710340b840b183ae05cc10f81d70646049c2b68184815b200c02d80d1033a08b2010c02101f618ac03582090d8901be0398389046101461c481f2804303ec315806b0d8a00844fe404383b2) (ReplayFast.packedGroup 6 0xa12cc39700050956164800281b30364001407980f2000a089c113000502ae0558002822b045400141098212000a129c4e30005079e0f3800284a30bc4001424f90de000a125c3c1000509262a58002848b0aa4001423d89f2000a00ac0150005040608080028477101c00140d381a6000a11ac911000508ce13f8002845f10f4001418d831a000a0acc159000508ae15f8002844f28f400142218492000a03bc077000508561bf800283eb183400141f1855e000a0f0c1e1000507b6006831a82d705ac00141e9866a000a0efc2a5000507763be800283b3117c00141c5856e000a0dec581000506ee2318002836f114400141b3889a000a0d2ca35000506862058002833714cc0014195832a000a018c0310005062e2868002830f0acc0014183918e000a09cc139000505de12f800282df2084001416984c6000a0b3c969000505964c980028297052c001415d89ea000a0adc9550005054e31c800282931d4c00141478be6000a0a0c96d000504fe4a88002824724dc0014121931a000a08fc8b30005046e44780028223003447a410f854e000a086c7ab0005042e21f8002820f108c00141058842000a07fc3c3000503de12e800281e7003412840ef8852000a06fc435000503362198002818f099400140bd877a000a059c3c5000502c61e38002815f0eac00140ad86a2000a053c4270005022e086800280e30954001406784b2000a02ec00303520744056891080b31fb4028c8ff000500ae0158632809f115c085402b804e0554015802f831618ba015c0270bbe0554015802f0359012e101861a805f0a5c001402b8006055429a81ac804f031c001402180060adc2a58167095a264200bc003056e183429a8162801f2674001400d876e000e006800f005e22d4007802100b208840aa80170006003410586d707d6061200bc00f004e0272007c02b009606840078017092a12742b8850909c2000a025c003002e003c021c20b012500ae00680590056189c0e887ed07960442015c1b300b200ac51b8067016100ae0d98017001e000c02c8a370c66177c1a7820503ae21740e28981081a06bc091810703c9000e00183ad00420f54001800d0cae0cec30e8021047a08ec00b87a70ace121431b811707de178a001c02b00b2000c021804b06e62232015c02107de00aa01bc0d104f500ae006802b015e17b2015c00300b20dcc1e480b08017022c0cd4003801623740058037005600840058059044205540ff83eb0c960164110804f000606f4218404f80b2085c24c88b5009a1b44028827901f605240f880b302d100de006802f916a1ab2015c00b02ed009e07984a4801700841f7800b00b2009a005c49b001a002c40b800d001601640318641014e0a1a005c02107de00841ea807100b2002c2c4806303fe163a005c0170f4e15a438084ab092a00840058183099e104420a80af07da003c00b80ef0055002e03880af0042005c00780370f4e07fc1a683430ade15542b485590ae214242b3857f0956125400683e707da179c26681e912ee15940b7844b088a0e9c224800b005e093c1dc81b700ba033409f402f8a6214bc2858215009e00ba005c00b0a9102be02c81ba80e3016451b81bb0bbd018e0eb81a480a3011c0fa821b10fd013606884d30f06016c0a380af02d100de16d804d0b6e016401b808b072a0e4201bc0590546167c0ff85a1042e126401b80d109a6016c11181470912131c25489a6809b00342d5404b801a016425880df030d00de01b81f5017a027c4d3403786e2086c4d3400d80960032013c1bb0bf1003645a8017001a1b5c0bb8021006e1b441ec8026806f043c0bb400d916a003401083ef006d012e01083ef001900de02c8037041603dc0aa4037801a00841f586d1001a008416183d900960554126889f009600dc0aa404b804200341ec82c30b6a056c007403783a20164028400d85e6003c010817707ce0032007c0590096010c007804b00e6016404e8037042e043c2a786d0806f003c01b864b02360b5a023c0c3017a0124023809f10fe077c2f2403780b2012c0218059001e01cc010809d0dae04cc0ee80370a260c5c038404b809a003c025819d00b20cca026c00f00b2012c02681d901fd013636b84bd00c6085c2ca8323046612640ae831f09b5012e007864b040a003c02c804b02aa1bf436b80df063e2232007c02107de0134007811e817704c41e983a8801f00841f7800e80c712f4111400f801e018c03980590176060c166853903c6177a05dc1830209018e09080bb009a018c313820b0d5e01544f04063817601340314121809a02ec08fc2ad0bd902ee05d811b83a2016407f410586be0b3205dc02107de02ec0c182cd06a6005c082820b10ba046c2ef410586a6005c010820b0f4e167c310856900fe1f4a05dc02107de003e0c1800e809b05940f680bb02aa01cc02c80b9009a0c740a081ff0c96041404482170932047c09080f501f6090c0a941ed82ca016411081ed02a9088637e82a303a20f2c50e404d858601320f6c20b028301640b2814103b7076c36b41df898a07b205dc05900e602ea0b2c02107de0132082c7550242077a026c2ad00b20414026831d055a01640b285f903fe082c2f080b900e6085c24c811f0242077c0448548823f122426386f0809b0ab40268465023d05961b2894302ca)) (q (ReplayFast.packedGroup 6 0x12fc0df82470066059401e4033892a056c059401b80e6006c012c209051d006e0728217035e043c2af889500e20b4c01f401780221abc313820901ca085c03084990b52035403882d301c10036008800d002e006c011c12b0eb6075c05d805a8037125424e85710a12008c1058092802f1254006849d0ad21be42b885090a4a159c2bf80330192044c04685970cda18cc2db864d0106069c10981fb0372005c073801b01ba17e436980910049044e064802881af075c0c640c9801a045c06480d7042904461fc85f881af044403240c9822e0044006867707f217b2019c495001a12742b486f90ae2142429285670afe0394019808d0b2e19b431985b70c9a020c0d3821303f606e407380dd0da60a4c04881d7004a17e205dc14710e102361a48011092a127405d857101ae142406480b703fe18ec2f085a1005a023402b40c9869202ec06b8065835a177a019c0e500530044083400d892a0044323849d0ad21be42b88509001a09cc089810700ca0d24255857701761f34206812d027a02dc0ff85e10b1e16840148057010614f4064801f113a014c1688032827b1e1c33e85c4825b03dc08a80b08227071410b80750226047c2d881b304de140c2ca818704d9047e00b8499110201c40b4820f0161044e24a84ab0aee1034087811184120c12087c1c50f0e19f42e280f7017901d600886af0c4e082424c85a900e2037c0b480b102021962006c011001a03f4049820500ea082c30d4093812618ca03ac4ab098e085c24a820d0aee13dc20682230532016c08a807481fb0e74357400d8022191c072810700ca003405dc2030412186a032c495038a165c33686330b6e17e432687a70106069c25a85670ae215a42bf85250a121be410981b9004a16c41088834801b004419380e5020e0a741398495069212ac05d849d0aee159c2b4856f081a103c209857f0df215543e680fd0a5a00341ca85a0801b0d2403283490f9a125425583830b1a186c048800c8177043c2558349092a12742bb8569081a1be405d80659016020c0738065134102ee0e283e9017609e41458436821f0e042d04107936e189a066c1e1019a0ce2082c0f9040e1a7c3db8359023d03e60f0814c81bb004413c802b815a00aa06bc85d081a006a06ac35b06d6035c09640d380e603e4269819303dd018606f810700c216a205fc2dd04f202b423a40b3838a0c5c308406186b6018204fc1f11159020605b86490726129c0268061002901de19480ad04f211b2032c2470161006e00881090322006c1254061813e02fc068878300c900f60e281628057043c00dc01b02d9008e313859f0c421f942ef402183c2136406a80cd03ed005e06f81071101004e1c480608023256c1798013002206d412880170152044a00bc01303c2096404b8021019a017400b8013043e07ac1288011036a078412c81b71286026a010c09703ea0172008c013004200440aa4021807a004e01580130dae082400b81c502d6071412489df0042124c1a387f88027008c01581b5002e087c0138013009e07ac0bb81d5013601da009c027004600ac00b82090bf2004c0fa81890101004e1fa8012804700ac00b821f0046013c0f580b301be07cc44040b382ee068401581c50492180c0bb81a10492090c0ff813d09260d1c39d4023804e005c01180ad00ba06dc0808115016607fc30140b382c2041c06f80b308ae0d1c31f40b38b2a04fa011c1f5004607340094023838a092409e80210926111c22b834702ee06840ff873a80430bbc121815d025e04041d98006802f0bcc00b82db0042027406e8255012e1a040aa86d1004601ae26581e701a6076c082833f00d5008600b82db05e6008401180b2820b07841b984d88167005c01ec1e1038a00f40668105016604440d4821903ed04461fa81108167041406681e104b207142ef821911c100f60fa803c802307841768010807b095404b814e804307840f382df0042078412c81c503ce07d43d385710a1200f406981e703c20d741b783730006251c059825313c500f60f381f50bce025c1f982cc8043071401e81e1004205740d8812f02020ecc13e8590804307140f38249007a171200bc02b002e1b5c104801700561b5c0e2816b002e07141248021039f04042f24021802e1b5c010802a82d7093c26187f880431fe40e280b30492277c01040178056005c0da81c5004e073c10485f90d060fdc0fd86d30c9a098c26181df013605aa10ac7930bf1083e0808602839f009c0158017039e02b402e41d3818e022440441cf8056005c0e7802700b9073e0e281cf017a052608089b2827b213c0d780b303fe04fa00bc01703ea071410481fb0c9a130c0c4825a8227078411b40dd80ce07d40db814905de1ebc06e8214807b079c12481d30225004e3698329048a04f401e80130716096a040c6d304b6115c04041d383ce078426c823f060212420a7c20f0c41017649a82cd126a053a015c8b5005501660e98232805700ac02e80590dad040e0c486d280b301643c98103045e180a11ac1a903a2083411a405d80ba00aa136c1c506f20d14098840508c1000e136800284af095c001401187f6000a006c00d002109a652f8002808b01140014265943e000a131c295000505f60be800284bf0c34001425d860e000a0bcc1790005096e16080028207040c00141cf839e) (q (ReplayFast.packedGroup 6 0x5e00e800104a203e4082801680430c64000401d803a004400e8007000207741ed847e803b0004010801d0152094200ec001003a008412880370046000405380328047081c3174021800e078401184d709aa09d41ed811a803b0074003809d005a0f7c368401d806e007400082db0042032c06783b4804300040f081ed04a200b435582cd08ee03b40d780f510160cfc010402d83ba000200ec00100ce0784176816f01b20c4c1ae836f0396004c17a849302720074442402583c2029c0ab80bd024a004a000c02d030200040628007005e1b5c0128007005e1b5c000802d00720f6c23c4001805e1b5c081802f0c6600b401a8000805f00bc11a80008073001c0f48167031e05fc150402f80020674017803787b6001a017c02d000200bc3688155006b081c05f402f805a0004017820d017d00be10583e8805b1f5c003802d0dae00d40178024806b00042db863300fa032c01a8006805b000411a802c805f06a40e8808b090500b6000802d005d00ce1708032805b00b40008133013a03f4105859f000e032c03f8035892e09da016c001005a00be105800c805b03640b7806703ae023c0918035028200c415a8283033e0b9a006c007005e0552000c7d7000200340088007036a0d7c1ed83e8801b000400686d702aa08240aa803700371fe410b801a801b001c000800d004a001c039802d07b61b4a016c2dd02e2026419e8164801b00341f18006801b0004006820900e600b401b828f0bd900de033831d017201e418584b70605003600380010bbe078c1ed82cc80030004006801080671e54051805a801b001c005c7ed07c60142000c001001a08740008209000200342a6861a800300341d28007005a00340058025000e125c0168273069212742b486f90f9a00cc03d81ff0b4217842c78083101615144d0805301e203a400080f28067001c016802f87c6177a016c1910212075c09d8929024e203c052400d801a00b416386d6805b001c0068027004a039410485df07ea0fa4016802f013603bc16a80330b2a036c24f814508dd00ce2438120805f085c0d780eb098a05442af859500b6127c0d1402d81ca085c0d78265112a03ac2af85c501ee02c2013c1d710060a241c7400d80160bcc006821701ca1264127887f009a01c400f848702f206842f2400d800e002c031800d004b0f8c2fc400d801a0c14019400d842e126407282f302b222540268071003e121c05e400b801600340e882a302a623f2006c00b0c4e26dc003800b0d5a1abc313820900c60f8c2f6400b867609cc0058633001a07ec326821701b2071c0758261047500360338273001a068410d823a8017002c01382090049009e012804b042e0394075889506e205ba012c0670342086c0b7400b804a08240054025801607fc06c808904860a4414c873b0482009418981c8804b06bc112834703ed002e00580d88027121c24780af03ed00360e380d8800f22d400680070023060c3f6400d800e027400680970da227c400680070022004c02f4023813e08aa009c1e1035e004a008c251001b001c36b81550412001c0aa86d707ca001c0aa86d70416001c36b801102aa00343fc801b80e6039424c824f10fe0dac02484d30036011a006c00702aa1b5c04e800d0d0216d4016801103561ab41a481c5008a279a00fc223005e016a006c0070dae001c0aa8209001a122400387f9000e071413382f7049e066c43f400d800e055400681ff0c96004e10b81c5092616542d881b30a060882006c1af0ff1001e00382550019001e0068027012e0174006800704a2081c0098024802f081c100861a800f0034013809700ba003401381c503b2005c0f8822b04ea001c002801e802709340068027002e025c0e2801f01ee004a00fc119047e03fa00bc1e7037a05240dd400d802e003400f82350bf21e4c11a822f036604bc3014017802e03140064017802e003200fc12b0366016200bc1a9038a074401b81c30382054c04389b30462014414c88e708f6085c11683f90a561e54009c03d01790036009800d00c203040814013801a004c1058025002d004e0068013002e007c1048198803f005c1048011002e00e424e85690df208e40118077007e07fc00f403f802e00444db81af01ca08940b985a901a200be0cb8257012a010200bc02300c9004e006821f002203043238017007e013c0f5802f016e0824039801301a60e84169805711c100fe32380c10022009401c849d0ad21be411c81ff0412007e04080330b4217842c78083003d00ce0d78085051d009632380c1005d005e0088627136e039403a400d802e003401182150046082c032400d802e0034012863313e6085c0e28207017e12640d9813108c216c2012c20b0022189c1a9885d081a043a00bc00d00e6005c012803f006601863418023022100ce008806108e600ca030c011136d00fe24a86330c4212ac3d385670afe035c014c3f90bbd00960088117005200fc10a8073004900fe08b806480531abc31382090c4e039410b807300c212642d480d50092134c061801b907205b200bc00d00e6191c00b802900360044019864d03f602fc0814033816e015c09a401b80e6191c00b80110c66177c30d8057067e2174101840d025a04f200bc017003618cc0728217023e191c2fc80ed02be020c3368495093a159c2b4857f0df2) (ReplayFast.packedGroup 5 0x8b5000600440004003800e002c000c8b5000a055400180010dae00341284001800a055400182090002082c00d4001841600042698008801b081c07c4005800e0f8c00383db00090026003827106220bb405c817d135a09ac0a58745070a04da002c003059a01540068005001e000c0f14005800a000c1668055001a00241144005801a001c0028003059a0f8402a80010031001616682790006015400281ef0bf2085c09a400980e60e3a002c19505c6203c0fc4003800e00140948002800b001c1ed80038012078400186d1014e1352001c0090006001412881e10046029c134869f00d2050c227832b002609a405380010c42225415587c30051002600486d702aa082c00481550dae0824004800302aa1b5c0ba87f88013002400a8207001900560018009002a0824369817b077d005600180090c6618bc0bd804a8013001c000801505e6002200ac015001a114c0038001002a03f400b845a8033082c3414017815a00040eb8109032a13f411e82e4802b001c001800d07c60b3413c80e3023a075c05a400f841617e2001c0030002003c34083f70139003e01b8003800600540078207000900561288003800e000c000868107ba000c36b81550412000c3688279015a1b5c0aa820b03fe192c10b80e5093221fc024816d022a073a001c00707b6001c000800d00060f840104003800e000c17980010013116c0008479033e005a001c0070002000c33b83e10d59000e00481e10002000c2da81550d0202740c2806b12ae02a411383730029000e00380090002000c22d401383fa00b2007c1e103d9000e00383db03c211e4134825d00060092006c00700020f843104009800e002435786270002082c13883250412041c10b80e5093216a406f804d003e12240e44009801e00040048a13000d0026007800d0012004c037401581f60072009c00f0002008410481108013003c0068001004e1b4c1058019000e09c4176800906e2086c0e5801500260bfc05e400983a60022013c00f001a00bc36b820b005603ec00e83710436009c43f402f800e003c000845a805702b413c81b1020202ac145816c804f097c14d401d83a60a7a007c001003a11e4007819f0d5e189c1048016803b001c09983db0139003e099809d003a010c000801d03ae11e40cf875b001e009c2a682090c9900861048682801f001c084818b021602b400780c700760a84036401d83ae11e40cf81a50b8a00c4086848f03c9005e084802b08f100063eb8000800b078426b84d504ea046a000c001003a03e40668021002e02840f8800511160a8a016c2070c35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443930 : (runProg 6 (evenMask 217) (s2443930,get4 s2443930 0) p2443930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h64 h75 h91 h96 h107 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2443930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u30 Z1508 30),(R u101 Z2734 101),Z4003⟩,⟨Z455,(R Z1869 u116 116),(R u57 Z2926 57),Z4111⟩,⟨Z897,Z2161,Z3327,Z897⟩,⟨(R u71 Z1175 71),Z2385,Z3881,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1588 96),Z2784,Z4022⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u37 Z1906 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z4130⟩,⟨Z916,Z2263,Z3564,Z916⟩,⟨Z1227,(R Z2485 u128 128),(R Z3944 u76 76),Z1227⟩⟩,⟨⟨Z285,(R u101 (R u65 Z1698 65) 101),Z2803,Z4056⟩,⟨(R Z703 u94 94),(R u37 (R u7 Z1974 7) 37),(R u121 Z3143 121),Z4154⟩,⟨(R Z1021 u116 116),Z2330,Z3708,(R Z1021 u116 116)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2590 u116 116),Z3964,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z1756,Z2856,Z4092⟩,⟨(R u65 Z849 65),Z2056,(R Z3233 u64 64),(R u65 Z849 65)⟩,⟨Z1109,Z2365,Z3823,Z1109⟩,⟨Z1435,(R u52 Z2655 52),Z3983,Z1435⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u30 Z1518 30),(R u101 Z2745 101),Z4007⟩,⟨Z484,(R u37 Z1879 37),(R u121 Z2940 121),Z4115⟩,⟨Z903,(R Z2168 u122 122),Z3339,Z903⟩,⟨Z1212,(R u107 Z2414 107),Z3899,Z1212⟩⟩,⟨⟨Z155,(R u91 Z1597 91),Z2791,Z4027⟩,⟨(R u30 Z664 30),(R u101 Z1932 101),Z3105,Z4135⟩,⟨Z950,Z2299,Z3610,Z950⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 Z2516 121),(R Z3950 u76 76),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z293,Z1726,Z2821,Z4061⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3155,Z4158⟩,⟨Z1054,Z2341,Z3733,Z1054⟩,⟨(R (R Z1340 u94 94) u122 122),Z2594,Z3969,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z1760,Z2889,Z4097⟩,⟨Z866,(R u57 Z2070 57),Z3251,Z866⟩,⟨(R Z1126 u94 94),Z2369,Z3859,(R Z1126 u94 94)⟩,⟨Z1487,(R u52 Z2659 52),Z3988,Z1487⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1568,Z2758,Z4012⟩,⟨(R (R Z488 u73 73) u76 76),(R u101 Z1890 101),(R u121 Z2944 121),Z4122⟩,⟨Z907,(R u107 Z2250 107),Z3385,Z907⟩,⟨(R u96 Z1219 96),(R (R Z2456 u44 44) u64 64),Z3925,(R u96 Z1219 96)⟩⟩,⟨⟨Z179,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2795,Z4031⟩,⟨Z682,(R u101 Z1937 101),(R u57 Z3116 57),Z4139⟩,⟨(R u91 Z961 91),(R u101 Z2311 101),Z3641,(R u91 Z961 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 Z2529 121),(R Z3955 u76 76),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z1735,Z2837,Z4080⟩,⟨(R u96 Z798 96),Z2034,Z3192,Z4162⟩,⟨Z1064,Z2346,Z3759,Z1064⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z2644 u116 116) u123 123),Z3974,(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1814 u67 67),(R Z2909 u128 128),Z4102⟩,⟨Z878,(R u121 (R u107 Z2102 107) 121),(R (R Z3262 u123 123) u128 128),Z878⟩,⟨(R u71 Z1158 71),Z2373,Z3864,(R u71 Z1158 71)⟩,⟨(R Z1494 u94 94),(R u52 Z2663 52),Z3993,(R Z1494 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1581 96),Z2776,Z4016⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u101 Z1898 101),(R u57 Z3010 57),Z4126⟩,⟨Z911,(R u107 Z2255 107),Z3434,Z911⟩,⟨(R u96 Z1223 96),Z2463,(R Z3939 u76 76),(R u96 Z1223 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u37 (R u1 Z1666 1) 37),Z2799,Z4052⟩,⟨Z696,(R u101 Z1941 101),(R u121 Z3136 121),Z4150⟩,⟨Z1017,(R u101 Z2320 101),Z3666,Z1017⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),(R Z3959 u76 76),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z1752,Z2847,Z4086⟩,⟨(R u65 Z840 65),Z2052,(R (R Z3209 u94 94) u122 122),Z4166⟩,⟨Z1076,Z2358,Z3776,Z1076⟩,⟨(R u96 (R u91 Z1427 91) 96),(R u52 Z2651 52),Z3978,(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨Z444,(R Z1865 u116 116),(R u57 Z2921 57),Z4107⟩,⟨Z891,(R (R Z2141 u44 44) u58 58),Z3319,Z891⟩,⟨(R u71 Z1169 71),Z2378,Z3875,(R u71 Z1169 71)⟩,⟨(R Z1498 u94 94),(R u52 Z2667 52),Z3997,(R Z1498 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u30 Z1509 30),(R u101 Z2736 101),Z4004⟩,⟨Z456,(R Z1870 u116 116),(R u57 Z2928 57),Z4112⟩,⟨Z899,(R Z2164 u122 122),Z3328,Z899⟩,⟨Z1177,Z2392,Z3883,Z1177⟩⟩,⟨⟨Z87,(R u91 Z1590 91),Z2786,Z4023⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u37 Z1907 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4131⟩,⟨(R u91 Z945 91),Z2266,Z3569,(R u91 Z945 91)⟩,⟨(R u96 Z1228 96),(R Z2486 u128 128),(R Z3946 u76 76),(R u96 Z1228 96)⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1703 65) 101),Z2805,Z4058⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1988 71) 101),(R u121 Z3144 121),Z4155⟩,⟨(R Z1022 u116 116),Z2332,Z3710,(R Z1022 u116 116)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z2591 u116 116) u122 122),Z3966,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z1757,Z2858,Z4093⟩,⟨(R u65 Z856 65),Z2057,(R Z3234 u64 64),(R u65 Z856 65)⟩,⟨Z1112,Z2366,Z3833,Z1112⟩,⟨(R u96 Z1438 96),(R u52 Z2656 52),Z3985,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1519 30),Z2748,Z4008⟩,⟨Z485,(R u37 Z1880 37),(R u121 Z2941 121),Z4118⟩,⟨Z904,(R Z2169 u122 122),Z3359,Z904⟩,⟨(R u96 Z1213 96),(R u107 Z2420 107),Z3901,(R u96 Z1213 96)⟩⟩,⟨⟨Z158,(R u96 Z1637 96),Z2792,Z4028⟩,⟨(R u30 Z668 30),(R u101 Z1933 101),(R u57 Z3106 57),Z4136⟩,⟨(R u91 Z952 91),(R u101 Z2304 101),Z3613,(R u91 Z952 91)⟩,⟨(R u121 Z1268 121),(R u121 Z2519 121),(R Z3951 u76 76),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z295 u69 69),Z1727,Z2829,Z4062⟩,⟨Z771,Z2011,Z3158,Z4159⟩,⟨Z1056,Z2342,Z3746,Z1056⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2632,Z3970,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨(R u71 Z366 71),Z1761,(R (R Z2906 u116 116) u128 128),Z4098⟩,⟨Z873,(R u57 Z2074 57),(R (R Z3258 u123 123) u128 128),Z873⟩,⟨(R Z1127 u94 94),Z2370,Z3860,(R Z1127 u94 94)⟩,⟨Z1489,(R u52 Z2660 52),Z3989,Z1489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1569,Z2767,Z4013⟩,⟨(R (R Z489 u73 73) u76 76),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4123⟩,⟨Z908,(R u107 Z2251 107),Z3386,Z908⟩,⟨Z1220,(R (R Z2458 u44 44) u64 64),Z3927,Z1220⟩⟩,⟨⟨Z180,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2796,Z4032⟩,⟨Z683,(R u101 Z1938 101),(R u57 Z3117 57),Z4147⟩,⟨Z970,(R u101 Z2313 101),Z3661,Z970⟩,⟨(R u121 Z1279 121),(R u121 Z2532 121),(R Z3956 u76 76),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z315 7),Z1749,Z2839,Z4083⟩,⟨(R u96 Z800 96),Z2048,(R (R Z3205 u122 122) u128 128),Z4163⟩,⟨Z1067,Z2348,Z3760,Z1067⟩,⟨(R u91 Z1422 91),(R (R Z2645 u116 116) u123 123),Z3975,(R u91 Z1422 91)⟩⟩,⟨⟨(R u71 Z370 71),Z1818,(R (R Z2910 u116 116) u128 128),Z4103⟩,⟨Z879,Z2117,(R Z3263 u123 123),Z879⟩,⟨(R u71 Z1161 71),Z2374,Z3866,(R u71 Z1161 71)⟩,⟨(R Z1495 u94 94),(R u52 Z2664 52),Z3994,(R Z1495 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1583 96),Z2780,Z4018⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u101 Z1899 101),Z3052,Z4127⟩,⟨Z912,(R u107 Z2257 107),Z3437,Z912⟩,⟨Z1224,Z2465,(R Z3940 u76 76),Z1224⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u37 (R u1 Z1677 1) 37),Z2800,Z4053⟩,⟨(R Z699 u94 94),Z1957,(R u121 Z3137 121),Z4151⟩,⟨(R Z1018 u116 116),(R u101 Z2322 101),Z3668,(R Z1018 u116 116)⟩,⟨Z1317,Z2586,Z3960,Z1317⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1753,Z2850,Z4089⟩,⟨(R u65 Z843 65),Z2053,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4167⟩,⟨Z1103,Z2359,Z3778,Z1103⟩,⟨(R u91 Z1429 91),(R u52 Z2652 52),Z3979,(R u91 Z1429 91)⟩⟩,⟨⟨Z450,Z1866,(R u57 Z2922 57),Z4108⟩,⟨Z892,(R (R Z2143 u44 44) u58 58),Z3321,Z892⟩,⟨(R u71 Z1171 71),Z2380,Z3876,(R u71 Z1171 71)⟩,⟨(R u30 Z1505 30),Z2700,Z3998,(R u30 Z1505 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u30 Z1510 30),(R u101 Z2740 101),Z4005⟩,⟨Z459,(R u37 Z1873 37),(R (R u57 Z2929 57) u58 58),Z4113⟩,⟨Z901,(R Z2166 u122 122),Z3333,Z901⟩,⟨Z1209,(R u107 Z2409 107),Z3885,Z1209⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1592 91),Z2788,Z4024⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u37 Z1910 37),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4133⟩,⟨Z947,(R Z2275 u76 76),Z3570,Z947⟩,⟨Z1235,(R Z2487 u128 128),(R Z3947 u76 76),Z1235⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1704 65) 101),Z2806,Z4059⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3149 121),Z4156⟩,⟨Z1050,Z2335,Z3713,Z1050⟩,⟨(R Z1338 u122 122),(R Z2592 u122 122),Z3967,(R Z1338 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z1758,Z2859,Z4094⟩,⟨Z859,Z2059,(R Z3235 u64 64),Z859⟩,⟨(R Z1123 u94 94),Z2367,Z3854,(R Z1123 u94 94)⟩,⟨Z1447,(R u52 Z2657 52),Z3986,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 Z1520 30),Z2753,Z4010⟩,⟨Z486,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4120⟩,⟨Z905,(R u107 (R u75 Z2200 75) 107),Z3382,Z905⟩,⟨Z1215,(R Z2432 u79 79),Z3903,Z1215⟩⟩,⟨⟨Z161,(R u96 (R Z1653 u94 94) 96),Z2793,Z4029⟩,⟨Z679,(R u101 Z1934 101),(R u57 Z3110 57),Z4137⟩,⟨(R u91 Z954 91),(R u101 Z2307 101),Z3632,(R u91 Z954 91)⟩,⟨(R u121 Z1270 121),(R u121 Z2523 121),(R Z3953 u76 76),(R u121 Z1270 121)⟩⟩,⟨⟨(R Z296 u69 69),Z1729,Z2833,Z4063⟩,⟨Z776,Z2028,(R u30 Z3178 30),Z4160⟩,⟨Z1058,Z2343,Z3756,Z1058⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z2641 u116 116) u123 123),Z3971,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R u71 Z367 71),Z1763,(R (R Z2907 u116 116) u128 128),Z4099⟩,⟨Z875,(R u121 (R u107 Z2093 107) 121),(R (R Z3259 u123 123) u128 128),Z875⟩,⟨(R Z1128 u94 94),Z2371,Z3861,(R Z1128 u94 94)⟩,⟨Z1490,(R u52 Z2661 52),Z3990,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1574 u27 27) u32 32),Z2770,Z4014⟩,⟨(R (R Z490 u73 73) u76 76),(R u101 Z1892 101),(R u57 Z3000 57),Z4124⟩,⟨Z909,(R u107 Z2252 107),Z3390,Z909⟩,⟨Z1221,(R (R Z2460 u44 44) u64 64),Z3929,Z1221⟩⟩,⟨⟨Z183,(R (R u96 Z1657 96) u128 128),Z2797,Z4033⟩,⟨Z685,(R u101 Z1939 101),(R u57 Z3118 57),Z4148⟩,⟨(R u52 Z986 52),(R u101 Z2316 101),Z3663,(R u52 Z986 52)⟩,⟨Z1288,Z2537,(R Z3957 u76 76),Z1288⟩⟩,⟨⟨(R u7 Z316 7),Z1750,Z2841,Z4084⟩,⟨(R u96 Z804 96),Z2049,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4164⟩,⟨(R Z1072 u69 69),Z2353,Z3762,(R Z1072 u69 69)⟩,⟨(R u91 Z1424 91),(R u52 Z2649 52),Z3976,(R u91 Z1424 91)⟩⟩,⟨⟨Z386,Z1831,(R (R Z2911 u116 116) u128 128),Z4104⟩,⟨Z882,(R (R Z2138 u44 44) u58 58),Z3317,Z882⟩,⟨(R u71 Z1165 71),Z2375,Z3868,(R u71 Z1165 71)⟩,⟨(R Z1496 u94 94),(R u52 Z2665 52),Z3995,(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u91 Z1584 91) 96),Z2781,Z4020⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1901 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4128⟩,⟨Z913,Z2260,Z3439,Z913⟩,⟨(R u96 Z1225 96),(R Z2482 u128 128),(R Z3941 u76 76),(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u37 (R u1 Z1678 1) 37),Z2801,Z4054⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121),Z4152⟩,⟨(R Z1019 u116 116),Z2325,Z3691,(R Z1019 u116 116)⟩,⟨Z1322,(R (R Z2588 u116 116) u122 122),Z3961,Z1322⟩⟩,⟨⟨(R u7 Z339 7),Z1754,Z2853,Z4090⟩,⟨(R u65 Z845 65),Z2054,Z3211,(R u65 Z845 65)⟩,⟨Z1106,Z2361,Z3816,Z1106⟩,⟨(R u96 Z1431 96),(R u52 Z2653 52),Z3980,(R u96 Z1431 96)⟩⟩,⟨⟨Z452,(R Z1867 u116 116),(R u57 Z2924 57),Z4109⟩,⟨Z894,Z2148,Z3322,Z894⟩,⟨(R u71 Z1172 71),Z2381,Z3879,(R u71 Z1172 71)⟩,⟨(R u30 Z1506 30),(R u101 Z2729 101),Z3999,(R u30 Z1506 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u30 Z1517 30),(R u101 Z2742 101),Z4006⟩,⟨Z483,(R u37 Z1876 37),(R u121 Z2939 121),Z4114⟩,⟨Z902,(R Z2167 u122 122),Z3337,Z902⟩,⟨(R u96 Z1210 96),Z2411,Z3897,(R u96 Z1210 96)⟩⟩,⟨⟨Z141,Z1594,Z2790,Z4025⟩,⟨Z652,(R u37 Z1911 37),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4134⟩,⟨(R u91 Z948 91),Z2276,Z3609,(R u91 Z948 91)⟩,⟨(R u57 Z1242 57),(R u57 Z2493 57),(R Z3948 u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨Z290,Z1712,Z2815,Z4060⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121),Z4157⟩,⟨Z1051,Z2340,Z3715,Z1051⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z2593 u116 116) u122 122),Z3968,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z1759,Z2888,Z4096⟩,⟨Z864,Z2061,(R Z3236 u64 64),Z864⟩,⟨(R Z1124 u94 94),Z2368,Z3858,(R Z1124 u94 94)⟩,⟨(R u30 Z1450 30),(R u52 Z2658 52),Z3987,(R u30 Z1450 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1553,Z2755,Z4011⟩,⟨(R (R Z487 u73 73) u76 76),(R u101 Z1889 101),(R u121 Z2943 121),Z4121⟩,⟨Z906,(R (R u107 Z2217 107) u123 123),Z3384,Z906⟩,⟨(R u96 Z1217 96),Z2435,Z3907,(R u96 Z1217 96)⟩⟩,⟨⟨Z164,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2794,Z4030⟩,⟨Z680,(R u101 Z1936 101),(R u57 Z3112 57),Z4138⟩,⟨(R u91 Z958 91),(R u101 Z2310 101),Z3635,(R u91 Z958 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2525 121),(R Z3954 u76 76),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z1734,Z2834,Z4064⟩,⟨(R Z782 u32 32),Z2031,(R (R Z3179 u58 58) u64 64),Z4161⟩,⟨Z1060,Z2345,Z3758,Z1060⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z2642 u116 116) u123 123),Z3973,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R u107 Z1799 107),(R Z2908 u116 116),Z4100⟩,⟨Z877,(R u121 Z2096 121),(R (R Z3260 u123 123) u128 128),Z877⟩,⟨(R u7 Z1149 7),Z2372,Z3863,(R u7 Z1149 7)⟩,⟨Z1493,(R u52 Z2662 52),Z3992,Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u91 Z1580 91) 96),Z2771,Z4015⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u101 Z1895 101),(R u57 Z3001 57),Z4125⟩,⟨Z910,(R u107 Z2254 107),Z3433,Z910⟩,⟨(R u96 Z1222 96),(R (R Z2461 u44 44) u64 64),Z3935,(R u96 Z1222 96)⟩⟩,⟨⟨Z186,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2798,Z4051⟩,⟨Z691,(R u101 Z1940 101),(R u121 Z3132 121),Z4149⟩,⟨Z1002,(R u101 Z2317 101),Z3665,Z1002⟩,⟨(R u30 Z1305 30),Z2541,(R Z3958 u76 76),(R u30 Z1305 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1751,Z2843,Z4085⟩,⟨(R (R Z806 u76 76) u79 79),Z2051,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4165⟩,⟨(R Z1075 u69 69),Z2356,Z3763,(R Z1075 u69 69)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u52 Z2650 52),Z3977,(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨Z440,Z1857,(R u57 Z2919 57),Z4105⟩,⟨Z884,(R (R Z2140 u44 44) u58 58),Z3318,Z884⟩,⟨(R u71 Z1167 71),Z2376,Z3874,(R u71 Z1167 71)⟩,⟨(R Z1497 u94 94),(R u52 Z2666 52),Z3996,(R Z1497 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R u91 Z1586 91) 96),Z2783,Z4021⟩,⟨Z635,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z4129⟩,⟨Z914,Z2261,Z3469,Z914⟩,⟨(R u96 Z1226 96),(R Z2484 u128 128),(R Z3942 u76 76),(R u96 Z1226 96)⟩⟩,⟨⟨Z284,(R u101 (R u65 Z1692 65) 101),Z2802,Z4055⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1973 7) 37),(R u121 Z3142 121),Z4153⟩,⟨(R Z1020 u116 116),Z2329,Z3696,(R Z1020 u116 116)⟩,⟨Z1328,(R (R Z2589 u116 116) u122 122),Z3962,Z1328⟩⟩,⟨⟨(R u7 Z341 7),Z1755,Z2855,Z4091⟩,⟨(R u65 Z847 65),Z2055,(R Z3232 u64 64),(R u65 Z847 65)⟩,⟨Z1108,Z2362,Z3820,Z1108⟩,⟨(R u96 Z1433 96),(R u52 Z2654 52),Z3981,(R u96 Z1433 96)⟩⟩,⟨⟨Z453,(R Z1868 u116 116),(R u57 Z2925 57),Z4110⟩,⟨Z895,Z2154,Z3324,Z895⟩,⟨(R u71 Z1174 71),Z2382,Z3880,(R u71 Z1174 71)⟩,⟨(R u30 Z1507 30),(R u101 Z2732 101),Z4001,(R u30 Z1507 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443930 ok2443930)
