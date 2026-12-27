import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (lf 286725) (lf 13758931085) (lf 16712081633) (lf 138550948364346)) (node (lf 53330676293663) (lf 105181121517887267174711324) (lf 3522881) (lf 126458870415456)) (node (lf 34638441930775) (lf 16712016073) (lf 3195245) (lf 34638441930775)) (node (lf 4362592289) (lf 16712130791) (lf 819224) (lf 4362592289))) (node (node (lf 253969) (lf 53331750363153) (lf 3514795) (lf 14362001475)) (node (lf 1368103) (lf 1585320401457348640) (lf 3293515) (lf 139654083887216)) (node (lf 66524816023577) (lf 68727060930605) (lf 3252619) (lf 66524816023577)) (node (lf 42336097181701) (lf 136905708339416) (lf 15033171996) (lf 42336097181701))) (node (node (lf 2214731785) (lf 1540282755446358038) (lf 3424537) (lf 1695828)) (node (lf 4228259887) (lf 1603340847750594628) (lf 3391835) (lf 4228259887)) (node (lf 8388976669) (lf 69826438324271) (lf 3359103) (lf 8388976669)) (node (lf 126457663258823) (lf 17114816699) (lf 15033172012) (lf 126457663258823))) (node (node (lf 1261038684137005064) (lf 1810525) (lf 3359031) (lf 14362001492)) (node (lf 62126769446929) (lf 66527500755045) (lf 3514795) (lf 62126769446929)) (node (lf 69823216672815) (lf 13577312605488510795824) (lf 15435874311) (lf 69823216672815)) (node (lf 876635) (lf 17114833145) (lf 131953610063926) (lf 876635)))) (node (node (node (lf 73735) (lf 778319) (lf 1144052860462170336) (lf 12885549120)) (node (lf 53330676293661) (lf 69825498701915) (lf 3211591) (lf 139653010145376)) (node (lf 11437260579666835947542) (lf 109412288176133265261609002) (lf 3285391) (lf 11437260579666835947542)) (node (lf 4362543153) (lf 17114783927) (lf 16912449560) (lf 4362543153))) (node (node (lf 647215) (lf 5839167571) (lf 3227913) (lf 16107044931)) (node (lf 10847144907794593103878) (lf 15101272225) (lf 3342673) (lf 10847144907794593103878)) (node (lf 137451705688234) (lf 110016824881924623630630988) (lf 3449251) (lf 137451705688234)) (node (lf 55531042086981) (lf 8389615707) (lf 16643981340) (lf 55531042086981))) (node (node (lf 5436088337) (lf 122060287959238) (lf 3178785) (lf 819279)) (node (lf 7449600047) (lf 61029942616135) (lf 3342685) (lf 7449600047)) (node (lf 1564735) (lf 9372026984762365821102) (lf 3473791) (lf 1564735)) (node (lf 57729796874311) (lf 1711436586065690716) (lf 16643981356) (lf 57729796874311))) (node (node (lf 4228128799) (lf 68725718605909) (lf 3277113) (lf 16107044948)) (node (lf 12953460911) (lf 66527500755017) (lf 3391845) (lf 12953460911)) (node (lf 106115691405487) (lf 1007715) (lf 229400) (lf 106115691405487)) (node (lf 1794255) (lf 17114800369) (lf 105565599039546) (lf 1794255)))) (node (node (node (lf 1122313) (lf 1827023) (lf 3195139) (lf 123158187999296)) (node (lf 53330676293649) (lf 69825364418591) (lf 3342663) (lf 16912449636)) (node (lf 12752183462) (lf 62129722712165) (lf 3408241) (lf 12752183462)) (node (lf 106115624206496) (lf 9372063017957162926262) (lf 12482723868) (lf 106115624206496))) (node (node (lf 1433759) (lf 1531274456545771588) (lf 3211535) (lf 13893173320)) (node (lf 1908903) (lf 6778806307) (lf 3424597) (lf 1908903)) (node (lf 4362559517) (lf 138554371817676) (lf 3187075) (lf 4362559517)) (node (lf 1671365) (lf 8523833403) (lf 12482723884) (lf 1671365))) (node (node (lf 47830836387863) (lf 123709622509769) (lf 3309863) (lf 16107044943)) (node (lf 16040583343) (lf 13208364209916567371814) (lf 3277151) (lf 16040583343)) (node (lf 35738356211743) (lf 62129856946225) (lf 229383) (lf 35738356211743)) (node (lf 12101532530700077023240) (lf 69827243663423) (lf 105565330604086) (lf 12101532530700077023240))) (node (node (lf 4228112407) (lf 53332555767837) (lf 3326269) (lf 123159664394326)) (node (lf 16174686353) (lf 66528037642313) (lf 3359079) (lf 16174686353)) (node (lf 140200686117047) (lf 811059) (lf 12885426200) (lf 140200686117047)) (node (lf 1679437) (lf 17114734785) (lf 13893058618) (lf 1679437)))) (node (node (node (lf 9740205138888510980100) (lf 62127843418185) (lf 3326211) (lf 136352327729216)) (node (lf 123708011454609) (lf 53332690051153) (lf 3162443) (lf 138553901154406)) (node (lf 135252682399910) (lf 68727060930661) (lf 3506545) (lf 135252682399910)) (node (lf 811075) (lf 25233924152) (lf 647196) (lf 811075))) (node (node (lf 1187857) (lf 1761367) (lf 3326223) (lf 131954818023496)) (node (lf 10994520702001000833058) (lf 15705358563) (lf 3408215) (lf 10994520702001000833058)) (node (lf 8389091357) (lf 69826572574823) (lf 3416479) (lf 8389091357)) (node (lf 98531217785703672605851654) (lf 16980599003) (lf 647212) (lf 98531217785703672605851654))) (node (node (lf 31338296188951) (lf 123159866687688) (lf 3178801) (lf 16912449615)) (node (lf 62126769446959) (lf 9076843046387410583718) (lf 3408225) (lf 62126769446959)) (node (lf 34638576148511) (lf 62129722499121) (lf 1695751) (lf 34638576148511)) (node (lf 745549) (lf 1720444884831944766) (lf 117659958689846) (lf 745549))) (node (node (lf 18144022470681) (lf 68725718556749) (lf 3408193) (lf 136353804124246)) (node (lf 34638441930803) (lf 16712016103) (lf 3228009) (lf 34638441930803)) (node (lf 9371806279240076607646) (lf 2023651) (lf 1695768) (lf 9371806279240076607646)) (node (lf 6241755205) (lf 16980582593) (lf 12483067962) (lf 6241755205))))) (node (node (node (node (lf 1161964990027055108) (lf 1695823) (lf 16712081601) (lf 139650460008506)) (node (lf 35736342732825) (lf 123160135155916) (lf 3547567) (lf 131956428636256)) (node (lf 34638307680279) (lf 7449976939) (lf 3309933) (lf 34638307680279)) (node (lf 35738356228145) (lf 16712130775) (lf 15435874328) (lf 35738356228145))) (node (node (lf 647185) (lf 62128917192721) (lf 3547567) (lf 15033172035)) (node (lf 30239724199971) (lf 1585320401457250336) (lf 3342667) (lf 138555109113976)) (node (lf 1405189058732695576) (lf 62129722466349) (lf 3375481) (lf 1405189058732695576)) (node (lf 55531042054213) (lf 2056315) (lf 819228) (lf 55531042054213))) (node (node (lf 3288473609) (lf 1540278906820018198) (lf 3490073) (lf 14362992726)) (node (lf 7449485359) (lf 1603340847951945796) (lf 3178845) (lf 7449485359)) (node (lf 1423172670513840156) (lf 69826438291503) (lf 3383707) (lf 1423172670513840156)) (node (lf 126458200178887) (lf 16846250171) (lf 819244) (lf 126458200178887))) (node (node (lf 2214830107) (lf 53332555817045) (lf 3424567) (lf 15033172052)) (node (lf 11215908654132681342992) (lf 57731273498697) (lf 3539297) (lf 11215908654132681342992)) (node (lf 69823216672799) (lf 13577312605488242360368) (lf 16107044871) (lf 69823216672799)) (node (lf 12175328519692063703106) (lf 17114833137) (lf 136351656640566) (lf 12175328519692063703106)))) (node (node (node (lf 188423) (lf 909391) (lf 1144052860462170304) (lf 13893107776)) (node (lf 35736342700049) (lf 69825498701911) (lf 3227975) (lf 15435874404)) (node (lf 11437233557518980268054) (lf 15906726115) (lf 3309935) (lf 11437233557518980268054)) (node (lf 35737953509409) (lf 16577781975) (lf 17046683672) (lf 35737953509409))) (node (node (lf 9961593105864873607174) (lf 6107603027) (lf 3326217) (lf 16643981379)) (node (lf 12282355879) (lf 1859683) (lf 3277139) (lf 12282355879)) (node (lf 16778772667) (lf 110016382146554406048989228) (lf 3473785) (lf 16778772667)) (node (lf 55531042021381) (lf 8389615675) (lf 16912449564) (lf 55531042021381))) (node (node (lf 5436219409) (lf 135254830153943) (lf 3277089) (lf 1695844)) (node (lf 11879702699) (lf 61029808365639) (lf 3162463) (lf 11879702699)) (node (lf 35738356244535) (lf 1974385) (lf 3506559) (lf 35738356244535)) (node (lf 44535120437257) (lf 139105000063196) (lf 16912449580) (lf 44535120437257))) (node (node (lf 6375612447) (lf 51133398294557) (lf 3195197) (lf 16643981396)) (node (lf 16174686383) (lf 66528037642341) (lf 3424613) (lf 16174686383)) (node (lf 140200686117051) (lf 1007699) (lf 360472) (lf 140200686117051)) (node (lf 1925327) (lf 17114800353) (lf 12482797626) (lf 1925327)))) (node (node (node (lf 40133852209157) (lf 1958095) (lf 3227907) (lf 12885721152)) (node (lf 87045020344130017658339344) (lf 105784551419033653416149022) (lf 3424585) (lf 17046683748)) (node (lf 135252682399910) (lf 62129722712109) (lf 3441009) (lf 135252682399910)) (node (lf 565315) (lf 2039929) (lf 12885426204) (lf 565315))) (node (node (lf 1695903) (lf 186923151433810) (lf 3244303) (lf 117661166649416)) (node (lf 127555161342088) (lf 7181492323) (lf 3473749) (lf 127555161342088)) (node (lf 8389140539) (lf 1957999) (lf 3219847) (lf 8389140539)) (node (lf 1630279) (lf 8255266875) (lf 12885426220) (lf 1630279))) (node (node (lf 47832447000599) (lf 136904298930391) (lf 3309867) (lf 16107823216)) (node (lf 1450033) (lf 13208337187768711561254) (lf 3318163) (lf 1450033)) (node (lf 69823350956087) (lf 62129856913457) (lf 360455) (lf 69823350956087)) (node (lf 12101532530700077006856) (lf 69826438225983) (lf 109963377180726) (lf 12101532530700077006856))) (node (node (lf 6375596055) (lf 68725987057741) (lf 3277119) (lf 14362116182)) (node (lf 3959873587) (lf 13282160193960349040712) (lf 3424615) (lf 3959873587)) (node (lf 105015911309471) (lf 679987) (lf 548888) (lf 105015911309471)) (node (lf 5436448837) (lf 17114603713) (lf 12482936890) (lf 5436448837)))) (node (node (node (lf 13490069641) (lf 62128917192781) (lf 3350935) (lf 138551351017536)) (node (lf 123156108132496) (lf 53332690051105) (lf 3195211) (lf 139653412798566)) (node (lf 35737953558553) (lf 62129722662989) (lf 3539313) (lf 35737953558553)) (node (lf 1613893) (lf 206716307046456) (lf 1695772) (lf 1613893))) (node (node (lf 1140957193) (lf 47834326425623) (lf 3227927) (lf 138551887888456)) (node (lf 15704899755) (lf 13134568226422340206660) (lf 3424599) (lf 15704899755)) (node (lf 4362444829) (lf 62129856897071) (lf 3441021) (lf 4362444829)) (node (lf 98531217821735768159698950) (lf 16980598971) (lf 1695788) (lf 98531217821735768159698950))) (node (node (lf 1261038684137005078) (lf 136354476007624) (lf 3211569) (lf 16913129596)) (node (lf 35737416605713) (lf 9076870068535266164902) (lf 3440993) (lf 35737416605713)) (node (lf 69823216705591) (lf 62129454063665) (lf 688135) (lf 69823216705591)) (node (lf 876621) (lf 1720444884026638398) (lf 123157516910646) (lf 876621))) (node (node (lf 53328528793629) (lf 51132995575837) (lf 3440961) (lf 138552827412566)) (node (lf 31339772796967) (lf 15638257865) (lf 3359083) (lf 31339772796967)) (node (lf 1581121) (lf 2056419) (lf 688152) (lf 1581121)) (node (lf 7315497029) (lf 16980517089) (lf 126456320278586) (lf 7315497029))))) (node (node (node (node (lf 872488965) (lf 663631) (lf 16711950529) (lf 12885450816)) (node (lf 53328528777241) (lf 1826911) (lf 3178821) (lf 136354475212896)) (node (lf 34638307581975) (lf 7449960547) (lf 3211631) (lf 34638307581975)) (node (lf 35738356228129) (lf 16712130743) (lf 16107044888) (lf 35738356228129))) (node (node (lf 385055) (lf 101553901283135817486237712) (lf 3178761) (lf 819267)) (node (lf 56628540137507) (lf 1585320401323032608) (lf 3178833) (lf 139654620758136)) (node (lf 1531963) (lf 68726792429613) (lf 3408249) (lf 1531963)) (node (lf 46734143692805) (lf 8523849851) (lf 15435874332) (lf 46734143692805))) (node (node (lf 5435957257) (lf 1540282755446259734) (lf 3522841) (lf 15033172047)) (node (lf 4228243495) (lf 1892455) (lf 3195229) (lf 4228243495)) (node (lf 1423205656265441308) (lf 110620845065368920025317422) (lf 3408255) (lf 1423205656265441308)) (node (lf 1646665) (lf 16846119099) (lf 15435874348) (lf 1646665))) (node (node (lf 6241394717) (lf 68725987057755) (lf 3506487) (lf 819284)) (node (lf 11216124826914795126800) (lf 66528037642343) (lf 3195235) (lf 11216124826914795126800)) (node (lf 96111964126363120197550110) (lf 13577312604388730732592) (lf 16643981319) (lf 96111964126363120197550110)) (node (lf 1695949) (lf 17114833121) (lf 138550679928886) (lf 1695949)))) (node (node (node (lf 319495) (lf 1712335) (lf 1144052859925168320) (lf 12885590080)) (node (lf 53328528744465) (lf 69825498701855) (lf 3260743) (lf 16107044964)) (node (lf 11437260579666835849238) (lf 15772442795) (lf 3342703) (lf 11437260579666835849238)) (node (lf 11806208975238511067168) (lf 16577781943) (lf 360476) (lf 11806208975238511067168))) (node (node (lf 1302673) (lf 6107619411) (lf 3178765) (lf 16912449603)) (node (lf 15503646887) (lf 6913040483) (lf 3375445) (lf 15503646887)) (node (lf 16778748074) (lf 110016824881924623630434348) (lf 3506553) (lf 16778748074)) (node (lf 97926090784102505085681668) (lf 8523833451) (lf 17046683676) (lf 97926090784102505085681668))) (node (node (lf 7674638256168252833928) (lf 135254427492550) (lf 3522851) (lf 15435874383)) (node (lf 11745452199) (lf 61029808136231) (lf 3211615) (lf 11745452199)) (node (lf 69823350956091) (lf 62129856946281) (lf 3539327) (lf 69823350956091)) (node (lf 12101532530700077023300) (lf 2089087) (lf 17046683692) (lf 12101532530700077023300))) (node (node (lf 2080595991) (lf 53332555767885) (lf 3244349) (lf 16912449620)) (node (lf 12953460881) (lf 62129454227529) (lf 3457381) (lf 12953460881)) (node (lf 106115691372719) (lf 1007667) (lf 12214255640) (lf 106115691372719)) (node (lf 1925339) (lf 17114800321) (lf 109963645616186) (lf 1925339)))) (node (node (node (lf 40133852274697) (lf 1712209) (lf 3252619) (lf 126456722931776)) (node (lf 87046201075363972919820304) (lf 105785658223678075989245982) (lf 3457353) (lf 131956831289446)) (node (lf 16510337207) (lf 68726792478821) (lf 3457393) (lf 16510337207)) (node (lf 581699) (lf 25233924200) (lf 548892) (lf 581699))) (node (node (lf 1695919) (lf 186922681647172) (lf 3260687) (lf 123158724870216)) (node (lf 1400875) (lf 106993846205060452603936802) (lf 3490133) (lf 1400875)) (node (lf 3959791645) (lf 62129856929895) (lf 3375485) (lf 3959791645)) (node (lf 56630687899719) (lf 17114833147) (lf 548908) (lf 56630687899719))) (node (node (lf 47832447049751) (lf 136903762043081) (lf 3391789) (lf 16643981391)) (node (lf 35737416622125) (lf 9076870068535266394310) (lf 3342687) (lf 35737416622125)) (node (lf 69823350956079) (lf 62129856716849) (lf 12482723847) (lf 69823350956079)) (node (lf 8560226109437932765320) (lf 1720444884832075870) (lf 13893025846) (lf 8560226109437932765320))) (node (node (lf 86441664369572614550798358) (lf 53332555702301) (lf 3350935) (lf 126458199326806)) (node (lf 3691405347) (lf 16175145191) (lf 3457383) (lf 3691405347)) (node (lf 140200551866551) (lf 1666398938913718322) (lf 13422362648) (lf 140200551866551)) (node (lf 6241787981) (lf 16980582641) (lf 117660227125306) (lf 6241787981)))) (node (node (node (lf 24740152582149) (lf 53331750395921) (lf 3416479) (lf 139650862661696)) (node (lf 6644129827) (lf 53332555735073) (lf 3244363) (lf 136355548954736)) (node (lf 66524816023607) (lf 62129722662957) (lf 3359091) (lf 66524816023607)) (node (lf 46734412161093) (lf 206716307046456) (lf 688156) (lf 46734412161093))) (node (node (lf 2214731789) (lf 52232641372183) (lf 3375385) (lf 139651399532616)) (node (lf 7315267629) (lf 1603340847951945826) (lf 3490135) (lf 7315267629)) (node (lf 8389140525) (lf 69826572574767) (lf 3473789) (lf 8389140525)) (node (lf 127008023060679) (lf 17114816747) (lf 688172) (lf 127008023060679))) (node (node (lf 1261038683667218440) (lf 6376104027) (lf 3309873) (lf 17046683727)) (node (lf 62126769446957) (lf 1908841) (lf 3473761) (lf 62126769446957)) (node (lf 69823216705583) (lf 13577312605488510992464) (lf 15033171975) (lf 69823216705583)) (node (lf 745551) (lf 17114587327) (lf 12214632502) (lf 745551))) (node (node (lf 35736342749209) (lf 68725718556701) (lf 3473729) (lf 139652339056726)) (node (lf 31339772796951) (lf 16712081641) (lf 3441003) (lf 31339772796951)) (node (lf 4362592313) (lf 16779231458) (lf 14362001432) (lf 4362592313)) (node (lf 7315628109) (lf 16980517057) (lf 131953878499386) (lf 7315628109))))) (node (node (node (node (lf 4630585349) (lf 647239) (lf 16175079617) (lf 109964048269376)) (node (lf 53328528777233) (lf 53332690034775) (lf 3227973) (lf 138553498501216)) (node (lf 11437260579666835947558) (lf 7449960491) (lf 3244399) (lf 11437260579666835947558)) (node (lf 35738356162593) (lf 17114783975) (lf 16643981336) (lf 35738356162593))) (node (node (lf 647199) (lf 132505178546321) (lf 3211529) (lf 15435874371)) (node (lf 56628540203047) (lf 15101321377) (lf 3211601) (lf 139654889193596)) (node (lf 12752216234) (lf 59930162339885) (lf 3424633) (lf 12752216234)) (node (lf 55530236715013) (lf 8389615723) (lf 16107044892) (lf 55530236715013))) (node (node (lf 3288604689) (lf 1108007568621101254) (lf 3522847) (lf 15034081376)) (node (lf 7449468967) (lf 57731273482311) (lf 3277149) (lf 7449468967)) (node (lf 1423205655862673436) (lf 110621361574202983892762670) (lf 3441023) (lf 1423205655862673436)) (node (lf 44535120453701) (lf 2072701) (lf 16107044908) (lf 44535120453701))) (node (node (lf 6241361933) (lf 53332555816989) (lf 3522871) (lf 15435874388)) (node (lf 11216124835161333678096) (lf 62129454243913) (lf 3375461) (lf 11216124835161333678096)) (node (lf 106115691405495) (lf 8892402629997261095088) (lf 16912449543) (lf 106115691405495)) (node (lf 1925325) (lf 17114833089) (lf 139650191573046) (lf 1925325)))) (node (node (node (lf 581639) (lf 1695943) (lf 3187075) (lf 117660629778496)) (node (lf 53330676293657) (lf 69825364451415) (lf 3293511) (lf 16643981412)) (node (lf 11437260579116744491030) (lf 1941613) (lf 3375473) (lf 11437260579116744491030)) (node (lf 12953575585) (lf 16577650871) (lf 12214255644) (lf 12953575585))) (node (node (lf 1433745) (lf 12470404365078758056002) (lf 3162383) (lf 17046683715)) (node (lf 1368201) (lf 7181475939) (lf 3391829) (lf 1368201)) (node (lf 4362559533) (lf 131957302051020) (lf 3539321) (lf 4362559533)) (node (lf 97926681079912863791333380) (lf 8523833435) (lf 12214255660) (lf 97926681079912863791333380))) (node (node (lf 30238650343447) (lf 135254830145734) (lf 3227943) (lf 15436734566)) (node (lf 12819226795) (lf 13208364209916567371846) (lf 3244383) (lf 12819226795)) (node (lf 35738356211759) (lf 62129856946257) (lf 196615) (lf 35738356211759)) (node (lf 12101424440460528091144) (lf 69827243663455) (lf 102266795671606) (lf 12101424440460528091144))) (node (node (lf 6375596059) (lf 68725987057749) (lf 3309885) (lf 17046683732)) (node (lf 16174817457) (lf 66527500738633) (lf 3506533) (lf 16174817457)) (node (lf 106115691372703) (lf 811091) (lf 12482723864) (lf 106115691372703)) (node (lf 128657491869900) (lf 17114734817) (lf 12482895930) (lf 128657491869900)))) (node (node (node (lf 9739988966106397196292) (lf 53331750395977) (lf 3285391) (lf 131954281152576)) (node (lf 123708011454623) (lf 1843297) (lf 3490121) (lf 136354877866086)) (node (lf 16510279846) (lf 59930565189677) (lf 3482023) (lf 16510279846)) (node (lf 680003) (lf 206716307046456) (lf 13422362652) (lf 680003))) (node (node (lf 113261375897744) (lf 186923151433796) (lf 3293455) (lf 13422592072)) (node (lf 58827831877675) (lf 15772475619) (lf 3359063) (lf 58827831877675)) (node (lf 8389091373) (lf 69826572574827) (lf 3391869) (lf 8389091373)) (node (lf 98530627489893313900199942) (lf 16980599019) (lf 13422362668) (lf 98530627489893313900199942))) (node (node (lf 10256777044239291965446) (lf 136904298930377) (lf 3522861) (lf 16644694136)) (node (lf 62125695688749) (lf 8781695141208057757862) (lf 3375457) (lf 62125695688749)) (node (lf 69823350956063) (lf 62129722695761) (lf 12885426183) (lf 69823350956063)) (node (lf 647245) (lf 1720444884832075838) (lf 12214501430) (lf 647245))) (node (node (lf 1318945) (lf 68725987057693) (lf 3375425) (lf 131955757547606)) (node (lf 1499191) (lf 136904835915977) (lf 3506535) (lf 1499191)) (node (lf 9371810785588483047582) (lf 2056439) (lf 647192) (lf 9371810785588483047582)) (node (lf 7315529805) (lf 16980582625) (lf 123157785346106) (lf 7315529805)))) (node (node (node (lf 9887797112474236461060) (lf 62128917192777) (lf 3449251) (lf 1695811)) (node (lf 10699552943005631823907) (lf 1585320401457348688) (lf 3260747) (lf 138554572243056)) (node (lf 66524279136281) (lf 68727060930637) (lf 3391859) (lf 66524279136281)) (node (lf 55530505183301) (lf 16712016089) (lf 14362001436) (lf 55530505183301))) (node (node (lf 5435957261) (lf 1540282755446358086) (lf 3408153) (lf 688207)) (node (lf 11068532859376786292748) (lf 1603338648727339076) (lf 3539287) (lf 11068532859376786292748)) (node (lf 8389140509) (lf 69826438324327) (lf 3506557) (lf 8389140509)) (node (lf 117661570236615) (lf 17114816731) (lf 14362001452) (lf 117661570236615))) (node (node (lf 10330428900450345598984) (lf 104576584825608357357961242) (lf 3326257) (lf 17047347326)) (node (lf 62125695672337) (lf 62129454243941) (lf 3490145) (lf 62125695672337)) (node (lf 69823216705567) (lf 13577312605488510992432) (lf 819207) (lf 69823216705567)) (node (lf 876623) (lf 9408965512754617893054) (lf 126456051843126) (lf 876623))) (node (node (lf 53328528793625) (lf 105181121531399715726917660) (lf 3506497) (lf 15033204832)) (node (lf 34638441930791) (lf 16175145161) (lf 3178861) (lf 34638441930791)) (node (lf 4362592305) (lf 17114800375) (lf 15033171992) (lf 4362592305)) (node (lf 15906480325) (lf 16980385985) (lf 136351925076026) (lf 15906480325))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2c2518417045e1064158851c85af0b5c1bc82da81a30e3406841c3841e070a0dfc20f037d070610781c08377081c0dd41b9840e06e20dbc207036d06ee0ca81ba837306540dc41b7832a06da238c47508e1117e23a845e885711d421541e389a6078a015c4d30055123e269848e898b148427c444f8a42113a21dc5210875122e290848a856b14cc15a44c18a661cda001c533000512f62998500895714cc262446b8a6611aa217c531085d120e29884ca813f120c04f4075890601d222bc48308ad124e294849286eb14e41ba425f8a72097a250c4e10979125e2708496892b145c28a444d8a2e13d2223c517092910de2a1843686eb147c1ba430989fa0c2221bc4fb06110ad627282b484bf130412f422f895608ba0f1c4a103c5027e226809e80eb111c03a402b886e00aa217c42f005510ce219802a882b002c20a449b8416126a365c0090d951e4617f87908ea30b843a840a9801a02a2117c197045d0ad60cc82b4844b081411241af832606ba1a2c20b06890d1e1058346852b082414a429384120a4a0d6c193035900660048018802f002400b41bb801e06ea0dcc00f037106de00781b680af002c02b47b1870a04523d7c3390f5b0ab41684473871606f416a44358452014c1204411886a00aa0b2c47302c9000e20880028a6f09bc29b47ab8a561afc16147a9874a14de29b83c88f4f0ba41ca451d8a86147224dc1e3068a126c29985048f4b150429147a3850a091a35cc6b907911e86178839488931124015479f853e071c11f45098056024c224c42f0a621122239c473005510d628484348f3b17dc301828b0be9013600d804c8de708a437983988f3708a4119479985ca0e52231c33308c505b60b7816d006d03a607680e88f2f12dc29147958452090a3c9c32506421a323c8c0f10f1f006c0594287845a0a1c11f478d874a0f62243c521090d1e2e17583948853148421446f38de608c2382c053010a090415084bb8e0a12ea3c4c5ad0f0f04ec2e644a38946078a38dc13d0b991c1e130830f0795110e22184e10a5a0e6229bc71b0a6d149e38385268f0b08a40d182350e260aea3c1c26f04651e061b58232882b013c20a477f8142045a3b3c1a30ecd1df612a877b86020e823bcc05302111ace07186b30055111622282ba8e2f021415244ed8792111638b84ec888314a4220442388461112218c43100551dde0da8775855a0b3a3b9c22500561294298842e8edf148c1cc44e9815a044a257c3b5095e18741dd8603025e1732257c3b50ee61a4c2d685cd07f21a942c585e7023e0ff41ff83990d421a2429282eb063a1076138841d095e13a43b782328ee70ed42e6869306ee045c056869b07f21a9417083fd0d420c743b8c3950d6e1d423b7c36f05791db6114839b0ed71bcc11946e78dce0a92360c21f011e074c0c686c109251da610f82a4893b12740f146fb8df61d72367c6cf095d1d9e15682ba8ecb068c17682c28ec7023c02d4761855a0c7415e46fd8dfa0afa3afc2710ebb068c11b449f85d20e6a20bc1e3082e127a3adc0a105a51d661ce805b0a5a138422147578d8211023aac33905160d8c11f850f096f150c25b449982ce04aa239c4350a1211ca075c0eb006d103e207849903c51d4e19c828b07b51d4615682bc8e9f03843a6c22306c91d2e021804103191d26181830505751d1e11482408e8b0db41ec47438a7612c629484b08e830ce41ae473f871e045239ec1bd049d1cee2c48739827a15aa392c7250ad11cde24d81e28e6b04bc30047338d0e04f42e0473187120452397c28b07b11cb60a4818c8e5705d408a47158e2a1842394c16702291c9e1c283a08e4b04ec2b5441f8a26107c2938394891b1424246472382761702390c1bd0716093238fc52b0d7e12d238ec13b0b911c6e20e852507311c661bb812a8e2f145c29e471587ee186a25ac2ad05c20afa210c4b5072a1084296471389da145c259471189d21074387c52507291ade35b84e881d303a401b470d8a221c2e29c84e88df31be437a470989d2107428883648e0f0a94382c41f09b51c0e11482348e0311ec37fc41f0a4e0e6216cc1bd05b1115629c84548dfb0dbc11a46fb854a1b8e37184ae8df31bcc1cd46f78b6603bc2e346c98d9213a237ac271046d1bce35e85248de30b941cb44eb8a5213aa377c3e50c211bb62a084d68dd7056c1ec446188c2150c21e46e98056078c218853309351b9e23f84df89c2137a372c5370dc714e426c46e18a82143a279c52909e5119e21184668dbf09c404482a08a83150c2a046dd89e614a42a346db87760df236cc5290a4d1b5e27885228dab0a2c1504463850a0f521a4c52908c50346056811305b20b6c15b80d106911b4e2a386d18a5212ea367c539087d147628e83748d9b08a413e82328d9700ac00c842f0a62109221cc491083700ac20d84388d9310742928396813309dc1504097812e026401b46c7884212d2362c5390a6d13c62a184f08d87150c23046c18a5211ea20ac0030056104429984308827000c20a84128d7f145c27644818846120235ec539095d1aee00181e30826148424e44198006106c20c46b98a6e1ade29c85248d6b00ac07286b3885e14c422c46b18bda17e42f981a304611abe02982428677029c19d82d08d5b09041b981088d571aa434582e50d191aa617582e10d29) (q (ReplayFast.packedGroup 6 0x17e2078c18d01e20d8221cc187073e0fdc1fc85e907ea0f8423386030bfa17dc2238439011e15ba21cc5550bd617bc23e821f0446086c2f682550ade17d42f982290d6211dc26b86c10542098c22684390da2151c26e81570faa063226ec4dd0dd206e41d683370e6d10e62f682550bea17cc2b785550bde14643a381b900a210e2226c5550bd617bc19c881f0a961524250844d086a1d1c2e780510dd20acc3bf82d0903f0ce43a9881702ae0eb437446b1843e17b412a85f50be615bc10d82230aaa17ac2f784b70a8214643a3805109ba06e419c8753102e055428dc3ad10891376248848b08361f1419e83da88fb0a8c26b84db0d8612dc2a0849308fa0ccc19c85fb09ba0b5c0d985f90a3217b442581cc8a3309542fa85f30a1f08a411f44dd814202b42e781530e8a041a23ec2a30a1e1372223c18707ee0f843ce82550bda17cc28d85ef0bd615541fb85f707ea17f41f08603030e1e7412a85ed0be60fe42f4856f011e119c28c86b1043e0a24146844708fa143e24a881e88fb087c04785550bd617bc23e84dd0a921b04152843104da130442482b30292054c2e7811905a213c4287881e8233028408c44478bde17ac2aa86b1043e0a34145844708fa1b0427a81cd0926144c40fc3630fbf03742d846c182aa03640c64447888e12540e6836301b213d2358c21f051a0a2c19c833d066e13d428f826d033a0a9440f81cc8a33087c04780e1002a14641b183d30d82146e0d185f88a33146c2118060830f0fdc1fc85e907ea0f8423383a1030e208a124c3110fbd061e1f083f707f217a41fa84670742209c0e283e10c060fe42f486b107ee0fd423383a10bfa17dc16281c1030e0a14124879c830f0ce410f815502ae0b742aa85eb0bde061c1ea83ad075e146437488470bf1146604880e10a320a8a0c3c54b0a92137c24a82a3030e0d8a358c3e107ee0fe42f483f508ce0e8416e86030bfa17dc2aa85eb0bde0be418085fb0bda17e415686b101c203644238849107a212e0d185f290930ce429483db075a147a423c21f055a0c6c0cf87410e1a0aea358c5ed043e0ce41b1850f0a3614442a084810d7a14a41ed818d06d60a6c3584845875e1ba2421c28b0a3e13d4420c19f039920fe218846b028d20f62a2870b057d20ee30183390bee17d43ce8753036a152c2a484a1089a08fc1b782ce90730adc1be4837875e0f52280c2230a01119e301838507020e0c2e785fb0bea1e740a985f70bfa1d4c2a684670a9612842b7883580a61de41b98240906709041b5872e906306cc12246e18dc21d4a417c31d06bd20b61b588168df7087c04282710df520ae1148233047e20a635e84b8904f0be42fd4825810608cc367805a90470c042f64821810a016a40fc44709b92066099881881e3125423e40cd819a02ea075c0f101d51e160da828b059e0a8c26f84f68e07068c15681b50f0a1c0c25684b309e2111c167834f03991f76180863b0d22068c17c8699055a0bf434f87dd05ba10141f5861b0d4e0ce42e5831d01ba1ee415d481d836e122c24e47dd8d0e021413882fd06021a7c31d87dd0d210db61b683d6800703d4001481b8882136a40cc13d0b61205e14583d4902b14ec258881090270aec1b78230902308a43c1480f84ee16720acc0f3009e0562209c49d0562104a3f2c4c10ffa1f94374480d880e0fc42fb860304de1ea2405c15b07ad0cae195850383c6140a1a0c34107ad1cc60b88730901309e418fc31f0791201e1028209053d20160cb81930461200e102820b06b9192632486250abe1ba239ec38b0e7905660ac81088fc31f4c3f0831b0981200632d81ee8fff0a141ec47fd82c6058421843b98af20edc1dc81ee8a630d942988223086109fe261827e8ff7098c15047f98016002402f47f787ce0ffc34446ef8dde18723fac1f503e608da3f9c20504120a8a0fdc1fb046d1fc610d826d053d130e11981f9046909fe20b84c704fd097612e842f0822130c268829304521c0c11981f904fd1fbe1ff83fd0d0508f611e82ce80cb019411947ed84ba0a4a3f5c197032608d2224c4490c3a0f8c30b444987ce0ff4350407d80fa01cc02d425d845609741194095889202523f4c20b04120f523f3c197033214720afc3b1051a057a298c36506be086c298415d876205743f2c33d07ad1f8e11a81ab00051f863e982c3035213023dec05305161ef23efc31b093914ce0428271043e14ca28cc51906c51f7610f86fa8fb7135c15047d986720f523ebc2a30fab0d541ed47d386220abc15e47d18456098c119415f82be0f623e7c6e106bd1f2e34087cb0ce909ae13582328f9b1844129860e8f9708a43db47c986fe0e142f347c78016002402e47c582aa055c21947c3844a103c25247c1811e020c2d047bf8d7a1eda3dec2290ec6090425b843c8f770af43dcc70d06bd14ce29983628a33137c28c47b784e208ca3dac3b10e5d1ece1d885288e6f0f54369823e8a87098c13684a28a73088410b851e8a67146426f82a48a630cdc26042f784aa0bdc1d0452986720f5a290c433091606e228fc289051a1ba228bc3f907c2187228ac31d0ec9140610d86e889fb0a140d9824889f7134414944f987f20fdc30844f5840e10e40dd44e589a613862c6812f0b2113561c083830ce9134e098813b0b61132e18e836488eb106c26a422f8512) (ReplayFast.packedGroup 6 0x219c349867f0cca0d54339486787da2184180872704ae0e143be886710e219bc33184f30cc121c6434826f04fa1682433c3ed0d36219c34083550ce921b6435886d10df185406e85c490db1b7427786c70312183430788110c2121ae30980dd0b8521a618c86dd09de13ac363853b0f39219e430866689e70ce43ea84f30a8e04540a4875290c30e14216485b90b6100c1fc869e90b7185c1fa861a907b20f430e83e90c2d212e20084050c2d20a630984030d19203634a84030c291e4e41487468ce3183c201867681f70d4407d86710236175a338c0fb10aa135630683f90cd903ee1a8830110960e841bf83810706062442d886510c2100c26a880d01f6176a26ac38306fe135433886730b7e19f433b826f0dba1e4c1d284ec81f72184114880d10761a0433f80fb0d112186308860f0ba2184c2d9886104de0c941d283c9108e14d2432c4050802183c2e8861310c2185430b822901f70e9415686dd0672139c278851d01f61f5242dc3a107061c1414b84050e29212e1a8825704aa216c382811b0f9e0fd42f2470590c6212c1fc87050c1d212e30d83ed10951c1611483f90a2e174414587050b25218e27c86868f9f046c3e748618c3a046c2f3485b90b6217e2df81410b3d216e42d885d8b8205042d0485b901a216a067c30d019e02ea42dc18910b316cc427c1410b25203611483c707da100c3c18857109e20342f048578b9a05042d64139827204dc2c648558b3a05042de47df874a0c943ef484f896214ec256826f074a211c1e480bd0b7d2136114884585162112425c6a70cf619b434385e504520a2c21a84b90d7a1edc2d54845810a111a1a8c3510b1606241f6857086a30d442bd46dd863221421a8c8450ad6212c2b6884f0b1221342b884050afe09bc1a883a506420f2429a85410db9214e3fe8431051a0f62428c2ad05be0af236ec3cd0ef60e041c185830dba03fc294484b90961624427c3f907ea15c42c2884d81ba15aa425c3850af60c041d0835184ae09542bf857d04de0d44422c8450b09211e14584b70a821d1c080872e86a30e94145835086ab0e94145826f06a3211c40b835506a2130a423c5450a961b1426f83c906b20a7a422c403031215c241ec3ed08061a8241dc61108061a0a419c3a504de1cbc2a288278d7a1e6a411c60d103f100c334481990320e82406c80d064216ba40cc25708191c161388704901b17642ed85e50bae0e94400c26f0fbf20541e444f785160ce43ea84f709e612842a3882d0481043e079815b021d1b762b8858b0afa160c2c0840508060fe42bf85850b120ce41d288170dba1f5615682df05a11f3e2d780dd0bc11ebe1c283830bb2046c2be44378a020d5421b435b87020d6a16dc38b05f606f416d43c587760f1440046038c0604e42d6479d8f020f223c2c23506de0aea3bac3710eea0e6a3bbc21f053d104e157841284cf099c144829e8eeb1adc15e4737889e10ca26ec4e50bd2137430081850e6e17fa3aac3fd0bf91cde2fc83fd05d617f226ec4dd0bfa06142ff82eb0bf1137626e81850bfe17e42d88325101a17ca396c043008a0d92376c04500820a8a364c6c90ea106162d881850c0205042c846b185be1ac217bc38105ed090e1b982428dcb0f6437682a08dc7014c0da87948d6314a419c87ce8beb0e0c3be45ed829201dc0c844bb89760a7a2f5c2bb06d20f222a6c33d066e1ba2299c21f05ce1d02271c2f905b5137640c85e889870f24372829e897712ec11f44bf85be0ce43ba447d85be1eba233c3390eed11960dc8286889b0da421cc6b907290e7e2948369059d0d261aa8501075a0f5a0c3c465069212842a38832830b0fe42f48187030a0e1423e85ce830b0fdc1fc85e907c20fd42fe8187087217ec22682dd08ce17b40c281c1073e0932233c3010899061641d818508cd11f608d856e889b10e42fd83a1089a17b41fa85fd05ce0f84301833907f217a41fb85f70b2215bc2f987df0a65119e17385f7043e180c19c85f5107606d43c2818306de1d52226c3e107f217a41fb85f704aa15bc2fa879d0be6023c1148591088f09c43db86e30541070e0e18255038110e60c383f90bd215bc08d85cf085b02b408b401f885e10b400f435b85f20e82131c21f0545061e1f0860307ea17f41fc85e907ee17dc0c3843904c6111c2268157051a020423382a306b61ac423b818c88cf135c271854109020f6c1a9818c888f10e40c383f707ea0f842fe8467088e1e72233c3f70bee0fd42fe84670fe217ca233c5f309b21af421c818707ea17f422385f50452130a131c439030e0fdc1fc85e907ea0f8423386030bfa17dc144847d04c6135c25f85f5088f095422385ec84c70a7c13185f2897f0ebc2a0872f0292054c08a85ce88fb0a2435884d70ade17cc04787fa889b10e40c383f707f217a41fa83e108ce180c2fe85f7089a17b412a856f0bea1e742f9808f08fa0ce425f83ad102e15342a584810942137c21a82a30b9e0d6c3968114897f023c2aa85eb0bde12fc21a85cf09ba0a8c26b85410ea614660a487b089bb15542f585ef0d62140423b86c088fb17b42f982550bea08a42b7808f0aaa17ac2f7847d093a122c0dc8519097f12fc25b848109ae1b0428082a288fb0eb419b88170e6e15342a581b90902137c24586c10546088c219444d88720fd42fe844785da))) (q (q (ReplayFast.packedGroup 6 0x16c1fb843f0f7e1a22223c27d104910de1bf858a87bb014c41043618eae016a1acc359086d05a6096816901750b66024804706c103b60b3811281670e3405980ed038502ce05682fb01660b621bcc28b05122072059c379015a0bec059435187460f2a17ec31d01ae0d7a12cc2ed043e0e9418c83c9098614ec29e853f051a124c24a84df06ba0a9419b833d011a210a0e1c16d0e7d062e097818482e70eec1e541238312048c42c81c2824706242d98037031602c409184f9088e0c740b983dd0ebe1c4c3b241898236163c09d85ae8247178408d86168163100c1fa8123016206220b9c58f0236164a058c0b108020bf401b82590e4d02c61c2812308020d2c058803702e619bc43988230cc60e940478117022a02b40a481c1049e0a1440786e482e70e14091840107ea100c1a580b1006e118c35383510c36023c08b8115015a05240e0824f050a16ac13886e506d605ca231c4030162118c38d861c88c714641d2838502461004201803708c618d4303826f011e045c05681c1049e0a14372446387ea1004231834b0e6620ea231c40308c6151435e826f0eba184c234c13d0b85118e1d28385006e21840e087ff049d0d3e11082a282470fd42c4840302450afe15682e303461b8c1a782be888f184c08d85dc86130e941ea40b7866a02dc18443dd8bae046c306434f894213ba058c3e107da02c42c481238e7215c2058c123069e0dfc0588116869f048c17c83eb07d20fb41f083cd069e20f408d85e0869f0d3c0e1412387da0f8401b81230313070c0c48858869f00dc0c5885902361f3c2ed85dd0bbe087c18c82ed0e121b720e1c5e50236186a0c4c11b0311062e303811b0ba5048e1bf83a107d60dfc12c87b1085a0f740e1824e8167044c059801b02d902ae0de847308c6091a02cc15506860f5a01bc5f500a215f405581c5072601642c580370b120fdc2bf828b0b0215a42bf857d0ad60c742bd822904e205cc119882b024612cc23486bf091a21440dc41738112111a01bc05100b2162c0558037060205cc2bf8257080a1c9c3bd85710ada0e040a985830b020e9418c86b082e7014402c858b0bea15f4055857b045203fc258878281ff09bc14583a50a76136c2a383c9053e0d3c40b405980a20fb42b883e10e7501460b980510a2e01641f680ff0d4d016642c886c80a30c0402c872704ae05cc05585f50316183c306861100a202142c9418b860201641c2872704ae02ac2fa842d10ce1ec442a814903161a04438867e831720cc13787730ce901660b98059031621b41f685170d4d062e02c817310b203fe1f6885680b303fc42a80ff078e0f340b980ab069617d4180818b0c1e206402c838110ca18420c5c5f5080a217442f80598516016207fc1730bea03fc3bd84d504ae1c1207fc0ab02e6062c01b854907f217d41c0860f0c2a16cc02983390e2a184c16f84f7063a03fc370835e8a930e042fa867b0c361a640298339080a218c34882df09ee03fc3a98549092a0d7c18e85ca8eff056c3da418b8ba20fe42f24173815600dc08d817303160e142eb418b8bae10b4333818b0cda0f8433785bd0672199415682df063a1eea0b9c5f502e61a0a3b9c8690ce51a0e2df813b0b3d05ce0b983e10bb2172c1f08671827616aa2ecc13f0acf04f42c6440d90a219fa0b9c11b02e610341c285db07ee16bc09e85e4881b1dec12b81ff8e4616820b9c7890156023c0b98051870a01442d184f3030710b42d24051851601420b9c28b011e046c028858e81f70eec09540ab81f602ac41e885b109620ec1458173080615c441180598452060c02c87930f0505ce05580fb109620f442d883b074a1a342e383251002208a055c0ab02e607fc1aac13d0b8d07fe055817307d21c6a055c1ff015616141fa8588815707fc180811b06aa0d4404780fb051621cc20683f5015501461388050881b023c145805104e216aa1a8c68707ea1a0a0ffc0fb06020f1c0ff835102361ccc1aac40104ae1c9c2f043518b0a10042bf41ff8516062c39c808f0305062e09e85bc831304f42d7418384de014207dc5f50afa19c40c185f50cee0fd407d867a8307046c3d7877d0bb103ee1c2877d0ce204f42df403786a203ec1c2877d06aa00dc0c48670806f0c043938257006e19fc414868d0cca060c1fa83e90d2220cc3494037806e062441e417382e60fd41f486a682e71a7c1f086a0806f0c043938257081a0a2c01b83c707ea216c439818b0157014413885a680a30a8441384d8806f0c043938257081a00dc33485c70d3e09bc3ef403786021c9c12b840d0efe0b140e180370a32203201bc28b0602034c0e2885b10e6196c2b386590b96060c0c580d501b621d405780ab006e152c25084df0e8e0a8c150805103ea1dca01bc28b0f6a0f6c0c2833303fe089c01b81730f6107fe1b381d503fe06c243ac385022d1dfe1c2877f101a21d41fa842d0d3121d6430869490e719b41fa8668901b20cc0c488228eff0e140a48183022602b4406440d831220ea1aac30101f61c9c12b83850efa0d2c430835510ce21ac437877f079a103443984f309f203742e048738c1e03742df477f8efe0374436c5170c351dfe2e583e10b9913ce3bf84f290cf0e140bd83ed07f2045c43186a70d2219ec34c80a109e50d5607d886106021c9c12b83850efa21b41f681170142) (ReplayFast.packedGroup 6 0x5e6130817282ef10141f68688816702840a48110806700cc05940e9806603a20b6c033038503ae01980ea82d300cc0b640978066025a068c03301a1043e35f82ba81df1a8c34382530cf500d615081f5054500ce0778035006613b432b403383d2196c0bb857903ca193c0f785d502d2014c197860b02f2079432781ef0baa054c107821308e602840b481870066043c2f841878516061a0f2c64101de05e4197860b02d215e40f285d5070a13cc32541e58516054c21a86d30ea50676171870d06b905de1fb864682d3083c10886430706093a01ac1e90cb605a432b81eb0be2067432781ef07f200ce0f481e506fe05e41e68035006605dc3ce419d81de05a432b8179067207a40f585f10cb614ac24a852d09be149435e85230a82187c2ac820304aa17541bd864704b2190c2fa86410c620b9c10f836307f2182c0a9838701c203641eb83db053621241b5819d046109660b4865702f203bc1bd864704aa1754291854103d2196c3a9815304b10dee0b4865703d20fdc32d425582d2195c0bc80ef03d617c4197860b070a0ce40f4865b0a56125429684df0a5e12042918541096e187c2ac857907ee191c047837b07420e1c3188255006e190c32086c10516205c3a9874705460eb41d7807109e90e1e0f481e506fe196c07782e7043e0d741c0c70705490dee047817901de187c2ac82dd0602192c318821f04c60d8c1ae80e101b20c4418d84e2865f07a41fc865a83d705a432b81e90cb607ac12cc3f90c1507ae0b4865702f20ec4291854103d2196c1078211029a14641ec824f07ee190c145864682f307a4389865a82d305a430587a703d207941bf803503d602ec096416983d2196c3d18259079a0cbc32181e9006a00cc0f581e506f605e41bf816886f7083c1088436865f03bc12c81490a46150419785d502ce17c43d983bf0c9d0cbe0f4803304b20f3401a80f702f207941bf832e84b309641bb837b0c860cbe29286bd03d2196c197871507950dee12c85250e1603bc1c5864f05ca192c3b085ba865f03bc1a581eb03ca0cba12cc25906f617c212cc2590baa148c36181e90cb6083c10880f30f5e15e408f8779049e190a1bdc1e903ca0dfc095425981de07a432d86530cbe13a432783390a4613c408980a10faa192a0f4c6410702197c38d860b070e07a41bd853b0db203bc12c86570b360f7a1c3c2590cae0e0432f80ef070e193c17283950a4a1c6c30586c506f617c40b587b48b370e0432f80ef04b2195c38d860b070e07a41bd853b0db213b63c5864a86f70eac077837b07920c6432543818c9603bc12c865705d60c641d283950a4a1b141e4864106f709f42cd42d582921c6212cc71b0c160b5412c84050c8d0b5638d860b07da197a12cc641074a03bc12c833905aa190c40b85450d7a204216ac3a504b203bc320864b05aa17d431842d5863213b212cc71b0c1603bc30f85590406193c1c082f90c960fb41d0865f080a191c16a864304aa19042bc863104de096216ac71b0c16101432383ed0cbe0e9432580ef06320b541e4826f0c810b5638d860b05f2084c1c0820f05aa0fb432f84050c8e0a2c0f785d506f611cc29a85410f1a05240ad85f103d60334094451981de0e0402885290c9d0f7e3cc864e877b01040e941ef815a0be428c41e983d607a40f281ef0422084c1de816b07bd1ed61bb879c8f6305a409547af82b61e8e1f3865e8e870c3c05f471584c21e6c32046538422084c1da838907bd0d9e1b587d88663068c18c8231041b1d0c1e440ef8ca603bc10684030c150836077865307ea1c6c32d40ef8f46196c109820d0662194c38a83670e3603bc30547a38ca6195c1fe860b0f4604842bc47a38ca60ff430587a30f4f17c409785ba8f47195c38a83310ca60834109836707fa0fec323860b01a60eec2bc808f073214bc240818d02921e7601a81eb017604a23c9c09108351c5632b865305ea0bfc325864f0c621c54292870b0c82068c25a45ff81e617fa3b9c23b05a51d9e145872f0bda0a823abc1a30f560e6a399c70b05c513b613784ed05c51c6e09e85ba8d930b8436443318b7607ac0f283310ca61c6c39985f107fa04bc30547118e220af2399c3bb02591c6e01a81eb01751c563d386308e130bb410f87088e270f8432f41bf84ae094c0df470580e2016a2a4c54910a11c0e2a283d68d5f08a4357437186e2041a377c4f10a8212fc3ec81b30f451b8635b87508d9f0e9439746b186320b0a31ac61d07d618422ffc15b020d153623085248a930ce43dc453d86f20b3a21cc26f087114e613782368a3f03bc0c844618d7a1b143ce442d80be1184086422f8fce08ba1a4c20506910de60ca8378877f0e3421643bd87820ef41df81ee8a33083c10982d6845f082411745018fd21f921acc20506b10976104825c81570e2c05544f9841214e227bc20b0a9913d6102850089c7082428f437984120de2261c13d109d124e1738702891b046c3de446785be119a171c2e30ecd11ce1c084e288c7003c27a4447871e045a21bc38f049d0f163fb86ee83df17c40f7437f87860f1215fc1850bfd01461bf866f070619f421b83810d361f2422380510c7a0afc349444786fe111c30e866f070619f421b87c9045216b4202868907ba1b3c3db44478f9210dc08d837f0cde0e0c33e8053045216b422380830d4e)) (q (ReplayFast.packedGroup 6 0x19ec34c84930d21033600280cf0ada0474066858681e303c418e87330a2103c606e882e81cb14a43d2879881ab0f2c1878750819f033c1df858281a30e54292870b0a29033e39c8589019e001406883fb0b0903462c3856b05ca160406e831d0a91033e00280cd8e720fdc2c4408f85f20d6c0df80d080b30e3427440578b120484351400582f6001401dc5d90ce2172a00fc6d30e8900160028723003d0036029800c803f00142d0400d86c20632005c27f0f01001639280050016048c006801f09d900362c680cd006e168c2648596801700143928057001605240a680fb0309002e09d818b019a01641dd808f01ba063423c847b08aa1104030803b011e11ec220805b009e11fc26f8567053611dc2a084f300160eec006826107960c3c2ca80f080b30164066c3f50b4d01661dd808f01ba063423c847b08aa110403080590077020401d826107960c3c05f80b502590166047847b088211fc26f85670ff211dc2a084f30776003413083cb061e16542c78299070a060a006c47f09be023c02c800c80af1c9402b80048103038411186e70319015e02b81850262163202cc28d03d61b9426c86bd0f01015e1dd801f0b5e12342df838301f604b406786da803f0eec1c28117025a1b6c18680cc801b0a9414d847708f211ec2a086bd0882007a005c00b00120034216401f8ff213cc03082370f021fd40c980d4800b1c9402c8149029a001409080da800b0164392808f0886020402b82710b5205fc1cc852f08ae108c1308149011e0014030803b003d001604783990a5a137c3f9852f08ae108c136827104c205540ab814900c2001400fc0e509c90016002801e81cb0eec09483cb016a1d0a02bc72500b205340a4805701b703ec15f4057811e110c1cc852f0a5a108c26f82a500ae01140304057811e0e6429684df05420a2c3f9852f0846055c0a987c50876015c3b140818b920f1c392808f00b205340ab81550886020413883990a5a137c3f9883f0a5e108c0a9814708da10ec02d80610dda0a2c02b40818e4a023c22180590b92055c0a9808f073214bc296842309be1fcc15082a50516016c0308057008a084202cc0590b5204ec04040d58396150c25340bd88461af426f806105a208da040c5c900b31c9404783c702420e6422185230a5e14b42a0848109be063402c80bd010204ec06e85a6817b0a6c279827104da16541a885a68103023c09083990a5a137c14d85230a8213cc29286bd0a5e120440282a501ca086c1a840598e4a023c09083990a5a137c14d852f09020634291854109e6149438584230886127c09d80bd01aa036c2ca84a904c2168c02c8081075a0abc1ec82bd051a0bbc2dd408184da138c04044a9869604841cc85230a8214b426f852f090214942ac81ef0b45127e1a58725011e04841cc852f0902148c2a0842308860f1c07282710b3503960478121073214b426f829b0a46150427985250d7a14bc2118481100a03940f582a50a321bd43fa80610396129a072c121073214b426f808f054a07ac29286bd100a14bc240829b0a46150427980e5100a0dac24f84a88b770b040d586cb00c1166e047818d09e609b4221834b0b360f641eb828d01861ad43a580608b370f1c2da84a88ab3146404782a503d60a6c27983990a4a1af440287f5094d12a61d883ad075e051c23884a2894f089425384a5098210bc1d683408887159422187f886a30634070855885a3001c21540598732149438585230a820f1c3a88059061e0d441ec40c5818a0b42215c237054a018402287f50396089400c842b0951150e1eb854307b1017e376805e8af306a411b456784da086c15240f189ee1174078834885330ce442483db01e3036414c80f08ab31b040c6845d051a1f5a2a1c28d09ed039607283d68a7b0ebc14483d8873f0ce42788541073d0ef61de82a28a770bbc3a4442185de10843af4521827e04ec2e5449b8ace16aa196c5970bea167a0f5c28d03d503960c682a501860392040c26d07b613cc2a1849b01020cb228cc091031a012c152450385de0e52279c20b04120f6a276c1310309132618e80dd0e12145225ac28b0eed097e116825e843b13d41a2849b0a1a087420d41338b9604cc2d8438786720e1a22ec4f70a360f5a1a4c3db07b20ebc27b432d8fae0632072c04b00560d2422e80e480b30ab4170828907321494385852f0902148c2a084f1096a068c0d484c907ae14a402c833f065a024406d818c89930eb41e7853c865b1b2425a81a90a060cb2040c0810f2512ce005800d0219127e0f98230821f12cc1b4810e865f011c19744738666028416b443788c621021efc5c3034616da1dbc37507a20b421d0c49f03461c7a1c3c4f10a820b441b487d886cf0d9c120437f872a1e943ec437b84b20e52059c2e9016506d636b82d2816706d414583950166148a1a7c61309e6183a197c04b05450a6e14487fa81671504059425989be14b2059c4b709e208fc1b5836f07b202cc16942558e8e093e3cb839880b30f5c02c833f09c5019603282a0832f0acc19f83750e0506560ca81970c420a2c11f42138016003c122421188761f12107c087069d081e264850d050207841a242038516143a0fac2070a4107be35e875c83d7020415041e9876e20e20f2c1e50d1a0bbc31c41e585e20bac31b41c389be0a7a0bbc1770c69) (ReplayFast.packedGroup 6 0x1692017c5c50196160c04b8699037e177c08f802f02921934313856107fa0f9c1cc86950d521a6c29185250a560c743ba86c30a821c2c24a82bd0212041c11983690562013c1ec82890a62037c06e409781961a641ff8680805f00bc345403184e2047c1cc85230a5e1494296854108461af426f806100b61bd43e88781054208440e58045009e001c0f981af090a120c217840f052a05841a0402f8b06199c0fa8077037e177c326802f012e169434082710b8a00c434b811f073214bc292852d08461af426f806100b61d7c11b82a5008a013c0d586cb0856035c0a0821d0d3100c61fc8242805f07d42e28031005e169404d83ff0487050434c41f58cce064406981f5043b0fe41f383ff07fa1a5c34d8681043a160a119c33d05fa1712115c07b0541087634a81bf0bbe047c1cc85230a4a14ac2a086bd0e16125410e82230d2a06fc2ef864d0c4e158434586ab0b8a0c7415e835f06d20dbc158833d0fc6214a10ec6950d161aac26585c4842309c438b4201823e0e620fac699019716940a085c48177032c05d41bf83d606fc2fd816703ea0ddc08a41f583d606fc24c85fa837f160c0f581bf0d320f9c34d81f50cce16941ff86750d021f2c0428271030312c40c041f5871e07ac0fa87290bf507d62d281350b8907ae33386150032160a0dfc1370b89068622682bc833b05f430c4197840206c20c9c4b70a820d9a0c6c3b11015060626d86d4829f053c1ee417d90b2216a0a8c28b045210d425c814d8d7a1e0a098c445079104be1d38315079104961e1837c81df0a2c12240e1825e15ba041c3350105037639b80a881b7090411f805501e10366278854108fa14a40508149022503061ea83db0182146a066c00d0b920fe42d9403b81de186c2d981370bd1004e00981a103a5006600c80050f11006600280190242062401d8131019a0afa01dc03b057e04bc2c6403b82ea053200cc4e5000a00ec2578019010305d40954019807600641f287c080330494067817d0302036c06e80050aa617042c685b90b5e09c4380839901020634291852f0a4a14b406c84230d7a137c07083dd009e006206ec0dd02a106060be803b019e06042e0858d017b09c41cc852f0a4a02f4296418182760f8c2d3417d87ca00ea0a8c7010319033e067803a829f10fc35e86cc829709b42bc40db800a036c3c380db000a16b206dc17d01b503ae138876c81b700ec07583e101b6049427240db8292052c11480db0732149435e87b701f6164206dc5a90262036a0a5c3e503fd03ae34181490e7e03ac098814b0b1d03ae00285d900760f942578181019e064c2fb85910bde15542e784dd029e05441ce80eb0a4a14b429585fd0d7a137c24a87d10dbe06740cb4193832600ea067c3e1019d067611183810e9d065e23a8294830f014c12a40b9845608ca00cc02b08a610442688433085201843e88187052a02e413180010031061e20884d10fa201843f582950546098c3658007046a0dac1b7835881d70f8c300406980d21c12026c0eb00990616127850e829b04ac1e085ac826701443bd400b8fd20e9432c4005800a002c099813b029a0fec2e3414d8a4204ce002800b09360fec2d340ef826604f439a40a7814e15ea06ac6ff0a8d029e00580a70b0a0fec39d40a7800a15ea052c1070212029c0528414819f1c742d4401f80a60a2c0c38779003e20d2006c00d030a19aa006c00d0b7a04ec2ce408385660b3a007c0530d8612dc0414009801e00240e8408384861de203ec0530d86062c239810c80170614005808300fa05342c8408389a6002e0c2800b032e01f639281210732149435e852f08461f1c3f5872502420e6429784810116148c2a084f30a4a1af42118005052e033c1e3807c8017002c0c2872502420e6429286bd0a5e108c24085230a82020c3fc87eb032e13cc0c680ef01ba0efc2d7400b819e061439281210732149435e85230a82001414b80d5032613cc2d28595001603920ccc30d057103560c2872502420e6429286bd0a5e020c240870b019e05ec0cb818d01ba035443782610f0203920cbc0cf0327052407d40d58776171406a886a83171b0c2a0836d0ef1061600685a9001a1c72067c34b019d01be175858080db1504361806f00da1d140844081812202020c1c3ad032d05fe1778756816f0c4c05b415789e61172005c3a50015051e105821c827f0b9c0ce411b8332104a05bc3b3016d03c600781f4819b0e24395407d80160f6403e80cc8007000c08440ef80ae022c0028297010603843608053009e104426887ed07b20d2413d878081c3020c02d40cf801a0f340bd840a8117022c070818c80170eb41d7800a819b0f5c1ec833d04b9002e1b5800a801b00141fb800c811f0c2c15c400d801a1004002400d828e1cec02b8005019a0e4c14b83cd0bb2172c34c85ab01ba023c1ad80830bca003407740cd819a0c0412b85f50e4e17642e5867b0b56179406e8083001b054c00640cd819e126c06684690d21033619c80cd027e172a066c2e701e102c60c981990575015e002805707f602c406681210236178c34e8157077e1a5a0abc1210b920374347831d02ab0b7c2a440578162176402b40b1800a0fdc01b80b1019f176431d40b18162033c0a3c3550d3d033e06683cd000a05ec09180b1011e033c12987270bb21f742d540cf8bb2)))) (q (q (ReplayFast.packedGroup 6 0x14b426f83af0d8612cc11c84b7032a0f6c1d686ad00aa1d1408380c706d608fc1668147053e0a8c0508333036607d416e84970d9e1dfc01086ed010e02440e981f9041211c40a2403d807a00fc151408f80920a7a010c021051608e41ce85230a5a14ac25b854109be12540ca872f07b601ec1b583af075a08fc0a381b9053e1224245820b0a0e07f41b2834480f70a2c197407987620e5429185410e5e167c1ec828907ae0ccc0af852d092e15442ca80e5015a057419b815708c6051c13d88410b2d01ce1f385ad072a148c27883fd0b4e01cc10e847d01420442039c069023211f2034c0ad0225016e1ca852d09be148c2a086d9074a05ec21c826f01fe0c9437b87668083047c1cc85250d7a02e436285230a821b0c00c85930b2a0b4417385ad0b4e0e9440480790b22010402d807305aa023a02dc019023e0e6429286bd0172164c16885ad05ce169c1d286c5101201042cf852f084615441b980f5046a01a40b181610206016c03d805c80d30e6429286c5074a202429185410aa216541a8878d07ae0a1419b827f065606942cb40418a5e108c29185410aa21654029806900b60174020809509ee05841eb408f85ce169c16885ad0b2a167c03981490256049c1e180bb03220a9c0cc824a80e70e943c683d702120cdc039826b09f501e6079815902b601ac0c6877905260cdc13584d0806f02b407640118b16004400c866e8023187400880370d4e180c03c83770e5101e624c8010806f16b4008866f095e09741e280370cfa0e3c1be808f03820f2c0f381ec806f08a43db86bd0a4a145c22487990d49004633780110d25009e2928200802308dc0d1863d0352066c2c580190c3a179c31780370d4a047c10085230a5e149429684f108461af426f814f0d4e0ae422482eb0b5a0f741388085042201e43e8867d00c20a8410a8027037a004411581d4829f162c2f38237034618f401b86a5040214942d6827d08c20c942e640378b16006430e83f902ee00dc2fa86a70b5a053c33e42378b1600642f382370a4a215c353851704021a9211bc58b00321af42d6823704fa09c41e286a686b31af43858812850707cc19841ed83da0a0a06cc38f01b1008e011839c86ab136c14f4351874a04c609885288683123c2854335890e048203dc0410129002e005807a8063002c018424980160922198c00b0f850cae00586ba814b002c052430d8016146a08dc00b0235059600581648617002c284430180161aca17dc00b10a50be6005884885ef002c29840958016025217ac00b0ff90ade00586e88553002c195429b80161f820f1c00b03c50a56005840e84d7002c20b420b80161302104c00b09450816005841a83bf002c20841dd801610c2015c00b0055075e005842e8243002c24e40d5801610ca044c00b0829020e00586ca80af03942e3404d82920392014c56b003216ca013c2950016133c266848b098206dc041402384b20a82005c2050caa077c0ee81d70052009c011800b00ae0352005c2050caa002c04486088017013410286550c7e196415b84d70a82002c32e81df03ba075c014802700460fc406ac6510242192202bc2050caa013431f82ed05ce1974304805701a9081631f804d0cb209ac2bb412185d6107c02686590416081418c82eb06b9035606a800a811304841cc852d09be1fcc0448598824304842bb404d809a182431f80190aed013602683f90ca901361fe8651009a0ae41ca852d0412137c14d404d83be07740eb8029004e008c026420987fa194429182a90a820c3c10483ca8553077c0ee81d70052009c011852b092a200c026c2eb0c9100c60428030805b00b40264297852e102212dc29704b50a0e14b828283330aa40cc425184a20662153c2a703310bb61f7819885cf101c0cc42df87f6066216dc3e503310b5e202819885a30fcc0cc425384a60662167c3f703310b161f5819885730ffc0cc42098412082c1d183b507aa197215bc26f100d0a6e130880684af095c0cc426b872609ac0cc83c7003209bc304880707da135c32e8541001509ae32a83eb080a1974006860881db0874076419990ba066210cc3690e2102ae11580aa841b02b43c8816900b107fe13e820d0d9906660cc81ff0c220034067868883ff066434283f90d0d06660cc81ff0c21066634387ef0cfe066418e85c0833306642ed857f023e0bac1cd85250e161af433185a10f0a06ac0d4855d0c4619143e982bd06de0ac413586ba8333170433f831d04ba1e2c35b840c82631e9437840138432004a06ec26f05da068c18c80dd06d60dbc098407d858a0662017c07d005d023e162808e80b30164017429986b600ba0f4c1e9005d00ce019802e84ff1cf401740ab815600ba13dc2db005d09761df802e84ab0bdc017424f8e4200ba0dec1bd005d02b6056802e84870e2c017423385ea00ba115c2fb005d08761c6802e83eb0b5c01741eb858a1aa20e5c2c50d55070616282b8837f0adc01741af858a0702087c2c5072103760d1826f0662043c11840b984d202e2065c2eb06c5017e046805e8183047c027807f0eb101ee10f8267096a0a2c13a82a3041e01ec27b80c106c5026e138822a805f00bc0f54097875209941e4406b87621baa034c04f0a5e108c29184b70d86016c034806b0d5901e6027807900b500be34585c5005e1a5c1fc86990282) (q (ReplayFast.packedGroup 6 0x15413b866c80ab00ac1cc852d09be148c2a0800b05160a8404280550612162202ac00102c60a2c01583990a4612dc10981610a5a137c02481d7094a0a84042829f0472065427885250042054c01f80ef047e0a1c082836f01ea08940ed81f7028e1ea402a82d2807f0a2c25b80bb09e21b0c0b0816301e202bc16482cd013500d614580010732148c25b80bb042608e40ca852d09be149435e854102c2058c1148271030a00d41188049053e02540f9830d06e900ae005800102a6052414583cd0726040401582710e8e018c25b861b09ae0a8414b80770a3d00ae08f8001020203e4010800b02c2058c0a9866d05160e9413b802b09ae136426d84b70a821b1436c824506120f241ca8303069a0b240dc8341068900ae13b83a50516012414f802b096e15043f382130482091418481d7045a03c425280f5059208941ca81f70d7100ae1d285230a6a0e541e48357028207dc11284a50aa6075a010c00102c2058c015803f0042016c031c277074a0a2c1148847095a135c032403f8056002c000815302920a2c30d805b04e200fc34f806302021d1c28f84b700ee1f6a031c399030a1bcc29681c70385008614583990a4612dc1098239032a008202dc02b001600040a9814905160f341c9860d0cda0a5c28f80770cca026412c850280431494296854109be0084184402b801600ac2d585a305de016c2ce402b8002054c2c94021874a0a2c13b8099041e1ea414f80630606085c12f82b6801700040a9802b0016008201ac049045208c43cf80da804315c400ec3fd0b09002e00e83950a56125429684df00560084000816102c6056c0a9828b001601ec024822304c20d9418781730b620c742fc401d805600040ad8149051600740808067095a135c01a82290ad209c40324067851612dc3a3803581f617ca00ec02b004200040b0816302b6054c0a4828b04720e64291852f0a4a14b429584b70a82115c38584df092a0654109801d102e0da41b583af075a08fc033807b007a012404781b90912082c01a81f903fa0b64160809d0121023e024803d078e0bbc1788091013a0a5427f8329011d02760fe808f8b8602fc05a812680cf03c418681c901d9007614580010732148c25b80bb042608e40ca852d09be1b0c16e802b004205840b1815306660f4407e810b003a019c178808f01e20a1c07a408f8002056c26e83990a5a137c145800102a6058c0b080210a4612dc05d83d10d860b7419980fd02160074033803d069a0d4c17581490776023c05a8128811f14bc22b80bf0b85019e1458523096e084c11c81950a5a137c2978457078e039c1a285070a0a143424584c5097a12ac102803d0092019c04782ef013e08ec28e82b5013a170c05f81fd0651027e29684df00921bb424b8523096e143c14381cf03f2021a047c52d09be0124292870b0a4612dc17981b90a1e08fc143808706de07f40fc82c080cf143410285070916051c11084648093023c150401d80020a2c1cc8523096e084c29684df005605840b181db066e0074150829f0092075c252822505de160200ec00102a6058c0b083990a5a137c1458523096e084c19b80e707a202ec292830506ea08a4183802105ba0ccc07e852f013e0c0c0ed8239032a115c1e380ff017e019c1038205003a1062073c07b03ae1164073410385de170a07fc5c707fa16ca07ec0a1020a20c40fa400b8516148c25b82130472065429684df0a82002c07880db050e20b407ac33709ee13d4076c035053e09d4185400b8516148c25b82130472065429584950a5a137c2a0800b0616098a043c29f0546021c140402b8516014c1008523096e09140d986c3023e000405d810b014200842a0824106d6205c19981f505ba05840b182130a5a137c297842300be00ac28582f508d603c41b78239032a14ac24a85250e160f1c0ad815301da002c0a240ed85ba0d1418182bd04661a3205dc3730206090204dc09b021502be2a084b705160dbc04a823e81371dcc1db4021804200040ad8153029203ec048409586d20b2c40b40918eaa17a2010c00105161e641728523032604141c340018002008202ac2e10396184c1fe86908003000408f822901220a2c11c8055095a135c29183950f320ba417080950a8a152c25081950e8e080c07e82c703060dd41d7856904e208c414f82a100920a0a04ac22905161cbc1ed8569075e0eb41a182c904e2026c25d8231054201240f9864880ab000408f822901220a2c11c84b70a82211c0ca82130e8e080c1ed80550ad20d0c1648271072a149429686bd09be08c414f82a1009207cc18640918002047c0578095012200841148001023a047c2b8856904e20ff40f2876b072902be04880210002047408f8847095a148c1ca879b017602bc2b840bb84de18ec2818690815f0ff40f240918002047c01081c5051608e41158091096e1504423819504060f6c1d783ad036606e4199848903ea15a4105827103e202bc3cd81b103aa12c410a8354812b0e942c44091895a000408f802104521edc2b4403f85e20dec25a40218002047c2bd40018ede007c14582390d8612dc2a084b3032a1ab439783db0e8a01541b583af075a0ccc0838399047e0284063852d03660b3424b84df03ea051c16e829f0042075c01580db061a109422881f903a6005c00080a880430a2c2a0872f0732) (ReplayFast.packedGroup 6 0x15b41dd856f076a162c0ad83b903e202442a7857300f201d42c34079863a0bac1ca85230a56150424a815d02be14f40ab80df05ed01d61f083f9011d01be037858b00d20f842c3406f80d2161c05383f90ae101a6048854f0ae602042b8857b01321614022856f00ea01bc1ca85230a4a150438580790b1605740af858100d205240b4853d00720a6c0ee407981020f9c2b84075810215c402580990b0a02443cc852b092a148c2a086d905ca02042b880450ade153c2b983b102ba057c19c87d9008215ac03a84f500f20d8c19180df09c5026604083fd0ae10256172828b07620dfa049c21f03be138c15b844b04c6099c0494081814e162c00280e1076a0202048c2db0572023e2c5808b814e15c203dc36501860d7202fc6a1001a05f2028c0190b0100861c9838300a20034307401f803e05840b1805305160ce421a81930da210f426b85470fe2017c010407989ea0d7203ac2b3016d01ce111832f019501b6139831e80d70e3c1234015802a16a416b801500d616ac1d585a90b460c642ce826f01ba0f2440a832c80d70fe42d44015802a019609c85aa802b168c00a83e70b59018608f8568802b0ae4030858f0ad2000c2cf815b076203cc2ca8551023e080409885230a5e149429686c30a82013c3858497020e01ac0c680a106660cdc13d8597002a068c0d3819f045d018617583e7057216b403982eb029205a401c807880ab122c124404b87ce0042022c16701f501061448836805b0324062402981be1d3200dc58b000215f2003c339036e124424580070e820d7c025821b040a058c17c400786260c8c1bc883702410016048858d000e006c2d780410b6a154c2de80050b9615ac014806d00ea00c2003c5bd00f6001c2df8029805216cc00d85af008201b400083e70b99001e00d85af008200b42b5811f0b7a09440e285b50b1a09c404280550b9a0804291852f0a4a14b4361804f08461af426f80610f6e1bd415082a5000e0dcc142804504fe020c0b080a480ab16f400285cb00520152016c0290b6600b42e683e700c900b601485b3005a171c1fe8064805b010400d85af011e093c020802d0116148c04c408b85ca0252016c041011608e40e28029003616bc2da855302c6058401685c281331bc4020402d85ca0ce41cb85230a5613c42a08495097e06dc016848b06220c6c1248379075e1f6204ac54106720e7c27e83da8123006c2d78041011f047c2b5408b805216cc15c806580ca172a03dc0050b95013e03f8163009d01d602085b707be0bbc37c406d80520ae42d940298b7a05ec014404f809e01b4146807480ef06b4003806080cb00142de4057889e035200ac0c705de14ec27c81d3039a0054166846280ab0f9c2d94035868e078c285402785de0e540f78524800b010400d85af004e001413784610a4a08042b54005804e010400285c70b1a09f42308525011d00b61af807706b9001617685cd05ce00142d940278ad6010400d85af006a00b401380b8805b00a403285c705ce00b42da80650552010400d85af023e01541cc852d09be149435e852f0846148c2a086c3074a078c237820b0032154c29c826f035610ac1958085011a050c17d80a30bfd01562e6805500ca171a02ac3f1005100b600d85af008200b4013c6bd004d00d618a85c2805b09e40fd401b803616dc0208103008200b400d85b70b7a01541ca85250e160b9c15c85c30b8e172c0d186b0805b015401687310b9900b6016801b00820e4c08b80350b7e02b412d81af049900d6020801b0b6e02cc056402d803616dc020821d071e02cc2df401b8ad616f400d85bf0452015c02a87310b9a21142c6401b8e7e01540b885cd02ce16c41d8804102d2052404880e50b8e089c2e1807b005a006c17f8791055a0e540cb81d5014200d202bc0570115024601f805481171cfc045852500aa0b9c2e38041011f1e2c2e1408b8b7e16f402a86bd0572172c366858c80af010402a814902e2059c2e685b1076200fc173805680f700fc17085c2807f02b4115803e80ef012c180406781421eb40564063855a0ce425f82bb038e0d7202dc3d707b60da411e4055805216f2024c1bf024901062e4804107da0152020c58d00ce15ac020808500b6172c13b85c9009217342e3853f09be1da436a80630b6d019e020805b0b9609dc02485cd074a171c1e480658632170a031c5f50b7d015602a85b2809301242e440418b920b1416b804080b717241f080cd0b99015600680cf0b9901261f484030083173400685b2805b05a40c78227005900fe0b7816901d21e3a01ac1b3036900ae3cc831d0dc1004e09a82be8007000c2d580010ad201042ce40038002000c15c8592800715a4029811f0732148c361852d092e14bc24084b70aa216540008153001e062c08686ad03660b340638291051e00bc16f82dd0b4e022c0ee84f701e2004c0014021861a205a000c00b00020a2c01a8229007a00840808747097205342c44021851600d4015800b030a00842d5403d823e061a01ac02b001616ac2bd811f00a608040108523096e03ba010c28b0732148c2a08309000212dc05d8239032a14b426f85250a5e115c36183a5005600840ad8153007e012401e807b04e6099401a823b06ea025418281b90916048201ac10b059a06e4244846b04160c1c18180bf028500ae005802b006a))) (q (q (ReplayFast.packedGroup 6 0x26c348804307fa184a018c665006201e4347868d0f3209c4021861301361a443cd8673048601441cc403180f21a3c34680430c26026c34886250abe14b426f80590cca160404287690f361e0431b867300621774019873f009a012a02cc2710cc900fe01f8058813700140a085a280fb01f402c4079800a01e434880998282000a03cc04307f2184a037c06f00f20452021c17b0085008e0428022812b15341cc405780ae15c42b6811d0b0d024e0a0861a811f0b843b8402d805a1c3a02ac5270731014600b811f04ba1772010c19f056d007e306801f04ba184c2b880570ba2007c14c80030042095c12982cf00a1008600f8571000a05f437d814104e2181c30d82550a2e0154307401f800a007c28b84c30c35007e00f83850126023c0be85f5069d007e049817d0ae2023c30285570ba2015c00f860f00421df2049c08f000a05f412b80930ef60084167861b06420e940ff80028127023c12b8132811f023c303817d0c2605dc06e886c811f181c2b8800502fa023c2e88613063a0b8c04984e709d612dc28986e30a66183c01082cf0c360e94377408f811e181a049c17d063a0b8c27384eb09e2144c23385330f99023e0be8339000a184c18e82e3027e139c10f84f1059e119c30d860f074a0362043c1b3037a1abc3074083879a0a5a008c2d1002102060b5801080fb05c4008407982ea004203ac3f1002101ce1f1801080e30fb4008406f87120042032c3c10021018601384d480af062402b405d804e1832024c0490c35015e2e88123023e1862024c2df0039011602b80a8805f0b6c0084027800604ec0024015823e0804017852280170abc18b82bc800f020c02e40038b3a15a400a85910006001c03785a90032047c01385928007001403785a90732149400185ab008a16b409e8593000616ac03785a900160c842d182d105d609bc0164045800616ac03785a900160e6429286c506421c2c2a883a510120f2413485a305d60b0c15e81ab023500de3858764804f00dc2c7400b80e6169c00583f10b59002e0058568802b000c032400b8016163c03785a9000616ac1d2811f008a14dc00185ab00c2168a005c5a7000e08342cb82e700de16a400185ab04de009c2d14003800e000c2c7800b00e200dc2c9400380e2002c0038593077601bc2d4812b02d61ec42d680490006090c2cf400b89c2164c005859109c200542c94007800e01ce2c98071803215a2022c2e70b4d001e2d18071000e16ac02283a500de16a41708439072a0b9c29285a70e161b72038c5a3000e16ac030c3250009011603785a90b5a0b4400385ab04de0fc400e82e50f321494022802d0b45011618c85a2800f001c005c3fd0b4d001e00380150b21001e2d183e70b5a01bc2d482e105720e540bd85950aa201142c7806100160e84003406f80de164c1c9800d019e16b2037c2d700e201042d3806f0b2e168c06e859c80df01c4039825d0b1e16742fa83ed0b5a01bc2b440738082169c2d180710632071419683ed0b5a0e9419c88170a8a1c2c428407187f216aa037c1510b3d01061f483930696100c020817c80d306043cd405f8c0e0fe431d40438086199202dc1ab0df9015604286d510360f72028c01902fa183c303861b06321d9427785930d8e1b32021c0510c2501060068010805b1c2c0d0401d8b4e00b400e869e805b016c021802d00aa185c01b85e10776010434e8449000219dc3d8824303d1016e02a82b90c2d015602d8584805b1614016869f003a169a016c0430776010402d8617008a1784334805f005a043c11c80550571017e1f3861680b700643344043808617f202ac0410d3a169c13886290ac6047c0428201006214bc292852d03d6108c35e84df0df206ac21540438b4e04d400240418082185c1c980cf00bd010640f83930b4e1a742c2801910b600760a0800480370e5429286bd0fa1005e2c0806f003a0ff41f383f90b0a162c2c3801b002d00762c0856f07ce0fe42c5801d0b0d00b636d807d0259006e0e282eb0122153c053857100360ce4156804101ee01a41c7857d0f160a2c04a85230a5a14ac27885410326137c24a805b00e201cc01681648037029c2b883cd0122010c2b6801b048601d400e856f008f1b6c0df87b080870874034404185d602442b6800b02f6153c2b98799000f0ab419c85230a5613c42a08495097e0cec02081b7000e1244245845f04920d741af822301c5005e17580910ada05ec2b98575043e1e84291852d0a5613c42a084df092a005c19c82ad0a6601041b1833b061e0c4418e831b0416116c071804702f20a9200bc575012215b43d0852b092a14b426f8497043e0bac005817b078e153c2b9805502c6058400b81d903c20a24049829f065e09841b2830f02e5005e10f8043066e0f4c00b83bd01e90156048856d0f4214ac24a852d09be125c292870b0a46150410f82eb00160f1c2b9853d00f20da41d68043079e005c0e682bb00aa06ea00bc19f0346069c105826b0912109c26381bb010e005c0e8404386ba0d8c124848b085206ec0e681d1034e010c00b40798ada02443d085230a8214f429584950a5a125c10f82eb001615cc1ec83d7051a0cf403c81cd03a606ec23180550e5901e60d1857a803b0014037856d0122153c2b9857b003a056c18e82eb00f20e540d487aa80eb00742c0800500de) (ReplayFast.packedGroup 5 0xcc16b80070022000c00680330bea0fe43368589109a19ea008c0030282001c3518003001a00cc33585870572001c006803304e2021403486790022090c00983bb008d0046003800b0aca18ac018831d026a0afc1dd815510a204ac06b80df09ce13bc0a485410d8e052c17c400b803a002c17384c3003a002c01382e70091002e00e80030282002c017805d0017000c0a080310022000c01184210016008408f802d07fa18ec10685e4805b004401180070062000c010811f010a09c4034842100160e4c17083950a46149429684f10d7a007c26f88050fa208441508285005a174c12d81af00d618ca016c3fd0bca00b40b6867a805b001c01880390f220cc419f80668047000c0a0802d0017000c01180110726002c02c8021810a02f2005c007004e02140088271006201a4307842107260ab417083950a4614bc292852d09e2108c35e870b003e137c37a82a10356008402b800b06f21d6c223402f87fa19b2016c3fd0b11008e0458006802300740088141008216a2008c007002200341fe819c80430214138842a803f09b4193803a800f001c00240118d46010434f40078062012c011801d00aa0064010801f009a00440a0807d0b12001c2f24021803e013403e803100aa012c0088075003a006418e858f00a200b4032811f04021494295870b0d8a125405880970ab600bc10f807b06ba0084139800b006901462c480078cda18b408f82010a4614bc292852b0d86108c35e870b092a001a017c39d0a4a0144192852b092a00a436280970e160864005802f00b601b4105807f00f6077202dc39d0a4a1c2c0d0829d005d001e18e802902fe0af402d82b1000e0bf406380c906e1001e0448006809b013402a4065805a15ea028c26f00a10156025801f00e21a8c09b82bf00ca0204095404d80460074015c02b0061012e025801e804701d400fc0110062000c013801f0c0e01342b886fb00b9007e0138003000a0044018804d00ba00cc2b8805505d6007c011805984ba015a011c271006603ac011860f050a09fa02ac02b006501360138003000a013404940078182001a026c073003900ee0d48358805b09bc0164021843e0c6404b82eb00aa17ac097808d00fe0082017c39d0a4a1b1404b870b0a5e108c0d082c3057a09cc157833500ed0066026803080230044017805d000a006409e8042805f00bc02c806f007501660178031000a007c02b803300ba186c192800304fa0252028c70b064a0682026c2eb0039010e04885888067007c30c403181361a4402186130572168c03c868f00621af429280330d1a160402682010bb9013603c868f0f320972018c0310067)) (q (ReplayFast.packedGroup 4 0x14ac11584b7092a004433d8053007a006c0074015802e000c15c400f823e003c0d98014802f009c00b85d1001a002c018878b0a4a1c2c12e800b00620c74428401780ba00c4006800b000e0d2c00c839301ee015c1cb852b092a148c25b80030086009c303831d002608ac04380170c1e00f4029801500370a441e9879502c20d7c06f80f0802f0034005834b00320e5c008c5250e16148c2a0800b000e00341a5801900620c7415e82190556006a001c01100160034018831d0006175c047825c8007000c006800b06960064018831d072a10742924011800e002c006834b0726020c0108007001a000400886610ab6005a011c33d05f9005e005800d00620c74047800b000e00341a5801900620c7412180170402047c291852f0a4a14ac3618541009e1c2c24a82bd00520aac15886db0be617fc0ae804480230034005834b00320e5429784230022153c08f87c68043009c2ab801100b9007e27183490bda0a8a00ec00b0696003400c80d10061006e12880aa80270034015800a80230034018800b063a0d2c00c8007072a149438580b1003614ac24a8029003e148c2a082190fa60a6c280802505f5003604c8007001a00cc00882d7000e0044006801300c2017c003800b00220034019803107f2162437d85aa802702640088007001a) (ReplayFast.packedGroup 3 0x50132000c000801d0cd9000600782b9001e000c005800d069600640188503043e14b424b8009001a00c4005831d0006140c2928037002215ec000825d0bad0006018800b063a087c1a5800d0032001c281852b092a0d94069835d066e004c01485250e1602c429684df092e148c2a080110a5e000408f804f086e007a007c027001e1832009c00b000e00341a58019004600c2008c52b092a1494385852309e2002c003800d06960064018831d00c5003e006803100160d2c00c80d10007000c00b80150c761794009803e8007005433680150c76000c003800b001a0d2c00c8031063a010c3c580130a46)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 6 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h26 h30 h44 h58 h59 h64 h73 h82 h84 h90 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u78 := (R u90 (R u74 (R u73 Z472 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z1938 101),(R u128 Z3307 128),Z4063⟩,⟨Z768,Z2354,Z3619,Z4148⟩,⟨Z1347,(R u84 Z2693 84),Z3811,Z1347⟩,⟨(R u30 Z1609 30),(R u121 Z3027 121),(R (R Z3954 u76 76) u114 114),(R u30 Z1609 30)⟩⟩,⟨⟨(R u7 Z304 7),Z2029,Z3337,Z4087⟩,⟨Z917,(R (R Z2458 u44 44) u64 64),Z3668,Z4164⟩,⟨Z1413,Z2768,Z3854,Z1413⟩,⟨Z1725,(R (R Z3102 u92 92) u122 122),(R Z3973 u78 78),Z1725⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2193 u44 44) u59 59),Z3434,(R Z4115 u106 106)⟩,⟨(R u7 Z1137 7),(R (R Z2566 u18 18) u58 58),Z3735,(R u7 Z1137 7)⟩,⟨(R u30 Z1520 30),Z2821,Z3880,(R u30 Z1520 30)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u121 Z3144 121),(R Z4010 u86 86),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z2329,Z3572,(R Z4132 u106 106)⟩,⟨Z1202,Z2649,Z3763,Z1202⟩,⟨Z1571,(R Z2883 u64 64),Z3929,Z1571⟩,⟨(R u37 Z1885 37),(R u128 Z3291 128),Z4046,(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u7 Z1973 7) 37),(R u128 Z3311 128),Z4068⟩,⟨Z774,Z2385,Z3644,Z4152⟩,⟨(R Z1364 u59 59),Z2722,Z3823,(R Z1364 u59 59)⟩,⟨(R u30 Z1617 30),(R u121 Z3038 121),(R Z3958 u76 76),(R u30 Z1617 30)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z2067 57),Z3353,Z4095⟩,⟨(R Z940 u20 20),(R u128 Z2480 128),Z3696,(R Z940 u20 20)⟩,⟨(R (R Z1495 u89 89) u94 94),Z2774,Z3861,(R (R Z1495 u89 89) u94 94)⟩,⟨Z1729,(R u57 Z3111 57),(R Z3977 u78 78),Z1729⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z2218 u75 75) u105 105),Z3469,(R Z4120 u114 114)⟩,⟨(R u7 Z1149 7),Z2600,Z3749,(R u7 Z1149 7)⟩,⟨Z1553,Z2856,Z3884,Z1553⟩,⟨Z1824,(R (R Z3179 u58 58) u64 64),(R Z4014 u86 86),Z1824⟩⟩,⟨⟨(R u7 Z713 7),Z2335,Z3585,(R Z4136 u106 106)⟩,⟨(R u84 Z1213 84),Z2655,Z3776,(R u84 Z1213 84)⟩,⟨Z1581,(R u57 Z2923 57),(R (R Z3939 u76 76) u78 78),Z1581⟩,⟨(R u101 Z1895 101),(R u128 Z3295 128),Z4050,(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨Z141,(R u101 (R u71 Z1999 71) 101),Z3319,Z4072⟩,⟨Z778,Z2401,Z3651,(R Z4156 u114 114)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),Z2754,Z3827,(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R (R Z1653 u92 92) u94 94),Z3050,(R Z3964 u78 78),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2138 u44 44) u58 58),Z3384,Z4104⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u57 Z2497 57),Z3710,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u30 Z1503 30),(R (R Z2804 u86 86) u114 114),Z3866,(R u30 Z1503 30)⟩,⟨(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R u57 Z3118 57),(R Z4001 u86 86),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114)⟩⟩,⟨⟨Z500,Z2254,Z3505,Z4124⟩,⟨(R u71 Z1175 71),(R Z2616 u59 59),Z3754,(R u71 Z1175 71)⟩,⟨Z1559,Z2863,(R Z3897 u78 78),Z1559⟩,⟨(R Z1843 u44 44),Z3226,Z4035,(R Z1843 u44 44)⟩⟩,⟨⟨(R u7 Z722 7),Z2342,Z3604,Z4140⟩,⟨(R u84 Z1227 84),Z2664,Z3784,(R u84 Z1227 84)⟩,⟨Z1586,(R u57 Z2927 57),(R Z3945 u76 76),Z1586⟩,⟨Z1905,(R u128 Z3299 128),Z4055,Z1905⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2023,Z3327,Z4076⟩,⟨Z804,Z2437,Z3661,Z4160⟩,⟨(R (R Z1392 u75 75) u92 92),Z2764,Z3831,(R (R Z1392 u75 75) u92 92)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3969 u78 78),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z334,Z2170,Z3390,Z4110⟩,⟨(R Z1044 u5 5),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718,(R Z1044 u5 5)⟩,⟨(R u30 Z1510 30),Z2811,Z3875,(R u30 Z1510 30)⟩,⟨Z1788,(R u121 Z3137 121),(R Z4006 u86 86),Z1788⟩⟩,⟨⟨Z552,(R (R Z2271 u76 76) u106 106),Z3545,Z4128⟩,⟨Z1191,Z2644,Z3759,Z1191⟩,⟨Z1565,Z2875,Z3918,Z1565⟩,⟨(R u37 Z1875 37),(R (R Z3234 u59 59) u64 64),Z4042,(R u37 Z1875 37)⟩⟩,⟨⟨Z759,Z2346,Z3615,Z4144⟩,⟨Z1342,(R u84 Z2682 84),Z3795,Z1342⟩,⟨Z1605,(R u121 Z2936 121),(R Z3950 u76 76),Z1605⟩,⟨(R u37 Z1910 37),(R u128 Z3303 128),(R Z4059 u114 114),(R u37 Z1910 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1958,(R u128 Z3308 128),Z4064⟩,⟨Z770,(R (R Z2377 u78 78) u106 106),Z3620,Z4149⟩,⟨Z1353,(R u37 Z2703 37),Z3816,Z1353⟩,⟨Z1611,(R u121 Z3028 121),(R Z3955 u76 76),Z1611⟩⟩,⟨⟨(R u7 Z306 7),Z2031,Z3339,Z4089⟩,⟨Z928,(R (R Z2460 u44 44) u64 64),Z3670,Z4165⟩,⟨(R (R Z1420 u20 20) u26 26),Z2769,Z3858,(R (R Z1420 u20 20) u26 26)⟩,⟨Z1726,Z3105,(R (R Z3974 u78 78) u114 114),Z1726⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2194 u44 44) u59 59),Z3437,Z4117⟩,⟨(R u7 Z1139 7),(R (R Z2567 u18 18) u58 58),Z3742,(R u7 Z1139 7)⟩,⟨(R u30 (R Z1521 u26 26) 30),Z2824,Z3881,(R u30 (R Z1521 u26 26) 30)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u121 Z3149 121),(R (R Z4011 u86 86) u114 114),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u30 Z655 30),Z2330,Z3575,(R Z4133 u106 106)⟩,⟨(R Z1203 u20 20),Z2650,Z3764,(R Z1203 u20 20)⟩,⟨Z1572,(R Z2884 u64 64),Z3931,Z1572⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u128 Z3292 128),Z4047,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u7 Z1974 7) 37),(R u128 Z3312 128),Z4069⟩,⟨Z775,Z2388,Z3645,(R Z4153 u114 114)⟩,⟨(R Z1365 u59 59),(R u101 Z2732 101),Z3824,(R Z1365 u59 59)⟩,⟨Z1623,(R u121 Z3039 121),(R Z3959 u76 76),Z1623⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z2070 57),Z3359,Z4097⟩,⟨(R u84 Z948 84),Z2488,Z3703,(R u84 Z948 84)⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),Z2776,Z3862,(R (R (R Z1496 u77 77) u89 89) u94 94)⟩,⟨Z1732,(R u57 Z3112 57),(R Z3978 u78 78),Z1732⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2219 u75 75) u105 105),Z3472,(R Z4121 u114 114)⟩,⟨(R u71 Z1158 71),Z2606,Z3750,(R u71 Z1158 71)⟩,⟨Z1554,Z2859,Z3885,Z1554⟩,⟨Z1831,(R (R Z3209 u94 94) u122 122),(R Z4015 u86 86),Z1831⟩⟩,⟨⟨(R u7 Z714 7),Z2336,Z3599,(R Z4137 u106 106)⟩,⟨(R u84 Z1215 84),Z2658,Z3778,(R u84 Z1215 84)⟩,⟨Z1583,(R u57 Z2924 57),(R (R Z3941 u76 76) u86 86),Z1583⟩,⟨(R u101 Z1896 101),(R u128 Z3296 128),Z4051,(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨Z156,(R u101 (R u71 Z2000 71) 101),Z3321,(R Z4073 u114 114)⟩,⟨Z779,Z2404,Z3654,(R Z4157 u114 114)⟩,⟨(R (R Z1389 u89 89) u92 92),Z2757,Z3828,(R (R Z1389 u89 89) u92 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3052,(R Z3965 u78 78),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3385,Z4106⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z2499 57),Z3712,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u30 Z1504 30),Z2806,Z3868,(R u30 Z1504 30)⟩,⟨Z1765,(R u57 Z3123 57),(R Z4002 u86 86),Z1765⟩⟩,⟨⟨Z503,Z2255,Z3524,Z4125⟩,⟨Z1182,(R Z2618 u59 59),Z3756,Z1182⟩,⟨Z1560,Z2866,(R Z3901 u86 86),Z1560⟩,⟨(R Z1844 u44 44),Z3231,Z4038,(R Z1844 u44 44)⟩⟩,⟨⟨(R u7 Z723 7),Z2343,Z3610,(R Z4141 u114 114)⟩,⟨(R u57 Z1248 57),(R Z2670 u20 20),Z3787,(R u57 Z1248 57)⟩,⟨Z1591,(R u57 Z2928 57),(R Z3946 u76 76),Z1591⟩,⟨(R u37 Z1906 37),(R u128 Z3300 128),(R Z4056 u106 106),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2025,Z3328,Z4077⟩,⟨(R (R Z806 u76 76) u78 78),Z2439,Z3663,Z4161⟩,⟨Z1400,Z2765,Z3832,Z1400⟩,⟨Z1712,(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z3970 u78 78),Z1712⟩⟩,⟨⟨(R u7 Z335 7),Z2185,Z3425,Z4112⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z2562 u58 58),Z3719,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u30 Z1514 30),Z2813,Z3876,(R u30 Z1514 30)⟩,⟨Z1791,(R u121 Z3138 121),(R Z4007 u86 86),Z1791⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),(R (R Z2275 u76 76) u106 106),Z3546,Z4129⟩,⟨Z1196,Z2645,Z3760,Z1196⟩,⟨Z1566,Z2878,(R Z3921 u106 106),Z1566⟩,⟨(R u37 Z1876 37),(R (R Z3236 u59 59) u64 64),Z4043,(R u37 Z1876 37)⟩⟩,⟨⟨Z762,Z2347,Z3616,Z4145⟩,⟨Z1343,(R u84 Z2683 84),Z3801,Z1343⟩,⟨Z1606,(R u121 Z2939 121),(R (R Z3951 u76 76) u106 106),Z1606⟩,⟨(R u37 Z1911 37),(R u128 Z3304 128),Z4060,(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u37 (R u7 Z1962 7) 37),(R u128 Z3309 128),Z4065⟩,⟨Z771,Z2382,Z3632,Z4150⟩,⟨Z1358,(R u37 Z2712 37),Z3820,Z1358⟩,⟨Z1612,(R u121 Z3029 121),(R Z3956 u76 76),Z1612⟩⟩,⟨⟨(R u7 Z314 7),Z2034,Z3351,(R Z4091 u114 114)⟩,⟨Z932,(R (R Z2461 u44 44) u64 64),Z3689,Z4166⟩,⟨Z1447,Z2771,Z3859,Z1447⟩,⟨Z1727,(R u57 Z3106 57),(R Z3975 u78 78),Z1727⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2195 u44 44) u59 59),Z3439,Z4118⟩,⟨(R u7 Z1146 7),Z2594,Z3743,(R u7 Z1146 7)⟩,⟨(R u30 (R Z1523 u26 26) 30),Z2829,Z3882,(R u30 (R Z1523 u26 26) 30)⟩,⟨Z1818,(R u121 Z3150 121),(R Z4012 u86 86),Z1818⟩⟩,⟨⟨(R u30 Z668 30),Z2332,Z3578,(R (R Z4134 u106 106) u114 114)⟩,⟨(R Z1205 u20 20),Z2652,Z3767,(R Z1205 u20 20)⟩,⟨Z1574,(R Z2885 u64 64),Z3933,Z1574⟩,⟨(R u101 Z1889 101),(R u128 Z3293 128),Z4048,(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u71 Z1988 71) 101),(R u128 Z3314 128),(R Z4070 u106 106)⟩,⟨Z776,Z2392,Z3647,(R Z4154 u114 114)⟩,⟨(R Z1366 u59 59),(R u101 Z2745 101),Z3825,(R Z1366 u59 59)⟩,⟨(R Z1631 u64 64),(R u121 Z3040 121),(R (R Z3961 u78 78) u86 86),(R Z1631 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2076 57),Z3372,Z4099⟩,⟨(R u84 Z952 84),(R u57 Z2490 57),Z3707,(R u84 Z952 84)⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),Z2777,Z3863,(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨Z1734,(R u57 Z3116 57),(R Z3979 u78 78),Z1734⟩⟩,⟨⟨Z386,(R (R Z2220 u75 75) u105 105),Z3486,Z4122⟩,⟨(R u71 Z1167 71),Z2613,Z3752,(R u71 Z1167 71)⟩,⟨Z1557,Z2860,Z3886,Z1557⟩,⟨(R Z1839 u44 44),Z3211,(R Z4016 u86 86),(R Z1839 u44 44)⟩⟩,⟨⟨(R u7 Z716 7),Z2340,Z3601,(R Z4138 u106 106)⟩,⟨(R u84 Z1225 84),Z2659,Z3780,(R u84 Z1225 84)⟩,⟨Z1584,(R u57 Z2925 57),(R Z3943 u76 76),Z1584⟩,⟨(R u101 Z1901 101),(R u128 Z3297 128),Z4053,(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨Z159,Z2011,Z3322,Z4074⟩,⟨Z782,Z2408,Z3656,Z4158⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),Z2758,Z3829,(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3966 u78 78),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3386,Z4107⟩,⟨Z1023,Z2511,Z3713,Z1023⟩,⟨(R u30 Z1508 30),Z2807,Z3873,(R u30 Z1508 30)⟩,⟨Z1773,(R u121 Z3132 121),(R Z4003 u86 86),Z1773⟩⟩,⟨⟨Z512,Z2257,Z3528,Z4126⟩,⟨Z1184,Z2641,Z3757,Z1184⟩,⟨Z1562,Z2869,Z3907,Z1562⟩,⟨Z1867,(R (R Z3232 u59 59) u64 64),Z4040,Z1867⟩⟩,⟨⟨Z728,Z2344,Z3613,Z4142⟩,⟨(R u57 Z1250 57),(R u84 Z2680 84),Z3789,(R u57 Z1250 57)⟩,⟨Z1592,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3948 u76 76),Z1592⟩,⟨(R u37 Z1907 37),(R u128 Z3301 128),Z4057,(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨Z259,Z2026,Z3331,Z4078⟩,⟨(R u1 Z830 1),Z2450,Z3665,Z4162⟩,⟨Z1401,Z2766,Z3833,Z1401⟩,⟨Z1723,(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z3971 u78 78) u106 106),Z1723⟩⟩,⟨⟨(R u7 Z336 7),Z2188,Z3432,Z4113⟩,⟨(R u30 Z1091 30),(R (R Z2563 u18 18) u58 58),Z3722,(R u30 Z1091 30)⟩,⟨(R u30 Z1515 30),Z2815,Z3877,(R u30 Z1515 30)⟩,⟨Z1799,(R u121 Z3142 121),(R (R Z4008 u86 86) u106 106),Z1799⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),(R u37 Z2278 37),Z3550,Z4130⟩,⟨Z1197,Z2647,Z3761,Z1197⟩,⟨Z1568,(R Z2880 u64 64),Z3925,Z1568⟩,⟨(R u37 Z1879 37),(R u128 Z3247 128),(R Z4044 u114 114),(R u37 Z1879 37)⟩⟩,⟨⟨Z764,Z2348,Z3617,Z4146⟩,⟨Z1344,(R u84 Z2691 84),Z3805,Z1344⟩,⟨(R u30 Z1607 30),(R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122),(R Z3952 u76 76),(R u30 Z1607 30)⟩,⟨(R u37 Z1913 37),(R u128 Z3305 128),Z4061,(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u37 (R u7 Z1971 7) 37),(R u128 Z3310 128),Z4067⟩,⟨Z773,Z2383,Z3635,Z4151⟩,⟨(R Z1363 u59 59),(R u37 Z2716 37),Z3821,(R Z1363 u59 59)⟩,⟨Z1614,(R u121 Z3036 121),(R Z3957 u76 76),Z1614⟩⟩,⟨⟨(R u7 Z315 7),Z2056,Z3352,Z4093⟩,⟨Z935,(R u128 Z2471 128),Z3690,Z4167⟩,⟨(R (R (R Z1494 u77 77) u89 89) u94 94),Z2772,Z3860,(R (R (R Z1494 u77 77) u89 89) u94 94)⟩,⟨Z1728,(R u57 Z3110 57),(R Z3976 u78 78),Z1728⟩⟩,⟨⟨(R u7 Z342 7),(R Z2217 u105 105),Z3467,Z4119⟩,⟨(R u7 Z1148 7),Z2597,Z3746,(R u7 Z1148 7)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z2832,Z3883,(R u30 (R Z1525 u26 26) 30)⟩,⟨Z1819,Z3158,(R Z4013 u86 86),Z1819⟩⟩,⟨⟨(R u30 Z672 30),Z2333,Z3579,(R Z4135 u106 106)⟩,⟨(R Z1207 u20 20),Z2653,Z3775,(R Z1207 u20 20)⟩,⟨Z1580,Z2908,Z3935,Z1580⟩,⟨(R u101 Z1892 101),(R u128 Z3294 128),Z4049,(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u71 Z1997 71) 101),Z3318,Z4071⟩,⟨Z777,Z2394,Z3649,(R Z4155 u114 114)⟩,⟨(R Z1367 u59 59),Z2753,Z3826,(R Z1367 u59 59)⟩,⟨(R u128 Z1642 128),(R u121 Z3041 121),(R Z3963 u78 78),(R u128 Z1642 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2086 u9 9),Z3382,Z4101⟩,⟨(R u84 (R u82 Z999 82) 84),(R u57 Z2493 57),Z3708,(R u84 (R u82 Z999 82) 84)⟩,⟨(R u30 Z1502 30),(R (R Z2802 u86 86) u114 114),Z3864,(R u30 Z1502 30)⟩,⟨Z1735,(R u57 Z3117 57),(R Z4000 u86 86),Z1735⟩⟩,⟨⟨Z499,(R (R Z2222 u75 75) u105 105),Z3501,Z4123⟩,⟨(R u71 Z1169 71),(R Z2615 u59 59),Z3753,(R u71 Z1169 71)⟩,⟨Z1558,Z2862,(R Z3895 u76 76),Z1558⟩,⟨(R Z1840 u44 44),Z3225,Z4034,(R Z1840 u44 44)⟩⟩,⟨⟨(R u7 Z720 7),Z2341,Z3603,(R Z4139 u106 106)⟩,⟨(R u84 Z1226 84),Z2661,Z3782,(R u84 Z1226 84)⟩,⟨Z1585,(R u57 Z2926 57),(R Z3944 u76 76),Z1585⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3298 128),Z4054,(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2022,Z3324,Z4075⟩,⟨Z794,Z2435,Z3658,Z4159⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z2760,Z3830,(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z3968 u78 78),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3388,(R Z4108 u114 114)⟩,⟨Z1032,(R u121 Z2525 121),Z3716,Z1032⟩,⟨(R u30 Z1509 30),Z2808,Z3874,(R u30 Z1509 30)⟩,⟨Z1787,(R u121 Z3136 121),(R Z4005 u86 86),Z1787⟩⟩,⟨⟨(R Z519 u9 9),Z2266,Z3534,Z4127⟩,⟨Z1186,Z2643,Z3758,Z1186⟩,⟨Z1563,Z2871,Z3909,Z1563⟩,⟨(R u37 Z1873 37),(R (R Z3233 u59 59) u64 64),(R Z4041 u106 106),(R u37 Z1873 37)⟩⟩,⟨⟨Z758,Z2345,Z3614,Z4143⟩,⟨Z1341,Z2681,Z3791,Z1341⟩,⟨Z1604,(R u121 Z2935 121),(R Z3949 u76 76),Z1604⟩,⟨(R u37 Z1908 37),(R u128 Z3302 128),Z4058,(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z2028,Z3333,Z4082⟩,⟨(R Z833 u18 18),(R (R Z2456 u44 44) u64 64),Z3666,Z4163⟩,⟨Z1404,Z2767,Z3835,Z1404⟩,⟨Z1724,(R u128 Z3095 128),(R Z3972 u78 78),Z1724⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2191 u44 44) u59 59),Z3433,(R Z4114 u106 106)⟩,⟨(R Z1099 u18 18),(R (R Z2565 u18 18) u58 58),Z3724,(R Z1099 u18 18)⟩,⟨(R u30 Z1516 30),Z2817,Z3878,(R u30 Z1516 30)⟩,⟨(R (R Z1813 u67 67) u97 97),(R u121 Z3143 121),(R Z4009 u86 86),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R Z571 u44 44),Z2299,Z3551,Z4131⟩,⟨Z1198,Z2648,Z3762,Z1198⟩,⟨Z1569,(R Z2881 u64 64),(R Z3927 u114 114),Z1569⟩,⟨(R u37 Z1880 37),Z3263,Z4045,(R u37 Z1880 37)⟩⟩,⟨⟨Z765,Z2353,Z3618,(R Z4147 u114 114)⟩,⟨Z1346,(R u84 Z2692 84),Z3810,Z1346⟩,⟨(R u30 Z1608 30),(R u121 Z3026 121),(R Z3953 u76 76),(R u30 Z1608 30)⟩,⟨(R u101 Z1937 101),(R u128 Z3306 128),Z4062,(R u101 Z1937 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226074 ok2226074)
