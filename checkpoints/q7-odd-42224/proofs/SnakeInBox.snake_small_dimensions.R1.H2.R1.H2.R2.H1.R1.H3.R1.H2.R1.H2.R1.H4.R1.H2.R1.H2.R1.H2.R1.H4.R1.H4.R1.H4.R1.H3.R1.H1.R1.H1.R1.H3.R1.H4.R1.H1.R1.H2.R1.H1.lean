import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2474136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469629980) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 14832738445) (lf 141303419347153)) (node (node (lf 927837191354318982) (lf 117660227125306) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605713) (lf 68725987057755) (lf 1157564759124345024)) (node (node (lf 7896026205551422750854) (lf 131955623329876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187741) (lf 6913040483) (lf 3473717)) (node (lf 53330676293663) (lf 141300197744801) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 2483200005) (lf 11543314476) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 1080987069898670284) (lf 2072789)) (node (node (lf 14027202705) (lf 138551351017536) (lf 14027202705) (lf 14027202705)) (lf 12953460881) (lf 123709890928845) (lf 3514795)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 13134568226422339960868) (lf 3522881)) (node (lf 123708011454621) (lf 55530505183301) (lf 139104396091565) (lf 3539325))) (node (node (node (lf 319495) (lf 12080185396) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 12544200348022960848916) (lf 1711436586065690716)) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (lf 169328347856916) (lf 69825364418591) (lf 3326231)) (node (lf 10478164982626875768844) (lf 69823216705583) (lf 7047274597) (lf 3342675)) (node (lf 29140078338083) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 12885426183))) (node (node (node (lf 95118293049477) (lf 12214460470) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 794711) (lf 140754603065566)) (node (node (lf 117108525670533) (lf 14362001487) (lf 117108525670533) (lf 117108525670533)) (lf 1531963) (lf 6510338081) (lf 3227943)) (node (lf 6375612447) (lf 140200551866543) (lf 7449960547) (lf 3457381)) (node (lf 12148056197) (lf 1794243) (lf 62129856946225) (lf 15435874311)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 11879637129) (lf 778319) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 131953878499386) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 68725987057741) (lf 3219847)) (node (node (lf 87970997764232) (lf 125358687682646) (lf 87970997764232) (lf 87970997764232)) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3408183)) (node (lf 10625756950164884652048) (lf 1153027620231151776) (lf 68726792233005) (lf 3449251))) (node (node (node (lf 11074084997) (lf 117659287601196) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 6107619411) (lf 1745077)) (node (node (lf 1812111379) (lf 14227767363) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 123709890863261) (lf 3211535)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 9298023808193998979228) (lf 61029808365607) (lf 3211591)) (node (lf 123708011454609) (lf 55530505150469) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 6376054807) (lf 16980353213)) (node (node (lf 10537312403) (lf 647240) (lf 10537312403) (lf 10537312403)) (lf 103366241058964) (lf 140202833862875) (lf 3326235)) (node (lf 121508719730837) (lf 106115691405495) (lf 7584161893) (lf 3277149)) (node (lf 55528894341157) (lf 4899528773) (lf 132507192090799) (lf 1105987))) (node (node (node (lf 918820095555379332) (lf 123157516910646) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 696393) (lf 140203706269886)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 11585104749883086422042) (lf 123710025212113) (lf 3195179)) (node (lf 6375858207) (lf 7084410014100092207262) (lf 16040943787) (lf 3211631)) (node (lf 125905692565637) (lf 6241787981) (lf 13577312605488510992464) (lf 16912449543)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 96768164659336) (lf 1827023) (lf 9445818463007429755056)) (node (node (lf 9731940489) (lf 13087801408) (lf 9731940489) (lf 9731940489)) (lf 16174686383) (lf 68725718491165) (lf 3285391)) (node (node (lf 10738630792) (lf 139652339056726) (lf 10738630792) (lf 10738630792)) (lf 106115557138605) (lf 59930162520133) (lf 3391803)) (node (lf 12953329823) (lf 1597507) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 13221601413) (lf 131952938975276) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 6241820755) (lf 8389615723)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 9298167940976811344028) (lf 3326223)) (node (lf 981886983952621714) (lf 35738356244511) (lf 128108608413863) (lf 3195211)) (node (lf 2885984291) (lf 125907840311429) (lf 9298240007367613317292) (lf 11543085063))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 122060220711062) (lf 69827243663455)) (node (node (lf 117108525670547) (lf 15033172040) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 140202833862815) (lf 3277089)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 132506789404901) (lf 3318163)) (node (lf 11611185315) (lf 876635) (lf 140203773485287) (lf 14227767303))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 16040452267) (lf 6241869907) (lf 141304358904033)) (node (node (lf 12282159251) (lf 16107823216) (lf 12282159251) (lf 12282159251)) (lf 105015911211163) (lf 123709890896033) (lf 3178801)) (node (lf 10671579287) (lf 1581121) (lf 68727060930667) (lf 3408241)) (node (lf 10846928735012479320070) (lf 7315628109) (lf 13577312604388730732592) (lf 94568469331996)))) (node (node (node (node (lf 873787397950718084) (lf 102266124582956) (lf 873787397950718084) (lf 873787397950718084)) (lf 127555161342088) (lf 132506252353741) (lf 811059)) (node (node (lf 11879456905) (lf 117660629778496) (lf 11879456905) (lf 11879456905)) (lf 16174686381) (lf 139103322218715) (lf 3350935)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472877) (lf 13134568226422340206660) (lf 3350935)) (node (lf 12953329821) (lf 811075) (lf 139104396091621) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 102266661453876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926403964965) (lf 6241820741) (lf 8523833435)) (node (node (lf 1220629) (lf 15435874371) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 69825498701915) (lf 3211543)) (node (lf 51129237069845) (lf 69823350956087) (lf 127558852591782) (lf 3342667)) (node (lf 11476967587) (lf 1026937276495052932) (lf 62129856897071) (lf 12214255623))) (node (node (node (lf 24740957888517) (lf 105565330604086) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 6510272597) (lf 1720444884026638398)) (node (node (lf 12147925125) (lf 16912449608) (lf 12147925125) (lf 12147925125)) (lf 12752183462) (lf 9371954918371161129118) (lf 3195173)) (node (lf 1302559) (lf 140200686117023) (lf 131957033582820) (lf 3539297)) (node (lf 125905692565667) (lf 1794253) (lf 9372026984762365821102) (lf 15033171975))) (node (node (node (lf 1433745) (lf 12482838586) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 14832853147) (lf 141304224686273)) (node (node (lf 14429905047) (lf 117661971955796) (lf 14429905047) (lf 14429905047)) (lf 103366643761306) (lf 1153045214564941984) (lf 3326257)) (node (lf 14966579351) (lf 1441187619047604256) (lf 68727060930661) (lf 3359091)) (node (lf 15503515811) (lf 14027432077) (lf 132507192107185) (lf 105563585773596))))) (node (node (node (node (node (lf 286739) (lf 13892812828) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 15906480269) (lf 141303419347121)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 68725718605909) (lf 1157564759124213952)) (node (node (lf 10134659209) (lf 138552693194836) (lf 10134659209) (lf 10134659209)) (lf 139101174472891) (lf 7181475939) (lf 3506485)) (node (lf 35736342732817) (lf 141300197630113) (lf 68726792429645) (lf 3375481))) (node (node (node (lf 4630683653) (lf 11543371820) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 1008921229322190992) (lf 2072757)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174817457) (lf 139103322218709) (lf 3547567)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 1062977070777794724) (lf 3547567)) (node (lf 12953329809) (lf 55531042054213) (lf 132507057627309) (lf 3359103))) (node (node (node (lf 581639) (lf 12080242740) (lf 581639) (lf 581639)) (lf 130303739125901) (lf 120960574849172) (lf 208915598884972)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 121506572230805) (lf 69823216705567) (lf 57731273498697) (lf 3424597)) (node (lf 55528357404707) (lf 98531217821735768159698950) (lf 110621361578709332567638062) (lf 12886007872))) (node (node (node (lf 112710479093893) (lf 13893025846) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 712777) (lf 140754603065534)) (node (node (lf 117110136348821) (lf 14362992726) (lf 117110136348821) (lf 117110136348821)) (lf 11584834533905444192282) (lf 6510321697) (lf 3309863)) (node (lf 2080595991) (lf 140200551866527) (lf 7449960491) (lf 3359079)) (node (lf 15369412773) (lf 1925315) (lf 62129856913457) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 15637815463) (lf 909391) (lf 8892402629997261095088)) (node (node (lf 3288604689) (lf 138550948364346) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 68725987057693) (lf 3227907)) (node (node (lf 10738647188) (lf 126458199326806) (lf 10738647188) (lf 10738647188)) (lf 103916399599773) (lf 1876069) (lf 3424567)) (node (lf 10805829789) (lf 9445602264933595480224) (lf 110016382146554406048989228) (lf 3473785))) (node (node (node (lf 13221568645) (lf 123156845821996) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 5839151123) (lf 138553767657652)) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 139103322218653) (lf 3244303)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 13208364209916567371846) (lf 3227975)) (node (lf 8265006124671624773776) (lf 55531042021381) (lf 9298240007368016167116) (lf 3539327))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (lf 8707655931444491223180) (lf 52232641470487) (lf 139104127525053)) (node (node (lf 12147925139) (lf 1695816) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 123710025195679) (lf 3522845)) (node (lf 121508719730829) (lf 106115691405487) (lf 7047258185) (lf 3211615)) (node (lf 55528357404677) (lf 99135754491495030974873608) (lf 140203907735783) (lf 589831))) (node (node (node (lf 918828891648401540) (lf 125356540198966) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 794697) (lf 141304359002353)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124557991190806554) (lf 141302345490653) (lf 3244331)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 130857723322538) (lf 3285391)) (node (lf 1368103) (lf 7315529805) (lf 13577312605488510992432) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 127555161342116) (lf 1958095) (lf 1007715)) (node (node (lf 10805715085) (lf 12885491776) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 105180088500219139439820828) (lf 3293443)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 59930162520101) (lf 3440955)) (node (lf 15100813471) (lf 565315) (lf 139104127639781) (lf 3219847))) (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 5704933445) (lf 8389615707)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 9298154428528259072156) (lf 3178773)) (node (lf 1286173) (lf 69823350956091) (lf 130857454854342) (lf 3244363)) (node (lf 6644080675) (lf 125908377182341) (lf 1957999) (lf 11543830572))) (node (node (node (lf 1122437) (lf 138550545711156) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 14899929238) (lf 1720444884832075870)) (node (node (lf 10537312389) (lf 15301640264) (lf 10537312389) (lf 10537312389)) (lf 1396149973036613654) (lf 140202699612375) (lf 3293473)) (node (lf 8117414157133615939724) (lf 106115691372703) (lf 15638257893) (lf 3342687)) (node (lf 12148056227) (lf 12175328519692063703106) (lf 140203773485231) (lf 14228185172))) (node (node (node (lf 385055) (lf 139650191573046) (lf 385055) (lf 385055)) (lf 12819226791) (lf 6241869851) (lf 141304358904001)) (node (node (lf 14429642899) (lf 16912449615) (lf 14429642899) (lf 14429642899)) (lf 104466222637226) (lf 141302345474209) (lf 3244337)) (node (lf 12819095707) (lf 35738356162593) (lf 62129722712109) (lf 3457393)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 132507192107241) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (lf 127555161325704) (lf 123709085556881) (lf 679987)) (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 123709890977949) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 139653010145376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 13134568226422340206628) (lf 3375425)) (node (lf 15100813469) (lf 1614019) (lf 132507057823949) (lf 3441021))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 59926672416805) (lf 6241820693) (lf 8523833403)) (node (node (lf 29139004465171) (lf 15436636262) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 69825498701911) (lf 3227927)) (node (lf 51129505521685) (lf 69823350956079) (lf 130857387475110) (lf 3260753)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 69826572574767) (lf 12214919222))) (node (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 5839167561) (lf 141304358887615)) (node (node (lf 14295408773) (lf 17046683720) (lf 14295408773) (lf 14295408773)) (lf 12752183446) (lf 9371950412022486253726) (lf 3227941)) (node (lf 2214846491) (lf 105015911309487) (lf 1925227) (lf 3309923)) (node (lf 12148121765) (lf 1925325) (lf 9372022478413690945710) (lf 15033491552))) (node (node (node (lf 1302663) (lf 12482895930) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 14967070875) (lf 141304224555201)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 104466155389082) (lf 9445746397716005126304) (lf 3375413)) (node (lf 14966841503) (lf 175926222913568) (lf 62129722662989) (lf 3391859)) (node (lf 12282355879) (lf 15906480325) (lf 141303419363561) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532105) (lf 663631) (lf 141303419314385)) (node (node (lf 2214731789) (lf 125356808634426) (lf 2214731789) (lf 2214731789)) (lf 62126769446929) (lf 68725718605853) (lf 3162371)) (node (node (lf 10805764233) (lf 139652204838996) (lf 10805764233) (lf 10805764233)) (lf 103916399665325) (lf 7181492323) (lf 3522869)) (node (lf 53330676293661) (lf 869299194305052832) (lf 68726792429613) (lf 3408249))) (node (node (node (lf 4630814725) (lf 13892943916) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 1080978823360118928) (lf 1876181)) (node (node (lf 1204243) (lf 589891) (lf 1204243) (lf 1204243)) (lf 16174686353) (lf 123709890928797) (lf 3383707)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697948) (lf 1892455) (lf 3178821)) (node (lf 15100813457) (lf 55530236715013) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 1122439) (lf 13893009460) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 1761367) (lf 208915598884956)) (node (node (lf 46732801122309) (lf 17046683715) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 105785658223678075989245982) (lf 3277083)) (node (lf 121506572230797) (lf 69823216672815) (lf 7584161895) (lf 3490133)) (node (lf 55528894275619) (lf 963883583311200390) (lf 132507192090855) (lf 548871))) (node (node (node (lf 112711552835717) (lf 116560447045686) (lf 112711552835717) (lf 112711552835717)) (lf 7449600047) (lf 6510256201) (lf 140754602934462)) (node (node (lf 7822230220957683957892) (lf 15033172047) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11585104751532957909034) (lf 53332555735073) (lf 3326247)) (node (lf 6375596059) (lf 140200551833775) (lf 16040960235) (lf 3228009)) (node (lf 15369281669) (lf 1925339) (lf 62129856716849) (lf 16107044871)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 15637815461) (lf 1712335) (lf 9445818464107209818288)) (node (node (lf 5436088337) (lf 139650460008506) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 68725718556749) (lf 3252619)) (node (node (lf 10067542152) (lf 131955757547606) (lf 10067542152) (lf 10067542152)) (lf 139100906021037) (lf 59930430972003) (lf 3522871)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 132507057873125) (lf 3506553))) (node (node (node (lf 10000375941) (lf 125355869110316) (lf 10000375941) (lf 10000375941)) (lf 102816082649251) (lf 102157552558725185994768402) (lf 3080296)) (node (node (lf 5570207763) (lf 14362001475) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 121510330736797) (lf 3260687)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 13208364209916567371814) (lf 3342663)) (node (lf 1335331) (lf 97926090784102505085681668) (lf 9298240007368016167084) (lf 10469212167))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 52232641372183) (lf 1153060608667254972)) (node (node (lf 14295408787) (lf 14227767368) (lf 14295408787) (lf 14295408787)) (lf 1396149973036711974) (lf 140202833862871) (lf 3178785)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 7584161865) (lf 3277151)) (node (lf 55528894275589) (lf 745549) (lf 132507192058031) (lf 1105992))) (node (node (node (lf 918828892453707908) (lf 126456051843126) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 1794139) (lf 141304359002337)) (node (node (lf 10256777031044682629126) (lf 15435874383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105016045559979) (lf 141302345490641) (lf 3309867)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 1941613) (lf 3309935)) (node (lf 56628540137507) (lf 6241755205) (lf 13577312605488510795824) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 98967589650476) (lf 1597587) (lf 1597587)) (lf 1044931881714614408) (lf 1712209) (lf 1007699)) (node (node (lf 14026940557) (lf 13893107776) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 105181121517887267174711324) (lf 3318163)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 59930430971941) (lf 3522875)) (node (lf 123708011454623) (lf 581699) (lf 130307900350637) (lf 3375485))) (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 5704933397) (lf 8389615675)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 9298167940976408625308) (lf 3227925)) (node (lf 18143888236565) (lf 35738356211759) (lf 130857454854310) (lf 3260747)) (node (lf 2886000675) (lf 954875284410613892) (lf 69826572574827) (lf 12080021511))) (node (node (node (lf 1187977) (lf 139650057355316) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 14430027926) (lf 1720444884832075838)) (node (node (lf 12147990677) (lf 15435874376) (lf 12147990677) (lf 12147990677)) (lf 105015642742935) (lf 140202699579551) (lf 3326241)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 16175145191) (lf 3490145)) (node (lf 15369281699) (lf 1695949) (lf 140203773452463) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 6376087579) (lf 141304358772929)) (node (node (lf 12282224791) (lf 16913129596) (lf 12282224791) (lf 12282224791)) (lf 104466222637210) (lf 1153045214564942032) (lf 3260721)) (node (lf 14966579355) (lf 175926223028272) (lf 68726792478821) (lf 3482023)) (node (lf 11745419427) (lf 14832771277) (lf 141303419363565) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 11543273516) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 132505178579089) (lf 1666398938913718322)) (node (node (lf 11879587985) (lf 125357211287616) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 121510733455517) (lf 3449251)) (node (node (lf 10404369013426501148690) (lf 126459138850916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 13134550210374361710628) (lf 3408193)) (node (lf 106113677893777) (lf 1630403) (lf 132507057823917) (lf 3473789))) (node (node (node (lf 73735) (lf 12080144436) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 5704818709) (lf 2072701)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 69825498701855) (lf 3277079)) (node (lf 10478164982626875817996) (lf 69823350956063) (lf 1908841) (lf 3342673)) (node (lf 93469629776035) (lf 1630279) (lf 69826438324327) (lf 12482723847))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 712789) (lf 141304358756543)) (node (node (lf 14295670933) (lf 14227767375) (lf 14295670933) (lf 14295670933)) (lf 12282282134) (lf 1843297) (lf 3309861)) (node (lf 2214846487) (lf 105015911309471) (lf 7449976939) (lf 3391845)) (node (lf 11611185285) (lf 1794255) (lf 1974385) (lf 15301640199))) (node (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 62125695688749) (lf 122060556427418) (lf 141303419248833)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187765) (lf 1153045214564843680) (lf 3391797)) (node (lf 1318945) (lf 106115691421873) (lf 62129722662957) (lf 3424627)) (node (lf 15503581351) (lf 13758931085) (lf 141303419347177) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 15637733541) (lf 647239) (lf 9445818464107210014928)) (node (node (lf 3288473613) (lf 126456320278586) (lf 3288473613) (lf 3288473613)) (lf 11216124826914795126800) (lf 68725987057749) (lf 3195139)) (node (node (lf 87970997764232) (lf 123159664394326) (lf 87970997764232) (lf 87970997764232)) (lf 103916399665309) (lf 6913024035) (lf 3359031)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 59930162339885) (lf 3424633))) (node (node (node (lf 78582687194285503361908741) (lf 116559775957036) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082665643) (lf 5839167571) (lf 1876149)) (node (node (lf 1543675923) (lf 1597512) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 139103322218701) (lf 3162383)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 9298010295745849426076) (lf 61029942616103) (lf 3227973)) (node (lf 15101075617) (lf 55531042086981) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 1237127) (lf 116560312827956) (lf 1237127) (lf 1237127)) (lf 6936768500368374268044) (lf 6376054855) (lf 208915598770268)) (node (node (lf 10182981046450943836164) (lf 17047249022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 169328347742228) (lf 123710025195735) (lf 3293467)) (node (lf 121506572181645) (lf 96114251522628260181950494) (lf 7047274569) (lf 3244381)) (node (lf 29140078338053) (lf 1035941177349128326) (lf 140203907735787) (lf 1597447))) (node (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 794709) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3162411)) (node (lf 6375596055) (lf 140200551833759) (lf 15906726059) (lf 3309933)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 62129722695729) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 15637717129) (lf 1695943) (lf 9445818464106941382832)) (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 68725718556701) (lf 3260675)) (node (node (lf 10738647176) (lf 138552827412566) (lf 10738647176) (lf 10738647176)) (lf 139100906021021) (lf 57731139264549) (lf 3359035)) (node (lf 123705863954589) (lf 1153027620096835744) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 11074117765) (lf 126455380754476) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 1744981) (lf 8523849851)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 139103053717661) (lf 3293455)) (node (lf 981886983952629915) (lf 35738356244527) (lf 13208337187768711561254) (lf 3490121)) (node (lf 2617548835) (lf 117111747289221) (lf 9298226494919463764140) (lf 10470088732))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 8707709974640019669132) (lf 14899929286) (lf 2089087)) (node (node (lf 99516339626131) (lf 14362001480) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 123710025162911) (lf 3211553)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 13282160193960349040712) (lf 3293535)) (node (lf 10773348923200854310916) (lf 745539) (lf 140203907735727) (lf 1105999))) (node (node (node (lf 139271) (lf 131953610063926) (lf 139271) (lf 139271)) (lf 12819226795) (lf 6376104027) (lf 141304359002305)) (node (node (lf 10671546515) (lf 16107044943) (lf 10671546515) (lf 10671546515)) (lf 103916399583387) (lf 141302345474257) (lf 3457325)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 62129722712165) (lf 3342703)) (node (lf 56628540203047) (lf 7315497029) (lf 13577312605488242360368) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (lf 127554490237064) (lf 101553310987325458780586000) (lf 1007667)) (node (node (lf 10805715081) (lf 116561118134336) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 123709890978005) (lf 3326211)) (node (node (lf 32437539397651) (lf 131956428636256) (lf 32437539397651) (lf 32437539397651)) (lf 106115557073053) (lf 57731139018789) (lf 3277119)) (node (lf 10805813393) (lf 680003) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 59926672416811) (lf 51132995624981) (lf 8523833451)) (node (node (lf 84672462880915) (lf 15302418532) (lf 84672462880915) (lf 84672462880915)) (lf 3691405331) (lf 1826911) (lf 3162391)) (node (lf 51129505521691) (lf 35738356211743) (lf 1071984270166769830) (lf 3293515)) (node (lf 11208532131) (lf 1026932878448541828) (lf 69826572574823) (lf 12080701492))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 122060220711062) (lf 1720444884831944766)) (node (node (lf 14295474325) (lf 16107044936) (lf 14295474325) (lf 14295474325)) (lf 104465886920854) (lf 8265145767599913156766) (lf 3178789)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 16175145189) (lf 3514795)) (node (lf 99517413499043) (lf 1679555) (lf 8855513644349823500462) (lf 14362402902))) (node (node (node (lf 1302673) (lf 12482797626) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 14967087323) (lf 141304224686305)) (node (node (lf 14429708439) (lf 17046683727) (lf 14429708439) (lf 14429708439)) (lf 855787295844155546) (lf 1013431976714698912) (lf 3309873)) (node (lf 12819095703) (lf 175926223028256) (lf 68726792478765) (lf 3539313)) (node (lf 12282290339) (lf 15906513101) (lf 132507192107217) (lf 102265050841116)))) (node (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (lf 32438747504683) (lf 132506252353681) (lf 2072805)) (node (node (lf 14027071633) (lf 126456722931776) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 139103053766813) (lf 3457285)) (node (node (lf 87421711769747) (lf 131956697071716) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 13134568224772871192612) (lf 3440961)) (node (lf 123705863938193) (lf 1613893) (lf 139104396091597) (lf 3506557))) (node (node (node (lf 188423) (lf 13087703092) (lf 188423) (lf 188423)) (lf 97318390292621) (lf 51132995510293) (lf 68727732019293)) (node (node (lf 29139004465157) (lf 16107724912) (lf 29139004465157) (lf 29139004465157)) (lf 169328347856932) (lf 69825364451415) (lf 3293463)) (node (lf 10478164980977407000588) (lf 69823216705591) (lf 62129454243941) (lf 3195219)) (node (lf 1351717) (lf 56630687899719) (lf 69826438291503) (lf 12483354682))) (node (node (node (lf 112711552868493) (lf 12214403126) (lf 112711552868493) (lf 112711552868493)) (lf 7449468971) (lf 6510272585) (lf 140203773386943)) (node (node (lf 99516339626117) (lf 14228774996) (lf 99516339626117) (lf 99516339626117)) (lf 104465886920854) (lf 6510338141) (lf 3211559)) (node (lf 4228128799) (lf 140200551866551) (lf 7315742763) (lf 3424613)) (node (lf 15369347237) (lf 1925327) (lf 62129856946281) (lf 15301927012))) (node (node (node (lf 1695903) (lf 116560715481146) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 1810525) (lf 1157564759124345056)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187757) (lf 1153045214430625952) (lf 3424565)) (node (lf 35736342749213) (lf 141300197744817) (lf 68727060930637) (lf 3539315)) (node (lf 15503646887) (lf 15906611405) (lf 132507057856721) (lf 10469572636))))))
set_option maxRecDepth 524288 in
private def p2474136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc0404a1183b60a6410d4a0f86ce0b6a506c1ff042d282e2e58662941311744244a078c5e1614321469b8d3627da502c72106f5280e31a86448c2b110430a864494031dd43ce49ff8cf60e3a4fec45d113127ee0fb82dc85870aac34482c293f30aac16149f78a02150428e49f593b223324f9c9770a3927c61238249080601a24f7c34d010127960fd89e493db00644f5c1f705ad27a613489e782de02024f2c35105ad1b2e14781fb04311a8e35186ca8ddf1dd4377495992b21d724f1c28f010127863b889958f321d7235fc34f05e91a5634a86be8d371d7434d878513a91c8639089950c59277e2a4862c93bb1ae43c986c282b305643ae49db92aa1c724ecc0cd0219275e265847c93ab150431648ab915600624e9c8cd13a3189446949cf8a8a18b24a0c8a70f9a25023afc7890ebd27363108846939722740d389129393069c08749c7854618224d9c9b311a5271631189c38c52240a4e0c9131246242426686608a5314a432a46b78f221ada4dfc7a30ca926f60ba812c93770cfc32b49b980ea0f4c35487930e61260e4c182ce936f26241bd47558eae1d524dac97f0ee126ce2ab88d6934b26943d149b181e20b6a386c6a30e1926be3d287a2935b1e243c349ab8aa614d24d4c7a90e171e2438549a783fe14e24d2c7a50e35268e2ce829f04a2025430849938952126c1f349878d461c124a7c61d0c8a1de43b1c7a50f2903a607486610b9623542a088d30f9a232c45383c70c4a113c466872988ba233a352c48f0c8908d60d2808081d71de430e40e981d6261c46c8661046a217c33285cb0f9a232c2e7832b0c5a1e0c3c286a50d361c1c3ae80e911260d641a7808110f20a9c15982cd03d6015446a821103b6253c41040e98b9e172c46a862d0f0a1a6c3cb832b01d21d8c3c186a50e0e0b340f587870d3a1c7c3c2869b0eba177446487cb06ea1ca413c8213129f06fc0f188d30a02264a4a2c47f0c8d1d8e3e688cb128903a62d985cb11aa173c31687830d4a1e1434d87970ec617743e688cb0aae234c280852b0a5a07bc07489458c2e0acc43c8363010219144a2898c81d31e1c34e871f0f061a94383832b119222943e582cf129e03a41bb837507820574045872d12cb01d434c86b0929f0cac46487cb0e531e0c3528707059e1e1c34e871f06ee05744a740eb930e236433085cb11aa08d42e785b31082259433280eb0d131bf40acc69b0f0a18b2075c85f05560afc195885f05561f34465815910f20d8c04080830c5a0b043c1802101d50566195885f055617743e688cb02b20b041ac80210102020c316878301d71a943838763119222943e582cf059a029c0f781ed000a1a1c2ab868911a61aa4394850100ea14ac07583c0934307ac108499f83920afa4b2c841046a217c33085cf12ca21e433282ab0f9a232c1958363010218b43c187850d4a1a6c38386fd059a0afc0f582a5037e015410a499d8376080a4cdc2a3042525964c388d9046a19842e588d50b9e1774332815911961f344b249998e0e1a944cbc7830c592656351878e82b30cac31a82e110be0aac46487cb11260da40ac862d0f061e143c3894f0d4a1a6c34e870f0f2e1c7c1728643046e0dd24b2c3590546020402a8964846b261c46c86610b9e08d433249938b0a146a4c8c9630f35263e15682c08373094412681b90461262e1bb89898e3a25fe3cc8796928b11fc3e688cb090e123c46887ff1296262a11ac35511260d7c43c863511961f341b3808106562514469897f10820ab431687830f0a1e1c352869b0d3a1c3c37e87970e3e0b9c17282bf0c8619141bb8375026e087411a81bf131125fe31687850d361e5c321856d12fd262e20f84fa928b0d54449835f10f218d446587cd06ce02044c588410c5a1e1434d87970c8619142b68585104225144c6c6291199262e31a832b055a18b43c187850f0e1a9434d869d0e1e1bf43cb871f05ce0b9415f82c10c8619141ba821d037e072409c89898ada09e441087ff00ba092a4c3c6610b96188446687cd1196229c1e3845d089e233a4c2c7a50ec5260e38d89818f4a1c1a4bfc1e30aae0a9410d809b0c2125f63c387890e3d25ee07c88ce92f3001403a86870f261aa2346c2ad055621e41af885e8d170014346868a92ef1c044bac7750ec125ce15582c092e31a8c390496f81ce0b3a4b6c467119925ae03b807906d125a600283d30d161e04399496788ba23324b2c219043606dc10149638d3a1bfa4b0c6350c8503a62c285010a8218b43c187850d4a1a6c383875d0f2e146c28c86430c8e072c0e186170c6218cc1f682cf07a603a439c8697800a1a6434b495f8c862576316895b8f2e25663cc878492af1e144aac7990df9254e29e8951853218224a7c7830f0e1a9434e87070e3e0b341ba837703de022c4a6c075050e1a9c3c886f092930c2c178824c928b121c468848f0ffe11fc4a286710f9a232c4a4894b129a1344040841f09fd253633886649297067c0c78080929319c44a3c5cf0cc525163e688cb06ca0d9c040829f0c8a11fc24784870ffe2344338819f083e13ec32f860c928715040ff88d49283074c0f08018927f15540ff8218927b0f8c00c49399272118449dc46b119d24e6483846311a124de47c846111f524d6499891d0a8a247a499c5490a822492498c86b0a9221ba497c28306e9) (q (ReplayFast.packedGroup 6 0x2e421a81bf0c3a143c46985950a460ed4030802b029a08fe54c8108828b11a422e88cf055618f42178b0708fe05143ff8ae70c5e28c446d414585fe11a445387cd11960514145829b13de08fa0a2c4691196229c4c9822b028a2cac123856d0b2216540df88d711a6152431682c30f0a10f4260c7990eba148225fc4c1097e26e2595c993045609340a2c30b02891b561e986990da92ca633985cb0c112c9e03a86a70f221b32592c59d04f928c633a834f14612c8e03c807706dd2b9e0618ae6946b19d451a4b2194061e5c3d087990e461e143828a810186263a36cc00f008e001c02280e5021112ce317864487bb073c36f87930db10f561ea83dd09652af6073810a847f020409082f7045208fc55e814c8d5b1dac3564b1f844e0bda25ac4670969294e5298a02963b01740a64b1b8b4618321ddc39b07752c6622e8828962f04cc2594b158b8e16443064b13865625ba588c62d161f1e3c391870512e505160a282f8961b03cc22943df8c5a1e1c3c4879b0c8d09f60ef852282970f7c13e8af7154211fc31786450f421c8c38287970f321e143ca87a50e0e08cc217863d05760a8c234846711961f344688b070cfa0e3c1c6814b0656217c1558ab70c5a0b340df853d03d6084a0a5c2a3034e0d241a88353064e02040a5841f15f52c2e0fd82d895bf18bc56f4b0986920c9a583c199034e12c213ec27d068b11a446b427d87be11fc2c086470f2a1e5c3d287990f461dc41a2845d04f92c162a2854d11a909f62c0846908ce236c3e588c904fa23521a2c5810c8e1e8439187050f2a1e94383852508ba11a423388db11261f2c45288cf11a2069c578885f05562adc16081c7038202e405e800502161a1c0738793059e0b4436f834503e51cf619586b18b6619521e6c477089d09f631785b70a8a194c32a85e90bd605a4047827d00ea1ac438c87530e7a130c1e684169393011c02289c896070d4c1a8808096030c043fa4aff8542278a57cc36506ce0202578c1ff152d0f7e57483df0cea2bda1efcaf115d20f7c23482330c7a0aec57c889295fb02e41604af989e20fd415080550e2e0e3c088834f02920c9a1fac3f515eb10342124af195d208cc57b81a715e20a84147845d09fa104426684d10fae0202578c63d0576069c1c6838f069e0c9c0a58afb15ea104427e43df95d208cc31e82bb0ce22bdc1518af9034e0e341c7834f064e12a40a58afb15ea104c1ef860d15e216ba57dc05501452be615186710c7a0aec206841f09e22bd61c6838f069e0d5c1ac83270102052457a4af788d2224a574c46715d12bc633982a3071e05245788af5808e01140834af18ce60a8c2ab8af1071a0d641ab808115e701540884af1882610343074aef8b0a160448f4aed8056084225ac45d120d12c625a83d909612bae16c81fb010203d416d4ae988d22342573cadf05812b96073845295c70a8c1c64ae18f7e020256fc6ff14a6191256ec0e715b712dc2294ad983a208a41234ad783a207e411481bc95ab07f42e6853495a70b5410c4ad18c5e195a567c05d032e055a566c7910d0a0012393c7810e4d2b2e12b82cc9593172c2994ac7852a0e1a562c6351587122c32247398e720f4a560c56d0c8d2afe15582d093cf0b7416d827313cd2af606980c900312aee3b0851a957314142838968956f0aac15f4aa787462a9a55ac3bf0a5d280614d828b01011d865008760956715e43214ab188c62442557c6a900e92ab61df8aab8a0214aa554c175026103f607e82dc8e671ccc1e94aa78a021462552c0f908a92a6605a8a9895470cac16c4aa188d2236a54fc9f314b52a7607c82da8e9301540874105820a084239ac1f705b11a463a483d30d221cd254dc06704a108c613681bb04612a660b88130846b064c11a4a9781f20b7254ac2830b022a42549c55304252a4631a832d0c862a3e4c48374951b00fc02082d09517195c50e86449513146c543c6130c85255e4ab82be950b02cc23c812c8e2f068c150838c868f01d41a386ad0ed61c5a541c09d01011ace00280c70d0a1e4435941d983d2076400c4a818c5a1ffc2a5880b08d229fe312880494fb03dc2294a7b8b8a14ca53cc0f5010129de33e81a709fd29d60be837694e716cc29a4a71837e0afa537c33906e929b60fc85348ec71d8c3874a6b8f461e9437d4a6993021e52533c29101012996312880a94c7172c0ff853494c30a9c149808094bf107c27e4a5d88d21ffa135c09d04d6020252dc2ad057d2966280851a94af18bc3214a55855a0b144c8864294a71e243cd4a518aba158428c4a4f8c760b92526c6170cad1d164bb82be8e87240433b88fa8d4306640cd889a8d3b1e243a146158dfe1c0c34e86a10f361d1430a4a2f852a28ba525c33f059d27fe0d389fe9493185c3224a47946e0204522c12106ba0bd251bc227146d290e1398218948316dc2f441f583ea06f251fc123016d28f639883d294770acc19682e694730c1417a4a3786b60bca51ac4d10cc928ce1b08363010128c62668664945f07441084a2d84520be2515c19b02111a6634c873893df0d2c4f748e788ce239a514c16b1425289e29e862c94270bd417c816f14252896144808094470d7c16d4a2183f60d6c16b4a1f8c42204250ec9af0f29286e1ab83590101286610c81b70435285e1148248942b0a640ef821a9427) (ReplayFast.packedGroup 6 0x1a3e3b5868e8e771dac39d47418f021d92370c7810dc11b6e3c086da8d771e0435d46b58f021ad2395c7810e551a9e3c986a68e7f1e4c51e46878f261a1a34fc7910d3d1b9e3c886e68d5f1e2435746ab8f321aaa388c7990e211cbe3ab872e804f1dd401347378eea1dca30ec77f0c391abe3be861c8d571dec30e45098eb61422216c74108591a9e39f842c87a71cdc1e940758d5e01d234fc6a700e91a4e3558074804f1a7c01340058d260012347c68f000921f632d85650bea136a3d2c34f146912c620584b08f470e6455c407f80fe28a213ec55304f91e1e2a08a588ef30acc52547238aae28522edc54b128507c602081f083e701040f9442d872e10b2284c3990a11170e20585c28b83102c2e044c588121312261c40909850eb61c983ac8787010c1e143c180860f0220bc405082d03b601f80ec8847155456a441386be19a2135c41304d50ed61cd83b4881b10342114421881a1082080c04702011766136899c8baf104c2eb42038092080a25ac4b5126d136620884d8876f0e6c1db43b987360ee226dc4130bb1135e20884da878f104426b43c5873a0f12161c4130bb507661ce83c68287050c54241b995ee05140dc81d905851c5654e88ce8e1f0d54339838c8e0f0d54382c67507190b0e233845d0586123c590887d11062204382888d0c5e1cc4155885701f20b6c087805516051c1633a84cd09f10b0e54087f70f1e2c84391843b0e0a263a0ecc14503b22bdc17f870f03722bdc38a846910be18bc17f82ab0e622a043c187a50e0e0aac1c2832b13de0b34167805503d6039c10c8211020e14f416146ad8d5a01d2398c48f15cd1c5657b82ff08d20e141a788da8e1f0d241c246878d0e001237fc7a50bbe26fa37ec22705e51a6602882108c031c443cc87a6898308742b68248849b02e40a841b9828a06e40ecc411081a13dc47341b995ee0c5c0a2863d049a0e3c1c2834906a20d4c581805d159e054c06480d302620f641f283e103720064260867d0b56076412381bb00aa28ba260caf7049a0c5c1c28b0300ba0d441a4814502a60d4c56780c902620f940dc8355071e18f433f860115f5093657b8317049a0e12161c0b9037e0b0a212c5b30a59093657b814504990f8e50181130f420b9c1c1c7230e2909361f18a1b07060cac18b838f15d219f434c824d01720544089817306de09bc12481bf03be10941568635087f0b9c39882be884b223444488850af215243168a990f0a10fc260424d862e0e0c1f18a1b071e2ba433e86990c7a0934033842504de09240df81df0e1e0ab431a898f14aa1bec37e86ff08d21e943cc87890ef21e143cd862d140610c430e850d11a51c3e42b8889110a152416146998c7a0934033832b0ada091434c80b902a2044c0b9836f04e6084c29e862d0f061e1c3d287890e1e1e6c3d182ad0c6a0b9a3d1ca5711191a6634c8425810205ec21284f68d330cac1298273042614f431687830f1e1e9439187070f461c144c78857111a21dc3de887b11120aac16182cd0c5e195454c81af0b6a16dc241848d03e60f4c34c86e4849b054c0ab824d02e602cc1b7813104de0f641f283e1048e07642d5424d82a609340b9826f06dd0f8e1c1831700f201dc02e8acf06de054c064813107b20f941f181b88e631bec37ac7a50e1d0f8e57d838f0c0219d42104383862e18f44f7805d159e0e0c0a980c901a6252457d8ad903be0e3c30083f700320f8c2d5409d813a27a2374c29714491b0e30c851a8d0b00140e786850f221b5a354c12305e903ae3d280ea89e70a7c146808089d708a417944b187a6170439887930ed10f564d7878287070c2c0a982f1048d052e37a876b0da105160a5814507aa206c1c184b109d513be029810e89d7206c41287b305422baa258c8250f660a845814383870618f421784b1104a1ecc27584ef09e610045818aea8803015457d8111080200b403644eb870610bc31e82bb160e0e34584838e87071b0c374838308fe04cc27588250f66207c150828f0d52020406480d301ea27b2374c47f026613ac217863d160e0e140a4810b01f22c62361c47f026613ac217863d160e0e341c481490f66209431e842f160e1aa6150828f010203d4083820905ad13ae41287b310461ec4195835506922c0c41a8819010618bc1568a030f2a1e9438787a3149e0b9c32a8ad10ac6097c0b2847500ea1aa43c986c30dd2046c001822487ab05145988af7052a0f5222bc0ff05b50f5631e842f07aa12c45838b39071a13ac15d842f0db211a422e88a7119e2bc407c83c708ad2ce615d842f0c7a2c1c36c83d5160618f42178b0700aa11a422e897b92f6043a59bc5cf0c192cd60ff82dc966305145748af7052a2cc2228c0f908a12cce023804905ad2b8643e8ae096630c5c0d0838506560c5c0d0847f16620ab431a8a030f2a1e843d287230e1e1c14173898f022602e40a6805d0222042c02280f9160611744714b3186921482597c30b165b08ac1794a5394a61bfa595c5c70cc52a66317862d12b61902523c30b148d28c62ce8522828b052c0a2899388d220823cbc055020d1d762ab86108a4311a443c4145828a0a2e234885e828b18f42178af7160e2ba423f82ab08d2232c453814510f218d45018b210f2a1e5c3d084a909360c5c4c987a50f321c8c3bc87850e0a18b44c782bf0a7a))) (q (q (ReplayFast.packedGroup 6 0x22325ddc32b10f2152c316878313022ee442b833705a2118c0764ae18c5a1e3c4c389710f7a21dc16087ef0556215c0ff87bd10f62eec19582dd04220ddc07a805502fe060c57082530d252e962a58ba511162ef45df8bc18f1e18b25dfc971130e0dd4160832b17752ef60e481cd038a1ef443b887b01761a2c316878f0f0a25c44bf837b0fa604ec2ba8b890f252eee1558857177307fc16c4bb788d221fa5d2c46917490f0e1e584630785282e3358a0a8a1f143c5dac54b10f1143e287888b0c3218b43c78987058214460618ba48a1f184c28786430a1a14445da450f8c321e843cd8987135a0afc287862c976b1864316878f0f0a261c4ca897f057e144c5c04bb3838a07343f78687176302ec1604baf857e186428e4bad838a1a2a5d5c1c9050d2ea62e28534974f0ce442b4ba58c4221fa5d1c54d10f12e862ce81df04fa0944018862507fa0ed25cfc199071d15462a88ac897032e043214b9d899a19c43304a1d8b9619840bd86629187287432a46f1866a0cdc4b2869f0de2230c240848916f21ce41438b9b8c6215dc32148c38d3e1bc432286470c6218cc46189b90b120a1a5ccc57914ad2e5e14288c38afe230a5cac3f307692e4e32a89a905a52e464ca8518971f035c2214b8d8332035c0854b8b89022e263198644970f15fc3234b858c8a190c1f884810e652e0e1ba837b16c60cd40c389b896e726545b94b818c2614625bfc6c3057d2df62ba873296f70cec19e89b896ef15c45bb4b7984fe230c4dc8b778c62190a5bac53f0b6e2aaa556c5b715592dce1cf851896e328f4309852a96db18dc5b64b6f867609fc1bc4b6d8c7226e25b5c18509cd2d3e2be85ea93c72dac5a78b03031a278c1c34b6b833a2da6150838e96cf07241634b6581d61bea5b1c33703020dda136c17d022108be136822e96c3030c5b0422f837608ba533c2a514cd2d8619c87fc96bf0aac19c82ce96bb1a241604b5b8942106427f4b59892e132427c4a798c2e1952100cb0305b20b6c1008a78963710a42158968883b0ad415b8686853f0a7c20e8b1a96af133422749b7936e191a4daca57136a17aa5aac29d06220e3a5a9c2e7015e2d4617282e70abe046c3648738969f2c0c1c44b4591ca2d125a6c4b715a12d261988b4906ed033e06f80cf0f212d2e31a86a49693056c1734b4784b612c23b3c5c70cc1162e19f865487a7162c1e98766968b1f6445889b88d23247c48986711245124e34884929687058c1734b419012033c06f8788957b12342bf8640944b2a343dc497d880a102c2f448f592fa0dd2478c38f157a0e222bdc57b0e7d237e47a8017001a00543c047af91be1eba475c5a511d516a62d085a911e116962cc85a511e323c400b800d002a0062475c91f11d6167c00b800d14492cfe1958662967b1fbc3994b3b855a0b9a190c18506ed0c5618a83210ff12ce6202840b0bdd2cc63a584c2950b18ec0b38a849643057c0b086569633102c204865296130e5c1cc80ea897b18ec25e8a84960f18ec1a085bb0ca92b9e0f382c895ab0ccc32b4a4b8666292a4d2c9a506ed2af61a98a60957316dc329456f8b6a15bc2f54a858686195a52cc9db057d1ebe00687ae94ab16cc33149ed8262053a44ac89513d925260068948942b0cec19e8692908b211450a486390c6005c00680150efd292e31d8a3d8b6e195251ac5010a5d28be2d0864c94532094418859f13af00344eb4a25802a1d9250ac017002a00343bd49ed802e0054006877c849b044c12649e98d921d4a4eec5630ddb0014376822493af005400b8756937f02bc08d89dd01d926764d786549293005c00a876a8f5f005c3d74943843e25e249bc5d10a6505c60b880b50201239e185805d048d231e20f867109fd230e13f8571137122fe20f86710c2122ee0f58abd05a122de31787830f1e1e144d7897112fe2b441bb83750c8a058423784c3011622ce4b28752915f17442b548ab89fe197427b48a784520744448c1f7037921f606680f101de041c51080550101217617f85ab852a0e121d9c3b3006e16ac128483f965a005240fc0b305e91ff615587c70582255438442fb86be0bea120c243048200e23f7c2af05621a2a3f3c05101451f6e094849713ad03be0778127016d1f4e3238643090a124431887328f8f0aac16747c385560b323d9c8df045208ac00687af802a1e423ccc03100d11e4e566868b0dae1ccc2c181ce80ff18d452a407b80f601fa00cc7e700311e263ed87888f031fac3c0477f8f761dfa3bec7c30ef91dee3db877a8f231f4c45547758fae1dd23b9c7e30ee51dae3d7876a8ecb1f7c3b2475b8fde1d6a3abc7b30ead1d463e687508e3300ec38c439d80960e721c8c7c90721176613b887c87cf01242ec43c5881e0f120ecc40f03b10f0e20383c28783101c1e043c3872a0f0a1e0c3950781005e00b83e6801b00341f34015802a0f9a00cc8bf00311e2645980188f03230c00c477f90ba00623bec89100311dee41f80188eeb22bc00c4773917600623b5c7fd00311d9645b80188eb7231c00c4757903e00623a8c8a700311c663e3801887c30f8400c439d873a00621c8c39100310f5e1eb801887370e6c00c46f98e321be2372c7190dc91b2638c86c88d831c6436043d38ea20f4a03ac75100e900163a880048da71d4436946c78ea21b1a3a7c7510e9d) (ReplayFast.packedGroup 6 0x31662568c58973b172c5ce4c61802e1d4262fc5cf010131760ec844e983f0e7c60f4c5b8c3e240a60fc47f0885103e2078c1e95ff103c57f4c01881e3002122c40f048905ae207816a9577103c55d4457881e115a4f1c40f13c51efe20787be8403103c1004a67881e299a478c40f11e10036207800c802b103c00a483f881e20fa43ec40f10f928062078a00802f103c00b4b03881e2c0a04ec40f01392be62078af89467103c5194a1b881e286a575c40f15d513ce20784f2928f103c4a34a61881e298211ac40f0469284e2078a12948f103c52349ef881e27ba040c40f0101252e207894a88f305340ab84790261315e2d38c5698b303841d7c3af0885315e0f483b10a452b7e56f82be98ab126c23e4a5994b20dea629c33306ed31461968374989f06642d54c4d8af215244ad4c4b852a06e2624c5e706e9311e37a897112fe0b9c1ba8b490c8a11cc4eb4c458d56141c0e74979835e25e206fc0df00c20552621c57f188312443234c3f8af2256a61ec5810c85304e60982c691c70acc16648cb80c2034c0ab440f9196118c20788e2987703c416e4c3989560c3c3264c37865a0c8261ac1c512d130ce19583749863061c4b24c0583ba301260bc1db059110461598c16881f103c208844e946b18d44af43c98a320f2451a4c2f814e0b42616c281137105662a0815898570aac19c82cc9853155c1094c0d981a1c023a2c7450a3505660ac8786984f29bc4c48a56984b02e422149998566266460b4c238e221c22610c54502b22efa60fcbdf17ca02024edc9db12e53076380896312ea1e6c54446e98f4e1952122c30b04520914374812105f1306e30c82cc95b32b7432b4a2d8af22a62122c30b048a13aa4abc62d0556255a4adc95b0c591ba600886e915b109161148011145a0c2c033805d002e27bc51982f902e6291c1b681bd04ee09142b54c1990a228f44274c17867e0b3260ac95512fe29241604c13817e1fba516c30b024a28b2608c34f05e5303e30783f70c1130364ba878698170ab43c1878f0f0a1bd44c3897f05d20afc11c86429787258c5e14c098b1e1932603c5c70ccd301603082509807195c132865298030e3c1c482a714352ffe1518b9f0cfa21a45fec46b10bd2fee113824697f3049417a4bf792460ce44354bf58b062fce2448646974318bc5d88a570c8a160c24089b896f3166c2c688de964f2c9c0c44b1b86160bd2556c5cf0c1129ce0f58a72954f168c2c888de945304940aa49e7845616442e2856a88fb049423e43b3875e0eca43ec00f10f916c614c8ba08b5b16b41ed85b093af0a145bc47bf8aaa1efa1d9c03107650e861c983a0897f102425f472587261c924a4c3971635251e5ed89e68d33154c4a445a98a7e2ab22d2c2970d31150e2a18aa68b2f19cc4a340e38b2e28a203dc07700f5033e07180ce8b2f165c2d445938b261692412c82513ad03be06680ee8a630124298479987fa1e620ecc04b03b12fc6185815702a20184091875a97df08ac17c4bed865a1ff228ec9910c8d040603b80550202043a1d2c3a5039a14725f5c3f315e92fa628085430a3517b6046808b0bd92f9e0ff853894830d2416c469983ba1a6229cc5530a7127862be8bbf13c229021e2c04b0789115e581845701012f960fd835b05b12efe0e4857d177d2b1e18c8ac6946b150c51a4be38616048c0aa4ab58a86140455a4be197622e121d0c3a1074a25a25efc2dd02ee0b625eec35f0cc52f6e023804905b90aa61098ac305512f660fd836505b100a6109802904312f5e14b805117ab077410d4bd383821a2a5e8c58114ad16fe19d85bf0ca92f3e0f2821a936b14fc2bc89b4979b226414188289797225c14188269793227c141882e978f2274141882c978b1be439c4bc38f36281a4a3c357128d2efe280853f0a352ef618e82c8976b061c1b982e5036209544bc45318a620762545c4b715152b0e1098099042d2a0e3178ac2929307940ea839d0a71200e401894882d705ac54141bd84de09cc0de4bb18c6215d43214b89873e110a5bec5b70a592aee150828f1606020416fc0f505bd27fe07889d88a1f143c441846b10f121ee55d8a068a1f143c5da862c8a1f1ef443b887b0f1e1e144c3897f0a1e222c56681c5039a27fc16080bb0d161f4c2c185750e6612162428b8893ff185c52487ef13fd2b3616382bf017602fc30b82af14921a2c4ffc643090a12445be45118392161415f86170c85143e28788750f1e261c4ff88190392144416349ff86320a544ff4725959a1c941d6495b92b6295a4acc9590a352e9e195845d153a2202570c0f5021d14d62e5853482db04440b6810c8f7f07fc10c8111021a05b4533450f8a1e21e42a587bf08d211ac43f88830d120afc16380b90c5a1e144ca897f0a3a0e7c221847f0946292444547bf90f2152c3df8ae10a4a07645d8846b110618b4231878f110225c45528b57174e0dd25ddc6e10d252ec60e681c50a96143c3de887710f6118c235888111062a945ab8857111a0ce431687830f1e26144b8898706ee05fc0c18ba50d261a2c3f78bb0974b096c12b852c95c307340e281bf10f2152c3de887710f6221c5d282790c5a1e0c3c7898112e22b8405d82bd000a1a3c34386e30d7a2eec1bb817f03062abc13f825711121f0c2aa885703fe084a5ddc88704b207cc5dd4ba7974e)) (q (ReplayFast.packedGroup 6 0x34dc4af4d4d96662baa6a5c45d1a932a7416c81ff1215022638d871f135e26b432a85df0c5900661228018807b00f40444d47891a160c3204d458bce295a6a1c45b109135062d38595108934fe06987648dbf1cfc36f81f29a2b25c44c3837506ee0a1413f8d1498c300540068c609a7b12ac191864c9a770bc40a64d3982c22c9a00cc15102ae048c03080189a4f0c2c6934d378bc20dd269ac2e51a6706d40f94d3187260e6428c4d2f848a055c0a8806102461dea694c1231a520542696c061029d34ae01287ee886f25cc21b86449a53126c2548bee823f057427040fb81f6047c05b4b4f85062d3a693cacf193d32a60648ca899a303e44a38aa513f6334267dc18319f534960ec8451119d25e60ed8978872b0e541cc852a9a47120c32249b58b6e26d2690ca9d08ba243a3abc1db03a607843ab41bb93622ccc16480d501b20b6c16c82f505e603d40dd83e10259347e327837101f929ce4c089af082229cc32a4d1d80620ed25c9c25704b62e4a68bc59d0c21344e5ef8a67042133d61cc83930a3e22d2672c2610a5930b65cd8c2c967b25fc5cd8b3c977b123c67a4b3d92aa30541608483167926a639383ac92f303545de40fd81fa339228ec99f0b0a14723d1cb63173630b45c144e180421f1c05384e08c3b188448244e186ea0ddc3e1808b04ae25e207ec4e11a2603f4294c629109503f668984e11a2e246444d80fd0c3a21a2225c62f067226044d785290f8e112c568461d8f461bec3c18795156e18b452b85150c391e8e1558339130226bc3e38ad115ba1124483461d8c4a244a282c62f05561cc419c85050a521bec38d8795156e25cc4d48a570966008405e8483091a1e4c3d181af0c3a1c34615452985560ce44c089af01d614a46154d1b8df61e544b9843b096526a619c8377197a057459089a916bd34661bb808b04b62c845934d178c42344a68ac17f17652dc62db8985135e2dc2689c4e115d134460618b2689c313844d24bc39786267a687c69708592696235889289c3341c31480fd1a1a138442989a5106d334e235884089c3341c07e8d0d17fa0ce423588d909c22742664c46b11b113863178cc909c218b452b84b30a2a138c26f8cd29a1b18846834bb3955e1a4c5d980c6934b18bc19c84e10c8a137c27189a515a113863ca87a1135e25c42708ad09a170aac3984d0980a60432683c46719252aae2a08aaa9a0b09141b6877a8813102c204865897f70a245fd4d03930226bc56c87c699fb0bcc67e82f89a03187c4164add930226bc1678add15a133fe0c2848b19e9337e2db8cde95cb1c2457287c6945f0c8c5174cfd82e604b2573c0d915cd127e2c787ae86db0c3c06481230d520be4115822706da05340a88067093e00525f7c12317de005253cc25704b629e41664a1783ae285a4edc0c313b60dda67dc28106f133e613182cc99ef030c4b94c31830230c267ac98b096533ce01f804105a52566309895899e300c41db4cef83ce1e421b6c16f06d933b60468b2699d70054006875099d320b41d1882099cf0ce4199885693ef0e8c4fb4ce59236338e23588da99c30abc15886b299bf26144d7852d0c262ae266ec0cb01e2043266dc0cd01b61e2266cc62115d32ba447d40fd99b22f6c07e893899b3326c49c4c858af2257a506c1ff0aa61a6450640fd83fe03e455280fd190a27ec639839c808b01140864cd7877e233266ac0f1019204323a2c6170c261d12669c3770e361c744d78955149a0afa668c0cb01b20e725dac78f130e263c5da8a5a996b048465a494781f204340858097128d333e1578ccd87de1c922b3c56718c9332e30f888499931e0c3c789af12e2195c270c4e106ed331e3b485c2998b0744108828919870a5c0404cc1897e2ae265fc1fb042132f61bb8375011609ec5934cb781a632da65dc35d13d532e634386df03e132de0648788991f074c0f0877495ab014c0698ad4976b008415683330c761e0c3c786f512e20b9c6298bb506e931e602a8c8e95ab041c374c18b18f1194630986510a5916f631d8ad48a0b14142de86ab0dd132d60c5814c811302245934cb3901a0efc3ff4cb1801e048c58e8080995f167c4224cad83062592655c40f01e216943bd4ca981a61dea653c5491099329605386b2994705fc0c186929827167448940c798260afa000c001018d3286030879096a7035c5a94c03980612c43294c9f97b6291a64ec0c901a61dd25a9c0c901a61e4251fc0f1147d0ec61d8803896872d0c5a94c9b83b22a9264cc46910c9325e38b845e992b11a447c4c9388d623325dac0a91769324617982f5044e04840404c8f832e0422646c1ff157511e602e8478991713543324c8983fe2aec10c4c8789a619a2642c1ff05ad320e0d18191010125462aa89509903134c3304c7f8216044407b8055010131f63e588a51192234c5d6869298f70cd413f837498f3065c0404c77801a005400b876498eb03dc1b444af895e2e3a36ac6070143028430444658daa062222fcbdb15f22baa22cc45f08b21194467445f91f2117c466404f809e04425dac181176931ce02984ef021a02740198210968f15745a34c7192fe12ca637c279042531b61e2853a98d715542e5853693c70c6c4f14c6998d2247c2a588d698d315342a488d298cf0c3c17a4c65801a005400b877498c7005400b800d0ee5) (ReplayFast.packedGroup 6 0x10d454286e30d2a0b9c05780ec886b0acc31d8d3508210aa62ee808905521c7438f8955135a11a41eb862319ee21021ebc01d18910aa600e85dd0b5232cc061837506ee05fc15487ab0f52261c4d6897318910aa613f82850186007468f84dd0bba16a420482a90bc6196432a86170c720b0437d845d1302130c51288b28553030c00e85dd0b520224316878f130e25cc42d87b91a2a187c435411b930216dc2268a3c803b17742d4801d05520f5c38d871d0e3e1bd44d78955196626b405e8ba30c5a18ec1568a5b1496263c21a85490cae195417282e70d5e16d40d8816508ea046c363850887c3152466543d78bba02242f285dd0b52347c26e801d05520f841ba827f06ee05f449780890c5a1e0c3c786f5135e261c22d83d709560c8c290863b055a09364c7824d05cd0f5e20487ad07ae1fda22dc40910321ec41eb43e1855217742d480890c4620e41f084478a92356a1f0c63b0bba18b43c189af0caa30642d981ff152e31b21ebc63b19510aa600e85dd0b52022468f83d70e3e26b4540862d03360c3c522853d0a8a0f8422382a917b62f9405c8af301010f8667685490a9a1b74410439581a61dca0b0c4090b6e28f42f785eb072a196431b863907d602340b0846487af1774044801d0b5232cc4978ced0576347c26e842f06ea0ddc13f85e502fa18b43c1878f130a26bc4c38b71167212ac5228cf1048a28dc56781ff1a4e2f6c16e840f0b4a032407c875107c20f5c49e845b18c92b3e20487e10fc631cc0408a4d15fa2b3a678c37506e220bc0ff82dd01f2358259ccced0fe22ce436c880d15ae28dc1ae808103fe169416e80f10ed52dc62ee85a90c5a1e0c4d78409130a16dc51e8b710cb201043284ced861e0c343f846018c022d22662ccd1119d00762ee8089003a17942ee80890c5a1e3c4c38cb30186263c2878cca996717740448cb18c4624c2655cb071953195c639c37706ea022c69c4c2d84f630b2605c635181530065ed8d1280330c2c00c4405880a33b25fbc30b1a5d2fc61858cb097df001c639440f97b6103a5d3c24517e1278629f89e096fb0c2c6944ad5800e2b525bcc01119892dd63398c00947f034451f4a17860a285a5afc30b17dd037e18e80de9667068c3cb4aa781aa32a2523c311182d28562d08aa68b3316645bc472d87fa33c236ecd550956091430f86dd148e2b3c0648d3e8dbb003c6ac401d803a02242f2c61f18d10aa61b88233125e1c746a5895506ba0d6c5ed82c7010208d40df805505520b5408744479a3e11746a5835d06b62f6c040823500aa043c07c86231091007604485a90266347c21783710c5a1e0c3c787850f1a26bc4b88987132a1cbc204837506ee09e4141828504fe05f40bf84470576030c36c82c7058206fc30b8a3d0caa16cc2f085e5142a0c3451b801d16661f841ae81ff01020f0e02a8210803b261c06182c1055e0b1c4b8837702fe0dd413f8285050601d44b28ca30dba1cb45ba81cf003a187c45a8b5f0786234a5bacd311a2928563d8881d17922ecc0ff89ab1059111e3118447102924c62348840888f18b43c189af130a137445387b70c3e213422381ff19560b72223c4090f6a1ab43a6884f183216dc5ba86390cb2111c26145a98112347c26e864f06560ccc19c833b067a28542d4885710c21ee43fa84ab03360c3c624878f0f1625c439b8ba7102e2df430f8930974f1aa4275877f91961dfa5bec28306f633b42f8857d17ed16a62d48333174d16a650a832b011216a45dc8b048b530cac59985a896732ee454e880d100e35546598b7496672a745be45a98c5a1e2c39b878f12e21e0c4c2832b067a0cec68f8a9d16662ee46af8b390506355c6ae86a91ac6229c30f8a47159e034c64e87730eca16a43a84d6386e2358622e8bcc967313745998b3906f62c9c575c08315d5357e1878d5d88ba201a6adc61f1099356600387649aaf12ac25384990fe22cb44014d558c3e202a05ec0bd05620b0250ac33901122854311883718921e3c4b889871a560ce43dc885b10c20cf419d864f17662fde30f8bf697472e8c3164a159aaa0cac54e8bb91ab21e3c4b88b7d1a5628525bec45d0fa928561958bb91ab21e0c4d780c30f1e261c160861716320abc4c2833b0672285437081f11aae030c160861908ba2df44854d598c5a355e22e854512153556044832b153a28263118a0881ff011c07f80809a570a14688c18306f53246078810e96bf031c69582c0823f1e0c3c7898112e2261c5af837712e6047c55b4bd18c5a2dee2a688d896e3347c26e85b70a8a18b43c1878f135e25c44c386550cb20dd41bb861702c20a1413f8d11058102260448ab988d22362226c65916e2185c31c82cf089a130a45bc62f0f0626bc32a878f12e2347c26e845d06ea096c45b4089868a18bc55c8088957b0a240404ab986720ccc195862f1572215c430885b0f721eec6aa86a517a22af45bb84b30fea205c241830b16f6020c6484d5586722ae43cd89ad189318b42a6885e95730cf41958c491572352a6a9cbb911712ae6259848316ee18bc55e8d1f09ba16dc2a2862d0f0626144d7839516322ae439f874b1aa311742614c498f3626b431685451a95022669b8d510c8602246244d518f2a1e844d789711a9f19542f18374951f0a0c5478bd09a6f18bc3168783135e1954316878f12e2)))) (q (q (ReplayFast.packedGroup 6 0x1ed445b87b70c5a14f42a0845d088311346a4430f81c60c3c490862f0d4a11743ca8909135e03e456d8656861f0c3c234844111b10c3e09f893081c7038c195833910022192071c33905160ccc29080e3037711a446940e38376188c00e832b1a3e186c187872f0c5a1e144ca878f130e007468f85170cee19340e48ced1aae038a326c2c7087a2eba071cced181219342d080e317f21fc2187c8510fe619dc255830f18722fe46048cae8c370cac397862d0f1e261c19d833d0c3611a446488a50f961f345758bb28c3721041958a9d1a85145e23486ce83770ce430d8865120623f468f81bb08fe0cac28b869d8c5a31c43c2461b86720a2c195861b08ba2a74484461b9a3e06ec23f832b0e5e18b43c2897f09663482220c62f0d4a123c06184408a2f15045dc88fe88831cc43d0879b0c36261c34e89ad058e110428b862c90c3161450381c90f421e6c4c3875f133e0b1c30c843d0a3d06ee0dd882391a611a447e41bb8672075c19581bb1003233454e87bf88c623e20ddc1bb0f7e0ccc2908ab906561cbc316878512fe26543c789870f0626bc4c2801d067a18bc5d88a5709661a946a38483100202f422e862f163213744118d5316321cfc5988c0290471cbc28080430e2a14044fb83a5038a1e4c54e88ac900320543f9819b048a2a9c5fb47bf86720cac39d877f0a961cbc42f477f8c5a1e144bf8a0715711cbe2a0854b177223520ddc3390376075e64c885e83771cbc199832b027e21fc4138305136206ec0eb8cee8e5f0ce439d813f10be1cbc438473b92062334397c62f0b0a152c4af46e588c6233236ec6190a3d1b46417824516be1dca367c8cd003a235a363ca5709660fc42378b468d8b12042bbc5890aee1ce2353c41f09ed1a560e4853a8c73017469d88e68c6f1e9c568460189861a9c3a540e181c2055a2f2c1c5039a07244aa897f0582295c5d8848505621e4a068c0d101c21e222ddc9af130218ec56c87788b531cb4221457b867233fa2b7c6fb12aa26bc5a68ae48ac3230c52b453b8b0a21ea284c245019d116e0c98ae0889b0d741ad8a67046a020402a8ad3021d00de01b839a888f1c7438487a714de0ddc3e1808b04ae0de221bc2ab0c5e2b7437d8795086d105e24d84a900190f862d08d3c87af145452b404f81b6013a1e5c4ad093a2d7a1b6c1ff0f7e015420742a99502117423480d5128e233a126c5470a82234a09fc45d08d23312021c043008214ba060c2b313021bd44d78411149e19541318563086a1704372876e803f18bc68f84dd003a2ef424786a502fe060c3ca87a10f3626bc4b886a30d3a195432b8a6f04b61ab403a8aaf0e9a1b143b685c107a215842618427129e0adc20e811d0182110400f813e82c3160c28c411b81f2243a038c1230ee500f63548772803b17742d4803d003a1c6c38f89810dea26bc4d6845d0c5a0f5c2348545089a21e200ec03d0552007468f84dd0bba16a40448161095624bc1b6819b0236188c038844705560f8431d841718f60f2c3d586fb0706093220bc63b1a9d01c62ee80890b52347c26e82a9007a18b43c1878b135e1cdc204861f082e01c4039827f160e2dbc2dd818910ee221432a85eb0d9e15bc2bd44179a3e17742d4811b09ba0aa43168783079726bc204898119e60dd41bb828506f31194593411b8bba16a468f84dd003a0aa401e87b910c20f5c08d885686db0c8c1ba8377104620643d88817050a09fc159863b164e180422d416190021eb454087f702371e0c31d89af195500f62ee8089007a1c7c4d685e50c5900f63278d1f0bba02242d4801d06e218e40cd84ab061e00f42a4892f0c6e340201ec5dd011218e468f86950c9e16a400e82a909ba0dc431687830f0a26044d7899519e61024497803d050a09fc0b087c71856039c1bc836d048a187c36387650236059c32b86590c26178428c83a30ea10de60f5862d0f0626043e38785132a26bc1bc81670cae196430985b30b6e178441789ab19d214645e343798c5a1e0c4c087c7135e1024679811a82c3066c3118508807b17742d48d1f09ba0aa434a8639125e18b43c189af0f161cdc4c0837908ca00f403885bb031217ac2f786d107d61cec2348416807b17742d48d1f09ba0aa43278089003a18b43c587370f0626144d781610d2a2604232840919e61e34397819b06e2101401e85ef0b66187c31185090f8e30ac07381eb07960db412286c7073a14ec3b946c780a6034c51543cb905e14ec1de882119d20f2a31cc5dd01120aa431c85491aa918e634a8d1f0bba02242d482a915021e0c4c086230fe630ac3e384dd0c720a1413f8d5515021e144ca8783135e1eb4400811b02ce195c32c86130bc214641d187fe823726bc08d46398d2a347c2ee80890b520aa454087831302188c3f98c2b03d61e2c39b89af0ff6200426e837908ca187c405856f0c721374540878b0e6e1e0c4c289af02c2203430f880b130211943c6872f0f5a2004202803d0bde16cc29d83bd0ffe0e8c1e5411b80ea259435686e30ea61af408d81f300061174076463980e216ec0c486550bd61b3c2bdc6390af51a563278d1f0bba02242d4801d05520dc43fa83d7033612ac187878f12e224bc40b836d048a1dfa31bc36d048a187c46587648a131fcc40a84ab1a0a034c5fb446582ba2c8430b82ce889b0acc31d8779160e) (q (ReplayFast.packedGroup 6 0x1dd2218c48d086108be2b4822e886316243234427891a2e1a20bc6331a4510264a682870f8a2f1215ccb190c5e23ca110c2b90442293a1fec2630ca90f860948802879f2f8c0338b5e874f0ff468e401f85a6007a187c2ad16ca263a044c2450ee5007e55c801f061e02240018d1f08ba11a44678821074e21e41e784690f96232400e88a5116e1174467862f09ba0ab43988a8103360f8442f84371a36141406043e181f227ec08584ef01921d421d3c003079e347c00185570f9a0e9c42f87cb1192229445b862f09ba10dc68585051502235418585b0874f113454e401f95720c3c0018d1f09ba007c23483e1074d007e1f0845d08d2233c3e588a501f2334459a88411a4a007c25b863687c311a446443a790be0e9c1e7c62710810e9e3178d0b0556346c584898119e6111c00fc955003d0de622e836d88d2233a187c33906561174234871510bd0b4e30f8002856b038c06281c7058d038e34587ef03820afa00fc97f14ae12cc2c4843b058e071c59e40038006007c4028d1f056a12ac26e82d3104e038c4808743145d038e00182d3104e007c40282b50c46211c68f84ab11fa22a43e888dd01c613742a4862d0f061e3c08f89af12e2261c432837504fe31cc32b8a4d0c760b0443f80b91a4d0b4e001801f056a188c42388fd0fa223740718d1f09ba0724466854b0c5a1e0c3c789af12e2261c18742b58006240c317801f11fa038c68f84dd05a604fc15a87830f1e26bc4b8861a85a7000c481801f11fa1f4446e80e31a3e137450387950f4226bc4b88ad118e601cc65e401f8006038c00f88fd11521f4446e82d30c46211c11d862d06da047c432436d91ba1f44454884706f22404099862d0f061e3c4c289af12e2261c1ba837702fa060c0bf86d9129a095c12d86550cb2185c31d86510582143c47f80b906d90de62a48d1517810b4e47e88a90fa22374169884703920de43c782b486f325c44c3837506ee031c13d8ca285a7188c00f413b8a920a0c47a862c80eb188c423401f91fa22a43e888dd1206007c03a884702760ad6316823b8a96233209dc78f0f0a25c44c3897f06ee2b34259813b0bc901d609f88cd0a9618b403a886519a2052e37288f8827f152469b401f8e7623f2001c1bb0006007c09f80e31a3e137411d82b5029618b42a583e0829700743c1878f130226bc4b88cf308120dd41bb808b0296119430b8acb164d0ad600e88bd0fca23bc407883112f2214408f82a88477000c00f813f01c6347c26e82b50cee08ec3168a810a7a15042a5845d033612ac46a84f909fe233c3e684c7099e107c20c808103fa17345d48a6d19d508ee3c18981135e33cc204823a856b000c09f80e3003a347c26e87e511de08ec154cc690c5908ee3c1878f130226bc4b8837708ca32f203ac7830f1e26044d789710475000e00f813f01c611a403a800283130724220400391921f2c31188410556030c4ed8b6112e605fc37d896308ba260438f82cd06ea095c65186bb0dc203b400181f280eb150431687830f1e26bc4b889870c9a145a00fc13f01c6347c00f808909ba01d4154878f12e20622154c77f0c5906261bb88110fd223044798783023e26044d7885308ca32f44bc883280eb007426e862f00ea18b454085410a96062438d871d018225544bf8a07096610ec4b98378831301d422e862d0a8218bc00e837506ee022c154814b0f561e9c386897f0966295c218850d0d560ad415b82d300e62e4c0c480ed0d6e1b32169c08b050e1bcc37b86e10da607cc0c4815d05a50de64208821063a105a0a5c08b0caa2c8412d814a85530dd41bb808b140e09ec3ca8981135e33cc204837880eb18bc3c1878f130226bc4b88cf308122b4432a852106e9007e03a854b074e13741ba8377030605fc46c862f0552007c3ca825b13390e9e38e897f0552236200fc2a908ba1e544c089af19e6102456886ad003e1d341e784c280eb007431687830f1e26044d7897100ea08ee2048cf306ea0ddc0c1817f14f2253203ac62d0f0a25fc15488c10f0626bc204898119e626543c78971003a33ec1ba837704f605fc3568075155e1d343b683a7047619521d3c61316da0e9c2c38518847723044d784dd0cae08ec2e083d10a06294426183ab084e1074075423b8476236209fc13f0515145e3118840882f1ffc4208879104223540cd80d5048a2df44f3875100c2105c0ab42a98c5e1a9200fc62f003a1a9445b87950c5a1504060801e827f06ec09f80e31a3e0aa43c1878f135e25c44c385171962193423483e106ea102426e81c904f60afc52687cb18e51936061844105820dd41bb80bd08d2073430b818302fe195412d8c7c87c319dc3ff83e11041110606182c6884b1094304430f997a0ddc15f8617164108ee2a1823b13ed04fe0dd830f01c6347c26e8441027e0aa43c1878f135e25c420483750c9a1fa4445863b1a321952290c25b18e50aa6316845d0a96150446a8af1119d04fe154813f0f0626bc20488530f6a22da154c62d0a960aa44204441861e02240718d1f09ba148422087830f1e26bc4b8864d10220dd413c86cf0eff152c46c46cf83361fac0448d2106b60d74040841f15f601743bf88328c9b007431788610c3719541ba837704b6022c590814b850e052c0c444418c5a14f42a0845d17b61102290c08901c6347c09f88531086) (ReplayFast.packedGroup 6 0x9dc3638a270c1d09c66038b81170e24546358925155a249c45c87e3083e09c431687db065628cc36389288fb72e1c48a87e315161f6c23d8b1f01012a2e631883f04562a2a603cb81170e24546358925155a249c1b88c7104e218b43c2897f18fa13e423f84970c8a318c6038adc98fb2e1c48a87e30dfa08d2638cb87122a297c556892711721f8c1958a3312521b1c3168271955a0dc45c38915170a1f8c59e82711239297e0d28a5e98d72ab4493880d170e245447688b90fc61f8443d862d0f1e1e145dd897112fe21b46218a3705da08d419582f5165a21f46318441092e13e2361c78f0f0a261c4ca86c2969b2d344854aad8c422e02146c28d1559319e31a8c3c858709dc1614c5581721ff2624c63b13b9311e31d81b08d87267c0e4857d0d8503860708924807b0c2c122803c987315e45fb4c1980aa117a601c785132a1464309895e97f315e42458bf78c8e1e6c5f4c9ad13bd01c6185807097c7038c20b4bcf8d5a1cca14dc38f07120a6c4f740898192034c04440e18c4a277c48e4071848a05440708070854f0e24153838e978f048463342a7854e27ba5cfc31b173d0f5e3c183d70c592f161e58150977f19cc64b4bbd80a62f3a369c1f70da51b46417830b0fc6018402e80670da228cc5fc4bbb8f0a25fc3c7897115792eb631984810c8126ee31d89ba972718d419f80c10f2a281a5c3c46b11a92e163148b8195d623fa5bcc6350c5e221c1a7892896e30a3c1c34b6f871e0e241a98afe96cb16144af4b618b0a2e025afc62900052d1e00f88fe8edf07dc1e1c3c308bd1d4e0788c7908bd0f46397891c84b7193c1b880fd09ba0dcc0bf81830c5e23b43f08b470f2a26bc568865504b625943a9876f0b820f442618b4d88c623525a3c17f0c5e23b445c87e1090a191432183f1185a189448e8bb111da22e41e98b3d8a96235259cc8d50a962cc6312891c964323b445c87e116322bac36f4b198c6a2bf43c746df8c6a0cb41598afd0f42191432183f104ba1c244c087110e360b9c172837708e6157c27181370925097631a862d15fa1e84321864507e20cb415982cd16121c6c37a82e705ca11cc12e81b50abe1b7a584c32d05660b3416786350c8619141f88c5106ee095c2f3808b02ba138c4a68b27090a30b257ec32d056625c4386838318a20ddc16682e51692095c0458bbb1a652bc615987830f1e260437a8971130e2d2455b84e105812bae23488d48ec70b9c3b1864281c301840704933924a24cc61f44e5885e007a1f4c62d0f161cdc3c2897f0b022ddc4af86470be218cc27283e895cb16342cd800c95bb24a407e862f0946249a362c6450d8a190a43dc5dd10f52b6e156863512be15fc4a54ad988e21aaa569c62511fd047e19c811e891b02f42464acf8f0a25fc3c18635055a280c5d8864307e2124c289847101d51e4e32385850c8a18c42428515039a071431687930f0a02ec60a4417973610c420b8732955311ec5544943855a18ec07540f381e61152376c38f070e068c4f7442b8c760b9c5278115022e250a0b0c9950d560e94215842912920e840b04563855a2d720d8c25f0042293c17386550ac606c405486ec93bb097c010833f0ef210445278655014e06bc4ee4acb899a0bcc33286690ce2141255ecc7b1886275c19b82ec93af2ddc2428c431372275c6884aa78c360afa545c44105ed2a160db8c6c92ef2efc4bb8a288b770cfc2dd458b8c76162a53cc26f0ad527ce4f982c494c726444cf4a518b02191a526c2f30a0a198a522c3330d8d28be28a85750b06031c39946c78c5e1e0c3c78785135e25c44bf8ad10caa0dd452b85e10d8d0f5e37d879507ae0afa515cc6912bd0d0e1a586fc82cb0d0c17381650cad09fe142827f164d0bb6242837506ee05fc4eb427183be0a642ce899d0aae28c4304841f0f32092c128856904e20c94176844705851d1605f80bb0a9215e4316895f0f0a1d144bf81c50d161f4a514c2ad133d28960c2837a8dbb161450387a10f36261c3af86dd057d0d062be815884bf0d04172825f0ca914d62aa853493f715244edc74512bd26f61ec83e50b5d26c60fb8b78933b155c68b498b8aaa298a4b7c41f09fe13f423f8a8a92b316145444045808e01124a7c95912bd252e31a862d0f061e3c6238784919718d43c1878f0f0a1bd44b8897f05ca2d241ba88cb0c8523d631a862d12be1e0c3c786f512e20b945a483751197095411b894c8e1f0a8c38781a90c6d230e0b387c6916f069464180fc877f0efc2a3852e916718b443dc6251269218619a827b06e9210e31388fc9003166c30847eb893a28a21d9c30b00c200e41d9822b048d18e60ee86388e9b15e447e4743898a139a39dcac3157a084a38ac32d158a262419046f783fe31aa36cca031322263a369c1d504251b3e399863317090fa61f484928d9b072455b46bb835e1a1235bc1c917d11ab60e68bac8d4b132462a46398102252c14b86388cb326044b7415582aa024c0a8405180a2077401c4651918e18da326c8490c46243a31bcaf9088d186e15582ad10ad164e2c988eb0b1e247a2f2c16f06d10c3e31a830e8b630d7c16c45899316190a290c883065a21a228bc1cb0a35143619688708a0b15a413885d68a0720442548918891b105c4b4444d965a175a223c6710cca198c2688c5e888311ec4de443788ba))) (q (q (ReplayFast.packedGroup 6 0x24945c38915007a227c0d3867d025229dc20f8aeb11fe2e1442789270fc60a8c1c6832b16f22c0c4f78a1b10da221c30d892901820f5c5984129807a227c5c389150112249433e8aeb11fe2e144278927034e11fc24b8161054604a41c6810b10da0cac5bc80e70c8a29a43e3416181722e1c48a8aeb11fe125c23f803d113e0224492867d170a213c49381a705460e345bc86450f42261c094897310d904a601e889f170e24540d3867d05460e343f1870f06a6326c58184d714bd03863b08ab28113249c0b08089170a213c0d8886d055603843c1878f0f0a26044c3897f12e60afc05c8021037e2e1442782ab170e245401e889f034e1f8c45d82110252042c02a85810af2039c04082d104a606bc1ee81f28363249c0b080890bba2e1c48a803d113e069c3838929126624745758ad282c3058423f8aeb11fe249c01e889f170e245443d862d0f0a25fc50184b3110e1e94494416195d623fc5c2884f124e2e1c48a803d113e069c45c87e102c224a43178235110e0ab4133887b04e221b419f862d0f061e3c37a89af130e263c0d882be84e301dc57588ff170e245401e889f034e1f8c58180f509de09c2133c927170e245401e889f034e0584494862f15d623fc1338c3c84e3042c4f580cd0ee508d65c38915007a227c0d3816112522bac47f8927069a08d4417858114ae099e3cd89ad0bba22ca11acb87122a00f444f81a710b9058633a84d109f104a65c38915007a227c0d3864314ae2de4382892881c32c143164089807a227c3f18afe80e302f45f1403d80e200f44438aad124e04a448e8b2110da022441781df170e24543f180e102c101c601e8887155a249c590886d11723064038892882c3116c10b821b04ce330a070c03d110e2ab44938129123a2c844368b85109e022441788ed11721f8429e85570c5a24943c78785148a2b6c4b8897f12520cbc19880e113ae2032094c8d5155a249c01e88870c6a2e1442782ad11da1f84590854b10da18b44af8c9b0f1e1e142ba890b130e296c0e2851302c103865c389150336306466a845b022226c41ca4089811224a45568927007a221c31a8b85109e0ab45c389150fc62c84070886d101a1cc447f8129124a19c431b81a5118e2d6c5ac847f18c6171c59f827082532ab4493803d110e18d42c08b0512bd03860448929170200f44438aad124e2c844368b87122a066c09987e30fc212943288925160a0a0c11a4089807a221c5568927117201c65a38a45167218b201ecb85109e2ab44938b87122a03840cd803d12522d1c25280d7088601c41cf882f01122474077c1c90db9022601e89290c4a2d1a01ec129170e245407087e3007a24742ab80ef011201dc1b1844681df2e1c48a858d0b361a9463140898ce2299c45f8c5f0c1100f65568927170e24540948b85109e03840cd8b3d0c5a1e3c3c2898712fe144441786d106160224077829902ae00f423f8ac1180904a64928aad124e04a4417837117922e1c07081330fc22c1411ac5810c5a1e3c3c589710e6e24bc1bd85eb0be2057c132840482532e1c48a80e103360c2c044824516fa1dcc0308157093612a4006822b05e603be0708b87122a066c1858089048a2df43b9806102ae129447f801f125232d43f183610c7103865c28aad124e0dc45c3891511721f8c40680ef065204a419583af10da0d7c1ad835d125208d40408b470c5e26444b786c701c10ebe1d7880c82532034094886d075f2e0459883d10f3626b41d743d1955a249c5c2884f11da22e43f0825b12aa1e141d7cb3d0c59096e5d8848512e62adc05f80bb0f260714248896882532a745a640ef970203bc4178b85109e04a44368625123a072459e895682532034077882f025218945568927170a213c48e81c90b0a0f444ed4129865604a412d892884e32e144278aad124e2e1c48a851d123a09c44928671054a171c2ab858d0c1109c6497898914a1096e5c3891503b223545ab8463121504a65568927151e096c38e897f140e2cc2077c80d155a249c5c3891511721f8c09483db01de0cac5c084a1132209c449482c30d8e18b443d89250b46254a138ca33034a106c45540ef97022e1c48a87e3094213ac1388773019a03bc17982f5044e02d411a8797010109c606d83ae825308cc4068aad06e22e1c48a87e304e21f6c4c88a2f082624a43408a27067221b451b8b2d05ea08d46318129092e1a9c0404413970e24545178991155a249c47688b90fc219c4492887b0c5a2eec4368a37089a104a517c991170e245447f801f12521174565890a93232ab44938b85109e2e1c48a88ed11721f8451788ff003e123c0618929182a19c41af871d124a21b455e899119ed28be1958233155a249c5c3891511da22e43f08a270ce20d7c492886d10f62eec3164a27955a249c5c2884f06e223b445c87e112521a0431786c70bba18b412d871b0e3a26bc4aa897f0caa12142598a570aba124451783d284b72ab449388b90d8e096c31647db84e22ab4493880d06e222e425b87db065619744948681168e1b1c56885dd0c5a1eac4b8825b86ee096c1ba47db951611ec17a4271970e24545c08c6b124a301c1388a2715161f6c24b81a509fd289e5c3891506e22ab449387e3065605ec2798a27034a13fc24b8c63162a24a456e896e944f0cac556892711721f8c51980811252) (ReplayFast.packedGroup 6 0x18b43c78acf1231087646a888310122d2c47d8625122608741568528864b08c4125421d910623544048b4b11f6121431a86450c860fc42b688e511622ec439985291012001414c88d5124e18f41b888b10fb20aec1928249043a1cbc16082bf01761ab2397c8d5110618d437d89550dea1e14172862d06561cbc290492791aa220c00288e511621f640df81d103b607740ef87891096244c52d86fb12c625544c0871f0f361e14316891d0a8221a40ff8c3a924b23545598916923b2c243164919930e296a127c22b0b2a093a3e9c62f0a822d9228dc5490c5a257c3c28613132a25fc28c851b0c8e310c3e98025091e26a2485c5050cd1239e0d18af28f9f1f3c1c3882b83461dca35ec2fd0dd90016002869991e2212a34ac055043512d6599879705b501ce2a085010d2900160028869105601cc25a869912260f142f8469991aa16140e485c313b51a3e1e286988b87152c46844b581f215621fec585039215044ed4073800a21a40248aa5127101c613285c2800b2ba4312882b000a01c448988d5065616140e482ab133e14d44b1879b0e3e1c044ba88e511621f645cd86431786147430986331236147c48a83ed087219cc39c849311360cdc19a8c2d195a0dea038c8d51056245c2c08071122607244fd4071922e01c425a882b12162ada038c79b135a01ca002c2ab11aa20ac47288b10fb2246416787c303d6001429a891307fa06fc0e38071122e155c347889b0d7a31bc1ba46bd91aa239445887d90e3a25544bf88e680e31f0c0f682ab059e16042a289cf16ba1e3c3c280e3014e261c4bf80710d651a3e46a82ab059e1f0c0028535122607ac1518c2887fb20ac1558919059e1f0c00283fd156d165e2cb80808a6b161401d43fd92aa1e14316854711a100161fe8005156e12d64aa878500e721b43164005855607240e381c1122600144368b5c800b22c43ec80a70d1e001435e86e303e601cc05380ed088a189425a43fd83d60aac46a88b1122e099c29a891b07fa258c15f81bf133603f21fec62f0f361ea41fe84b18c5e2b4432a8b9b0966295c23783f109612466384895512fe20ac155899f12260afc485c1c71215245606086629217235447288b10fb2239e038834d8c4a23ea068c8090e9a06741a6834b0602091402e80d1029a2fc4178878903ba239a068c809048a23543a6819d06e22d04068884b037223ea1a8c35103221d8247fc0c10cc123c63148ae891db099c0b048d599b22462463c03715d922ee13388ba917f02e45ae48bb8cf20a8c2c782710c1122e63ed810e916f012455248b38a821a245b346d58a0218b43c1878f130a25c44c3833117660cbc5d2837486630cc40bf837686d3030413386630cc2182436a817b0efa09a43c9836886a31eec1c383510fb522be2e680550f2d22ae3cb838c913f0d545df48878656039c3e3437f86fe0b7c387487b8b6e162c1eac3d5139d21be155862d0f1e261c538486d8a9a23423dbcad509c303d404044798ea62f6422f86e900ee11e21a3c9cf0f1e25c4141837b125e057c4c38783130a15140618cf70306158c5ae83470c3216e4672400f801e138239ec73d05b108b614d86ed03221eda0fac22d03e921761508afa909f004c114824519f920be387838480f71d34040807b0709203623588d6800f001c5b747e3800e278a14dc00705350a9e00382a68fc3001c45b46e9800e1ba201bc007006d1bb600386ec8fbf001c625473b800e1cea2eac0070ba91f6e0038c828faf001c63f459b800e166a3e7c00716e905ae003816a8f9b001c55d4457800e115a100c00704011f260038a668f77001c47847b7800e28021cdc00707351e96003893c8373001c0dc4797800e2c0a04ec00701391e4e0038af88efb001c5194773800e286a279c00709e509ae003826a8ec3001c530475d800e284a3a6c00713dd020600380808e1f001c57f4707891e191a071c78f0f0a261c4bf8ab712e61f4c0e380bb01c51c163a689008def21643fa8bff10dd1b7631082d28da3099c1f345258b9e0d5c33342c38a4a0b0a282c5250a0900f6542803c8d7f149452646a7931600f229ac53500791a962928c5c8d331bdc01e465194e600f231cca7b007918de536803c8be32f9c01e45d7941a00f22eacc8d007917464d5803c8b9b2ee401e45cb92a200f22e2cb9d0079166e644803c8ab32cd401e455598da00f22a9c9e70079154656b803c8a731a6401e4537975200f2299ca0b0079116e50e803c889b154401e4201840200f2223cb290079108e457803c882724dc01e4405884600f213ec27d00790f9e4d3803c87bb2b2401e43d1952600f20fec1fd007907e60fc803c875f173401e43958baa00f2194c5d1007909c62e2803c83ff07fc01e42678aaa00f211ac5530079080e29283e683b314942eb41b18a4a080a0b0c537007904a6299803c823f149449a40c18b9600f2025c5250ab1012629281d8808f24fc01e404585fa1afa01dc2ab133e0724606401185461d72007c15d06ed001e0258011000e011c007803b0f12118422a87d6807704a402280c100961f243e7803b0022001c00787b713921df4024862d023e1d6c5ab87d708c61f32094c011000e003c09487908093012c02487cd0a8e152c3f185390fbd04a623487cc808b037402240c197b61eea044c54512bd00f65c086210112)) (q (ReplayFast.packedGroup 6 0x25323d1c2b90f4522c615c8cbc91370ae45b64883857230c2436c2b9176921a615c8ca290bb0ae4593484b85722e82404c2b917c10e8615c83a08fc30ae456647df85722e0a378c2b90de11f6615c8b428f9f0ae44a447bb85722d423d4c2b913710f4e15c83d289270ae4249473f85721cfa39cc2b90e711e6615c89648f130ae4557469f85721a7a399c2b90e651a4e15c86928ec70ae45cb475d883213fa3a2c931108d1cbe0ff85d086a30d443dd46ed899a113a150c2a10d291b7e313800288af115c3cb8b0a8d7f069c08544f58832128427a46a1883e1dca04fc4f9013e13d234cc4cd08a11a0e26686608a3715e428d4435867e10d233fc6350ec5097e31d825e82cb18ec0b2467d86e21f7a232c15f08c919ee0208cb88cef068c42e45258ce6149223ec49d08f919d603c87e08ce3155c59240fd8cf203f226ec4dd0cfd13f626e8682835713740d5440d89ba1032210c4dd0841136626e84d8878f13741e3400589fa001227bc4f7000913ee27d800489f313e400244f589ea001227fc4ff000906960d28004835306a4002418f831e00120c9c193000906560ca8004898f131c002449b8936001224cc4990009125e24b8004834f069c00244f189e2001220dc41b0009107e20f800489d313a400244cf899e0012276c4ed0009134626880048997132c00244c989920012266c4cd0009106620c80048943128400244a989520012253c4a7000919b63388004894b1294002419b833600120cfc19f000912ae25580048ca319f400244a3894600122e2c677000914ae3368004881719d400241a183420012203c67b000903f6335867701f90f7631080028573232415c854d0c5a1e2c39b897d08d2237431288e90af2188447942b988d6001420388ef04ce0ae447b85c5078a0f7215cc46911ba188415c87a9135a18b42a58650880f102c002852b080e1404328c62511d1102e20588f7009223242318b5711c1102e32882b90f5226b42054651880e140430f88e88b8726144cb440788161e0c4c284070a8e2322295c46711b9102e46485470c59101e203840b0a5513065e5890088db049458d43e3867e19421e5cbcf07a508b617f822c87672c6436f434d8ce61f3a10ec29705120202082c7db03f604144f240d1915e011a044c29506220e1a002c0d11012235400288830c6a23c44258089055a244c398834c81132ba4314884b000a220c068880911aa239445887d90b860ab431a895f16ba18b42c18575017e02ec3c78785130e25fc52d848518690016002821d11360a5417f83b30aa207441148c110492246c46a862f0ada00144ad80890a82304c48b43b38d320ecc10e889b0fb6001410e889b06870bfc1a143b3843a226c00282ff052a1bb446a821d1136001417f8295037223ec1c2821d1136235431e832b069e0d243a6891b0cfe21a466d82ab11aa087444d800500aa2ccc39180e712260b3c4c083d6829b048c5e240d1800a087444d831702660a5446a86a112f2313c425832b01a2220c31a82ad029a02e465b898f03a21bec4b186f50f360b942608960829b0ab446a86350656001418b823311621f640a6805d0ee61e5c48d886904b611fc0a8811302e61d8c17380810ada1c4c1378963049206fc52d425b855a18d450186d915be1e544c086f5135e27720a6c2ad0c6a055c0a6847f07c5087600288d50c7a087412d8ae908da035c18583cb03ba014c03083b3196a2fec14b80808797001418582450f12048c1e5815582aa1d740a8452186be1afa236c8f11096235412d891711ca22c43ec88090a4211b448945218af215243a2895f0c2e2d7212dc6990a42001412d859d0aae077c518837101fa0a6410e872f0012004c4368589040606c4124824b00f20c2c3cc486d8b3a155c0ef8a3105320304305862517291cbe002825b03be155c518859d05320874391800500a601543c4824504521e641254521800a096c0ef855705a30a64109425b84b6244a007c2ab0c5a255c5ae87830f1e26044b8800f059d096e1b880fd000a0a6410e88d104b621a41af8a9d08c6241a12dc72f0a421e144bf878f130e1e0c4c0837101fa235410e800511ca22c43ec82ab12e6096c05c8809048a0c2c43680e70f8e0b4419581eb0d520844029878890db0014185824518f21df4354878915aa01845fd472f86e203f410e8005037e07440ee87890b1221a42e189568b1303c4511415b8c6a2a443b1858902b609fa10ec5210f0a25fc10e46df8c6a2bf412e86df0f421c2432289550876263a290c62d08da170c489446d8c4a2ba210ec21d122e21b446a88830c6a08744928913122e11b4002829706e2246407e446d91aa220c31a821d124a244c48b89270e5e08d4236821100aa238a236c91711aa273c3c789710f061bd44c0837101fa220c31a892512262ddc322847f0c860fc400288e511621f640f5852103f6238c313808300ee212c156856315b62d2405c832f13ae2d14404846d0dd201743a989ec91c70dc407e8919122d148644188690a42238a48cc8d51106239445887d90c4e117c425852115b51cbe46a888306e2239445887d904360154313884b01fa2b6c22f8520843b235444186350c8615b4493800511ca22c414c821d026625e442588d10a52244c391855700a628c4109872f0c4a0ed2397c3db00ce0c92294c4690a96) (ReplayFast.packedGroup 6 0x22a44e7878512fe258450183f111ca0cb4432832b07a611fc3c18c6716ba26bc5258905140a05f4402882701721d4c3328735155234b43c8415f8c5a1e3c4b8815f06e90bee0cf8080845f12a43d740918aee2fca044c4c911fd0116313809111fa08bc44b89c505f602244138045000624142c282670c5a1e144ca897f0c862a2431a81bf122a116c43f83610f920c2634a808085f708ec47e422f938a18f404888fd008a1774044882704ce0a8c06886bd10ca21fc5c989050182111c1a68c0f062616bc402876708260f1446684cd0a9624720e1c3a90f5105d6133853311fe116c26483cf0f9224da096c499094e1eba048c8cd11fa150428080450112209c3e888a90092118c47c809110ca04b444b82a3138a1af42c2887f056618d423581a7071a0e3c1958313100a24d4482853b0c8619fc0e581c30f2a045c08c8d0f01d504b623188f9009211ac00186ed1209024623188f911fa022441389c50b0a024450386430c8e241431a887f06be2f742d886fd045e122c1798307100902462a0895c808b23f40448827120215f42a4812d10fe0244022890512b62712022c90110ca0c242a48089104e15f417d8897008a0d3c332838702ea1c3a17dc9010112209c14182fa86131f444548309060e0bf448188051296225a17dc62d0f1e1e2c4b887370bd630cc52a409192020224048812d10fe23f42a4882705f62414316878512fe281c4a442fb86be14842e64091825a21fc47e808906120c1c17e8903112e130417d832b06be024448242fb920217344da890517ba288c332850505f602d422044358f2e06a400343f9856618ec21a82e70dc611d43a784c285f315f44ad42d1822e04644714143870e0e240ca870e825b23f44808089104e2fa43cd8c67138902ce1ac870e8113271417c80890166189c0a187048167225c17c8509016602240ed81ff04ce0b42059c2f90ada076c05980890c4e1c1414c8251119a11ec04a83f9081a04b2279c36709a21992059c4f312020224466847b016621fc4668547063a201448e84f312020224096c41f08be04b223dc299133a000c23d890489e70be42ee850887a7273c3c7878512e225fc19888e9065e0bb2044c0b310fe1f44454886509e6022418e8311100a225c1e988f5139d0f4e3e8824911dd05be19682b30c6a1c6c38e871f0dea25fc4d682e5090a19144e7862d0abe0fc42a083d28113219417c850909e602242a0884281131774059887f0fa2022447788968113022414e81db05f215b40b78b5489e70be4059887f0fa222a409b889706220be42b684f28a13189c38244e3844a1bac3708d32826f0acc31a832d11e6097447b870913021e84388871b0c8a0b94173837707e211cc2af84e3026e124a279c1db01120a540b7838e88f7117c23581a5124909262a388cc82df0944124809302de1eca1a8c463152e23e217cc2f9016621fc3118a3512050be611d884285e3000c44b414386220d42059c0b3045a225a059c0b30259033e2e68864816702cc3328305019e02cc47f832b06c61df41a7835f09e6225c4bc880503b6050c1bb871f135a18b429e8541134623f20a1c17d030a107c02a84fb059208440a1820305f1033e059830504662404332832b06c60d843be834f112e189c47e89df0f1e25c423d8805048a0174284837706ea05f413c80cf17e20bc43ab824688f7240405986650c4e23f42a489c50fa222a41a7835f112e219447a862c825b1b7c48240cf819e2c72059c0b3060a0be4114830515ce1e440658c1681bf06540d48080816705d423d80b3060a305a059c1430166037c096494b91ea277a169c2d31205127e2cf849e9293188c481493f938a211a49ec94f0c5924e63e98b92926f106420f80810f5e17242c78608926b233423586ec9267107c0024929883e1832493c8cd0dfa1efa2d1c5a30b221eba492c41f000a13340a548ef856618b4196878f12e231441bb808b11dd24764ae8ac48f6709bc04046fd899a199232dcc190435147e308865b0c150f3e268865f05371f243074241956e1c044b189750f362a1c28f41e785fe0a6c1c381a90e9905ae3568513056203ac05682c082ab2d4c48c40df848a0c2c067815512320f3c3c881e701be018409087b302d6094412383fb044e090404b808082d7027437e816a8f670c2c3d787b3165e02741234919848a05440ab8123194115a607b8080827f0fc42ae83d28123240448c835b06ba02043278a8f104e08741ea81ff012204fc47e409183be08d42e8821509b615a42b2809104950f5631783d51479246e3138846923324644e785cc923318bc3c189af147a17320aac12502a9245e2528b8e922702042e48608920f12241f4c3ad0e4e1cca0afc37b02be16043c2878b12fe1cdc2f583e904ca23a2367c68b0d250ae615c86ce87970ae41e543b385720eca007c2b9001d056e15c815a8a530ae429448fb8572247228dc2b90a351b5615c86d4868f0ae41a346c585721b1247bc2b915f923d615c8bba84bb0ae412e48f385722c62478c2b915e10fa615c83e881c70ae4071448d8572123213fc2b904fd105e15c841688570ae421548ef857223d2465c2b9119523a615c89d685db0ae417648e58572252a2bbc2b90aed238e15c896888130ae420448e18572345246ec2b918e5235615c8bb291a30ae461648c98572))))) (q (q (q (ReplayFast.packedGroup 6 0x259c1d4445787520b740fd837f0fb607dc27784570ea203344b3445788c60ea61d482dd03f61f6c4bd805508ae233a1d4c2dd03f60dfc3ed81f70752043c277805508ae1dd40668c9487530b740fd837f03ee03c407c877501b632521bfc7db11ce138408542dd86fe084411bc0550f2e3532100c46311b5050e23188d908c2101a08dc0551341034648180db0f0100f60ff85d5007a22bc108407f88c6319201ec8af0baa03440ff820100f200f42e683a903a6078454b83550f4900f610081a300ee01e42cd853d046e06fc2ea80d10abe07fc2e68a9705ba0d54421800b03a200f42d984db07b60f9426b81430c42044405c80d700da2bec20a875700fe116408d888988c6236222cc5790bd21dc44ca897f151101fe4268921110a20b4577807e828718ac22c88890c92050a444c459080e13e2421c1ff152e17341aa82dd01e208040d180790baa034440687a58f4a136c2aa480d806604423f2c0330fc31d443d9c4630ee91d5e2ea80d10eae235a3d4c211020a015445540ff8be208dc39785590b9a0f1402a827701fd1b562218beb068b026c0884019803224ac1a286d4803320341a289010c4a00623abc463121914a60d284178326020200cc8d7068a240445e87e5123e31a425a862d10621e144bf83a1101e14a4252819b01ae006444443a18c5a1e3c4c387e1039a07141d042b592fe0ad420b46eb8dfa198404f86eb09f11c160d280808dd71e4c3be82770bc91b8e3be86fc8d270a0413d869287970d1448043a187960e8236ac62112011af618580c90d521df41b08363032e2fc2345c68b10d11ac620f874c870b128c221423984721fcc314845d100908e63d687fb08c22a0435888110472175c3fc4239834e2a043c186f5135e1e3c4c3878512fe08e415582c10966295c05c83f10d7a1fc414a82ff070a239c3a646bd95021e3c4c382ab05820afc010878512fe1eb43fd86cd03822e6c405848d14fd08e615587ad0ff61fdc19f8a5b131e25845278239188d1ac622e86a78c42201234fc3390d8d1a56149826703fa084a0aac24502a90a3e14787da8cb7194430ec1a70719175e3c189af130218bc19c8c2b0caa1b1c293800e8287101c0a143a3873e0e8c48b8904896b161425a457d8ca2271a2afc1ff1481100e20f805501461844201806c8a430ebc0fe85d08a0b16742e540b5816a0b6a25ac1c913b5033e06788da833f107c0cf84fe886b18f421a43a18c5a257c3c286170c2618c4319899512fe2d7428c86470e0e02ec1f683a10e4910d649688c50fda141425a83cb086a14263c78785130e25fc3f043cb8b0615d42bc85150c5a1e144bf848507960ac405d8b5c896b24b43f684b5038a236c2a5862d12be1e1430b86130c6218cc4ca8b5d0a3202ec1d045058392161425a44c3880a020221ac4350c5912d64ed84358a96236a0a1c435028511ee2c2864688f319445aa447591b618a41e9c46912090f3e13381ff0a6d0f0e39f8cc68767119c0d343a9819603c425a40fb81e2032463c80fb01010d360128023058d0ad605e82b485c7034c064875a82eb07245d740cf88d21872056c04510fe02b40ba82e3120a05d40228847069a0cac19680ce869b24041a6878f12e2261c1ba8a5b04f206fc1d4886503fe0f0a1d4c7d11152003c1d9854907a50d3648082490c590b8e480887f108e18ec199800304921f44454862d001e1e0c43289af0d621cba124c54d119908de2ac80f10bad05d66498045108e1f444548175120608dc48283b30d4e219211bc175120618d42ee8045108e1f4445483330766219411b86550b661cbc0014237866618d415687ab0f4e25c41c1897f06ea314c5278b4912c2022c12a8237119105d631e817505a62412056c249069a0114423887f055a0b8c47e85410a0218b45ae87830f1e1e144c0898714b628a401081c5104e2014022884710fe0ab43e888a900061acc48280ad0d5618d41d4890285c70b8c2ab8045108e0ab43e888a9119a151c3168b5d0f1e261c52d81bf079e241432d886508270cb400743cf8f1e25c43c189af0dea0ab4199816510da22c462342e384f20a9446685470c5a1e3c4b88c5106ea21941958d4c84930b8c38f89ad04910b8e1a6887f05c625543c28249849218b2171c045108e0cc42ee82ad0fa222a452d898f004202ec209837506ee022c09a82e3120a18ec17387110f4e16fc4348bd311910b8e02288470492263c05d8a5b00420ab43e888a90c5a003c3c188650dea0f3c12a82e2888f150436a4413808a211c4c780bb14b600841988333065a0cbc4828865079e020c22f43cf837e1f4445488d50f1223f434381c10aae209c14c865a869b0d341e783d398b623f21e7c90110fe011442389cf0f0626bc5258905069a240c2a2878f130e296c4b881c9104e0f4c1e743a98646201405c887f0fa222a41d443d3808a211c43f82ad16ba02e46958285100a3144191847910c90f3e022884710fe24044e7878f130e296c0e48827038a1e0c4d78a4b120a0d3448182ad0a8a2d74010898101721f4445486d5100a0c8c1d4c6b3014e11e4432832d0f8d0d36022884710fe0ab4480854516ba273c3c7898714b600843c2897f12e21e0c37a87d1115218d46338a0312c22acc5a483f111ca0cbc1a682850ec61a7c23886d718890d3643f87d1120215140228847055a) (q (ReplayFast.packedGroup 6 0x13c46d8c190096076410b40db837e036c3a881e503ba041206dc1bf0285023602788db1832008c46b80c9085e02340df80db0ea2050e0ea81d1020b234c1a0882081b71f2c00d81e103ca077442088d302ea2082046c08d03f607dc0e98750811b008c10b86250095013e00388930046235c064864f003a233445b88cf009e1d4402980db0c5a1e0c4d78a4b10f2044433a840f03d607ec1478416805318b43c587370f1e25c43c189af0b6e00a2027c007112622dc46785b7114a1f2c064862d0f061e3c3c589af12e21cdc5258879114e2084014c92f05060cec19e85ef140a17ac1f5808d0ae6226c6604023800e224c2ee8029136604144208023009e1d4410688db040a050a106c76f054a117a102c007112622943e580c907fa18b441087830f1e0a6445386f5135e261c3b7887911b60ab4199820514b5013e01180071126041442085dd005226cc2ab88a50f96032400d8053009e236c001862d085e036c3c2897f02ea208414c821103f61b7446c83a10ffe0826374811082eb18b43c289950f1e261c0e488b3133e05d43c380ab199d0816623898e809f014c0278821053208440ecc1fb03a7014c0e988b7119d074e22e8461119a036c0b687050221013e06480330d1a117c54e88cf08ba233423081a5009d00ce344899e8047041442080290aae17744d98207041e008c3a8803303b2074c46d41d9800e224c0ee88210fa6050e36e88d8804706fc00388930f9603240d681d11042050c0e988db000622cc0ac869b0c5a10bc01183ef0f1e1c944c382b1057d074e54b88cf08be11840c9c1a50221050e41080b9116504164a080290aae04140a180d90ea207dc60041438c52233408680f90e510416003889300aa050a014c007112600a4420810500aa00f40a1c45f16be236a082c0071126040c3a8862703c2086c31482a50006117c23a410383ee074c10b40298192050c0148105020607643e480f50326043a0ecc21b14321162081c0c9000e224c0a1802900a600f4081875111a607dc0db882105320762082c0c9020a050e02a82a50436286410c81bf0ea207ac0f281dd11a6208428089d502b20ff43c1856d11b2261407e84248053050c01480f50326042a014c143000e224c3e4808103f6084c10c8029037e00f43a888d303a2117c41088db00061f4c34d88d9073e0e120a1c0c9020b18b43c78987020a1f2404081fb042606fc52d8be510f104160038893019218b43c78971020a234c3c2897f130e03d40a181b71042070c3a881f703b3074410941c380a62f520dbc62d0f0a26543c789870f9607244598a2902ea0afc3c38879069a0abc05583ef14461c9427288da828709e414c8a2510421ffc514851106ea21e446c832b178d04160038893005e1d445de82790f920a4451280f515aa1ffa064c0070a7a15142a3854111ae224c469802f007a03243a881e5177a0a943e480f5021a036c01a88cd020a148c23388db15ca180c26587930cc903262a3854511ae1504469853d007a1c8c0038893001203c40a188cd020a236c507845f0f92043406484670cda069420141438a8e150446980f10a7a151446b89d9007b00bc003889300a601543a8862701e2210422f88db007a06fc10282d70656041406680b7022605cc040835b10f20ab431d843e807b0154029802f0ea2117c46d80071126041407880cd016e0b6c02a803d02e6084c0fd8080820b007c466403d8f9208245ef402f83ee1b4c5ef87c8800f08dc22b802f08ce041410f870f0432001c01e81a702860754025889f0976196c32884d708ee1e5c20f84fe8287001c0d3811100660df40788437005d041600381fb020a03e40fb80f10fca0dfa082c1fb117100be0e186cb0fb606dc017810519221e42082c1c30d96001c019837e805f1b2c3ed8007037e00f445b820d03c20794019802f03ba041416280f50e1e020410c87e705aa105438b8143113e10841ec83db078e076433441438286233c4248911121220a42a385010a76278448786791219050e23188411042234c46d8073028506de00381b70f9a286210fc35305bd083610f803d116e1b2c3ed8ae10e1e28643f041c383860834003820706a108360e1803d00922a9410f842b041a118c003803d0eea24440ea889f00950836215821f007a012455281c3000e118c3ba8c8f109207440ea882900962424039890f0cf21f8c235820c8977069c32d865112661e5a106c1a7000e083401e81d103aa012c32d86510f2e107c200c40109fd10ae0e18007006611ac162442988c62122162c1a70221070e00388cd043e0b143a881e103ca070a162c00703aa074c0e1c1c31081087e07880cd0209070e01e804b113e236c469850100922a9446788a50f96001c103853d037e290443c82ad0c7630ec25d8751035a074439a882106561e5c039808311b219e43f187ff11ce02e44f982c50df61bd44a18a4f05ce10ac2148223043e04540e144bb800e00f4025889f11b6234c0ee882100e6188446c445980661d4222bc0f906fb279445c410593ca1f6c0834007820a0df4003810e8753033406d877485bb08842154007800e041416e8055041222aa1bec00703f60b741d4400785ba041400387a90e1e0df416f43a981ea0b5438b8080851f12ec66f4105851e041216ec3a908c60b740fd845706fe03c40fb875101b6) (ReplayFast.packedGroup 6 0x76c28f884918d22a7a06cc00913fe0eea028c3db07f6017c1924047905200a401e8c19006e0e6c02382110b4a08743c982de808f20a401e8c19005200d40a180470412201a023c0f5121220a401e8c19008e24340ff853f0a0200a41cf88ad0faa04cc02880d9060a0c34424890f0af214643af879b074103661af82f305ea1104485405183fe00a41cf80f51212220404b8051121d025e29f85010af218d4070851880a303d4484853f000e226445687d50c4621242238285088e060c5024047805200c41cf80f5121200f400388990532011c10880c90a0207ac31687830f0a26144ca897f0a5a14642d9856d04a20144403816d1092188c3148305121e23e45a5888080a30a64108821b02861ba43db8ad501460b543028662805300f404b853d021a24341338193105206dc014820703ba30ec3ba4029807a06dc316878512fe00a442489790c46117c403890f00aa01443ba80f10b12032c0838881158a0692028c0d901f500a601e864f000e2264014816d18321dd44038143193a018402887b6836f07441064193812e043448688cf04ce03d4484853d0c5a1e144ca81b7032623e20dbc0970a7a03d4484810d121a099c316878512fe1e3c4c3803d000e2264314884902da144440384af121d064e2a189f70b0a0724326410d81ea025c2ee804b000e04345e68829113203d448480970a7a07fc2e68173865615542d98b4f0eee25c41ba410d821a07fc09ac03d1876306422f8bdf0b4a26c43ba410d8bba025c07a804a81f7016c028404f809e00f204bc03d0c9e001c44c845f00ee015407d810313620a5c5eb821b0eea076c04b410381f603d44148103007a117c484882900aa233c01e864f000e2264086846b0eea06940788029020e032c4244103807a117c02a80f5121207dc50c81030b620a94424888112ee2432086c10d08d6064a086c0b901b222cc42440fb878a0f9a07ac36d0c4a23e204bc0291091013e64e8752807b001c44c8911007a24243128172807b00f42a588ce807b013c4038007113224442858003012e212445687d50c5a036c440803d105212d4310890e81b70ab4199863b0f061e3c37a89af12e221b432b825f11b900f606b803d147e0c2c12280f50eea08740308c5903ba301412387eb0acd025e003889901b62442027c0071132244402780db1091013e0038899009e24241e285f10192025a027c007113222b43ea804f0032152404b862d03fe1e3c55188e0809f001c44c83c5119e152c04b86d0807b288c510804f075227ac1ae808100aa00f2027ca21009e04340858055082d013e07d8007021a042c02a804f035632ec0db40fb944228fc06b8c7915aa020465d8774812f24443168105110205cc07d80f1019a21f40868097009d03ee488862d020a22043c7898712e205cc07d80f5026a1dd41d48053022219d45f28080826b18b408288810f1e261c4b88783135e22b43ea8007114e20a409a8a0506ee09e45e6828104f60cf400c88d51212155c3694135835a05f409a80b905820b1c30b82b1038e16fc345413582222f9402a8080820b1e3c4c389710f061bd46298105026a263a07dc1b713d60cac1bb817d021e042c02a80b9131e03ec44041b78eea0ea46844173803e23e20b6c023009205b4235869882db193c0148023019205b40b981d282db193c014802301922d7405c862d0f1e261c15f81bf08d630640b681b683a7306445687d50c320ab43f7845f11020d7c2d8873503d61dd40e985c30a59074e1af87d50b6619a45ee81d3030a21a433685b90031074e502827908d606942768111005a1f9a0dbcc19036e0064003811102fa0694502808102862f320dbc7c9041a1dd40298211022207ec382417388c605cc00d80bf0eea07dc2d88563110105ce45b8ab081f728841ae80808053008c06480f10052117c31687830f1e26144c381b703a6013c446898f14b605cc4098ab1152e07ec07d4173918a1fb407880a5000e0b2c05f88b7016e24440ec81eb035e0b5c33d817304a60daa0ecc3bf156a141c34241b78052117c01181b703a703341e941b78052117c07881b7111a013e02780b6836f0324014845f0c5a1e3c4c38023145205d6491808d8c4a0f4a014c023019201540788029007b19d4087402980aa1624316878f12e2261c01480b9019a263c5db402981e206dc16d40238192008c0148821000e224c046884101e218b43c1878f0dea25c44c3803d019a05d446d845f05b601540dbc32b14ea041a0bac0cd01e202dc08980071126193c082887910fa19d402741058c760ccc59d404f824e2884040403d800e224c466804f11b6000c00e850b11ae26cc01e8722809f1624027898f10f1023607880cb18760b6c05b81fb02e6020402a810c8053001c449808d00aa117c46d80291082036e3138b5e8053001c4498023011a015422f88db01e222943e580c9036e234c45b88cf0052235c4d9803c811b008c00388930192023446980f1036e3374420408d81e227d400388930c4e2104078842f003e236c16d868d16ba013e05c80c30ea61ffa011c08d119a008c3a881f7152e1ca2011c08d119a013c46d8c19000e224c01188d70f960414313884101b620841a3817501a61ffa06dc02311ae036c02788db1832050c0e94175939e1e3c4b8828304da0dea0a1c289197d041601188d701b6))) (q (q (ReplayFast.packedGroup 6 0x1cac0b581ef078218cc1e18aaa87b30aac2a0862d0f06260454683c78f0a26543c78987028d091e1238094877f004c42c43bb8af22ec45cc82051566146c3238a890fda21541a683ed0c6607142468492877302e458840b1821e02c408843a9834e11e404a439b8a521d721c2c045108d0dfe0f5816086fb260437a89af18910c7e18f80948663131c27c4135866204d21b6c58f0b8e15ac3b3866304de134404087c912510da6159832d0c6a05bc1bb8c510116232c1ad82e516920d7612a88c886b71c4c37a870b0f2a23ea1a9c9d50f0a26543c789870a8211ac0e48146853f0a7c04a433b8cda133447f41058f0626bc31785bf06761b1a06dc10501b50d462ce8094868f13343754341813a20da175c49b05d50c9623b8004863318bc159833f0ef2308c1734315802e003400a839c85ff294c52d409197361b1431980910fbd0bee466848711b1077e0ef809485df28640d842eb85d6129c28142eb91be12ac40142df8e5e07fc39e42dd834e102c1c6428186ea0a045cd88b10f3212142bb8c410e710b461bb837b066e234201ec83b007a24c416f41738b6617b201ec03d0c5a1d1431280b7909a152c420403d90a220ec669878f0f0a25c44bf803d016e18944268585140e25843238855107211fc336817305d619920b9c32b0efa0ddc20f817d02e502de05b8848807b20ec66982cb05ba2134312803d099a19b437e86610b9e114c1688c7485bb1e144bf8cd30466161416e8a0712c2191c42a883908fe19b404f86e285bb18f43c7878512e225fc16e42eb899a0b86023884885bf0a0c41e87b5108e057c3128ca685bb20f43da8853012a281c2c288610c8e215432184cd0c6612243d142d985660cfc52741e783ce025216bc77d0cd10a7614e809485ab0bfc04a42d18cca0d843be852912650b162458b6a854b122c15242b786c20bca152c185136d09a61348662816702cc3ed835716e10a3e18c8094836b06d44088635051e202a148c6290fe50a3e559879b135a2a0211cc629100906d6405837115021e3c4c381b5062a0c643f98a29012906d60da880a81670e24059838e836b2a043c789870f0626bc0da88130cde188c3f98a29012a0a54563882b071d06d60da80070fea193c2ee82e1137612dc20381a709f20e2400284a716462bd20dac0070fea0cfc11c863b0566188c3f9887b15021e0c3c789810dea26bc4c387790f8626ec25e8b070b1628a425c85b5137e0bac0da84e284db0bfc18c888a84c316144b04187806e216a0c0c181030e1e220f8c26103e1097622d80c104ce0da43878608846f18ec173822105a1087e0c782fa8143028420642178026219a107c17b09f1083600588c6841707f410842098c760f8a103c3d70c5e18b44ad878f0f0a15d42c1898712fe0afc259816b0a262b64399420593be15e42a48c0282e713fc32e84f6812b02540b941fb866a33e20f2c98712e223846958c7b066e23520b7c32d05661c6c4c082cf0e3e26b438e897f0dea18d412e82e70c8619140b180af02de11cc1f887ba826318d419682b311de257c2bf88e4812b02544104009801204c20b9c993104d050e3e3832b105d04be36a84fe812b05cc097820503f6118c414846b0286205c04a88350c5e079422186290c4a205431687831a060ce440d81a709fe0fcc1db802b02210816235847f094620cc04a8835025e1a720fdc173025e118c414846b0286205c04a88350c5e18a43128815105a18b43c187851a0625fc19c881b0ca22acc41841e58286205c05c80dd16222052097c54b025d0256234882708c620a4235863d0286205c40e87b1099a113c02481e5106215340fd840b103618b447a88f30fe22064252819b01ae11f422184f717d6025420d8625029e055c41285ad05de108a0fdc4cd0d060e54194852909f2128424b882483cb13343368767018213d4640882483c318c4319873283b30adc61741d38ca20e241c381950ec106de133860e832719cc29280df09f505ce310883282db08d40ff8c3b081e14e45614147857e2ebc5bf82af05620d3466641438026118c4104135865e2352097c62510590436231801280b319b448a405780b2015c15982dc820f194406f838c8207118401a40fb8992126427d40f588860e7c34d40e18e420dda06cc01308c6008a051c1a500aa028c0888401028e13fa05bc45d108d02760238012812f1884429405188ba004a027c4610025011e2318840807b211c00f88548027004c014c029152d00de018801301f22a5c0fd81ff006a02040bd804908a100d602a81a5021d00c654e8012805322dc0ff4013807a03d44848029073e00c400981f7183216c444080350a02150401b8c01037e323c54f8848806f03d44848035007a00a401881f70b62220409a8829073e243404b89770c9900d601881f7026a20a401e873501ea242400388990d1e2434141854902e500c6014803d006230ec1cd8035183200dc1088111013a0b62018c029009e0e6c018803d183207fc023823301ea117c46781030416014448680b7109218a464a40b7807a001c44c816d1276201c0cd841f014501462ee804a809f00a407a803d001203c42c4804f08be283c02a80d907b204bc1dc80cd016d011e014839f01ea242401e8829008e03c42c48c3b08be0b6c44081ff00aa0a5c28080d907f60fcc02881bf040e) (ReplayFast.packedGroup 6 0x105c0d387db09ba089c60840b586561d341c0813f0f8d020e540878512fe03d440981ef0a3618bc321856d03a61fdc0f98a5d100a18a43f9808305e608ac21f82f500620d0c14e80b504a2017c3b5805b00ca0f8404040b583a61fdc0f981ef14ba201431487f3010610fc17a85dd15021e3c4c38031037e077415f876b016a0aba041c51b03a61fdc018874d01c212dc0418651035224ca041c1d30fee00c43a6808315021e0c4c083490fea03d4409851b01c205a43d6862f135e0cac32a82630a3e202c3c2897f0ff6212a0f9c51b0a3e202c540878512fe1e3c4c38a5d100a144414841ef83a61fdc07a88130a3e202c540878512fe00c418182d5140e20420e9c51b14ba20143d687fb15021e3c4c3878512fe147c40580f510260a44083c2ad14b6258428a820681eb1ffc2358a810f06260401880f50fea041c195834f06ae1dcc3fb80df05660b3c09fc0e70e91041e16e803081eb00c407a835517b2041a07ac2a3006103865408783135e00c4195834f15a2204a055c651054e074a038c3ed075a0fa4393874717361252018c2390a3e202c0f985010a821fe43fd87f315021e0c3c78785130a261c4bf813f0a3600c45d880ab04322e2c5fa86e10e721cfc37c876901ea12cc5248647057e15e40e280e103de01c207ac7ad0ff62a043c2851f101625fc10c89950f1e261c3c181f30a82297423f80f50c7e11ac15cc16b028d03d628f880b15021e144ca81f30a02150452e880517121462055c51f10161fcc540878512fe146c5d8813f132a07cc280854114ba1fec07a80ab0a32191c1f6849281571fcc09f851b01ea147c40587f915021e144bf8bb10f0626140f98a5d0ff615e42c1880f09261ce425986f9102602ac070866d06561bf415c40f580622a043c2897f0a3e202c0f9850114ba2014319864508fe11c435582bd01e914e652e86a68a37297450f8804827f297440280b9143e00c63fc8a810f0a25fc3c789870f06261428f880b03e615043fd87ad16222d7416387f50c2e0ac455986ad0de60384195851b006104ae52b862f0caa2b44237813e80bf0bcc17a82270256049c040841b043a017c12845258a8a148e141815e83e708e43f981f315021e144bf878f130e297440286210c4a2044288880a83e708e43f98a5d100a07cc28f880b0c4220442918a810f0a25fc3c78987057e292423f82c70172265452e880517122eba0f9ca5d100a29940f985238a961ffa0f9c2390fe6297440286210c4a204440581f3039a1fd4291852483e708e43f987f915021e3c4c3897300421e144bf878313021fec3d6869f0a3e003c409880b06560cd40e28523101e01640f982188a4b07fc0df880f04ce0a6410941f38dc21ab40f981d88a472a043c2897f14ba1fec2bc8ab317620814323863307da124c23583e88a3f297453f451b88c61ffa1fac54d02bd08e652e823884bb18bc2d983af0caa0cac083420b81fa0f2c12e41a3852a105c0d187db044e082c02983f485bb0a8c16e43b387660f0a289c2770a51141619688f082cf059c262450388322002263c651092e131c27c80df089e0124202448d866e0cd415588c914c61bc2177c5b306fd0abe1b882ab0c362c0437b42a78e9a06a4153421990122fd40f04091910602420f4c1e90f2107c6177821882b31ee400387c081c31504316878f12e214041ba80e1174a022c5d5407180e207c429640ab8a8218b43c2897f176214043c1898500861e3c4c383fd02b21a6c16382bf0b060e4c1a682af015612341d086b285731ffc2318806812b0ae404a41c383860252119cd410129028e11980a284db09b404a415582aa0252276c505012913ae2d1809489cb1af404a44e392320252127c24f012908b6116809489b72b9c04a44d7909e0252236c46d0129130611984c0843b087404a414d829a025213ec27d0129132e2a88094851b0a3404a44bd8aa6025225dc5cb012912e658d809486870d0c04a44af846626f2251c9b10129121e4ce809488fb305c04a447997f6025222dc73b01291166338809488af25e404a4245848a0252228cc570129111e50a809488832e9c04a443f89d6025221bc5a5012910ae51c8094884b2f5c04a442396aa025220dc83f0129105e2d58094837306e404a440f965e0252201ca9b0129100664f809487f7284404a43f593e2025202ec05d0129016e02d80948487090c04a428985120252036c23300d908ae115809487df165404a43eb846616ba030c061012908a6114809486470c8c04a4295852a0252035c23300d5092e125809480cf019c04a406580ca025202fc05f01290f9e2d3809484a3094404a432784660c9a1f1c59101290f2e2d08094861b0c3404a4305860a02520eec1dd012907460e8809483d307a404a4297852e025214cc2990129076e0ed8094862f0c5c04a430b8616025218ec31d01290c46188809480330064428862907950f6657a800481c7038c3164143942e025207bc0e701ee050a1e1c67d01290f0600283f509f1064603e81910fad089e11380948573032c52342658cde02ca131c26304ca1f0a0b4c169118507be233846b07b207342a0862d0f0a25fc4ca8501176207bc3238519175a34c448341ef8a8218b43c2897f08ce11ac1ec8bb1039a0714155878313022a343c78987130a11842bc8583114a1acc10382b903b2)) (q (ReplayFast.packedGroup 6 0x8960e782250dce1b5a153c4cd01190a8631a871b0f2a0ddc1ba864512c209fc2408762852302cc4268aef000e21ac149829100610a4e57787dd116a31a407142918602221431a8a2a851f18a441140b3800e21ac42680b306e2234c23589cb0472247c6348b110c5a256c05c87830b021afc4c08887082d08e61518651047102ce04680b3081608be23588d282e3119c01340a18142181a093c77d0102049c215410982e204220f9c4e5006106ae0d5811082af055c0184161875e09cc0b041ad8b26166449541a3893608ba0d0c58d18c1067e0f98030829b009c46c40f7893a00c2055c2fd015502d642082930c5e0aac05a814d0f2a1e844c086f5135e261c4b980b9033e2334398846708ba00c40d381a3119e042c43c830101ed067e155828e829b2f0c46982930a7a18bc2598a57034215b42c088d70c4a0a8c23f863d119a0bec398845d0ca215f432d8031119e13e40cf8277099e020205ac84105260ecc466814d12c61e6c05a81a1834e06640d040b585260ecc466814d12c61e6c37d89af0dea260405a8a8308c200c4467831701ee2e3205ac2950556068c43c82d503ce02d420b41a3867e1de4208816504be162c4dd84490a4e0fe20a6c2ab057e25cc45287cb029a21e40d1837d0f29068e45287cb020e27420a6c2ab057e25cc01088a50f9605340d68245006202ec0d1850b0d09068e15582910995053616a82a712e602e43a881a3033205320d1c2ab057e06fc16a853d0c4a0a440d182a10e990a9e312853d18d20a8c0e142938f962294316878f130e001c42f8785055625fc2598973040e10ec4e94291914a1f2c469824d040d0a3e5e189d0850316ec3c1426984e212ea0a5c629070903a62a48c84819f15243128920804f171401380e90c42069c067814a84c7118c484414b86f2052a074c6210c3e03a404682378006064e57b8896804f187c074808d004e064c31082f08327009c074819b011903ce29487d68077000c44e4027804e177401d88bb0326167c07988ea832700ec45d82a3004e14f42e286110c3e106407dcc7701e7152c630403b804e151c2a08236804f03ec45d81a701f6064c131828f06061884074808d0b8a09a40188623009203cc01d86230bba11a442080c3004e08de30f88d28077188c2ad88470fa222a443f88cd055a219419f861f11fa140401d8a290b0e1bec38086f512ea0e9411b40f381f203cc08584ef01c909a61bc8621029509962678a7c84c717141518238848f172453c4239834e0e3a0c9c5c509560c6c604412d85021eba07dc12d01f610642e280e90546184430682670586196a096cc610c4211a43d740fb8b3e1884140849e81d308e407d859f048e04b407485c503261a84332412d81f6192c13280e881f703a42e2826904c6037c27f82690b8a03a413180df01f6188411c84a7025a0a062348c6084d303a420f87730b8a1994268859684c70a4c59b40e98b8a098c07484a708321d7429485cf04d21832131c59f01d308e40748247899a1324632846318c103a611c85c50c4203a42318469025a0d1c47c42398b8a0db2110c0ad112d08064aa82b483e704cc17541ef9786051447e41d5843a0774123406380c60ec20e5c837007a214a0b1c1dd08f1007600e85d71205043e4bf8485173626542c2847b12b2190c24881cb0c260fa428c40ed8eda1d3c6a840898ec2196a02bc709130225fc38d886106ee05fc140404d81120232013c1c908ce117423481a7114a1f2c00382a310be196c15589f906561bec38087fd0dea039c01a810f0e9a013443c863b12720b9c11088d9015e058c5cf80ed00621ae402b86870756009a0cdc42f00062bda080c19b006102c602a80b10201074e14a828f071d06d6029839c83432a0c018417588fe122c22180d781ae00c208ac71f0f3631ec62188e9066e0bb207ac3170061033e24c8330811b0684046862512450236046847510aa033c4968ce3086a00c40cd88db0a960e8c31682050f1e00644c3865101ea228a046c47510aa033c4968ce3118a045400c808d124610d44ef8549040a00c43c787850746261c4ca897f0775045623a8855019e24b46718115033600c421a8923011b023446d411591b6033c4968ce3022a228c0da878f130e05d407ac47510aa03d44b980b9118a1fb42a584350d9a104c018888d088212941e941b58c5a152c0ba4115819e338c07a847510aa0a8c1c7838d065604544918557036a1bec4c087c70f86039c0f580350216084c3a681df03aa0b8c19341b588ea215407a82ab05960afc4b981bf0172084c08588e704e605dc3a6836e822b0a8c1c6832b071e236c23a8855019e24b407a82ab059623143f681150d9a0afc4b98317045a06fc0e681c5017200c4446810b19ee02ec31a80e702ee1a5c3e3836f0e121a54388850108c60b9c35581190859045646d832b08ea2154067892d19c603d415582cb0df6260437a87c70f86039c0f5846908c600d45f7810b120a24443a680b901ae0334229888d00620c9c3ad84cf0c6a07441b782e70d2a046408a80af0a0203b418786c108590686550890482d3091401840f581ea013c439413f894a00c207ac873040200da070c5290222042c02a84e081070684018ca5d100a0a44041880f0a3e202c540878f130e1e0c4c08031036a1fdc00387f50a721b3416a822d016a) (ReplayFast.packedGroup 6 0xde36d850b039e06bc0d9852f19ae00da015c01d011a012c0058865004a2d4c031400b80f2240c032804b005a009400e808d11521f44165807503be002c00c8545139e23d4588800f006202e4195830b048a1aa43c8806108f2093c10f81a30569002e0ef85570cda0d4414c8459051a140c1da800b005606c410a4075805a23342a3807c804300840e0833500e901f600e808d00f2240c3e88065005a22a429280190cda003c195892680f3187c012407581761a2a038c30b0061019648d8024809700b4012850b003a023445487d106e221fc110866d0a560064481891b0c6a151415685630a4a273c4af87830f1e1e142b8857f0dea25c44c3897f11ca2d2452d8a03065e0084474849308e211cc35582e90a0e0892016c025003a0234466804b005a0062031c35f048a0c2c03186a903d1012e00e808d0a9a012c43280710255018e1af8245061611b420784010d521ebc3c883e700c60264201404b804a187c4818627108e18b4038801d011a22a43e8841312ae003c58888f510fe06fc19580b900620914185846d0972103c02586a90f5e04843c8806507ce0204031809904a101c6012861f1206007404688a90fa20dc4466802d003213041fa402d88d600b202fc307006100b6226833b0789009602f801911fa00b400e808d11521f44038854100ea11ac4ea83530f0a0e14012866b120501c602f8019003a02340388385192619b2038c02d00e223f4481823b096901c602f8019003a0234056886511fa22a43e8866b0a660e14195823b001d00964bf89950b0a2d84544847b1716043c012807080eb017c00c802d11fa007404680270cda240c1fe838480bf00b447e854900be240c14188a90fa2057a02fc8fd005a01d402cc5490d8618b2025c227056d00e61638ce1057d00b647e805900720dc400c8541003a023402f80ad10ca18b43c789710f062614280802d03a2233403e80310126118c47c81f5003a02340e88299009616cc29681eb0422084c02a85fb01021df4645404b84520074046807900aa012a049c01d011a0dc443f8221186e19b203ec8a90fa2115c1228847082621fa03cc29903a2086c0058865003a0234018807901ca011433685fd186e050c43f4079803a0234432829901e630dc43f804b00f219a4195832080f30444269809309d6092a025c08109aa0b5a016c01905321e4402981dd0386084429882030362233403c807d04ea09cc23188f90dda321c275824b00c200b40d5403991fa016402f801d011a177401c886501921e44025845e819307440fb876f17be0872025c04b084900e64ef878f0596017c2a088a90fa20324423841303ca21fc018830b048a1e445a9805303ba01840b18cb5007206c410e820c819322a43e880c880bf150445487d100be0064065810510c9032e00e80cb0119017e2a0801d011a017c43280cb802603c4081845e80bf0074046862d0f1e25c402f8847070a076c22b80cb0cda00c41648c3702a9017e437801d011a22a43e8862d08261e1443f897f09ca00c41d08903001e0f2c186832b00bd016647e801d011a04ac43288cd0a9622a43e8812700a607ec00e808d02562194466854b014a05f400c8059108e0e140ed8457019619b401882c9138a24740aac30510fd016600e808d11521f4410589030c5a003c4ab878506561ab44bf821900b1049e00e808d02562194466854b024e07e40b6879102fa006414c826704360fec0df815482fb0074046812b10ca23342a588a90fa204160f9810482db049c0fe81eb003a0234095886511521f440b6884702fa00644ef87830f1e26040f28abf0062039c56a417d8532099c0e1416d803a0234095886502da006413383fa824f0074046812b10ca23342a588a90fa2049c0be81fb8f22132c43f8131082624fa0bec01d011a04ac43288cd0a9622a43e881dd04220a6410e801913be1e3c0b688470826079443f803106c6048425c416d91521f4422b84db00620c7c4a58902824f23342a5801d011a04ac432817d02da09e414482990032277c3c7897103e6211c0938c5110fd07ce4ef878f003a023445487d1082607940f9887e82fb0a5c0b6c211037e076c0aac957108d04ae0ff845f187601dc02a843709461e42082c8470193115c018894b129100be0738c54803b000c082801d1236142c16988a90fa2015c432802f065603242e6402f85a618bc00e80190fa222a4285853d1236015c432812b12e200bc1ba8279177a1e4407880c90ab104ae3d580c905bd015e3178339014e1e843d58a570c8a195456883f102561574237815509be015c24941558c5e0ce432a82ab0f8607ec29384b0814f0ce44b889870e1a29bc1bb8973156e1f1c3e1808b014e00840ae8257035e1b3a082c01d05a618f432788a90fa20dc405688650672003c1c284fd05b902b63728012803b0b4c317863d0c9e22a43e883710bba1a041c280ad02da18b44af87830f1e1e1400e81050b0226bc4b8897f10ca191423f828506ea281419e817d11d200c41858154850b0b4c2bf85710c5e22a43e882850bc2194c25f801282db0dc4169863d0c9e177434080ad0c5e15140b6886506720bb42f185e70ac10bb619c862f14de309c37f871a85d70b3460d851708390b8e115856a85bb211c00c83850cda1b7c04642c38cda023215ec62f01d60f5a15ac30b09c5)))) (q (q (ReplayFast.packedGroup 6 0xe0c62983751692267c527808b06b9028e12b872d02ad022619c800e802b03740d3865105460e3400a817b02ee114a00ac007034e1944151838d002a0224274841f010209dc30486a504cd02260448761034e194400a80050c1a0a9c13b808103d2028c0f340dd804e01fe16988d8802b009c1ff807f002a237c2ee80ad1242111c006856d04ea04fc06e865103c60a8c11c80fb8cb604cc3a6841f0145037601388d90a9623043f488a10c5a1e0c3c78785130226bc4b8899501ba07ac087887101f60f3a087c33905d60dd41bb8cfb04f611943c440fb8a9618b43c289950f06261428083c881bb009c46c854b0c5a1e144ca803d0d6e18a4429403d84ce14da00ac3ff00fe00342b6847f0c5e19043cd89ad0c5a04b40878795002a037431282a30c5e03ec05b83cf002e118c2a5890910d6340c195865a802f02d442f401587fe01fc006856d08fe18bc320879b135a18b4096810f0f42005407d83e3079e00f444988a50f96005c42f403d8a9622743ee88b510d6005e053862900790056006856d08fe0ffc03f862f0c821e6c4d6862d025a043c3d0858d15ca03fc00b8015112a18a443187190722029c422412d849a151c0d0410f87fe003403f856d08fe18bc320879b135a18b40878371004e2c5c2ee81e3025a16341f1824d016e07bc1e782ae821f024c234889318c21634001407f801a125c00f807f0ca2064a03fc49708ee0f9400683ff0ada043c03f8093034e256c002841f05be118c2a3854b11f223f422985210ad1043e24b8027120601fe105849708ee003403f862f08d21174467845301f2217c685884103c6007c449407f892e009c13a406d826601b43a6841f0ced00360bc83ff001a163416f810f062a01fa087c3ff001a163416f810f0586125c14d87be821f00342c683ff0bee043c060804902f20b7416fc8cd092e318216ec58d07fe0b7403fc23d00fd0b761618477092e024c06f800482f310bc2348178801b003416e817987fe2334161845d119e0a6c2b285f702f10b7600682c308c611a447c8093034e0a9c00285f7083e058c0d7427584ea236214dc2a70381003624b83ff05360f8c18a800d002e0054630823d0f650b3e024823d04c50a6e01383ff07d6159416182cf11b20a6c024823d05a7118c48742cf8aca15b44a2879b135a0b3c126862c859f0b0c14d427588d2240a0f1c3a907fe0b3c0138627095d037613386290ca203741ff8027054607ec3078b1709e20f94169842281bb0ffc2b2802705a603720bcc10f0a5211a4002847718c103762fc85650be60ffc01380dd04ea078c10940dd8a5217dc2fa85f307fe009c1fd80550102037416e817902150b762fb85f50009037606e80d5064a2c5a16bc05502c50b4e31383ea83c7078c1f581da83f7020c0fd838e859f009c167823882c7058c0af80808423014c4068210859f07ec3148b168537099c0e081b109d205ec14d42cd8c52024a15ac62105690ade0cc838e856b009c4b6846b004d0a3644982cb08c60efa144c0c111d90a16153845284f30174018425781ae04fc22141cf88aa05e40e74245837e072422d821d03fa0c2211ec2a7089d089606a822508f9063e27c809f031e0202114c2670251054e08781b0820f1e3c3c2898712fe041a099c133064d01b6099806c80d304cc034403182a600c20a7c14f006105460a88030844b0c740184221864600c20c7c18f0061087e2558030841b12a4018420b893600c20c5c18b006106360c6803080bb0174018406180c200c2069c0d3006105260a48030833b06740184197832e00c20ccc1990061080e180803083f70c4c01840d581aa00c2033c067006107e62568030824b04940184121824200c2091c123006107de32784dc83eb193c27e41f38c9e0daa0f4c64f06dd07763278680839f193c26c408d8cd202320e0c661011906ce332808c8363198c04641af8cce02320d6c4d1011906ae205808c83470ca404641818ba602320bec361011905b61b1808c82c70d64046415f86ae02320aec365011905561b3808c82870e54046412b869e0232093c3550119044632e808c821f173c04641058b8e0232060c0c10119040e32f808c81cb0d7c04640cb8ce60232064c39307d1031e3178654815f0a6424340ad8a1606b204cc31109b5007e00f800a8127002c44b40919142009c00c408585560704497871b0e3a26044aa8201059e32944b9403785560cb431a80370e360a841bb8b4902ba1c4c38582ce806f18d419682ab13021bd401b82cf015e28ea03ecab712c61c7c63d879b0e021bbc1558283125e08f452c8337010a024442e4079956e258c3cd86fb0dea2604155832d0c6a0bfc51d8961059e11cc2bf87d8806f00dc54a86ba80eb087c018406589920232031c8b50fba247c634852280b714ac046404b817e02ec471403f807e010455f87b8806f0cb4166402d80ee087402d81dd04a100ae233800a804b2a3416682570301002e649800a803b080c125401b97a61a4a005c025003a0234025800b10ca0d7c00d85570cda2cac27986650f92132428187ae8037012c005886500f2240c016802511521f4400c85250036077c11488908037019403c8903005a273c3c2897f16ee1e3c4c38783130a1f4445485250a8a0074046800b10ca012c012802b0062310c2428733018e00dc00d85890f21) (q (ReplayFast.packedGroup 6 0x7fc14440d3818212ea025c62d01161e14284897f038a07342428bb111c6012c1588b5c817718b4588808b12ae1e1405d897f0d5a12145d887328167009c444408b8922160c1ef401b809a12f400d884509420e6a032c1050535018e02d82a7053613e428981b28013095c06b813f02020b0c3ae84f901461cb41db81ad00ca01c4004814e80af068414f808080a70a7c0d080fd02ad00ee13b816d0101002e117800a803705f40a9400b91a60434181892110d60a3c005801b0076014c0318651054603ec059405390d60a3c42683031242006c01d82ab001622d43ee80b305aa221419f825b00a6194448f830102720392029c86b051e2134181892100361f7445a803b001602cc16a888504b611fc3178d0b11fa0dc44e58295071a13fc27c812f083e106425b817b010226ec13987ab0422261c1db8c2512e500ee1818921051e213445a87dd113a00ec2eb842f0c5a029c02b82ed0f423512010c053024e2c2c06f401b91a604344358021003622744698063059e0222031c28f109a002c18182931241008600d889d0042022416788d280430a3c426801b113a0a54180889d035602e44e5808a80370c0c490800b116a1f7400d86910586034a00dc8b5051e21343ee800b01b6006c469824d00c5006e00d802080c706ec47e80db00c6030423189c080c7018c48f40db81b6234c06e81b3054e098a06ec8b50fba0c0c49085dd06d22214147884d065605f4007854701b9036e1818921001622d43ee891f01a723d415440c581f20a12005c0d30015026e08080d701c205740884053824e0baa005c22f0202014c435828f06062484005809b0166080c442882301ae04fc35f844301ce1cb418c8113029d026e147884d0606248445a87dd113a00ec19c842f151e015a044c2a304ce06ac17d4053845e208c06b8101027e095c044891f0d221d7427c872d076e0a9c0a7805302110226005882301122274031c303124210bc2ee80628113035c00581990112247c06582a301170e34579816281130a3c18189210bba0a4202bc0570111002e117800a80f3065c0c5808100e20682005c28f109a0c0c49088b50fba022c03c837101362214005842f018a036c0ee862d0bba015c43580d385e6004a062c0790016035c09f842f01362214080808b0d220b0c06980c502232bcc6a640c590d60cb406240d385861a44080832b022213dc062815502ba0d1404040c5851e21341568303124222d43ee886b05a6056c08f813681370404062813f0135031603c80c501a50396317867f05ce1c4c38889ad0f4e18b42ef80c68137035c072408b851e21341818921116a1f7403c8101001604fc06b825709f213fc25b83f301ca2214156863501360484435816f066616f43d589af12e20e0c1bb837516920b94045825502d105be0328c7703620604070412180f20404005813f01ae0394442832d0241026e1818921051e213403c8101001604fc06b80e5110a18d415684f9096e13fc1b888b50fba0cac0bd812110d6026c2de81f30f5626bc129897107060ddc1ba8b49011605a615088c8813705ec080806502ba020402e809b047e053a090c30312420a3c42680790202002c09f80d701ca221431a82ad116a1f740b7850518a20ddc1ad8369169209fa072c16903a9002e03c800b018a0394069c10100e210fc069812103a9034e40f80d30ec90756038815102ae048c17e412180e2082c1068c77083608ac3b282f700c204840ea40c580160314072c88501ca014443540e580160a3c4268303124222d43ee82cb006e0bc2062c32b06e200ec147884d020222d43ee816d02fa0394040886b00ba003c14b8afb083e31a203cc89d010601e447e80f5014704fc06b80a280f322741818921051e0f0c4264037865a18d4156807902b600dc2bf80c5131e2fb436c86fb09061bd43ec401b801e2c444ab8337017602fc00d4021940a003c588802112ad00c6092827900621d3412182f6825f0a3c4268007034e21ac18080b9018604bc47e43038c42208a180cc691621040e08184fa80cf07e4033815685fb01843b242fb8182183c20f81ee85eb06a45b442db81ca0b6a179c46311a5037616180c1097a01340d88c7702da0372178c86b116a1f741b4429f82da0a7a0d0c17d03410a7e038812105e903f602e808081bb0a7c04040a181fa1e3c050812d01ba1f7445a83cf014e21aa050c0a101fb03f444e862d020f152c44940fd825a18b4317853d01fa152c0838537119e176c42f827185560ce468183d6820f18b4222853d078a18e207ec12d0c5a000c21785dd0fba22d402b83cf10d503763c2897f14ae15b43c78271140e0b8c06e87c5148a1ef206ec5dd01ba21dc05383cf10ad028613883db113a041c45080270b1e03f413380a0820f223c3e0878512fe1e3c4c381070a2212f443a42eb871a1c3c0d681b283df058c0f741af85860a9c11e81af077a16cc55580c085d306b438742dd8a1a222a169c921116a04c4435427b82520a6c1e241ef8182032c0d841e380c2034c0ab41a1844e0bca0c8c467120505de46c89210c5a1e3c4c38783025a228446087e902ee21c41558b11133e0afc05c837d1116118c48788e703220d0c04041798b52055a0bbc12d000e2282096cb5f07ba248442987e911821dfc044810f90e2222400940dd855a18ec1998971130e) (ReplayFast.packedGroup 6 0x1d5438f879b08c200fc5b18b8b114a009202bc2cb0032030415280bb0f2a1e843cf88a5130225c43aa803f06420cac2468053811a023c02940358a82006411280350f6a0d0441e8369016220e40fc80f7097a211201ac54b0a8214f4031851500ca0a6406080630ada182c20a85830aea10bc16582ab00ae2adc5c586fb0e06258c4c087550e3e00fc5b18461114a04dc01a80258e7e1f7c3a580250e85018e031806588c2004c5fe40638532015c4b08647006b11fc01a887880af0b2c21787950f4226044c3803f12e62adc0df81cd038a015c45286b280af030431b80a503b207ac14481b504290006015801908d6018c2c185750002015c032806f8c520d02032c185178225c41bd832104b21a8c245862d0e2a2d8c3c2878d12fe1d545c58409011e021c2738141027a1184054811d13d2131202bc185178225c41bd832104b218b43c2897f1716229439c804b0df201bc143400180c615b4217822500ca18b43c1878f0f0a261c4ca897f00ae18fc45282190d6a00043e5816a80030afc0a382c70562000202bc0630ada0894032862d0f0a25fc3c789870532280c52482bf037e015c43c4063885e02f4031848b07bd02f64ed862d07be257c0e6878509121204309863101922e42032c7b5068220f40988839016207e407b80651089015e038825100ba015a05dc48b0c8d02c606b8009107101fe0ba839f0481019608282e2801301c4004402586e60092028c04d000a002c028806480f3119c166406588d62fe4031c22510810146028802a80a712dc162404d934a001201ac07101ae0022010c1a305c5002603c8052800b00240d581a705d600140048163004200d43248062806b069c00380b0804306ac17a8163035601940d8401b83560134174801a800b00240d58021001201fc00280350c5209d201ac009000a058c0af832b10e2214c017c02d01e600bc01a4005800a002403fc1ab00fe1872059c29503cd01fe38781ad0099001603f800902c606a40d589330009027e2878838800b01fc0048163035206ac00580190a9215e404f800508fe1054323879d0e6e17a42d981c0813703cc0a4818e80ff00240b182a7024e00b2032c389070e0654135404d835606ca016c1a90161006e04182030715003e250875c801300b4310800b0036003c1a08009021e016400c84b50a96217c0628022801303e400d800f068200b4005842f001221c4009809b009a017e0598018809b23043f485490c5a1e3c4b8898711c234ac1958735026a222c5f282db01c203c40684009805a002c02880190012013422280c5030e1ee442f805b8a96012a026c2c30532085c1e2805b01a6043414483f707c607fc026886280b71504280862d0f062614021805e80a3152410280e918720e7c30b847f117e110a00dc6290059003e07c82cb005a10bc005800f0396016436682ab00321bec4c08985003601fc1428b13035d006e165800b0d9a1bec4c0803f12c61e6c38f870112ea07242c288611762191c3218cf5048218cc1f6849305a21cfc0c18108801f03e4005801b0fd22304429800f00a20064161807f047a0a6c02480c080a3277c0f2878e801f03e446087e9059600b408080090032033c00782dd007701c4051401b81f200b4005803b00360b0c00c89df040a01444d683930f6a045200dc0f90076002c016805b107a1ed44a5801906d220e4420801b009208f4214405b805a002c01d80510032016c153823d00ca13d4024804d0629016e00c83c500b602ec060822881770b2c2a0862d0f06260401f805f8096118c452405b915a1f54467854b017501462a4820518720ee460f403b81ce00b607c800b0076016c0138019005a014415381b3065604ea028c03b001600b4049802700320164504402d8126014401d8027003203e4005809300b6017c15381b300c60cac10f80bd13be016c153829b036609dc2948005082a16cc01380190a921e2c39b85e90ada016c153829b036609dc294800500c6129c24c8b0d004e03f457a830d0c46135c016877a817b1524061862d16221e3c3dc885b11c1017e00580f9012600ec01380191412152422e862d0f06260401f878f130e219c4568cf71622003c20982210202087c05c832b1102055c0a8843f00c2048c3ba403b817a024c55c8379088a004c15380f9001611a402f80190586044401d885f0f96229443c8261026218d43d0854111ed017e00580f908d20de406d8585088a004c2a4885f0f96229449e8131129606fc43c80d500bd036e2c284450026072c0e4846910be0aac12084390a39008e1e2802301b5017e02f82c8821b03040db40bd801603e404980bd157104260bf8788817b0424049810d058602f400c410d888a004c1538093021a0064088803b08d2217c3e588a506d221e2088c1a51265043604980bd88d215e42228013017a123c5fb40bd844a02f4420410986f2024a02bc07100ad02f62bc854913be1e144ca8d3112fe1e3c4c38783130200fc05e8b7f01d2109c35681e081f30a3400588930a96216407c81090c52064a084c83b055600ca07ec02700b60a9c031829b0366129c13b85e512d60f6201dc2a7053600ec0d940fb8c42024a07cc0f9114218840c940f9832618a400587c1111e20ec07c8107009503e60c980e78016002412b8019073e0812072c23104950376219851881b7))) (q (q (ReplayFast.packedGroup 6 0x105c195874d02361f0a017c041000e00ec021800b0a92152c01740438c5a030c5874041834e00e4429403b834e00e443840358002003c11b402f829a235a007c00f001600bc007800b0a9218a401a80968073101c0e94035800218840bb4033801600be6268000801f00bc00c8033001e18a4000800b00720f140208267007600d419c82ab07ae26044d78c2b05de031a020c001001614042a0862d0f06261402182e1006a112c45685d680730004317800b007200ec138803580020014005885f10b61ee42a5804b040e00d4038861a8077000405b8341107a1a7c31640398002002c00285010a8201243168783130a26bc021844f096e2b4419c8ce710b620dc0258101007500d608080a2801f002c00788930a9600bc42c80330c521f044478001001620ec1558206805f004c2228019078a0364368400f803200cc000800b0ca2001403c83a9045a027c14c800700ae186c0078267005e0f5c4c089af0b76104412e83c506fd00be005885f10b61ee402d400f8ca20014116800700ae186c0008299034e0e34195800b00f20ea404f862f085e14042a0800f162202fc045895b13320af41eb8575008207b43e78034801f002c2808651000a08b400380570c360a640d3838d00f20ea404f885f005e00041958651001e18bc2178005088a131c01a88630f2a0f8c01c4057800a0ea432881a7001e210402b84631092131c42283e304d1015e0058651000a01e41d4822d013e001c41b82b300020a640d3838d0656003c317842f0a02011c42484c7108a0f8c01a8795007312cc23f84f902f6091c0f440358dea26bc075816505ce195c08b81190c0100ce00c8027000a00040968091053a19440d3801500f2003c27c838d09fe05ec20f808104e609bc1088069076e110c066878103a2084c2ff824a80530f340e7844e8047020411382f6800b000401180050bba31a417c800a804700cc011802908d2270a019c8d90053188c011c0290046214c23489cc805f118c10b40299082008e0058059000b00640178023000a194415181fb01560aec003865b0656052c000800b0052281c3ca89af15a2031c3cd875f0dea18bc2c2802308d221e442f82b305b20b9c0b2825f0446046407685c10a02150406e86ae805f0014166819b000100a600c8005138a008c0138ab88047018c002c023000a21440058001004e214c503879b135a02dc3164005800a002c0118001005218f40398a070f2a00644d7802f0ca208e415182670266097432d86b10c1d00be000800b00e6028450387a1130e16140e489db01de0624163854b073e024c05c844309420b7a014c023000204b404880050032001c11c82a3004e21c4099865b06561d341a5802e8047334c0028029001607240008023150500a600c800b039200cc316878f130e267c155862d0f1e261c16380b908c211ac5fe89470faa00a2019c00b0a960ad446c4005806600140058585000202dc4ad4033800a21444298035004d00160028033001600040e48a070f42261c55b805706e20564005858503920004503879b0ebe33d43d0898701de0b1c1a6843d0071015e0058001140e1e844c381c901de0b1c1cf843d04ae024a019c0050002002c50381c900471e844c38ab700c9001600c8001025a008c0198101004e2284328801511b2118c27f84f9121e107c0024033804600640198199056a118448784671206035c028c4050fad00ce000812d1349008e00c8023000e0abc00585410065008e000812d114205c407d4005899e130a000c06f00ae014400580050002008c669848b1872006424580cb045a027c02e85411239017603b82fe80af01440118001000a002c03f805701960064043819901ea023c0cc80f500b9023e43f812b082d017620b80d702c6019c210805d0ced021e31a80e880ff10bc028863d0c5501de133824500ee07ba028c0510c4233240024051800a01440c8407981ea0a5415b405781ea0a5402b4023804601be002806388ce11ac4c64023800a334c0118063000a002c664848b08c2147400982ab17f9008e0058059000a0064233846b119a035c0114063856a002c02c80188047008c00080050196099c06082a3021a303c473840c80af0e1c1c7819d02c5008e002846b00460014233898c80470014005805100ae0064669846b11b214d401140579842334a028cd0d0009013e31088cc806b119c4e640298c5a119c1e34025948607c2000c03500160014000805100f20092011c85f0052008a012c02b009e015c012802b009e015c0e4877f12ad015e032858503920aac03f851c80a3001403c80051142002c000883b00a2014e23083be80a307242c286cd020e3072027c09d039501360fe87d68003000401ac0fb08ce0012000c00500023322012c04f10e1000602680050016014401580010a96150429e8019053200d4012806f030a0064060829900ae018c2b685750b06182c20a88a5010e1e843cf89710eaa0c845b1805306f5021e24584611716292439c873f0d921d2c0438759058a13140b38b63066e260a043cb8b0e2a061424589710d460c845b1837b0de2021c0a0813d01520472031c2a501761e843cf89710eaa0c845b180538656096402988c880af18a43da402580ca122c00c85410182152c29e82cb0556015c2b685750b0614543058ab7082a1bec38189631302) (ReplayFast.packedGroup 6 0x9c328800b034e0004467890f042e151c01482a3000e002400a8b1100ba0e34012804d110218b405c846900aa302c47c806b022604fc0a74015804e00a401040018032009c01480070012001401180030ca2069c151838d0052001c012805500ba009c00a833109f2000446f84cf1225008e00180170a8e11a443f8865050218b2005c007000a002a007c65100f1002e001801900520a8c02d803f005e084c1d3801c8007018c00140098042080c11c40038026006c00480350006015c039800b000a075a005c00b19ee003c67b89630f36123c0618b110c2a2e6c2428a51086211a401983930e821cca007c9630f36123c06186150e0e0e7c2b680588017001445487d10126022400c800b0b020924071400b800a024c02280df0356003a004c00504ea001401a801f000618bc00480931a162162004c035000601cc02580050016002401080370031008632882a300ba08e432d804d00d9002e3178d0b0515002614a805b0096001443288cd0012010c10d801903d607f402a854d133221fc16a807a8013194401780b30061000e00280730096008c00580930072000c55c80050126002400c8af7051611a414185810f962294394820100fa0a9c38e8771038e0214430837b06560cdc42e81730119002606082c304f5000e01c80510032000c3f488c110e222845bd841305562d7444580b90012082c0cf80650041000e0028051003200e4049804500ea00f4029846910be1f2c43c88a50005014e0dc89fd04ca0872028c0c10586014a01ec0050996016c049804500ea012c2348071000a024c22e88cf054e2c343a88061007a078c028820b18c100e600289310125002e0398023008a00140d5800b0112006403c874504ea186c2c0803900ce0b0405c80f306f100e6466887f0a9a28d2011c023000a024c00f8af6804700140398023006a09d403b800500de00e400c406f86e201fc0a280830096194411c82a3071a01bc1e28161041e07a203fc0770096001443288cd10fe0cfc23188f90ade08244c78aa70f2a02e40df8c6701e61a5400c40778106012c018829500b603d403c84170bb2010c0fe812903d209941e2406f880a07a40bd809a804701cc0028203004608e400c803900af001413a4039806e11a400b4037919a153401b4035800a1d12011c20301060dc4002829500de00d401c802300ae01940dc87ae8047080c105802280e7119c039404582860112039c005192500c6002804b00b60a5402c803104260e9c1ed80e480df001402d829500de0162018c00500960a5402c804d0769008e0928031033a06343a6802280df0e9c128404583fa0112033c96312aa1e6c3c28c671745019601a803911bd00a60148018806f256c2c080188007000c01b4001815a0002031c0ff00010046008800080bb140c000405b83be000202cc27d0001015e119800080a713b40004051849e0002026cbbd0001012e11a8000808b1744000404387a20002020c0af000100fe22c8000807b1144000403987de000201ac3e7000100ce001854e805f0d4400040298aae000200dc6270001004e30f8000801f000411a81df052a086c16b838c801704ac00d40058c4a0002001c50b0003002c007801300022ff40014001800204b4002857b0005002e019800300160b2c02980070017002c4d280028017002c310800317fa000c23582bb000202d446c400b800618a46694005800600040058029000a0e5c1cc888f025a00d441e82bd05560192002c00505960194001400f88c2000a002c00f0052024c3108005001600f42a08501005200e40018001001e024c3168a9902ea2dcc3c24005805200e4005803d0a8200040178004807b00a401c8003007a00144d280030002295c3ca87a1130200fc0538064800b000c002822519a500f601480390002002c2b68579003200f4020802f8c5a1e0c3c787851302261c4ca897f007e00bc25940418072002c2bc80190ada152c28a80390002000c0fa8005097616cc449885f06722adc53580c6807b00a401c8001000607d400284bb044a00f42d9883b106e18b419c8783135e031a01ec005044a02da01cc001025a2282017c00309121204000862f001e002c2ba846b05721cca014c007007a00e4019800501ea000c005819901ae1504112802f08c200a4155862d082e1e0c1958659021500a606b8199000a03d40018001109201240148178805f001407a8371000600bc0004039807200f63108032805f00bc37b40398066035c0cc8005000600042308039121e01e402881f68073000c2308033127600140cc80f501ae019c001800102f211fc07b8029062a00e400c804d007900e6000800b0a9228b2019cd07000500be03c85dd03ed003e2338003801e000c01780930106001407a800b000208e401c890118d230fc48140038002003c0018af7005e020c00280f50066006414e8651071d00ce0198042806b0014112402f805e003c020890311521f440058035108e08ec0254035800200bc0078041120618bc01a800b008a19440748900808300d40028040805f00040178035000a0ea400c800b008618bc247845d0af219042348795135e001404c8311034e00044678095000e076c20b8751065628f413284cb037a07a2021c005157201060d38038805f00d40d3802f126200141e1402f806a0014017403b852a)) (q (ReplayFast.packedGroup 3 0x24001804900160032004c1a7035600a400c800915c500362ee81a703561c5c1c6870f035a0f02005c163047a00b2004c2a30356058c20f80110c1e0034081400180020024231845d009e2362004c0730002002c00a80088017003c02f40098006069c0098009008e002c007c00708c6005a004c01900060a74017865100520104007800700b6070c02e841f042601a400e400180e600d40008009002a004c02b4015800615142c0895a8013000c0d380130012002e003887100b621ec5e8826d11161e0c4c0803a8013000c0d3800707860014004886505aa21ec43f40098006105c19583d48003000c01a80730032) (ReplayFast.packedGroup 1 0x5000200ac0028003000e012400f8469047a1ca2000c00115ee001e00280930003006c00380730002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474136 : (runProg 6 (evenMask 217) (s2474136,get4 s2474136 0) p2474136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3969,(R u1 Z3 1),(R u1 Z3 1)⟩,Z961,(R u101 Z1940 101),Z2899⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4057,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1196,Z2332,(R Z3312 u124 124)⟩,⟨⟨Z545,Z4136,Z545,Z545⟩,Z1529,(R u57 Z2490 57),Z3568⟩,⟨Z768,Z1642,Z2768,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4005 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R Z2058 u100 100),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z370 71),Z4077,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1225 84),Z2366,Z3337⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,Z1545,(R Z2567 u58 58),Z3619⟩,⟨Z800,Z1724,Z2794,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z458,Z4099,Z458,Z458⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2401,Z3430⟩,⟨(R Z678 u30 30),Z1568,(R u60 Z2649 60),Z3706⟩,⟨Z869,Z1787,Z2829,Z3909⟩⟩,⟨⟨⟨Z290,Z4039,Z290,Z290⟩,(R u7 Z1146 7),(R u60 (R u44 Z2229 44) 60),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,Z1447,(R u44 Z2442 44),Z3501⟩,⟨(R u7 Z714 7),Z1594,(R u37 Z2712 37),Z3780⟩,⟨(R u84 Z904 84),(R u101 Z1898 101),Z2863,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3973,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1973 7) 37),Z2907⟩,⟨⟨(R u7 Z339 7),Z4061,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1209 84),Z2343,Z3320⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4141,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1533,Z2511,Z3574⟩,⟨(R Z780 u12 12),(R Z1655 u92 92),Z2773,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,(R u57 Z2076 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u1 Z392 1),Z4085,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1232,Z2370,Z3384⟩,⟨⟨Z641,Z4161,Z641,Z641⟩,Z1552,Z2607,Z3644⟩,⟨Z804,Z1731,Z2799,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1124,(R u44 Z2177 44),(R u122 Z3203 122)⟩,⟨⟨(R u76 Z467 76),(R Z4103 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R Z1335 u89 89) u92 92),Z2411,Z3449⟩,⟨Z697,Z1580,(R u60 Z2658 60),Z3746⟩,⟨Z882,(R u44 Z1820 44),Z2836,Z3913⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4043,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2237 44) 60),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,(R Z1472 u30 30),Z2463,Z3519⟩,⟨(R u7 Z725 7),Z1600,(R u101 Z2742 101),Z3820⟩,⟨Z909,(R u37 Z1907 37),(R Z2880 u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2911⟩,⟨⟨(R u71 Z361 71),Z4066,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1215 84),Z2349,Z3324⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z4146,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,Z1537,Z2547,Z3591⟩,⟨(R u76 Z790 76),Z1659,Z2783,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4013,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),(R u44 Z2118 44),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z415 65),Z4089,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2378,Z3390⟩,⟨(R Z651 u69 69),Z1556,Z2630,Z3663⟩,⟨(R u1 Z817 1),Z1757,Z2805,Z3901⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4030,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1128,(R (R Z2218 u105 105) u108 108),Z3225⟩,⟨⟨Z473,(R Z4107 u100 100),Z473,Z473⟩,(R (R Z1365 u28 28) u59 59),Z2418,Z3472⟩,⟨Z701,Z1584,Z2674,Z3756⟩,⟨(R u84 Z891 84),(R u37 Z1885 37),Z2843,Z3921⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R u37 Z2281 37),Z3298⟩,⟨⟨(R u76 Z522 76),Z4125,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1487,Z2476,Z3545⟩,⟨(R u71 Z742 71),Z1606,Z2755,Z3827⟩,⟨(R Z938 u20 20),(R u37 Z1913 37),(R Z2885 u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1021 84) u92 92),Z2051,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1221 84),Z2358,Z3328⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,Z1541,(R Z2562 u58 58),Z3613⟩,⟨(R u76 Z796 76),(R u37 (R u1 Z1678 1) 37),Z2790,Z3875⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,Z1083,(R u44 Z2128 44),(R u57 Z3117 57)⟩,⟨⟨Z440,Z4093,Z440,Z440⟩,(R u57 Z1253 57),Z2385,Z3424⟩,⟨Z659,Z1560,(R (R Z2644 u113 113) u123 123),Z3670⟩,⟨(R u65 Z843 65),(R Z1762 u100 100),Z2813,Z3905⟩⟩,⟨⟨⟨Z264,Z4035,Z264,Z264⟩,(R u7 Z1137 7),(R u44 Z2224 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z480 76),(R Z4112 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2432,Z3489⟩,⟨Z705,Z1589,(R (R Z2694 u100 100) u124 124),Z3764⟩,⟨Z897,(R u101 Z1891 101),Z2856,Z3925⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4053 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u101 Z2311 101),Z3305⟩,⟨⟨(R u76 Z529 76),Z4132,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1498 u89 89) u125 125),(R Z2484 u108 108),Z3551⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),Z2764,Z3833⟩,⟨(R u84 Z947 84),(R u101 Z1935 101),Z2889,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u101 Z1941 101),Z2900⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,Z1197,Z2335,(R Z3313 u124 124)⟩,⟨⟨(R u76 Z574 76),Z4138,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1530,(R u57 Z2493 57),Z3569⟩,⟨Z772,Z1652,Z2770,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R Z2059 u100 100),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R u84 Z1226 84),Z2367,Z3339⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,Z1546,(R Z2590 u113 113),Z3620⟩,⟨(R u76 Z801 76),Z1726,Z2795,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1112,(R (R Z2165 u105 105) u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),Z2404,Z3443⟩,⟨Z685,Z1569,Z2650,Z3710⟩,⟨Z871,Z1791,Z2830,Z3910⟩⟩,⟨⟨⟨Z291,Z4040,Z291,Z291⟩,(R u7 Z1148 7),(R u60 (R u44 Z2231 44) 60),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z485,Z4117,Z485,Z485⟩,(R Z1468 u30 30),(R u44 Z2448 44),Z3505⟩,⟨(R u7 Z716 7),Z1595,(R u37 Z2716 37),Z3784⟩,⟨(R u84 Z905 84),(R u101 Z1899 101),Z2866,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1974 7) 37),Z2908⟩,⟨⟨(R u7 Z342 7),Z4063,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,Z2345,Z3321⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4142,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,Z1534,Z2541,Z3575⟩,⟨(R u76 Z785 76),Z1656,Z2776,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R u57 Z2080 57),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R u1 Z395 1),Z4086,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1239 57),Z2371,Z3385⟩,⟨⟨Z644,Z4163,Z644,Z644⟩,Z1553,(R Z2615 u59 59),Z3645⟩,⟨Z808,Z1732,Z2800,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1125,Z2183,Z3204⟩,⟨⟨(R u76 Z469 76),(R Z4104 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1341,Z2412,Z3458⟩,⟨Z698,Z1581,(R u60 Z2661 60),Z3752⟩,⟨Z883,Z1841,Z2837,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4044,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2240 44) 60),Z3292⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1473,Z2464,Z3521⟩,⟨(R u71 Z733 71),Z1603,(R (R Z2748 u113 113) u125 125),Z3823⟩,⟨Z917,(R u37 Z1908 37),(R Z2881 u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),(R Z4067 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,Z2351,Z3325⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1538,Z2548,Z3593⟩,⟨(R u76 Z791 76),(R u37 (R u1 Z1666 1) 37),Z2784,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u44 Z2119 44),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z418 65),Z4090,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),Z2380,Z3412⟩,⟨Z652,Z1557,(R (R Z2641 u113 113) u123 123),Z3665⟩,⟨(R u1 Z821 1),Z1758,Z2806,Z3902⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4032,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1129,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z477 76),(R Z4108 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1366 u28 28) u59 59),Z2420,Z3473⟩,⟨Z702,Z1585,(R u84 Z2677 84),Z3757⟩,⟨(R u84 Z892 84),(R u37 (R Z1888 u5 5) 37),Z2847,Z3922⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4049,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1172 71),(R u37 Z2285 37),Z3299⟩,⟨⟨(R u76 Z523 76),Z4128,(R u76 Z523 76),(R u76 Z523 76)⟩,(R (R Z1495 u89 89) u125 125),Z2477,Z3547⟩,⟨(R u71 Z745 71),Z1614,Z2757,Z3829⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),Z2886,Z3962⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,(R (R u84 Z1022 84) u92 92),Z2052,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z4072,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,Z2359,Z3331⟩,⟨⟨(R Z621 u5 5),Z4152,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1542,(R Z2563 u58 58),Z3614⟩,⟨(R u76 Z797 76),(R u101 (R u65 Z1692 65) 101),Z2791,Z3876⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1089,(R u44 Z2130 44),(R u57 Z3118 57)⟩,⟨⟨Z446,Z4094,Z446,Z446⟩,Z1288,Z2388,Z3425⟩,⟨Z665,Z1562,(R (R Z2646 u113 113) u123 123),Z3692⟩,⟨(R u65 Z849 65),Z1763,Z2815,Z3906⟩⟩,⟨⟨⟨Z285,Z4036,Z285,Z285⟩,(R u7 Z1139 7),(R u44 Z2225 44),Z3246⟩,⟨⟨(R u76 Z481 76),(R Z4113 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2434,Z3491⟩,⟨(R u7 Z707 7),Z1590,Z2700,Z3773⟩,⟨(R u84 Z901 84),(R u101 Z1892 101),Z2858,Z3926⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4054,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,(R u101 Z2317 101),Z3306⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R (R Z1499 u89 89) u125 125),Z2485,Z3563⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2765,Z3835⟩,⟨(R u84 Z948 84),(R u101 Z1937 101),Z2890,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z999 84),(R u37 (R u7 Z1962 7) 37),Z2902⟩,⟨⟨(R u7 Z336 7),Z4059,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1202,Z2339,Z3317⟩,⟨⟨(R u76 Z577 76),Z4139,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1531,(R u57 Z2499 57),Z3570⟩,⟨Z774,(R Z1653 u92 92),Z2771,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R Z2060 u100 100),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z387,(R Z4079 u100 100),Z387,Z387⟩,(R u84 Z1227 84),Z2368,Z3341⟩,⟨⟨Z635,Z4158,Z635,Z635⟩,Z1549,Z2594,Z3632⟩,⟨(R u76 Z802 76),Z1728,Z2796,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2170,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4101,Z460,Z460⟩,(R (R Z1313 u30 30) u58 58),Z2408,Z3446⟩,⟨Z687,Z1571,(R u60 Z2652 60),Z3713⟩,⟨Z873,(R Z1813 u100 100),Z2833,Z3911⟩⟩,⟨⟨⟨Z292,Z4041,Z292,Z292⟩,(R u7 Z1149 7),(R u44 Z2234 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,(R Z1469 u30 30),Z2450,Z3506⟩,⟨(R u7 Z720 7),Z1597,(R u101 Z2729 101),Z3795⟩,⟨(R u84 Z906 84),(R u101 Z1901 101),Z2869,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1009 84),(R u101 (R u71 Z1988 71) 101),Z2909⟩,⟨⟨(R u7 Z343 7),Z4064,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,Z2346,Z3322⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z4143,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,Z1535,Z2542,Z3579⟩,⟨Z787,(R Z1657 u92 92),Z2780,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4011,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1060,Z2086,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z396 1),Z4087,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1242 57),Z2373,Z3386⟩,⟨⟨(R Z647 u69 69),Z4167,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1554,(R Z2616 u59 59),Z3651⟩,⟨Z811,Z1734,Z2801,Z3897⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,Z1126,Z2188,(R Z3208 u125 125)⟩,⟨⟨(R u76 Z470 76),(R Z4105 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1363 u28 28) u59 59),Z2414,Z3469⟩,⟨Z699,Z1582,(R u60 Z2664 60),Z3754⟩,⟨Z884,(R u37 Z1875 37),Z2839,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2276,Z3293⟩,⟨⟨(R Z515 u12 12),Z4122,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1475,Z2469,Z3524⟩,⟨(R u71 Z736 71),Z1604,Z2753,Z3824⟩,⟨Z932,(R u37 Z1910 37),(R Z2883 u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1019 84),Z2011,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z364 71),Z4069,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),Z2354,Z3326⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,Z1539,Z2554,Z3596⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2786,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,(R u44 Z2121 44),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z424 65),Z4091,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),Z2381,Z3415⟩,⟨Z653,Z1558,(R (R Z2642 u113 113) u123 123),Z3666⟩,⟨(R u1 Z823 1),(R Z1760 u100 100),Z2808,Z3903⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4033,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u7 Z1132 7),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z478 76),(R Z4109 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1384,Z2427,Z3475⟩,⟨Z703,Z1586,(R u84 Z2680 84),Z3762⟩,⟨(R u84 Z894 84),(R u101 Z1889 101),Z2850,Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4050,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),(R u37 Z2291 37),Z3300⟩,⟨⟨(R u76 Z525 76),Z4129,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1496 u89 89) u125 125),(R Z2482 u108 108),Z3548⟩,⟨(R u71 Z746 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2758,Z3830⟩,⟨(R u84 Z944 84),(R u101 Z1933 101),Z2887,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,Z2053,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z368 71),Z4073,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,Z2362,Z3333⟩,⟨⟨(R Z625 u5 5),Z4153,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1543,(R Z2565 u58 58),Z3615⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),Z2792,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),(R u44 Z2132 44),Z3158⟩,⟨⟨Z450,Z4095,Z450,Z450⟩,Z1296,Z2392,Z3427⟩,⟨(R Z676 u30 30),Z1563,Z2647,Z3696⟩,⟨(R (R Z859 u89 89) u113 113),Z1765,Z2817,Z3907⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,(R u7 Z1141 7),(R u60 (R u44 Z2226 44) 60),Z3247⟩,⟨⟨(R u76 Z482 76),Z4114,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2435,Z3495⟩,⟨(R u7 Z710 7),Z1591,(R u37 Z2703 37),Z3776⟩,⟨(R u84 Z902 84),(R u101 Z1895 101),Z2859,Z3927⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1186,(R (R Z2325 u105 105) u125 125),Z3310⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,Z1527,(R Z2486 u108 108),Z3564⟩,⟨Z758,Z1634,Z2766,Z3837⟩,⟨(R u84 Z950 84),(R u101 Z1938 101),Z2896,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1000 84),(R u37 (R u7 Z1971 7) 37),Z2906⟩,⟨⟨(R u7 Z337 7),Z4060,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1205 u20 20),Z2341,Z3319⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4140,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1532,(R u57 Z2503 57),Z3572⟩,⟨Z778,(R Z1654 u92 92),Z2772,Z3860⟩⟩,⟨⟨⟨Z61,Z4008,Z61,Z61⟩,Z1051,(R u57 Z2067 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z389 1),(R Z4080 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1228,Z2369,Z3382⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,Z1551,Z2601,Z3635⟩,⟨(R u76 Z803 76),Z1729,Z2798,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4025,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1123,(R u44 Z2175 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z462 u12 12),Z4102,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2409,Z3447⟩,⟨Z696,Z1579,(R u60 Z2655 60),Z3745⟩,⟨Z881,(R Z1814 u100 100),Z2834,Z3912⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,(R u71 Z1161 71),(R u60 (R u44 Z2235 44) 60),(R Z3262 u123 123)⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,(R Z1470 u30 30),(R Z2459 u64 64),Z3517⟩,⟨(R u7 Z723 7),Z1598,(R u101 Z2736 101),Z3816⟩,⟨Z907,(R u101 (R Z1904 u69 69) 101),Z2872,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1012 84),(R u101 (R u71 Z1997 71) 101),Z2910⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),Z2348,Z3323⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z4145,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,Z1536,Z2545,Z3589⟩,⟨Z788,(R Z1658 u92 92),Z2781,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),Z2117,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2374,Z3388⟩,⟨(R Z649 u69 69),Z1555,(R Z2618 u59 59),Z3658⟩,⟨(R u1 Z814 1),Z1756,Z2804,Z3898⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4029,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1127,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3211⟩,⟨⟨Z472,(R Z4106 u100 100),Z472,Z472⟩,(R (R Z1364 u28 28) u59 59),Z2415,Z3470⟩,⟨Z700,Z1583,(R Z2670 u20 20),Z3755⟩,⟨(R Z887 u20 20),(R u37 Z1882 37),Z2841,Z3919⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4046,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1169 71),(R u37 Z2278 37),Z3294⟩,⟨⟨(R u76 Z520 76),Z4124,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1481,Z2475,Z3531⟩,⟨(R u71 Z739 71),Z1605,Z2754,Z3825⟩,⟨Z935,(R u37 Z1911 37),(R Z2884 u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4000,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u84 Z1020 84) u92 92),Z2033,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z365 71),Z4070,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),Z2356,Z3327⟩,⟨⟨Z605,Z4149,Z605,Z605⟩,Z1540,Z2557,Z3610⟩,⟨(R u76 Z795 76),(R u37 (R u1 Z1677 1) 37),Z2788,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1080,Z2124,(R u57 Z3116 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4092,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1251 57),Z2382,Z3422⟩,⟨Z656,Z1559,(R Z2643 u113 113),Z3668⟩,⟨(R u65 Z840 65),(R Z1761 u100 100),Z2811,Z3904⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,(R u7 Z1135 7),(R (R Z2221 u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z479 76),(R Z4110 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1388 u89 89) u92 92),Z2430,Z3488⟩,⟨Z704,Z1588,(R u84 Z2686 84),Z3763⟩,⟨Z895,(R u101 Z1890 101),Z2855,Z3924⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4051,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3304⟩,⟨⟨(R u76 Z526 76),Z4130,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1497 u125 125),(R Z2483 u108 108),Z3550⟩,⟨(R u71 Z748 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2762,Z3832⟩,⟨(R u84 Z945 84),(R u101 Z1934 101),Z2888,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4004,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1025,Z2057,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z369 71),Z4074,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2365,Z3334⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,Z1544,(R Z2566 u58 58),Z3616⟩,⟨Z799,Z1712,Z2793,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4021,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,Z2135,Z3166⟩,⟨⟨Z457,Z4096,Z457,Z457⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2394,Z3428⟩,⟨(R Z677 u30 30),Z1566,Z2648,Z3699⟩,⟨Z864,Z1773,Z2824,Z3908⟩⟩,⟨⟨⟨Z289,(R Z4038 u100 100),Z289,Z289⟩,(R u7 Z1145 7),(R u44 Z2228 44),Z3257⟩,⟨⟨Z483,Z4115,Z483,Z483⟩,(R (R Z1392 u92 92) u123 123),(R u44 Z2436 44),Z3500⟩,⟨(R u7 Z713 7),Z1592,(R u37 Z2710 37),Z3778⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),Z2860,Z3928⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,Z2329,(R Z3311 u124 124)⟩,⟨⟨Z538,Z4135,Z538,Z538⟩,Z1528,(R Z2487 u108 108),Z3566⟩,⟨Z761,Z1641,Z2767,Z3841⟩,⟨(R u84 Z952 84),(R u101 Z1939 101),Z2897,(R Z3968 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474136 ok2474136)
