import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2459268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 1695943) (lf 69826438225983)) (node (lf 385055) (lf 35737416622125) (lf 68725718556749) (lf 3293509)) (node (lf 50031738707987) (lf 69823350956091) (lf 55531981545509) (lf 98966515908636)) (node (lf 93469629776035) (lf 1630279) (lf 130307900350637) (lf 125356808634426))) (node (node (lf 4630683653) (lf 10994736874783114616866) (lf 5704933395) (lf 3187075)) (node (lf 9731940489) (lf 97318524526761) (lf 139103322218701) (lf 3227987)) (node (lf 88521223348365) (lf 17114325167) (lf 531485236082262086) (lf 102265856147496)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 7449927727) (lf 13423370312))) (node (node (lf 1122313) (lf 486415151055273996) (lf 1827033) (lf 3211535)) (node (lf 3556941843) (lf 3557179428) (lf 15101321435) (lf 3228003)) (node (lf 2214846493) (lf 9445602264933327044768) (lf 128108407095464) (lf 11543273516)) (node (lf 99517413499013) (lf 1679555) (lf 7248412720) (lf 17047249022))) (node (node (lf 24740957888517) (lf 7449468971) (lf 1827035) (lf 3211559)) (node (lf 117108525670533) (lf 12953526441) (lf 141302345375905) (lf 12080021511)) (node (lf 87046201075363972919820304) (lf 97926090784102505085681668) (lf 7315742765) (lf 12080242740)) (node (lf 11745435815) (lf 14027432133) (lf 2089179) (lf 16912449615)))) (node (node (node (lf 548883) (lf 128105521225897) (lf 6510223437) (lf 69826371108926)) (node (lf 1433745) (lf 4362477615) (lf 105180088500219139439820828) (lf 3342663)) (node (lf 14631010459) (lf 69823216705567) (lf 55531914428452) (lf 13087506460)) (node (lf 55528088969251) (lf 1035941177416278210) (lf 130307497500845) (lf 12885450816))) (node (node (lf 11074084997) (lf 102815948431523) (lf 46734814781461) (lf 3285391)) (node (lf 11879456905) (lf 97318390276241) (lf 121510330736797) (lf 3195229)) (node (lf 990879889489084564) (lf 4362584112) (lf 130857454854342) (lf 109962437656616)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 140203773485287) (lf 1695939))) (node (node (lf 2751602697) (lf 792728653582860428) (lf 15101272277) (lf 3326223)) (node (lf 46732801122323) (lf 3557064724) (lf 53332690051105) (lf 3244397)) (node (lf 6509830175) (lf 581699) (lf 7315742763) (lf 13892943916)) (node (lf 6641602578041397330052) (lf 1925327) (lf 811091) (lf 125357748158536))) (node (node (lf 95118293082253) (lf 11879702699) (lf 53332555817045) (lf 3162411)) (node (lf 116558702747780) (lf 34088820293674) (lf 9445746397716005126304) (lf 1597447)) (node (lf 123708011454609) (lf 125907840344261) (lf 8389501029) (lf 125356405981236)) (node (lf 15503515811) (lf 15906480325) (lf 1144052859522465978) (lf 123159530176596)))) (node (node (node (lf 1597573) (lf 8560118005452542083208) (lf 5436416017) (lf 141304359002305)) (node (lf 1187857) (lf 35737416605713) (lf 139103322218715) (lf 3260747)) (node (lf 3394345040695296950284) (lf 12953575611) (lf 129757943210180) (lf 116558702215196)) (node (lf 29140078370853) (lf 43985364631620) (lf 1067481769849749676) (lf 13893107776))) (node (node (lf 13221601413) (lf 1053944579064422562) (lf 46734747664404) (lf 3178761)) (node (lf 14027202705) (lf 864788446912544912) (lf 9298167940976811278492) (lf 3342685)) (node (lf 2214846491) (lf 106115691389105) (lf 130857387475110) (lf 123156577386536)) (node (lf 125905692565667) (lf 876621) (lf 1144045712696787118) (lf 15033983072))) (node (node (lf 79791760605864921497911300) (lf 1062944631225090188) (lf 123159866671304) (lf 3326235)) (node (lf 3556941829) (lf 101167217803412) (lf 53332622934048) (lf 3309935)) (node (lf 6509830173) (lf 1630403) (lf 16040960235) (lf 126455380754476)) (node (lf 1368103) (lf 1053962173398220994) (lf 1040503) (lf 14227767375))) (node (node (lf 112711552966797) (lf 12819226795) (lf 51133398294557) (lf 3162431)) (node (lf 163848) (lf 279255615845777434) (lf 7181475939) (lf 14227767303)) (node (lf 2885984291) (lf 125908377247941) (lf 8389500973) (lf 105565599039546)) (node (lf 26940786663461) (lf 15906480269) (lf 1024092) (lf 139652204838996)))) (node (node (node (lf 1409359877) (lf 32438747504683) (lf 123709085556881) (lf 141304291885248)) (node (lf 3288604689) (lf 4362477609) (lf 139103053766813) (lf 3211601)) (node (lf 121506840682651) (lf 17114341567) (lf 129757741613220) (lf 138548935098396)) (node (lf 55528894308389) (lf 128106595147973) (lf 7449960551) (lf 126456722931776))) (node (node (lf 7231862348606289805445) (lf 216197523944275980) (lf 120960776315028) (lf 3178765)) (node (lf 5570207763) (lf 3557187603) (lf 69825498701855) (lf 3277151)) (node (lf 6375596059) (lf 869299194036617376) (lf 128108474212521) (lf 139649252048936)) (node (lf 125905692598437) (lf 876611) (lf 7315529777) (lf 15436636262))) (node (node (lf 92368641532036) (lf 3288719399) (lf 6241869851) (lf 3178789)) (node (lf 46732801187861) (lf 1515687) (lf 141302345490641) (lf 3219847)) (node (lf 4362346513) (lf 46734143692805) (lf 1925291) (lf 105565196386356)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 2072811) (lf 15301640271))) (node (node (lf 253969) (lf 16040583343) (lf 53332555767837) (lf 3350935)) (node (lf 32437673631771) (lf 104466155389082) (lf 106993846205060452603936802) (lf 16912449543)) (node (lf 3615787041520735256611) (lf 7822338331541218279556) (lf 59930162339885) (lf 12482895930)) (node (lf 26391030841380) (lf 647239) (lf 17249050845) (lf 139653010145376))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1827023) (lf 69826908110942)) (node (lf 647199) (lf 3288719405) (lf 51132995575837) (lf 3342661)) (node (lf 10404224882845128286226) (lf 69823350956079) (lf 59930162274341) (lf 102265050841116)) (node (lf 1351717) (lf 12027628456416746422278) (lf 139104127639725) (lf 126456320278586))) (node (node (lf 4630814725) (lf 10994736881380318601250) (lf 12470404363979179180050) (lf 3195139)) (node (lf 10805715085) (lf 106114751783085) (lf 123709890863261) (lf 3277139)) (node (lf 121506572181645) (lf 1144019871287689390) (lf 531485236082262054) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 7969930299079227113608) (lf 8523735087) (lf 647235))) (node (node (lf 22541129293829) (lf 95119232770189) (lf 1777863) (lf 3244303)) (node (lf 5704425491) (lf 3557179412) (lf 17114603743) (lf 3309923)) (node (lf 35736342749213) (lf 1153027619828400288) (lf 1925227) (lf 13087637548)) (node (lf 125906229502117) (lf 1794253) (lf 974947) (lf 13422420040))) (node (node (lf 9887797112474236461060) (lf 4228243495) (lf 14967070875) (lf 3227943)) (node (lf 117110136348821) (lf 106115288703145) (lf 9445746397716005191888) (lf 12482723847)) (node (lf 106113677893777) (lf 97926681079912863791333380) (lf 68726792478821) (lf 13893009460)) (node (lf 127005338443943) (lf 14832771277) (lf 2089147) (lf 16913129596)))) (node (node (node (lf 548899) (lf 6789194545579406164104) (lf 5436448785) (lf 141304358887647)) (node (lf 1695889) (lf 35737416605737) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 14631256219) (lf 11732417495893935505438) (lf 59380406452260) (lf 109961632350236)) (node (lf 29140078338083) (lf 1646665) (lf 139104127393965) (lf 13087801408))) (node (node (lf 13221568645) (lf 129204227498147) (lf 51132995510293) (lf 3293443)) (node (lf 14026940553) (lf 106114751766673) (lf 139103053717661) (lf 3244381)) (node (lf 990879889489084556) (lf 4362584096) (lf 130857454854310) (lf 11274936360)) (node (lf 99517145063587) (lf 647245) (lf 140203773452463) (lf 14227767363))) (node (node (lf 4899086345) (lf 1062946280693907620) (lf 14564368585) (lf 3227925)) (node (lf 1946329093) (lf 101716973625493) (lf 53332689952801) (lf 3162479)) (node (lf 53330676293663) (lf 680003) (lf 7449960547) (lf 116559775957036)) (node (lf 8412526040113757855906) (lf 1794243) (lf 811059) (lf 126457259802696))) (node (node (lf 112710479126669) (lf 11879702695) (lf 68725987057755) (lf 3195179)) (node (lf 116560313360516) (lf 34088820293658) (lf 9445746397715736690848) (lf 13422362631)) (node (lf 123156108116112) (lf 125908377215173) (lf 7315693645) (lf 126455917625396)) (node (lf 15503581351) (lf 13758931085) (lf 2072701) (lf 125358553464916)))) (node (node (node (lf 1597603) (lf 8560118009301034123400) (lf 6510223377) (lf 141304358772929)) (node (lf 2214731785) (lf 4362477613) (lf 123709890977949) (lf 3293515)) (node (lf 414348759850500108) (lf 106115691405487) (lf 129757943210148) (lf 123155772080156)) (node (lf 24741763391493) (lf 40136872591368) (lf 1135037413930401964) (lf 116561118134336))) (node (node (lf 11074183301) (lf 1417261) (lf 50583239688212) (lf 3211529)) (node (lf 7674638256168252833928) (lf 864788446912512144) (lf 1826911) (lf 3162463)) (node (lf 4228128799) (lf 141300197744801) (lf 128108608659657) (lf 125355600674856)) (node (lf 125906229436579) (lf 745551) (lf 7449976913) (lf 15301640259))) (node (node (lf 92918464454789) (lf 1062946280693858444) (lf 1794139) (lf 3178785)) (node (lf 5704425477) (lf 12148048020) (lf 53332622835744) (lf 3342703)) (node (lf 35736342732817) (lf 1613893) (lf 1941739) (lf 138550008840236)) (node (lf 25841275035683) (lf 1679437) (lf 974951) (lf 14228774996))) (node (node (lf 918820095555379332) (lf 16040452267) (lf 68725718605853) (lf 3211583)) (node (lf 262152) (lf 105015911211163) (lf 6778806307) (lf 15033171975)) (node (lf 3422855203) (lf 117111747289221) (lf 7315497005) (lf 12482797626)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 8389492828) (lf 125359358771296)))) (node (node (node (lf 2483101701) (lf 32438613270563) (lf 123709085524113) (lf 141304291655872)) (node (lf 5436088337) (lf 3288670225) (lf 123709890928845) (lf 3244369)) (node (lf 86322065875085) (lf 140200686117039) (lf 1062977070777794724) (lf 139648446742556)) (node (lf 55528088969221) (lf 128107668906183) (lf 8523735147) (lf 138551351017536))) (node (node (lf 73735) (lf 486415151055323172) (lf 118761551593620) (lf 3244301)) (node (lf 369322658980069395) (lf 3959840803) (lf 69825364451359) (lf 3318163)) (node (lf 6375858207) (lf 1153027620231119024) (lf 128108541542600) (lf 98967589650476)) (node (lf 99517145063557) (lf 876635) (lf 7382859856) (lf 16912449603))) (node (node (lf 109960827576452) (lf 4228259887) (lf 423388948615282714) (lf 3195173)) (node (lf 46732801122309) (lf 12752191654) (lf 141302345490593) (lf 10469212167)) (node (lf 6509830161) (lf 55530236715013) (lf 1941613) (lf 12080144436)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 2072795) (lf 15302516836))) (node (node (lf 385041) (lf 8781505959783715651750) (lf 68725987057741) (lf 3178821)) (node (lf 32437539397651) (lf 1564735) (lf 1876069) (lf 17046683655)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 68726792233005) (lf 13893058618)) (node (lf 216195324652584968) (lf 778319) (lf 16980484317) (lf 126459138850916))))) (node (node (node (node (node (lf 548869) (lf 139654889193596) (lf 548869) (lf 548869)) (lf 128104447402149) (lf 1958095) (lf 69826908110910)) (node (lf 647215) (lf 35737416622121) (lf 68725718556701) (lf 3211591)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 59380406698052) (lf 105563585773596)) (node (lf 24741763391523) (lf 12027736546106338197510) (lf 139104127590605) (lf 138550948364346))) (node (node (lf 9463472261) (lf 96218878664867) (lf 1744981) (lf 3227907)) (node (lf 11879456909) (lf 106114751783081) (lf 139103322218653) (lf 3342675)) (node (lf 720662262378037388) (lf 1581121) (lf 531481387455791142) (lf 11274838056)) (node (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 69826438291503) (lf 1695811))) (node (node (lf 2751537157) (lf 130303739125901) (lf 1827015) (lf 3260687)) (node (lf 29139004465171) (lf 29140413874196) (lf 1144037465621479630) (lf 3342691)) (node (lf 53328528793629) (lf 1597507) (lf 7449976939) (lf 109962706092076)) (node (lf 125905692565637) (lf 1925325) (lf 974931) (lf 13893173320))) (node (node (lf 9887797121270329483268) (lf 7449468967) (lf 1794203) (lf 3309863)) (node (lf 117110136283269) (lf 105565532881064) (lf 8302034753247350751392) (lf 12885426183)) (node (lf 123705863938193) (lf 97926681115943859833552900) (lf 59930565189677) (lf 116560312827956)) (node (lf 15503532199) (lf 15906513101) (lf 1925307) (lf 17046683727)))) (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123428) (lf 6510223433) (lf 1153061708313116862)) (node (lf 1695919) (lf 26941055115281) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 1286173) (lf 11732696719620923834398) (lf 130307766132933) (lf 10469629980)) (node (lf 55528357404707) (lf 44535120453701) (lf 1135037413930598604) (lf 109964048269376))) (node (node (lf 10000375941) (lf 129205167038635) (lf 50583239802948) (lf 3326211)) (node (lf 11879587985) (lf 106114751733905) (lf 139103053652125) (lf 3277149)) (node (lf 990878240020267148) (lf 35738289045536) (lf 127558852591782) (lf 13892911144)) (node (lf 125905424130211) (lf 630851) (lf 1144045712696983758) (lf 14228676692))) (node (node (lf 40134926016521) (lf 8707655931444491223180) (lf 15101272265) (lf 3195163)) (node (lf 3557007381) (lf 12349513892) (lf 53332555735073) (lf 3211631)) (node (lf 2214830097) (lf 811075) (lf 7449960491) (lf 123156845821996)) (node (lf 8412490009117514285188) (lf 1925315) (lf 679987) (lf 138551887888456))) (node (node (lf 95118293049477) (lf 12819243183) (lf 53332555816989) (lf 3309867)) (node (lf 2214764553) (lf 34088820228122) (lf 9445746396616225063072) (lf 647175)) (node (lf 1335331) (lf 117111478853765) (lf 7315693613) (lf 138550545711156)) (node (lf 1035923583082487970) (lf 15906611405) (lf 8389492828) (lf 126458065109076)))) (node (node (node (lf 13020446852) (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 141304224555201)) (node (lf 3288473609) (lf 3288702993) (lf 139103053766869) (lf 3342667)) (node (lf 88521223397525) (lf 140200686117051) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 55528357437477) (lf 43985364631560) (lf 1135037413527748780) (lf 123158187999296))) (node (node (lf 13221666949) (lf 59926403964965) (lf 119311307415701) (lf 3227913)) (node (lf 1812111379) (lf 3959857203) (lf 69825498701915) (lf 3211615)) (node (lf 6375612447) (lf 141300197695665) (lf 128108608659625) (lf 126455112319016)) (node (lf 99517413531813) (lf 876623) (lf 7449976881) (lf 15302418532))) (node (node (lf 110512261111941) (lf 1433647) (lf 6376104027) (lf 3211553)) (node (lf 5704687637) (lf 101167217803412) (lf 53332488618016) (lf 3252619)) (node (lf 53328528777233) (lf 55530505183301) (lf 15906726059) (lf 139649520484396)) (node (lf 56627600613411) (lf 5436448837) (lf 8523800679) (lf 15033172047))) (node (node (lf 918828891648401540) (lf 12819226791) (lf 53332555767885) (lf 3277119)) (node (lf 2147647496) (lf 12819325083) (lf 7181492323) (lf 15301640199)) (node (lf 6644080675) (lf 125907840311429) (lf 68726792429645) (lf 13087752250)) (node (lf 26940786663433) (lf 1695823) (lf 8389492828) (lf 126458870415456)))) (node (node (node (lf 4630585349) (lf 58827831877675) (lf 941365585509941392) (lf 141304157438144)) (node (lf 5436219409) (lf 4362477585) (lf 139103322218709) (lf 3293521)) (node (lf 121506572230805) (lf 12819325103) (lf 1892455) (lf 94569274638376)) (node (lf 29140078338053) (lf 128107668906181) (lf 7449960495) (lf 139650862661696))) (node (node (lf 319495) (lf 3984712917445207425036) (lf 120960574849172) (lf 3326221)) (node (lf 1220629) (lf 3959840787) (lf 12913153249393756454942) (lf 3342687)) (node (lf 423372451981025306) (lf 1153027620231119008) (lf 128108541542568) (lf 102266124582956)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 7382859824) (lf 16913031292))) (node (node (lf 1155085) (lf 7449485359) (lf 14967087323) (lf 3227941)) (node (lf 83418980840616371454885892) (lf 12953526453) (lf 141302345474265) (lf 11274616839)) (node (lf 6510092321) (lf 55531042086981) (lf 7315742821) (lf 13087703092)) (node (lf 11342766243) (lf 7315497029) (lf 2072763) (lf 15435874383))) (node (node (lf 647185) (lf 1450033) (lf 53332555702301) (lf 3195205)) (node (lf 50031738724379) (lf 35738356244527) (lf 59930162520133) (lf 92369446043676)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 110016824868412175078228012) (lf 116560715481146)) (node (lf 22542538801160) (lf 909391) (lf 140754468831452) (lf 138553766936676))))) (node (node (node (node (lf 286739) (lf 128105521160357) (lf 1712209) (lf 69826907979838)) (node (lf 9961593105864873607174) (lf 3288719401) (lf 68725718491165) (lf 3227975)) (node (lf 120409073885339) (lf 69823216705583) (lf 59380406698020) (lf 10469531676)) (node (lf 29139809902627) (lf 15503794375) (lf 139104127590573) (lf 139650460008506))) (node (node (lf 10000343173) (lf 102816082665643) (lf 51132995624981) (lf 3252619)) (node (lf 10805715081) (lf 106114751766697) (lf 139103053717709) (lf 3178845)) (node (lf 8117288054694580748428) (lf 35738356162593) (lf 531485236082032678) (lf 13087604776)) (node (lf 88255274414894044026257412) (lf 8560262138234951729288) (lf 110621361574202983892762670) (lf 1597519))) (node (node (lf 4899020805) (lf 97318390243469) (lf 14899937478) (lf 3293455)) (node (lf 46731190509587) (lf 29140413874196) (lf 1843297) (lf 3178861)) (node (lf 4362346527) (lf 565315) (lf 7315742819) (lf 11543371820)) (node (lf 125906229436549) (lf 1794255) (lf 974899) (lf 116561655005256))) (node (node (lf 9887797121271134789636) (lf 7449600047) (lf 1810525) (lf 3326247)) (node (lf 98966516703364) (lf 1531963) (lf 9445746397716005191840) (lf 548871)) (node (lf 123708011454621) (lf 117111747322053) (lf 68726792478765) (lf 123157382692916)) (node (lf 11745419427) (lf 14832738501) (lf 1794235) (lf 17047347326)))) (node (node (node (lf 1335429) (lf 8560081976655523119240) (lf 53331750363153) (lf 141304359002337)) (node (lf 13825851536) (lf 3288703017) (lf 123709890978005) (lf 3244363)) (node (lf 18143888236565) (lf 11732696719070832476190) (lf 130307766132901) (lf 13892812828)) (node (lf 55528894275619) (lf 44535120437257) (lf 1135037413930598572) (lf 12885549120))) (node (node (lf 11074117765) (lf 1053944579064430763) (lf 50583239802900) (lf 3350935)) (node (lf 14027071633) (lf 797232803100295312) (lf 9298167940976811344076) (lf 3293533)) (node (lf 990879889489035404) (lf 4362469408) (lf 1071984270166769830) (lf 116559507521576)) (node (lf 99517413499043) (lf 745549) (lf 1076488969238724782) (lf 15033172035))) (node (node (lf 4899282953) (lf 1062946280693907596) (lf 123709622493385) (lf 3277083)) (node (lf 5704491029) (lf 12349513876) (lf 53332622934096) (lf 3285391)) (node (lf 4362346525) (lf 1614019) (lf 495455339820105770) (lf 125355869110316)) (node (lf 8412526040113757855876) (lf 1925339) (lf 64877763379250) (lf 139651399532616))) (node (node (lf 112710479093893) (lf 16040468655) (lf 68725718605909) (lf 3178801)) (node (lf 262164) (lf 32438948806682) (lf 6913040483) (lf 1695751)) (node (lf 2617548835) (lf 125907571875973) (lf 8389501005) (lf 139650057355316)) (node (lf 1384489) (lf 14832738445) (lf 1024108) (lf 138552693194836)))) (node (node (node (lf 1089541) (lf 1400875) (lf 123709085556937) (lf 141304291885280)) (node (lf 5435957257) (lf 35737416572945) (lf 121510733455517) (lf 3178833)) (node (lf 88521223397517) (lf 12953575599) (lf 127558718357668) (lf 126454307012636)) (node (lf 29139809902597) (lf 43985364615176) (lf 1957999) (lf 125357211287616))) (node (node (lf 13221798021) (lf 59926672416805) (lf 120960776315076) (lf 3326217)) (node (lf 3422724115) (lf 3557187619) (lf 53332690034719) (lf 3244383)) (node (lf 4228112411) (lf 141300197695649) (lf 128108608430249) (lf 138549740404776)) (node (lf 95119098552453) (lf 745539) (lf 7449747505) (lf 15435874371))) (node (node (lf 110512261177481) (lf 3288719403) (lf 6241869907) (lf 3326241)) (node (lf 29139004465157) (lf 1564857) (lf 141302345490653) (lf 3187075)) (node (lf 53330676293661) (lf 55531042054213) (lf 1958123) (lf 102266661453876)) (node (lf 56628003282983) (lf 6241787981) (lf 2089213) (lf 15034081376))) (node (node (lf 918828892453707908) (lf 16040452263) (lf 68725987057749) (lf 3309887)) (node (lf 1269787) (lf 12550758555) (lf 6913024035) (lf 15435874311)) (node (lf 2886000675) (lf 125908377182341) (lf 68726792429613) (lf 109963645616186)) (node (lf 26940786647049) (lf 663631) (lf 17249050861) (lf 138553498501216)))) (node (node (node (lf 2483200005) (lf 58827831861283) (lf 6107603027) (lf 3162371)) (node (lf 2951695242168969035784) (lf 91880723694654925561987088) (lf 123709890928797) (lf 3342673)) (node (lf 121506572230797) (lf 17114325179) (lf 61029808365607) (lf 98967321215016)) (node (lf 55528894341157) (lf 128107668971721) (lf 8523735143) (lf 13422362691))) (node (node (lf 581639) (lf 486415151055323148) (lf 990910679573102740) (lf 3162383)) (node (lf 1946329107) (lf 1482805) (lf 12913288357382577569822) (lf 3162467)) (node (lf 1318945) (lf 1153027620231053472) (lf 128108541313192) (lf 105564659515436)) (node (lf 125905424130181) (lf 1695949) (lf 7382630448) (lf 17046683715))) (node (node (lf 24740957921293) (lf 4228243499) (lf 1810651) (lf 3309861)) (node (lf 99516339626117) (lf 12416622761) (lf 141302345441441) (lf 11543085063)) (node (lf 53330676293649) (lf 55531042021381) (lf 8389501035) (lf 109963242962996)) (node (lf 127004935774371) (lf 7315628109) (lf 2089195) (lf 15436734566))) (node (node (lf 253959) (lf 26941189365801) (lf 68725987057693) (lf 3227973)) (node (lf 50031738740763) (lf 35738356244511) (lf 59930162520101) (lf 94568469331996)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 139104127639781) (lf 123157785346106)) (node (lf 26391030841352) (lf 1712335) (lf 2089087) (lf 139653278580836))))))
set_option maxRecDepth 524288 in
private def p2459268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22de09f87e70f82054438d88fb07e22036085812a901711241f0c4ed07c210da035c939118e175c406873900d61e743e087e710fe0f4c37d87e50bb21c6c40585fd0ab616142c587ff0eaa0a640ca832f02ba051c19488b70b81231e2eb88dd11da17dc46382cc927701c412848dd8bae203439c806b0f3a23b43e087e710fe17742ed85d91276202c49f82cb11ba0a2c4a148dd8bae01ac3ce88d511da24fc165893b0bae1f042ec87e7101617742ed88dc92871d544a0c071120d24fe476893b0bae203439c806b0f3a1f0416780df002a06bc0bd8755051623dc2eb806b06521e7249ec28b065d24ee2eb871b1273175c406873900d624de499879c926b021c34b86d70c7d24ce14c88469263162c466492f829e24b6149832e92430b7c48ac1e505b524460ab832e91b706d448b406b91da175c035873905c620663e0884c80d723b4035853d85ba0b32035c8ed05ba23b42eb806b0f820b3c019828f0eaa21c400a43a9806603a2035c5d7030623b42ee87c10fce21fc0fc82dd059e0ea42fc803303a210942ed82db02160c5c199806b01d10ea62eb87c10fce21fc47683e30306080402088190f9e0b3c019853d11b60fa41d284430751236e2eb87c10fce10942ec891087c70f941f185fc8a7b060c0fc85d703a2236c0f788190f9e1f9c29e491191f603a229ec5d90bae14f41c385310b6209bc13c833a91b723b42eb88190f9e1f043f3887f0b0a0da44228518903320642eb87c10fce21fc48a87ff0b0a23b4490879d0c2a1fe4206892b0e7224440c181c311b5244649587390a320d4c488492b837a24a617182cc9243175c48a87ff11da248439c8925837a245a490c5d70f821f9c43f89150ffe161447689251241249e0e182d2924b09f414587550386094c491c3eb0a3124862eb804f11da24543ff881912421f043f3887f0b0a08040c188c7918e0b4a490c2cd0306070c3aa804f0516080240cc5d70f821f9c43f89150ffe161447685d90bfa206440583e70ff21c6c28c81bd0e72247e06788f49233103426a49158bae203439c88c50bae203439c891506ae24640c1886b1006013c0fe839303a20e042964919902e23b2406c8ed0bae1f044068918922b0e2c48a491d8d1e0ef248dc14f065524562eb88ed0f8224544068915123323b448bc2df0599245627d8540922713bc2824911809e0e5a487c3570a1524360e881f892170354484c15d01dd241e085812c920b13bc2b68506920714242e4843092030a6419748ff82a203ba47ec357086523ee40585fc91f3057447948f785f60b6a47ac15111e7013c07a48f1833e2072476c5d711da1dba477c5d3100523b62ee85d711d71e1c474c2b511c9239e29c851291cb035416148e38a6a144a470c071025d237e06a843091bb042c09448db8eaa236614788d7809e0802035c08f00d604aa10bc25101ee085c17748d5827e0cba469c1dd05b523461b88518919f064c10046918d5a18a61de86290d212336038825291970d9c2258436918f176c2f58883021617e43e087e710fe0b2c05e82df05ba0b6439c879d118e005406f88ca918f02f40c08217118e232e38d88c9829e03ba463c0bd01de04fc095807107d61d5428c828b0ffe01740388755032a15b411e48c5809e03c2461c36f0a2d20d615a88349183228c0df82110a26145c1f4802b06f122fe2068394903317f42ec8818917b0e1c299852c917714d4106468b8812104c1de80630d161b5c31c48b9892a10f20e7c0d50591072e0e5800f039d22de04d81f90402098c310c0870c7e188434b804f082922d6043830f116719143678674916315a42f748af837e0842456c0ad011d22ae0e281b1002922a61b88436914f0dac452c5330a2d228e0df83770a2d22861b38436913f02b4137808e913b188434583bc913713bc28348998826170244bc09501260cb244ac0d511270b0c050c5cd0861009610780250142016a448c227011d223e233843c911b0dac288488b8b3e16ea346c68d077922260de82d0910f17742f18616910b12ac21c48838bba178c40248818626023a43fc5d90bb60f4243ec71910f7175c38d431b8636023a43cc47709a921de114824a90eb06bc16948738b0e144a438c1af059921be2bb85ee90db0dac28b486b89de1422434c26d011d219e15281e104252196152808e90c706ac16648618bfa176440d485f870e14b242ec4790865193636c864c8cd71b64335485b836a1d3a3d6c7ad002921663e9808e90af1dd400a48558c1e1e52429c087077a190436c868c90a3127c21c484f893a10e2426c80d0599212e29a852a9093167c2de4847829e0cba422c1b3038e0052421c4b30c052106251849307a120fe2ad85ee907b12142f8483b810e014431f86d70c6120e607182d2906f01a412946498d1218be043862f0c9120d60c882c09067067c160483182c6023a417c169011d20b61a98430905702f4167482983320b02413c2b505852096129824f02fa08c2411c15d06552086171833a903f003404386230db21902313c00d0c4e189240ec2b50581206e24a84a707a1206624884a107a1205e05e82d2902b00341de86250daa1a3a337c63f0dae19ba409c5df0bc20f42408c165011d203e0b3833e901b06ac0dd8014879b0f3400a480b893212b41e8447d881211f426a480986d610da403c2930651) (ReplayFast.packedGroup 6 0x1b0427c46a18d8a13e2349c6bf09f1108e35084228c8f1a9421146438d46108a1dec6930779021e32380868c7f18fc043462b8c86021a006c62b001918b6316800c8d170fdc34548c180222302459c34d128d20ee01d883a87c3126c1f045158a6a14523bac77b0ee9219e170886683b700f40ed41d9807a0762211c34b084513e61a684f886c70d1c1b145a787fa169a25fc3fb097d12f61fd84bc86cb0d1c1b24361868e0d82028c03b00a10e1601f8384870700fc1c1441587ee105244fc405113d0de61a78378883b0ffc20e45af880a16ba262c40309890dee1a7837a86fb0d3c1be45ad880a16b22d8c4050b610e261a883889037175c40d462588060ffc4de40a58c4a029445949a38b3e268627785229327184c26184e6916720f44748702814b20f4052831106720b8419f82e70c4a1bf406a89930e36174406a870d0e0e1b6c45949938e1a1c1c36d86130c8a1c4a475c3870a511b3e2a286028d1f264c043464588ee2682312c64501aa1894413877a8c4b191406a87a50dde0fd405282e706220ce4170872d0bc61f9c2e889a50c4a22442af868e8c8b191433ac5c711c9191605282bf084a25f432286cf06720b8433a833f0c2623ac47487730dc61de439080d511671894448855f13461a3e45982c305921a3c4ccc2b9056e065c31348918c0a16f414388908c4b03542cd85a30b3e189436a868f116610cc2f683dd133122ce23789b28c4b035431286631166173415c82b711be00340ed8045004607f2459c6c10c4a0b140cb81870332003427c84210b9d224630185bd02760a6c185c8b306151b3e18b897300d204ac09780eb0216003c01983cf1381118e0958463021519d632288e913721dfa322c0a512fa109415f82e70622224419c80110dd21e9c17080eb0e4e04bc0948069011e178c17b82550f8217444e186050c0604ec18586750d9e191404380490536252404d85be9387165c2cf827b03d61ee2311c62300192706118824880a7014c10549bd89ca1f5a4d9c481077926c61ab8392932316ec2e0859b0536214a455c22b049521a623b85ec85e711dc43f40a5814a0bcc3c882bf042e02b44c84217815a21a2058c2170255029645580a50f2225f417985eb057e26e43ca89910bc618640584991811e0a84135898185ca0b6a058c0b109d2110427640a5814a20f438240a5814a22ae4748770814b0bcc13682fb0f2225f42f5831f0f3a023c2e88619014a02c409780bd0c0e12cc274879508ee26cc4d842f381aa26fc4c0883d0e0a0bcc06a87910f16264423b87951022089c17c81170492093c45581830ab626dc3cb49af8b96141a4c8c83d0e0a1e2c4cf8183131e26ba4c0c0d5137e0bcc41e87050f220c74047881101461e5423b899f03062642179c0d50f221e2c4be8425057e20f438282f3137e22462f28891137a01c412183d1020e0be2448c9af13022242179c0d50f2225f421282bf05e626fe413877085e70c74047806905e626f609789bb806603aa30fc00d034a187c36b8658937311dc2f849b78a0e26d62e582c49367060c43f49b18f221e3c3c486e508ee17b42ad855f0ade09444cc822713361c8a4c0c07113012246448812f02560924083855501d60f4401383e5016526be1258253045201b400a49ad8ab609424d5c10505dd260612282f9020e2602448c891049126a6115818085e704ac1798248934f0fb41f7824e934b0fd437787a50e5a03544d049a38ade26624d0c5ed0ade157c4cc499f81aa21fa4cec2a113370aa4047499990fe10bc0cb81870842107c40a4997885210b24cac0870c7e1b5c329465b8db2196a459c8b3010d264e36786449323094c4c7c55b0bd926360cc874e9317060c1294989877e0f1c257437f869e0dfa420c315067d1dd63ba88410e05261e09f833e930b0c6c04782a3067d260e1c38446930317941e844298b9210a4284497f8ab6146a28ac1b90a2925f623385f092f71014200852e92f3078416d497785f625d62cb860491df174447748438b2e210a4b9c317011d25c60cf81910e6525be156886492db15c42fa496b855a023a4b4c40d0b8122be02a88ae9027178c3ba881292cf0d5c4814965835208a41244963845206024b0c0570425257e36b861f001919fe36a867e92bb14cc29446358daa18d24adc0d910c321841614959895610f24abc47f0be1255617182d492a7033407a46958d2a0ef24a8c1990401253e2258884929b112c21c494b893e113c21f440f881e0e524a4c0d501e9251e27a84f71029251623b842e927f013c49cc40d072d21fe16288618b9a10ba426c3390cdf0aac151808e853f0a7c3378086903701ac3f8893901c61c6c40580bd103621343e782df0e7203bc47a814f127e1fe2426c06b0fe2202c2fc87c10fce232c43f481b8bae1f0403587f10fce176440d887f10c2175c49c87c1109a1ce44a1c0bd118924fe30a879c9273175c3b785dd0f0e244615a88dd817a0b0a430c8cb0f9d211640585f70bae1f9c2ec87c100d61fc440d887f0bba1e1c1b88519087a02f442288dc8c831904043480b8bae202c3f385d90f8201ac3f8881b10c210f447dc0bd01dd21862eb806b0fe21f043f3887f07d22182476c29312212376413876e918f13bc29048b781c60b3a405c5d70bb2176c2ee87c10fce21fc03587f1103622dc3fc813f1015)) (q (ReplayFast.packedGroup 6 0x188c01181050d1a01140fe80f503b613342cc85bb0a920bb210fca2b132229b451f84bf15321a34547864d145628fc4c88623043e2a6c48f836310b92a6e082830d05e12a662048475099d29560038003057a2a1222dc5d1145629f422d83250602181c5408a7914a929ee21783db0861297e53c8a7a94ab174453185ff14b2186c34784c713b1116e534845a8ca719840ed445b94be03bc2e88a7d14c628ac52c868f0d7218fc329864102c22a2c2e88a2b1322298c07e8a550f2e29f454c40fd883e03f42388a7908b52a662e884bd118a180c3c685970b3e1e644aec38712b92a5e53c84bc951704341d4c2dd059e0ea41664a5f8bfe131c07781770c3526461a58347086105de0a885d1145629f45318a59147e1904367834b0b9a1934210810501e2011452f8a6f05ba05da367ca3f14c610bc2188475099a13241a389910d9e1a320bbc007020a0bac17782fb02ee0ce4544c27d03f129ae5358a8b01aa1dbc544860f0ece2a560ae890095172a2c413876f0c1e24243b34a93828e0bfc1954a91945618fc33d8363151f01140784a8d850a0bf41944a8b904e2a263b786110eb12a165308a2b118a299a53eca6501dd29ae2e88a6b0602246c4f388e90dc21d6c380873b150229f405e80c301a604bc034806d1506188c5428a87828e27a2542c7630dc2298c3208255011d2a0e0b686e894fb0c045408a7f14f92a0614b8159065929fe0a380ee94fb1744180860714f223a43708a631212296453dc68f13b129e620f8455085d29de0248a7582b603ca539ca6d0186034c52e862294db28fc52a4a6b8ba2298c47486e10eb218543b38a3b14b229b405e80cf0e0204bc02e8a6b0c82027e0ad809e94d71d9c05e812901ee29c43ad8a6314b629ac39d4a71883e11a425a845a94df0aec0b882ee94db174452c876714761d6c3708a63147e27fc3208a5b0e7629ac47f870094d717642ed8a3513f129a602480f094cf18fc320867b0c461084217843107b60d8a532c133026a181a4cac99502c1298e1fe83fb0c0529861a5834d0b9d297e51f86410c461084217847509921a342cd8602813f012414d8413013d297615d8a5c947712e451d4a5d831213cc21485ce94b70a3c50385610ae61a32503c5c10b7a10245034a59860e168c3024a5594aa173415d82bd08620d7c3114a5594b2290452a890294b306240cd86230842173c280843094af29042858a5586ba1a32529c8c50f1929363968a4c94a304bc43a806d0d89293e2b5891c949b004400986c494970c045014a498ea607040d78726948f198c0ed4a458b3e1754301469d882a1a743324a43870e14c2304c0eb025d16de26985b70c1129062ae84f10a0d28fe20f8469085d28f62cd855d0b7928ee18486069473033c0774a3786d214cc2884a3580e22032519c04101e9276e00889da94630c0448d4a2f829203ba093c10b024d28b63378342909317f42ad8849101527de3c889f693c300444f0498d83222632515c03b01e128a618183050c55289e44e8696944b05741974a238b0a15fc4fcc76313f128860ca8506943f08040c182d1143b02f40784a1b82ba053c3894a19898a111a50bc1b3038e1c2250ac0cf08f210ba509c0bd121128460e182cc941f14a429682770b6128361a9850894170a3c2b6896894130c041944a078b361a32502c3810721280e2ea859f0c09278e00889e2940312d425c885293ff01244fec15b01e927b602281fc80bf0a3402f824093bb27b44ee49eb802227aa4fdc421085d27e600980110dd127de00980110e1127d62ed85fd0b16160c3c889ed00261c224f2c77b13c927ce2b6890e93cb27b44f249f18812214a4f7c00d0cda08824f6c5fd0bb2176c2c5801093d7004c36149e985320cb24f3c28b065127962fe85d90bb6162c4f1c01310ad278600986d693bf013c45f49dd8bfa17642ed858b13b7004c3d649d98d7212f24ebc195113527561ac843293a70a3c2e049d187f219241c249cf832a24124e6c2930b81272e28b851307d20de24e4c1950401271e3958725103d27163f9818f13871ebc3ea86f3103d2706144855f10a526f631786bc93670ddc01b858d04a526962f28012928f0adc15c86268f831ee44d3824f0f7b0fac21e47b987da0fa421e47b586ee14623d8c4f10b9d1ea627985ce8f4f15a439947a18dfa066438a478b869e10f23aec22704521afc0474073806201ca3a1c95f0c4e196448e857503490f463c8822d002208a4384438988020e221c2c3f907090e0e1fc8382870b0d241c2438386920e0a009c01307a1004600883d0802b1ec400a47278f7a0052384c78b00291ba63ae80148db31ee400a46d78e12005236ac7b500291b2e3e080148d8b1c9c00a46c38e860052360c7a100291afe3d480148d771e9c00a46798dd200521e5c3cb00290d461a88014868b0d1400a43c1878200521a7c34f002918b633c862c8ccf19e433346578cf2195a328c6790ca118f633c863c8c6f19e431b43bd8d760ef2043c6bb010d003635d800c8d031aec34046af8d761aba34ec6bb0d391a8e36a86a288471b5421146638daa198a32ec6d50cb9192e36a864a8d0f1b54343468d8db21a32311c6d90c451aa636c86a88cfb1b6433e46938dae1a4a31fc6d70c7d1ace36b86ca8ce31b5c33846698dae19a2352c6d70d6513e636184f88d47) (ReplayFast.packedGroup 6 0x34427986150c4e1fa451d8ad3053618aa13fc77d0d9e09fc2ec85db13b60f4c3f8877d13d21d2c57787930c2a1fa456e87eb15e214640e381b30f592bc61a98369127e1f1a577cac50fe127a62ec85db13b60f4c3be89e90f2618543f48add0fd6070c28c82cd07d60cd41294add8ba229643e887ab0de22b7c56e8a4104fa0a6c500860715db0bec5704add94b21f443d586f1147a07e410081d10092280430382dd11ed27a63be83010c021c440a789e88c0328d44ed427f8d9e1fc42e887d10f561bc42ad827f0fd617642c385850e96276c1478453158a1e4c30a87e914b228ec569427f8ab61b3c3f885d10fa21bc4300874b158a06543c9827f0a1618543f48a3b051e170446b86a30812104c1b08a818cfe18aa300c6cf0fe217442ad87d10f561bc4119858b0b06296442487930c2a1fa451d89db08a62b4c14d86410c5e19ac56f8a410a0e142c34a85cb09e60f6c2048221099e16ec30082e893b71f4c4ed48498ba2296419283010532186c1968a810c0e170451e84c7028e18fc34b884911ae142c1ea841490931a3c35c86410cd618ac0cd81890c4e088415e82f1020212f2367c6110c1e1e4c54a87e888b7116c367877b0bb2176c42489e294870d4c28c48498bfa27942ad85850e7a1e041478195109216f446b81f90f06165c3bb81d114852b0e2ec85db13ed2b06146820093eb23141b1414d8092053407a427f860e09fc302826503f11b3e03586cf017a035406780c301a627d438085fd025e0fc452dc5d90bb627e24fac0bd0ba2298c52c8ac105a6060c55589f51586295602482008d9f17445318a5914d228ac53e862f0d7a296c3678aeb05f60c042fe855b15ba2b9c503c27d067d1b3e2e88a59145629f45318a690c82264451f80ef02ba1b3c17d85fd0ab6281c13e833f15b91b3e2e88a7d145629645318a690c82264407786cf0b9a28fc0a8864d14e6295408282ea94b717445318a7d14562964534862f0d7a296c57582fb060217f42ad8ae704fa0cfc4fa4aeb952e181a4fac9f5145d2b9e515862f0d3e19044c885c10b7a0f5c20a859b11e61a3407e899494b7174452c8a2b14fa298c5348641132228fc0778a5b02ba05dc571c9f50e7d2b76474875895971cec2c5858313f128be14782990e7d116e22d8acb0ee228bc05e80d515561d5a517cacb0ee218443c386150efe2b745178ae2936f06644db4a2f8eae27fc3bc86e3145e2b9c143830a95d3251c48e4ae78ef21b8c3bd8ae70b4629b413185bd0eee07e42ad818303321e042ec85db0a320da44f14ae7945e27fc1854add8ee218543bf86110f0e2b74571c5d113fe18142d18ae295cb06242834ae38ef21dcc371877b0bb2176c302860713c6166c1e98a0095bb1dc430a877f13fe0bec5178add04fa2b8616e833895bb1dc456e826303f22b7e0c1853c95bb1de4371830a95ab037c42b4acb95aa2b2c3ab80d515ae1de43b986e3053223940e7832915b70adc15c819715b92b2e56a8acb017a033c06180d305a61c0c097802f15b52b763138a2895b7060c3bc87730dc60a640fc8abd0402098c18280490c82188c0b6885695972b5c2e885ff064a1de4371861b098e2b2c4f481470c0e18142d18a5e95b3297c3034acb85322b5c3bc86e306060c14514867f159623243bd855b0bb617644f183d30dc61de432085d10ee61c0c52f86030b361a3420f843106a61a8c51a873d0ada1e041b185190306235a565c303053217042de83d70b3e2b2a56bc04915512b2e1828299145218bc331869f082a013c46b8acb03fd2b563c3860f152a1dfa074c10d01d105560aa84d495a7170450384130c812b460d788cd00252b3e1808acd85320ca2565c16f03b52ac60fc801b03fd29ae31186270c82167448e445b94d6116c06780c301a62ac40354ac990ea2b1e0e08014957b0804076832c956302f455e804905362ac2562c30113cd2af62e88a5914c602f45608aab157a0a3c561c7050f120b4c372812f030600bc0fc8ac30c46198432081db0612280a561c16d0e112b0605e830105320b4c4f48183157f03b41004abd8e0a0b4c39f812f005e21d43844abb809e07f255cc46909a12ade0ae89e8956b00ec0794ab381da2ac61008aaf83060b4a556c06d0d952aae16e82ce896f12dc268445b94d6116c0354aa982b203d2553c6110c2a1fe242ac8550f392a961fb83fd0b7d2a1e17f8a868d5b17041ebc3d707aa10ca33bc48b0d5a1a3c2ce8628861b28ac31f808713a219ec33b830d154a277c1b14aa594821574174854d0b7a07dc0784aa38d2a2274316867b15430aec3d48362953f0bf41964a9d87ee0fec2694a9b881211d42e08a6f87ba10ca536c287009e152e20681ff099b09942df42ed899a03ba001c6b5050e28ac51f8003084212fc0788a99008a28fc4c88695113a19ec3288a3f132218b40e981ff03f2013c0c4836310ba04145374003850e28ac51f8991086229ec00186a305da173c15d862712be247433d859d0b7e16f4206855d06c50bb6143854b05d91a8e02280230401152e0e9817503f1000e143800700060af42e782ed85da152c2a385bc85db0a1c44e891d0cf60bb42df85bd081a13f41b142ed850e168413286a30a0207e210fca2b0d1e1ae4320864d010e19dc332863f0cf628fc4c88a6d14aa087c2e682bb085e10c450a8a7b061a))) (q (q (ReplayFast.packedGroup 6 0x1cc2031c5990a41000e001827f0f0a018c040451f906e25ca0bbc045119d02063f780810ba205dc1848a3b14ca181c3fb80f30966013c273844d0f9905de2e88a590fc205dc3b680d5056a0b145348197030e0664542417782ee102c3cd44cd8cb2069a0bbc7e10df2174452c8a690d1e1ae43cd817715d608fe17d823e82ef29a43cd817701dd02063f7880501021e6c176c319047f0b7419e406384fe1fbc0018062843f056431540638f0a0a644238719150e23a43b687e10f761be403180bd0186034c09782ed0ffa133411f875300d2034c06187e30fc21eec37c808f04aa087c0e9c04903a50bb605e829905a6060c0e182010ea603b4496423f8ba2201402e8299108e1c6454387e10f761be4266875300e201a4036823f0fee130c27484e7089a107211fc299150e1f843dd86f9013e08fc176862a80c71e1454387e10df22b5c03185d114b20c044848ad880c71e1414c88470e322014031851f0ea5018e3f087bb0df2018a33bc045033608022cec151147113f6100816f03fd0c6e2e88a7c861b0bfc0a3832c85db03e4313423f82ba2a7a10fc30d0c5503f60ed81fe81f305b4393400384fe1fbc3c28003010323a43b6400384fe1fbc3c280810ea60bb43cd831b0f36102c37c87bb0fc21334147823f0006201430b85d114b229a4263863f0c5e2b9c33d85610d2a107c07e8431132a1a8c479836280070a3c11f86f90f761f8426687fd0f3617fc30987f701f228fc53687cd043e000c2b0859d0b79087e2e9821f1002060c48688bc899b0a3c2b681950b7a235c0fc82010a0e142c13280490b860d743208a7310910bb614787e10f761be41978063032702f45594063851e211c1978159151a2a1c31f863900c62b1404386d105da19ec3178a95047e1a5420f80bb0862064c4fa423f8ae61ab2031c28f0762158410e823b047e064c03142ed851e15b40ca85bd113629042d3408184fe1fbc49a879b0f0a1f8437c831b01021ff40e1881705da201430b85d114b229a4263868f0d722bac576833505990bb63cd87e10df217fc30987f7147e03e414385ff0ffa1e6c3f087bb0df203e453687cd043e2a6c17680038d1a000a176ca9b14da17fc176871910ba11e40a886a306c6134433d86a5097d0bb612a87e30b3a16f42ad866f106e023a10fc5c50ba610c44008353114903e64ff821f0b8a174c53d8431152227444ef40818f0a1e6c18d87e10f761be4040854305da09f4143829b0d1e18ac32086b901f2201430b85d115da131c36640f986361f843dd85ff0c261fdc07c868d097e2a6218dc31b100a1744266431b8c2619dc3fb42ed8f361f843dd86f905da201430b84c70636102c20f85d114b229a452f8ae70862021c301850309fa19942cf81f90b9e0aec0ed42ed8c261fdc17680f9881628fa040c79b0f0a1f843dd86f9010209f4143829b01f21fdc30988050ba21334347862b0d722bb4366caeb0186034c186ca5d0c4d03e614d82870f361f843dd86f9098e185c2ff86770c5e18ac32080f907a6277434a81f70aba13c40cd818914e6141431385c70ba6030c18640f98fc21eec37c845b08a603e233bc1490c77102c07740f985360a1c32080f903ef290452b856b0d1903e6143829b0c56066c0c481f70c4e030c07840818f361e1433b80810fee184c40285d1099a1f843dd86f9063603e4088c0cf01f903e637c87bb0fc20c6c20f85d114b21c64038812f017a037c534843114be1c9c0438ae70c0605b433285030b3e076c0fc408187a60f0c11987850fc21eec37c84c70c2e17fc4ee811105da156c1f8808100f2052436689e903360624313863b00ca203407c871893bb107c51f8a15017a238438c467789f61e6c3f087bb0df2116c2c6845302221fdc30988050ba20c6c266ca7d081702f4555431b947a133451e85d114b2066c0c481010b82102c57380cf0635102e534840b0186205218dc62b0cee030c31341118fc6131c30b82ed029219bc4ee81830636094c38c805d01f3033c23c80f9022127a606180ee8d9b29042de889b14ae1b342d3431b8fc619bc0c1825300d20c6c57042ed85da27760fc81d105ba0c6416d42ed8fc21eec37c819b031204042e084130fc21eec37c85bd0b821024535842101860bb4217493584fe0c9414c8619108e1c6428fc5e1146a177c22d41d382b203ca080c56b0aba140c34a862d0842030c21840bb87760ebc14c88d703f2080402280490a3e16fc20a869b0d2e18fc17e81d3157a189c15e81010175147e13280870c561b442d385d30a3e07542e782bd0c4d21262de85c104ca24d420a44cd91ae07e41008049109215ac34686990c82105426648498b7a295c13286408cef16f42e083d70cee27ec535445b8fc6004c008872684ff116c3be827f1091257606682c2909317f440588490eca0ad441a874b0b0e20a43f5484990921e4c2e885fd0ab61f443e986f113ba17642ed874b13b60a3c1e983e30b0a1fac0ca8add0fd213a42598a590402235c2858607008a01241b08309150121263e989dd158a1d2a367c59712b909fe3be86cf04fe1d943f888350e960ad44248acf0f2618543f485d90bb6276c4f482c5030606643f58af10a3127a605e80cd11c21c42424c7f10ba2296441a874b056a1f443d586f10ab6161c2c585830fd6276c0cc884908a60b1428387930182) (ReplayFast.packedGroup 6 0x279439e4afb819a0b2257cc04f01e5219657c897310ca0cea57cc163055a0d0a543c357150d2bde0cf82c895eb17642c84a8781aa2a1a579c44b10112bc657889e50b062b9a578c5fd0bb22b9e3bd849515cd2bbe0dd81ab10ad2bb60d881c507992bae3bd857f0b0a278a573c4a713c52b660de895495ab112c21d4ab382960caa54fc5c508421494311868507052a6601188de952306841624a8f836a0b32543c199136a066428446498a4614840eb864907051ea621b8439006a0dea065c045019603d22b2c5650f5118ce1b0867d0c6529ce2b485f4945b14142e4842c944311bc2f849358ae217ba1cfc1c712690c36209815b10f1069e2b48868830b13a41cf84e682631f5454340b1810202c43be8ae701620c3404081850bde04c42b8873c83270aac41b418581621df404085f1090211bc2f7877103a61de43b986e3034e1cf414585670aee0cbc1948177113a1a540a3867b10a6064c13181ff03f2013c0c288970c5a26162108430834f02c4040877d0be21214381848108de17bc3b881d3057e1de43b986e30466157c44e8659053222c419783290f02051c493885315aa098c0b68ab1034d1ea62788a2082631dec3d440b1816202045598081061a02c44c288e90be211dc3b3848108de20f438087630bde157c2b8873b145a04c43b74a2d8e021cec3b0875b0d2a0c945394a0980da1ba2098c3190262203a0d3c1a703f1261654c86f10f561f4454f876482630aac4c240bb85fe04c419540b1861a020405880bb0bde1f4c2b887a90e9527d622a86068f530b7451640bb8162020405d87928577037c3d6424785761ea205dc299152a282405d40b1810202c412385ee86371a0c1b1426584ca09740fc4247863615c40678569048d0c6e18d85f08cab070c28c431b932215bc2b885690abe0c9415f848508ee11bc54883bd0c521954336865f0c9e01ec03c8049053613f41008221034e0c6c35184308cab264434680ef13ea195421881610b9a04cc098c13105d527d654789f4952329443ec49f5932222744fa49ab89e21412123c0bd048d13364af84cc848f2a441238a510e29091e52887db048d02c604080b115b1204e48e84f30c4d1b3636d870710a50c6e2e68421135502c62f882bf0d9a15c439f85690f2e070c3c4878f0ade157c2ad848508ee11bc38282d3017a0c6c058879c861b0204186877d10262b9e3ab80d50ee61b8c572c2c911ca17c40cb81870332173415c848112be237c4fac67b13e9204e1868081102617bc2b8856914a21e02409cad9061a204c0404a3585162892409c7710ef617ac30c82990ae20cbc39e814f0e06204c2f08a3495c30a14181832895bb2474343838295b317bc0404abd83d214aa28fc51f06712a0e1af819b12050c36040830d15062ace37887ab0fa21d9455482b5106a209c16085f10bde0304068818707be0034313866d123a116417782eb04be088254fc793056a2a3454981d3104e0b0432080c101a22a7a554c55f0bdd2a7e0c38622953708941254a8394ae2a6419288e90bde17c43ad87610ae2157c242847708de1cec38087670d2a184c3b78a73863602f406180d3025e01b4541431b8ba229643468a7306352a0e3ad86e1150618b254cc8e90d9a1d62548ca510e9d091e123812e86371a5432b831b02c203ba543c6f30f5e214a406c159065d0c36040880d061a1e4c2f785710ad229443f5424780d20b744b98246950305d42e74a5d8b361812348c69109110c362f58a57116217bc2f8855b0ae2157c242847708de2a0405e80c301a60c343cb87d90e2a1ecc37a874f0d2a04bc094862d01ee0aec52e82ea95032a04186ca5106192a1638980df00290c3639f86190e0a070c058c30d0b9a02c403885df0bc227da540c9910f2e1f643f9868d0c261ffc2e88a59063609fc539c049053603d427e81ff013616fc2cf865294bb0bec16e824785aa091c19c4a57890215bc2f64a5185ba277616689c7838e070c49ac1b30d85233e1fb83fb099d22961a583470859225e3518362908f0fdc1fe85ba902f13cc572480d8bd60c9430e8619098e17fc05d46018a66144a05dc2bf0d9a1f443d586f1053222c45438847065e1fac3888159151a17bc2f8862b0c8215c42b7855f0cba1a343a5845308ae02ec0e182d30c02037c1e6816d0456069c0c081d115611b3614c88b1150e0cbc0ac8a8d0bde17c42b8856f0abe11bc55286ad01a603b40ff8201007a05bc315865d034d1ab6515899110a51a963a386df0e82214a186c2d30a3202f4416427f8fb21ecc37a8852847f06cc362408180061c8439780810e6e0c3439186a50ba209fc52c87250dba1cac2fe85d90bb6156c52683d307c6162c38e823f0c0e1814259859b09d21cc425a8a0114760a5456946a580d61cba186c5fd0bb2176c4058a4d0602162c403871c81030204397421b86020caa040c73701021c8c30886150e721cc410d80bd01aa2aac38f421b8e46086c13fc8e90e3d086e10d823982b603ba10dca3f0ba228ec52c86dd0e56190407781510dfa1c9439582dd15560b3406f81830d8a07dc0d9873281031b74474871f010202f406780c301a61bf4528812f05a61c7402e818305260c34197823902b2086410d89c681030c9439b86dd0e5602042ff85d114b20c0418d861b0c0e131c52f88971551020639c860f1212)) (q (ReplayFast.packedGroup 6 0x2592136cbfb04da179c4d288d10bba01c411482f9110e07bc08a811d160a0b9416d817b135b26b42f74c09849e09242ad81830a0d2c1611487fd10021db40f782e505b62c140bd89ac910f01c4254812f0f7210f43e0813f04a20d4c13e866f0306221c3fe886b1001221e5fa832f0f2d047611482f90bce2694038866f067e093c44383e908920472600cbff042e3002136cbff181209b44b24c0997f62ffc2f38229180e30240c1824904fa19bc17d8c0b06521c8a605c2fb18161dac501831f0edd302e0cc8c0a98132ffc2f38229180e3022605cacd0f2d300617a8c009813177418882fb063e2e646048acd0f3130265018acd0f392e66399873717321cd2603c1b117f20942602c2990e3d23460d8858911a1300e14c87309803179c09585e50952004a5fcc58117f12ffe2f3807113492ff62c5858300252fee0d7883897f316240094bf794061daa08ec437023a10ea5fac5690a152fce1b384a9086d2fc61b680e108752fbe2888bed806e0d3a5acca7701e22d643204075825204b4051807497d7035c4a3408981aa2a4404482c49507034c5414be9818627ea5f3c29b050e28025f2c4b50c0616cc2674be38bfa17745f0c3370161194e31186528d170c4c17c423d8d1608f25efc62716892f760e18838846b0ad417782c1046a17ba5edc19d128d2f661ab8b8097af11dc2194bd580da094a5e9c60704ce180a5e8c22704912f3e2ba8bcd88f617d259ec2c905822cf45d84bcb832e061c31349638352258a5dfc1070259212601e8848953f0d2c54f49b386e626ca56ec34915b916562f185df0bc2278a2c7c58f078a1652551c347154522465318890964b0a745924a679322299a424caa51091297e1fd8a5e953f172454f4a6b87fa29aa4d9c03113652c8e1fe8b2293e30fdc4f84a0187f6280256ec3fb15b925ae170896a90cb0b844324b7b868e2dea366c70d0d99230645788c0972314d45c8402985c200a2593c287164d2a9e15a895c9157160445542a985522efa02ac53900a9274601f89d08577038c15d4855954e21524f5c74913d5278e3bd89e2971b17945c6407387d601ca455c1b111552f26556812e888b1f9c008844480c7107c210862d0d121a541c18062978f0a640fc4bc583760b42055c0ab00b12f0e206839086b70d6c0d08508888b1f9c00986ca8883111422083a2842b0ab410a4053855a014a5e0c31105b52efe0db8052977b079442fc53710bd2b7625a8adc915f14e44574bbb8ada0a0c2de4b7f86d6256629c851090cf03844ac482d8a6a14b2152c5c9105a145a044c18f16fd00a643381e1054a0224014820c8113022402d8866842302a402d8210863b078418e82da977303843744bb7895a17f2482c19f12092ed61bd843c976706ec00a4bb197062d125d7c71501be1b525d6c599043a153a5d5c02b04152ea60d581bb0e4d2e9e17d88d2974b10345d1c15108fe1352158c20d01520ac25d0c1e106420b6a1d2c20d0052084a02ac05506de0e925c9cb9305b525ae18882db03c225ac5cf4843870e23ac42184468b4b175418185a50c090dfe1f4837e973f20c419c4b9d870e0e9a5cdc31106752e662b4889a972f12e43034b958baa268a5c9c1dd0e4d085602b8214903f057c19382e902e2095c40f439b8a560e6c298499b81a2011c07a484f8892213a054c20d01520842136c26d13352e460df81ad06a214b24f0c70f13c12e3e224849d0f512d9629b8b64971b17742f3845a84eb09c413a818092470fc44914b8b83660b325c4c01101cd2e1e0cc82b9170b03041624b838ac617ba5c0c4310b9214125bfc5030202107c218446d88da12d42684b7d881a133a409c4f110252c862cf852293cb27943bf8af1819a23fa4f2c6e30ee61de44f28785166a063c0d08af105860314590447388e617c2578c5f1128e2bc259ac2c90582031406b82b7164317c43138af18bde11cc2438b3493cb2dcc3b88615019a0b240cf818f03421cf4578877d13ca1dec37187730ef2119c2508491085e10cc4f18421083e0d7459049b5886e10e41a980bd136a14225bdc95f0cf60d825bcc6630c552dde062862696eb097412c852296e703344644b718b9620a25b7c18f0342251c3118b6d818a0b0a5b5c2c10b9614225b4c18f0c4d2d9e0cc850a95df0b7c5774b65870e14ba577caef05992d8e04a80970b812d8609f80ee96bf113c0584b5d82de0b025adc5670bdd2d6606880c10c45270614e856f13812d5e235847b0d192d562338b2896830b0c5a085f096a7060c28b494581aa25125a8c47709a12d3e0718850969b15a42824b4b8186034c3114b4988de214a5a3c46b0be12d162f885ef07be11ac48e4b4382be214a5a0c0bd08ce10e259fc2c905822cf60688946967719043158623128e03041614b39935e0b0259bc56916092cd62b1891c9667119c2174b318ad2141a597c19903f12cb60c180bd05912cae181830510a52ca61a9843c964f16842df4b25938217ba591c5a30b36214a590c54310292c7e206888a963b0b0c4cc82c8962f2c5c39e4b1b8baa167c4634b1983a628a258bc1b1038a215a58ac40d09a52c4e18182890659293e2ae8a4e96230e141c84b0f86aa0e42586c04107292c2e4a382c493e3104c4f84b0987122862583c0cd11e92c160cc889a96070d8c580c62d0d052bfe2b685bc95fb) (ReplayFast.packedGroup 6 0x7b63eb808b128a09343c8831102120be40f6876303e61d243ae805d01c21f4c23b8a5717d218920f6c9450bc61f9c126879103da14f24a2c24d0f2201742f583c707920efc2f48319135a184c3eb895713c225143b182dd155614f416d80df02f61afa4a2c24d0f2225143bd424d878e01742f583c913020b9c2f4808b03de023419282b305320ffc20184050bde156c2b485710fb61d24194832f0be2308c289851905f604fc233860d0c3a13945af853f182e07a435f8231006209324c0c299064a01742f587a50dde0fd41ff8403077e16543f386190bde15bc2af8329065e2b842f88305027e119c27487d708d62d0a4a2c2b5021201743d286ef07ea0f1c1e483bf0bde15bc2af8827058217c405e8187032e119c4a289e10252059c3eb80c117bd251602e87a50dde0fd42398b768c4b035402e87a50dde0fd42f6899f085e157c5e5841f1239121e2b784870be918061df859483e701742b881f2823f097c4f74109878e0424085411b82e227ba084c1f300ba04242b887490ad2308c3ed410980ba042449a87488213017417b81090ec6046c13e883f0495046e02e82e7077e165417b86ef0116046c12881f30ad21f6c2898519006201cc08f81170d7e05b40c081d103fe2ac402787c50c020dac1ce87df0fa6189454f894483e717bc02e411b80ba1f9c2f5840107920efc2ad858d0b7a167c3ef8c17141e07442998c1303fd0426173805d077e165417b87e7021207b441c82d30fa6037c08d86bf030207440f981ff009e01244c0855b0ae209443a4498180ba295c3d283f50bda21a42de85c108de10542cd8a2683e709f414782490e9107b602e818317321d24147857103f216f40e8859f182e1f7a084c3c7021101763f185d70fce174461a877b18621e440f783c707920ffc20183bf14b207b416e8763154e0ad441a89e10e9209ec3eb8a3b021607cc0b6805d058a060c0cc87db0b0e1464289835313022f8c1b5853f03d2305a4c0c467095610cc3e9405d8f4a1bbc1fa80bd01aa034406087d30c4e12ac315812d00ba027a0f9c5d70fce17443bd8a3b106a1d241df83c707922a9c4f082b514b21e94377840107ea101435f8c37002e074429887df03aa29dc5ac862b03e62e1431341ed98621e440f687df182e07a461c87630a7a26045554c3983da1f7c60b81e903a21f8c61a877b078e0f241df8aa7106a27843a48c378792023411883c702161afc0368c37030600cc0fc812d04fa17ec4124c3784a209242c3827d165e1f6a0f6c7e30bae1f9c2e88c350ef630c43c881ef08020234201851d0b3e280c17d82db03a207b44d0817b0fb614f42238763106a1d242c385130a320e7429f4c358bba1f8a619c19916e2141a618c7e3159a30be1e483c7077e175c3f38301185b17744f14beb97d60b225bccb7903b530ae40b81da82f313cc0bc4c2985822aa45a280c11795254e0a88952933326640e74c2796961902612c1910591308e0e281b10d7d308623787d3183f10042018449088d30760af862e97ab06dc5ea402d836e00b41294c1b836a255260bc401080a14c2609c04f0f89301e06882c897ff038c55549ad880610144d64b99838206bc35f4b7796ee24724d6c3190c1926961488852930300cc35f488782ce13a2304c0df0d7d16b62568499002509ee30a8167094a13a2136c2e310c504764c0822917fe09b408e81af1359047613682290bc62ffc4d283c50b5a09ec60985e7180e221c08e860912fa2e62304c229001e2ffc2f18887134a304c08e83c50b5a09ec0c1825118120fb40568608973309f42f58b99001e03ac60b813f025d305e1978c16983303543f54c178f2e1e6459b875898272ffc13682291825305609f832c84f70c441148bff0cde09240d7817b134a269c08e800f04f620c430449a58bce2692606c7fb03321daa604c249030209ac1594a6b88de29aa4c0c22903d206040d78c0d12c6179c5ff8c07181215044c08abc981308a40f48181035e258c60683870a62260660482791301303608e8bff0452003c2f3866f049206bc60689a501d6269c0974c0d8bce08a43378bff049206bc603811d04da05b409f8167134a0f4c60687670fd2303e06a80ee981b09240c1824f0ab630344348764981b21a43f588690fa21bc43d585ed08d603bc06880c10c5a290434a4c098bca178c2d8496584de16c2136c5e30bce08a45ff8c0702da30241368965049e09242ad8bfd030606bc37c87e10eda1ff440287370ba20a6410081f911362d9c2e085bd182e025c2d18a47145109b613e8c0d035e06a40bd826d181e0bec4c04c0f84fa0ca46044c0d8bce08a45ff82510ab62ff440285bd0b3e20040f48180981309b4600c5dd0f3509b62f3822917fe301c3378965049e09240d78bfd0eda1ff439b8b71181104762f3822917fe301c5fd85dd04da258c606811d05f6303c0c081831802093c2ad8c150eda1ff42f188050ba22d9c60b83110f35305e3038299065a2cbc10085c1013629941c783d50996212260ac22917fe3004609c83f049d3006600811c982312a40974c0f83d209b208ec26d03d22fec2f3822904da269417c8963181e1f0408a811d1301303e337898092c7077c4b14c0d8bce08a460385dd16091e9e3d385ee9817178c39c426d8bba179c4d2807111a209b44438b058e6622c439b4887933a)))) (q (q (q (ReplayFast.packedGroup 6 0x283c55286ef0f260354529844d0986174c4c187988ddf130c2e987990892111c1c083870f1a013c46280bd019a1c1424f86ef07252dde2268982954b174c2e38299154a2b3419782c303a60b0409980ed030e07fc01e826316f12d0e47287e8950f2a1c5a1873716ee1cc259ecb3d16d22ec25bbc72302ba1b74392872b141e171c2f18721065e02ec2f8847b08d62c925afc8290fe52d662e388290ff92d4e22588c096872a1c50785c716861e542f1877f0586034406080bb03a62a34160818713852d0e50785c7152a1e3c3c486e50f36178c3b885f1104e0b0423d846b01822f2c554891c96830dac299844b070e0e9c1d08bf101552cc600986c095b325f45794ad186e210f254fc533107e2232543c5d7141d289e16180bd0879283e2e885c70e7228642e88a0f0892289c4608804944f174440d884e943323943f84a0f8ba21e743fc815d141e28642e888ef08961fc406a83ff0ffe14cc0464a0f8ba21e743fc815d141e286657c87ce941f17443ce87f902ba283c60787f0941f17444778387088e286422e88090ffe26b60cc8404934f1cdc3e687fd150e1fba4d0c6750f2526760a489d093131fa42528710930319d43e3497b83721d424b9c8871675251605e8353128925be0dc851692d7175c3f7494588ce10fa460c5c7168122b64b8898d0e39221e09d8b14910306e441f851290cf01ac40d85f908721fc22d6c49f15e5015602a85ac823b015408e486580aa2ff2426c05517f1147e02a851e906301545cf482f80aa22b240fc0551711204602a896a8fcf015443247e380aa20c23efc05515a11f6e02a884c8023015400847d780aa2672009c05500251f4e02a8972842f015410b47a580aa20ba3c8c0551101023e02a808e8ef70154408476383322cc23a4c0710492269c019812e8e1f16240e283750a351bbe1a9843e842314d410846bf886e00d421c466f80aa25ba108cb9111820842304c5d9141d1806413872086e70dcc21e44058b8e10e4201c0bd05891006060862c87ff171c0cc82c487eb01543374059814e01621dfc36b087d08c63f787190952125c22d41f38956125425389e0811b17142e380d511be0b141a98b5280ab015404687e30ba208c202ac0550f2207cc3a482930f220efc19441f383e610143b141f380aa1e441df81f28793057449643bf811a30bc3f141f383e601543c8832b02ba307c3eb41f38fa602341df81f3171a1dea0b9c8e5039e17340b9843100462cec13dc29d1019057e0af824d853a0cba0f9c0550f2202343f1881d056a209c00f80bd01b203240f983010463175c3f341f38e1e02343f18329065604fc0f987d7094a04a407b82ea83e71e9437783f500bb052c40f405580aa017418c87e682ab104c0aa405d80aa0bec02e8a030fbe079460b41ed806e0dea02ac08d0fc6017420083ff0806175c17087e711a607b43ef859f0bba0b6c3bd81d113421f6c4958763088e2a9c35f870f00aa09ec228837710cd07b648a805c811b07b404681f30c021f9a0f6c6090fae255c387408d8c121f5c12687d303da1e4402e87a50dde0fd404683c905ce2aa42f888b10bde11ec23587db0ab615c434a8749054e06e4125883904621d8c0b6882701820344316460983e61f9c0f687910c2607cc3f381ed135a1e42126c83d0e1e17c40f987e703da1e441ff840308ce11dc3eb8613110d07ce4a287d3049a17fc2f586090c2e131c3d283f514ae17c423781f30fbe280c522813b097a1ad4554868c928b17fc2f58609183e185a3e2c2a7014918260f6879100ba25143b182e30f8a25ec4c087d7034e1f6c5c5860915b126064a2876303da1e444bd805d05c60ffc2018167068613a4153846712da1d224bdc7c5107a1c3a4a2c9450ba207b43c8805d12f6172c15a877b06220b6c0e881e516421f7a4bdc8e50f8925160f6879105c201723e2c1ed0f2201743e982e111621f6c0f687910802100c60f84470fae112c3e2840d03e61f7c2cf8a030b7e0bec13e833a8e5b003432f81a28c4b0b7c16a440591b6017602e872c878f0bac19480bb0be2116459241ed83da22c43ed805d124a1cb20f6c24d03da1f7c0f9c05d03e61cb20f6c8b10fb60f1c3b181ed0ef60ad419285eb00ba1cb420184050ba617bc2ad856f0abe15c43a481b90176209c16085f1003e189417d82fd11ce14643e28353128a0cbc4bd861d0c1925ee3d286ef07ea3084429809b01260e5a4a2c57100ba1e9437783f5053a270432084570cb61d762e784f7034918963b181ed0ef60ad405d87a50dde0fd4175832908b227021e3c1ed0ef6292c3f341ed8bc61f9c312830506060f1c3ef85ef0fce15bc2af81ed0f4a1bbc1fa8a45065e17c422a89c083db0c943d286ef07ea04fc0f687d702be2d1c42946258bc61f9c50187df078f0174396840103ca20b4126c8b10fb507ce0f2853512f507b62f583ff080618644be84e8821315bc5e6408b81be01b4096405d821201741e3808b07920efc1268791128a0c440f689e103e617bc2f887490ab615a424287db0fa60be4611851906ee1d720f6c24d0f222514188810900ba022c17c81f30e921d74036898102ce07b4312812d1846119c2f685690fb52606084805d12fa04aa312c945049a1e440f9874901160c4408482f90eba01b402e85eb03da04b423389890bda156c2b487b50fb5) (ReplayFast.packedGroup 6 0x1e9620383968e8706e4439467586ee1c222e3c01100261b522d6c5870a310f862f08b84841f176c5c2408d87c2023410786750c2616b410787a50ce9170e45888048b5b130c18c82e10c1a177c5d085ae841f083c47785d30bae20042d688b10ff516b610785d3011a23bc26183e1057e171c2d688e50fd916b6224844707120dac2d685390876228c073420f8b8e083c2e1874311ca1e4a3a1c3e103ca171c42f88870e860f840f2882d07020f8429a85c713020b0c16085ef0306156c28d835307260e4407685b9065d221e47287ee8e8722c460c82c28b87083c2e1808d0b8e0b0c22480bd019a214438c4675841e17442e388051432170e04684491181083e2eb808d0ba201ac40d884f0fe102362e185d30cea0f840f2808d0e86170c2e38b430ba6170c10786758cea1fb2107c5c307c2079444389a102ba19d43f787d10f561bc44c987c7121203440608b3d0fd614d44168381079210343a5832f037209f4586820e932722f434248878bae02322e1c08d0b86174c44387fb0bae22c440048878b86174c04687f50bae200456c87cb0fba1edc4d3457f8afe14623d2c7a507c1170e1f0808d0b861e960f2874386320b8416d45c3811a0f840f785c30b8e174c3d288870f1e1e2437287950f322ef43c689930f2e21bc1ad82c3058217bc2f88b830182063c23587429327178c2ef85e10ee225ce5c2888e910f1e942e989730fea05742e987dd0f6e1bdc45887fb15b21f2c48c832f08f611ac5928887065525ce1f0808d03ca1e944b988b10fe620b422188c092e70f845de81ef0ba2171c0ae897305860cbc05e80d1065617c4233899292e70f840f2882d0bbe17840778b85017a110c21d47a58f4a02342eb879a8f4b174c04687a50bae20023d2c08d0f4a175c3fb4881894e2a7a3d2c15d0b8e1e9444082c3065e02f406880cd06560b0455a89ad04b6057454e87bb0ffa1f3414e818f12e526b60ae89ad08ce12ac26a840d0e1526b61f081ef0ba2264e21e835304b6057454e8ab5053a264c09d868f0d7212fc22a80f3123220ea4c9c5c3162a134c3e485b90a0922065de83e08f4b0f840f2808d0a6a14ac2d480ef0bc202f40668b85087a08be21281f3046102362e8808d07c223bc0f282e1177a08bc40282110ddf22c43ff422f87c2174404682e111de079440585d905b6219c18b84430b6214c2046c5d1011a1ffc458822e87ff112c5f9422f8ba2201430d880a811b17441f088ef0a6a08bc04687f0845f174447783e103ca20b429a88a3108a2014295855711020d445c881810a2e09cc5c285e7045d0f862e885c70dde0ffc39c85d30e6a0c644c98613098617842ef860d149a16ac3d283e1150d264e1ff89930cea1cbc3d383ff0ba61cd4398899312ae1bf45a0899307fe1ca439885d30e4a1cac4d3c5c7081a0b0c05e85f11552119c23d846b123a10f434383531621264e1ff85d1080b1ce42eb873687ff10144be83fe8d0b22c43f543ff8dde0ffc18c86ef0d0a0ffc30989a7080a174c4c984c30c1a178c4588bcd0ff5264e30985e1057e130c224860d0bbe264c21c8167103e130c309844907c22d642d587a487ff269c34285d10ffe0ffc4d6849f154a1c6a1ffc5d1134e1ffc3f880d507fd26b622489ac934f1bbc4d38319080a25f43778685134e17842ef85e30ba62e6406a8b9d104e1e0a5cecb9d0c26130c3068bcd8b561e940584b99973a184c261860d0fda276c2d58b990f4a13a25cec44916ef2e1421b4b59888e138c20b8388934f1a142e885c7143217445ac89a70e352d662e3895c934f11242d6885112861f3a202c6850dde2d6420286130ba6175c40083190986178430685df0b56116c3d283e116ee269a1f0c44907c110163428b590ba2171c40287ff033210143f88b5f81aa0b12202c49d089210125acc5c716b223945af4b998832023a5afc5d70bbe17843f7845b170a112424d843696b317445a9c84510092a7e008801300291a1633a8684941b064446c4953869e145a342c6ef141a175c2f185df0bc21a143f487ef13b6255c388877d0b8e20d416085ef0e96060c2ad83f511991a1650685d70ba61a1454f8953173228342eb86850bc61e145538718953f2f344004953941a177c2f08b850d0a178c2eb8953153e1c4c553877e953f2a7c5f149538fee1c644a98041009e1f34299844b17391a165ef8a0d0b8e2d643428b5e8ec704fc57c468596a61d8c3424b5997be28342eb8b5897bf28342f085df0bc6175c2e98b8517be2004447878297bf28342ef85e1170a178c2eb8bdf17e2223c3bf4bf196822f8e27d8684911f209c2f880bd111d267600881c88d0b174c2e386850dd61e7c3e18c2913392f7e5c2810d0f0a116c118843d01c21c9c46888350ea52f363fa8b9f92ae1c5a5cccb8912ae1d8c38a4b8991621fca5c2c37706e229b6009834e933b209c4ce85e30eed2676536899d13bd2a9606683fe941f004c00886d8941b17442e387f90fe22834507882990521ffa507c5d1100a255c38d87f111de13ec5a087cf0d0b013c2e9840d14da277c1cb838506a61a1433e899d017a034421e836508ce0f742f6499d93fe26744794a0d8b86211440585f910361ffc21e819914191d8e2e187628ddf171c3778a0f150f23943974a0f8dde2a1c50784490bae230439b49838bc2177c00946ef950e)) (q (ReplayFast.packedGroup 6 0x18823d3c719023a20ec5c684a311c1188640b85c103b631840ff4097812e1b74392871f107a24d452b871d0f4e070c63282d30e4202f4180860714f231ba04bc5a50532025c5318329060a0c0c52b89351266109448085f11552074c09f846708de1ab405886cd0d4a02f44938a08812f298c52b8acd012e1da452b893512660c0431080978532025a310cbdf0f01025e51e8303053215a42f68c63102e170423786950cce076c0ff803b012e317a2d2c285098e268c5a487370df21eec3f0859f053216f42df83d9140629142d283050c4213f40e98c2714bd2d265a4871f107a280c49a83010e3a1c840e18c649693167c14c8c5514c6280c1818305183e295c2de855f03a62d242f849a398e20a1426387370df21eec3f087fd0532167c54189a30b7e16f40ea83d9140629141828bc70a06040420f8455085931c645887330bde2b342f889010abe15bc181830508de056413f4c6f865618140a38159164531b62c4858113f12b5e0a38ad6932f0ca4195829d0512265a598c01116612e663a28865173131ae2ec85db13c1087e0a3821e81fb13f407e4c698b6a0ca2633c9a518cb314c1694bdf8e2a1d3c08e8baf17be0b4a631c347069a1412630c03b01da0f5c3104a09823a28240974c5f853228f45954c5d809e07fa4ccc99911c92b6e0e988e515b6073a5e3c299178e08040eb86218092188262ac03b007a07fa61bcaa915d130861498afe983f0d241a6852095c3060c60f4ac78dfa06ec36b423f837a08fa4d2c9a5156f06d40d581bb0d85269638e81c1156d16de14089a4850b16dc56387310bfe0c9421288370ece0a1441e8c5495af05643204ac795ae279c19285ff0b6e10943a68ac7050b0a143fb4ac7864a16dc56b8425106e1d9c5ed883d0c0a2b1c3bf85f115262b840e98c370bdd2b1e08e8a85023a2b1c1694beb8366144a56bc5b706021dfc56b85dd17d52b5e19285b7084a20dc3b383010efe2b5c42c81830e26047454282d295af16dc2ff8325084a0a143fb83010efe20dc3b3883d0e262b5c5f5811d150a249a5f5c7f7060a0c0c3a685f103a62d6c2408c2095af0c942ff85b7084a0a143fb830506061ebc37987d50fe62fac56b890306ba17c4237885309e2158c2834beb864a17fc2db8425050a1fdc3f98a830f5e1bcc3ea80c318ba12042378bea98bb0c942ff85b7084a0a142f887f680ab048c24c805510ca08ac1284c5b90c620ee41d871898b30b7c39b4c4f83060b322dbc5ff064a10942db4ab7835e1b122dbc837050a313c2db882305f626e416f88d312121c9c05e8bc49077037c39345b7850a16dc54a87370e5611dc41d45b7850a057455a8ab70e6e1c9443486070ade12d42db4c4f93721db2139c27310490a161428859829e28e2142cc4f10b20a1462a873118af2b1461d4c5585be218c54282ce982721c46094285989e17743bf8301189e21643a685dd11b61cc438985eb050a0cb409f8003093212b42ec8a9e850b181c3a688db0e621bcc14b8285159202f453f8a5e95931d3456482d298a71bf438e811d01be1b12628c0330d85313e4118859189e0c04512828b0bba2bbc3904c4f90460c0462784670c36177457e4c4f9046057454e815d120220ea55cc0bd188d272614589c890b320dc3b3815d15721d6c37088590b6e0c04626c5dd0ead20ee182815d1626135448c841301e603bc00c883a8b6f0cb414e85b68bf317e40014c4785be0b3a41bc8370f2a1e4c6238c4b93721e6a624c2630a45311e41b879301aa17744df4c458b1627da621c06d0e1131061af8946934b2d6c4d24c3f928e108c2e74c3d96b62ba261bc3df0a8a3086237813097b720f43894ae98be20b0c2378ae8963323945ed81ce950f1af425e490b86ba10ca42cc475081213522dbc32d17e612e42db454f90a62c8c278854e906f308448587e90de21eac3e887ef02ba0cbc543805d04fa1df441185ef186e156c11b81830e96092c41b822710b1242e610890b0faa1ebc37987f701aa0b0c2f885cd056e0ae423784810592237c2f780230a06251c4af891d0cb22d6c2a281a516321812533c01b01aa0664024804f030e299a610cc210fd223a461dc5dd0efd30866108c2912161f4402e8c349873025400d8b3a986f057459f8a29012a03ca61ac5dd0ef930c606a8860985f12d43034c2986960d1c46f87aa98470f6c1ef850a9843242c378497f830625fa5b7c5e70bca2e724cbc1430c8218ac5b78996983f02f416a49858192261260ec2a117a1305e4a3818b0581304e5428ac705a92ff61b7851a97f307143844bf3964618124fdc0c913f52fc62b089f097d710ac409850890ef06bc43b4be383820b4a5efc1c10da922060d981c70db1125624a8880979b13d4291414b829630725d9c5db173b2e1421e403180620dea5ccc58300221b0211fc1c7047d2de61ab886a96af2d5c3204b6d904e1e1c08e8c250ea90176413805d103926b64d389ac96b30f745bd4ab9896a2ae25a1c9050ea92d060f0820a967b06ac5d94b0d8c4619840ec4ab3835606ec3844aa5835606ec3d6405d803e0ad418082eb043601741944a878e22255c3f74a1993ca1e024d6cbcb132d269e15c8b6c93430c14559499797d60b024c9c357132e23f24c0c0e31109017605a805c918300f45bc4887827e2462439c5810a3120b61bb81c50a31) (ReplayFast.packedGroup 6 0x188406a88e506520adc15c81cf1456224c61485ef0526008c281895f0cb20a640d246218ec21b843ad800d0c412d460c48622863f0c7c16d49bd937a2d440068acc96a3316439b8ba9059926f60068acd001a201c4de82df134a0b324dec00d100e1b74392872b18ce26f4390462186560ca40a38620937b00341948a930c41206616f88188ce7131c30d400d8ce6025c006806b100919ce33980d5001a209c1ac40f981f2188a25fc9bd097d249623380028ce7025c03586728f4f107c2174779832a07e2339c67305ce003417d84250eda17842ef845b0f4e1cdc3bc89008f4f0b7c4698ba905a202f4464883a8ef304fc0a7815d01021dd638c84a30fed19ce00683588b5f240439843598bae022e2f18784801b003404580970ede025c06a87bf0fca1bec367400d8b5e035404b8425058617c415a82b7057212040e786cd145630a444985ef0046140c311800d12be19cc32f867b061e0d8c042826304b60d6462e81a48d9b04cc07745af81161d6c37087610bc61d5c17e82ff0f4d165651088148117025c4928c87124a0bec2f085df011617ac19286cd0c3a177c49282fb012e1b8c3bc85950efe057423b89190eee17b45a8830d0ab615a4259813b0f02183445a8a3704aa16ba366c5df0bc2249417d877501170bf417f808b084a17c423386cd174302c409f89008d9b287439587250f4d022e45881ef05be234c5d0810b107a2aa452b8a210be217bc233855b0ae2022c4d280110b8e0d3c28c408b811e02441e086cd01161a923bac5df124a20f43ba8925084a22c43c08c8904b617bc1978571027e1cf405881c3122e1c82644c595124a1dcc3bc86e30f4e04cc197883d0bde2404496827d0e06156c390873d00e206d41294c878f0e0bf417f80970f7e1f9437d87a6990b02c43904c8396b616dc40688528f4f28845548a570f4e214a492c925012e178c3f24925812e249409f814f02ba24d46414b4d89022d32641c5e30bca179c3fc87550e36111408e84a312de302e06f86ca969b15ec2fa4925865e0a4c492825b065d24960778c8300fe034c0618097124a2404605492594ae24945108b4d0ad210ac2fa492591b624925a6c8131699320e1738097049a2ad445a4925924a1d3a640c8130a1131fe0c881ce98fb073c39d427184e2023a63dc06d04a131e609f88f292b7119c4ad4c77833a0b2260bcc170c4d16962e885a498eb0d5c4494b7183322dc4284498188962602639c6bf086e29b61b38a6c98e3047436c4c6f8b3e30825bbc5d90bb62dda634c199103930f62358c6086b3035444a8359187931962f785f116b60f7c3484c618af6159c34a4c5f85be22da62ac031087930de0728014984f179c5c24c1589ea14825f0cb3f17bf2f2c0608b1c9793047415d8926978f07445ca4b4981c204ba577c03f00760e5255cc0e100292826018843e91c310dc35f834e91ab15d4595485f8512087a14bc29702a5149601f803d0a49199e33386d2812f2ae404b80d511c1025e55c8b4911aa025c2f584250eb61d8437087570ba20a1450184c70ed629643028607141228c42cb870111c212945778bc7028e2b5c3178b4b0d7a0794425876910be091a5e3cab906552bbe6028c1501012ae65a488d5060a0c0c18087570ee61b8c3bc817291ab2d2446a8ab906022bba46ac8591692174414288d5012e17ac21286fd0e421294180808111c204fc05e832d05a60a4c4d24ab9957223825d6c347069a14243d948e1945617445048285098e238246ac5d1053223541944aaf817a2aba46ac2850532025c2f5842506022d2442c8703094a23540014b498bba025e2e880968e8714d43a14ae98ac22eb22e2c1b10b590fae2eb83ea80c717140314a678076299a56dc1ef17c1204e1a6881292df04745e440b183de02c2433c53512dd125624e849487d7219c405403187d600c253fc0c914bf0ae41614a1d807600f436e829903fd26c62de85bf07b210524d1c29d02a7054c1974097850a131c4d186f9012e03544d88a0911c329fc47049b18fc21eec37c8303060a05ce06a8172812f268c04b876c90bf107c25e4097812e268c56d82df15d220040f28a1d065a051c50482850c0e2004263885f0f9a181440086f90b2e168c42589d114be1ff407689b0943b09f41498753036a082c16a804114392ba604b89a314062b6e0f78285098e0bec1808303060a1e1462c89151002167c3f087bb0df20c7416d808f03a202442918a450d1e190427b86b916962a5a54cc4f70b9d268e4d1842501aa0b0c2f885cd0902298c0e78a2b185210c4554802315d1268e4d185a49413056414e832c9347025c4d1875b0dc2295c53183050be22aa4310846f065e056459549a394ae24d45318305060617c423788db15521b7c3a086a50f4f2c9440645a58c0a31a42f74097850a131c04b85a50e6e1be414c87a7065a03540a3815911c3181430385a314bd1e9e37c87e10f762b6a2d2c0970b4a2b3436e87250e5617c452b846f06520cac5328b248b4b169436e87250e560354367c2c30be217342408c371532073a310c5ef144227022d2c305060603542f78a630abe15bc2f881d308de1ab204bc5a5012e1cdc14c83290eda0c043c2830506060a6440087e10df20a14263893303a60cbc514813f0cc61e9c3a986210ffa03f40278c610f9a1b3c2df46218ada))) (q (q (ReplayFast.packedGroup 6 0x23845a78367171e175c1f4880314621e6430a85fc86cf0fac1b38a310f3218542fe821915e910ae17088d2884f109c39a842b0f06309c2f7855b0ae225ec28c442b88560dc4447442b884e1cd42158803107e214450785590bde30542b887990ea206e4153824a90a310ac401883f056a109c39a808d0fba1edc37b845308be04e411d8827058217c42f78aa9017a060c1ef8853087a239c1a987cb0822012c1cb442b8bc2177c50744278bd610ac3ee87b70dee17bc2f8846707be109c16082c9056a0adc05e878316de1fb406d855f0b29109e2f5842b0bde156c0f781830a26146421387830bce179450783690a7d109e2f5842b0bde156c0c185190a26061c0cb81ef0fba1edc37b836f0fda0dac29f436f904e0ad42f883df011a1654213836e885720043fd82bf181a2dc416485f106a602f42158467087a1fb2426c00d0f311dee2e582c28d4b213428c46758be230f42f74647856a17bc2b783c68be7175c4014547829e033448d82c3065e0c1418182b7059230e407a441994520cac42f832887a306ac41c4017802e10620c2c15b0092135404e8200802f005c3ac80e3030a1cfc5fd8caf05a50a361b58ad4830b1e6c0f780170eb2038c0c280e3142e0b4a0c2c2330f2e0dec2bb85f316aa142a00bc28d030a1e5400b83d10833312c3c943d18f2e106408e8bf9023a1a941e8867508790f462548497196a0f4220cc7950f361dc465882b50be2065c0c385ef08f611ac212808d0dca1e3c3c48a5f0c5a2054323836f8a8e173a146c1850f361cfc3ca81910dca1e3c3c485f108f611ac16082c916b60adc15c80d11029061600b87970f3607bc4be828d01aa209c3b881850f1a23cc09f836f18fe1cfa1b7c11d06de1c2403681c50256041c65a83d104a2094c1f9822708320aca1b7cc43023a00d43844185851a03543cd80170f2e209c3b889350e7e04740c2836f0e11061614680d50f36005c3cb88270ee224d439f88510bc6005c3cb85330f321e6c14680d5104e25f4372878f0f3a18645018a45027612cc0c2813f0ef6252412a80490615214606a88270ee204745fc851b0bce32d2146c31f051a065c603431f830e0adc160428d8f26131c00b87970f360434428873f032232c416480bd063e0a343c6431f86d6252a146c19103de0afc172808d0dca1e3c3c4804f11ae07f4146825903a22cec18f8c9b0f3a17c44fa8c6490a3214405e86a5104e04743b848518892214208fc5f1056a2aa452f85ef0ade1a4422c82ef023e0baa52fc0c114bd165653f8594802f06643cd886f19621cfc08e81cf0f261a9400b8c4308ce29ca00bc86f0e7e0474384813f0ad217b40cc8017039e2e1c3728c230ad2205c2858af916f5310e08e8c43025d332e15a808d0be22e0c2f783df0d2213fc63dc4570b9d0f4608e83d118f61c22510cb5b169a288448e4bfd8a722ff2664c08d056a173a536c28705361a3a2a6c23b003e0ba417586050a9a05c405a89ee82a72aa4239848710a62c940a9436d86da29b2663cc450e7d33162ee878687d7113c1f54cc380260044660c34f086d32fe0ed868186c21a043324cbd803e2cea65dc5a103ae149a65cc29b03fd32de1ab878c996b16242c089f694eb012c53a4cb38ab62f52622c583188932c640e8770995f070438449939506264c4b380c3190d275606989d4995706640fe4c278bca309a654c29b050e214a653c67f0d35328e15d8710982b0c042d2488986ee10f209cc30905d604e430345998b323052432c47306520cac0a18b248d171f8c113868a8d670b7c4444261895617f2120c00d0fe108ee18382e904c2181210cc5fd0bb6219207dc03301cd018603080bd03060b243ac406180661c240d9879700c21dc44588c0080c3060c55980e30e0a00cc384816d036606bc39f8723145e1e5c212806080bf15b402f40618ada1c8c372878f0f12017e44d88d70b82017c11d8241043201842de854d0a160f545bd836101f619ec359889d0c7e169c25d8309028204f25a7c449086d1de6147877891ab2e5450181d111ed1a96070870881bb2d6c5a240b781de03cc00c80dd017202dc2e744bf82ba134409d8a9d156a12fa1f0c9a50a790a5e14b847311aa17ba1bdc7970e7e0654391400f81c60b3c2eb8ca301c6003c21e81278bbe0f82007cb4f05be328c5ff80e3087a10e422580310bc6329c0078bfb06f60f0c65686a5195e32b4352828b065e04fc0934ca79946038c21e8cab006e20e2352c7530e3a329c65486a4995f1ccc4378736995b1e6c39f886f0f2d32ae65180e30f1532a65c18b5b0e9d1a963a687530e7a2a4c0e9847b08d62a343524ca78be21fdc6528752978b0b7c5e24ca5946a1cda651c467021a177c2f8822e9943229c0d981c706a1327e0bd82da993b0b7416d4c9b826603ca5a7c449169d326605c85ce982f305c0ce8b3e977f125c5df49b380da00e44d9822d0491325e2c0851292a706e44518952992b15a43f54c93835a0832648c349068e2f0c3cf4c8f8952125c54f4c17928e0b0c0608c1696d306845b44c8d81be1b0a645c73d11b61c82644c6fd11b61bfa643c47508d210ac6404b99918a1f324dec4670bd921661ab88948c431d142c58b98801b2164006417388ea242a006c09700d626f4310876d0f761f8437c800d06520a24195814702e518864de800d084a) (ReplayFast.packedGroup 6 0x1d0c04a88330e9a156c48a40d7924217743bf80d70e861d3415a89a3100e050c160882705fa06740c5896281af0ad437987af0faa1fcc4138997018a035c4d1814312f60b024c2c29314360cba30dc5d70c35050e17f8143065525ee17e89c492ef1bcc3d787d51675258e06289c29243175c3fc8a4b187524562cb82930b7923fe3f480d50fee0b0c475c2b5187509a6134882e8d331a644d8480d801a1fa22c7c5a11891103e4bb82da81b7261406d881285ef012c2074291867a09ac417402b81c20ddc01b802b0b1e0fd44d9428185020a4440642358bde17c411a845918c10a0615a82c103160b0c5498cbd05fa0a04194411982320fd417b874891c712e453284d09193112c22348bb909e14f4384484f91761c9c42788bd8bae1b2a427c325117a213c471800d11921eb2471c00d0f5a0f041e583cd03e628c461648c98f1602f415d88c90dad22f639388bb801a1eb41a785f108ce2d3c3c58a130029229e4be878a90cf1b2c1e683c10796178c4f1484f8dd217ac384800d0f5a213c4338889904e215a433c6e90e121aec33c834510ce151c2f186ca90cf17ac384800d0f5a0d3c1e6822f10ce2d3c00a4873851e16f2433c709001a1eb42f58909109f0f3405e80cd045e1e2a04ac8e30129212e65080949087248404a4837922a02523a1c743012920ce42580949003219c04a46098c120252108c21101291fee5de80948a3b14745fb47f592c602523f6c84301291f765b2809487370e6c04a47cb972202523dbc8eb01291e6651b80948f072af404a45158a2a02523b5c8a701291d4645d80948e6b22f404a41eb83d602520f1c1e30129077e0ef809483d307a404a4387870e02522d5c5ab012916a62d4809483cb079404a45358a6a025229bc537012914ce29980948a6314c404a452f8a5e0252295c52b012914b629680948a5314a404a453b8a3a14ea1c4c51d071114fe28e853e8e2f11bc3d346d9838621ca333c0d115210dbe1b7819705810dbe40e85ef030e0dba213c6670b4d0b1e15a8c750bde036c160818f06dd0a162398aa90db102562138801012a1fd414282c70fda1dac2ee897b109d109e16387ed11621fec2f584268def064449e8abf05911b6624389ad1239109e142876b084e2002367c301100d0b1e3678801050a1dac06a82c68d9f0a143b580d50fba1edc37b86ce8be720cc0cf856d135d04d6209829b0b81025609a8801050a1dac04a8717019a0b1e16182b50bba1e0a04ac1351002025423382850ed612ac61887ec826b25f404ac2c70ff622c440085f30e6a1fb409a82c70db21c5c3fd88ff0ea22ca404a47518db21c5c16387fb11fe15b43a885dd0f32176c4a04095850a1dac04687dd0f6e1bdc5b3850b1356067c3e5840d072e17042dd809504ba280458a860714ca0c9c14f47cb929e1f2a09ac3d3026a11ec3cc8800826b0b1c3fd856b081217042dd825d0e6a1fb436c871711fe133c26a8135013227442f68801110a10f4225835307221f2a39ac2c70ff6069c4448ad1142e200421282850ed60234263883703060b1c3fd819f0ea2303439a82a70db21c5c4988798942f28fc481835d142d2b4614280d50ed5224e0db8c1c91130b1c3fd81a700d6200236cc28515e21daa163cad110022e7c44987ed11fe0b1c1b5843c858f2b4440088930fda13ec142876b11fe1f743db87cb081a24d43a886d90f060ad42f8847b15522d1433f868716220d940108023058d1b6608e88890db12c2e17f82fd16ae17c2584c289064e246458a846b0276214a2d6c1b90b592b4647f88930fda2b443cc4af583222bea507c5d91765224e142876b01aa26e447481cf112620043c1818306a6176428c85e70b0a283a56ac0db1126008c1644a7f8cde0ce250bc2850ed61f743db86f71482240c48e835f1615051623c814491ff23fc3f68a170f0617744dc8800942f0a1405e88270ed527d608a868a93a70d0c19e82ab0f2123fe142876b11fe25ee488878292971f4c19c48ff91fe1d442ee8935100110ae188842a91ff252c38b80bd11fd252e0708c7091df077464948e78fc61a2c1138117049d220615a82ee90bf023461f40dd982e0372428c0d118ed1b4e1e18bbf020e00bc03a46378c6e1b4a426c46b0bd9200e2b889d282ef0a3c0bb47998bb6176450745f981ca0b520a2c14509a115662f585f886cf19bc1a14285850a2aac142853d06ce00cc36c4367817a0d9c3f6828505ba1edc37b82cd1716060c64f87fb05f60c643e9880311de0244481835d01de181c3028a6514f22c8a1b3c28505ba0d9c22587cb059e02f407286d910c6231439a43678ab2039436c828517fe1c5c16e82cd10e22e2c64f87510ff60c4418c878310de20042ed85d9141e129c46583671611156655582858f3221441428799001e1c5c499873505be239c16880bd11910a163cc88510f320a1405e885f11921c5a142c2850fea156442788008ab31e6440187dd0f6e1bdc4268717029e17c4197832b08e617bc1ef825b060a320c3a8855905a521364408838850b1e644a58799109a131c2e882850fda0b7c62380e510c61b62426c84d1005252e0ae89010e69213642687ed001e1c5c2eb89571001239e0d581bb0db122062ac875110de22043fd485f81c6214600687ec8ab307040d786d887d701b45a4436786ce2ddc3fd436789f6)) (q (ReplayFast.packedGroup 6 0x128400a4417882e005224fc49f002905960b28014894b129400a44dd89ba005224ec49d0029183e30780148c27184c00a416782ce005230ac6150029113e22780148eff0fec1fe85d70c061f923b3c01300221aea398c5d90bb61252379c3870a591b260dc80948d5f023453183f907ee1abc1a983908d5f1bcc39580c50d921f4435787d90a6a228c28b81ad0d751abe3f283fd07ee16ec2b486ae8d930fe41fb87310d921f62398c6f30e56031429a83fd07ee14442ad85ba8de70fe41fb86f28e2711dc46746f3809e0e52376c5690b751b261ab83908cbf00343c740c58f460eac37683f907ee1bcc2e584ef09ee031400a865f0f860e441ca801d0e261b241b2867b0cfe257c35583b307560fec1fb84cf134e1232389c35307f60fdc267846708ee289c3e8465f8cbe1f44364c0c5002a1c4c3f288cf08ee1abe2eb87e08cbf1bcc27787d90c6b0ff41fb836b0b7e16ec2ad89590a321cac1478747038a06c435d40c5898e1bcc27784f70b960ff41fb87310f1e18d42df85bb05261e8c1da83b307561bb416082c3003e069432c865f0cba257c35786c90192031424485f10af91cc638987e50de6172c1fe83f70c260c642df827d101e25743864713811a298a379c08d0a4118d61fe83f7053216fa290c3f907fa14822dbc15d065e16bc2fa85b909a916be0af846b08f6057454e8ab5065e208c4848b4516122c94068863500a2326a1b9c11d11c10c4e3668b96850b03845c684a906e504c62f8846b08f626842db40d7844a023a02fc199166900562d78795002a1d9c55580150ece04c42d7879501ae017c61b411f81ca2f8a02fc1af0a7900ae1fa83eb11ce00ac21e40158b5e1e5400a873100be1f543d786f3023e1dfc45887f306260a14389431381ae1fdc03681c506de0c4a08fc13100be0054398842501ae08cc3ea87af0de6209c40e801f030e0a1408f45af8fd21dfc00a87310b5e1fe43b38acd05fe0bf4413881d003e061c0e989768ff3017c098800f182a1fe22d7c015143616ba3f4c05f002a300c098873101ae24cc38987f7065e17c409f846707d50c4e09880d70fee0fac0368647191d04c6098877f0626224a1b7c7e307ea2f42189c7e9012e1e5402f85ff01ae17ac30b836f0e260c4c1fa8767002a1cc4098877f01ae1fa406a85e706220cfc2f288e7153e156c2c489b70fe50c4e18987e9012e0b743ca436f91f6017a189c05f0fd217fc2f5861702621dfc06b80970f2a2f6c4e987e307ea0c4c19d41b5856a0dba098c7e9026223a43b3413181ae20343ca805f05ba28445c4401580be005438981b50efe04c43ca88b10fe62a9c41e87670fd20b8c5c588fe90430a9c41048fb907a1fa20dac1310f2a035c17082a706220cec0da88938bc61fe20dac05f0bd617fc30b401581ae04c43ca810d036a1dfc08e8015112623ec3b3489381ae2a1460d401581ae04743f1868b022e224c00a48fb80be035c08e8795054e02943f48015036e01b41f58249045a323a0dac1310f2a1f9c47d81b50ecd23ee09887951222258c19988fa92c7017c2f780d702621e54153892101ae04c43ca82a70ab62f543f1801503522a6a490c2e1067123ee02f80d711f601a43e948fb92fa04ba163c2c7199620723fbc0d7023a0052098c1310fe622c402f41b591b6035a098c1b5001a1fa406b81b902622f743b34131801a1fa406b81310efe047455c801500da0ddc3238c8f0879191e116858104a104c602f827b0faa1ebc37988270c8e2a4c40e85f102620bf465e845902e22202098c05f155209ec3ea87af0de6191c54985ef05fa15bc09841b58e2606d43b380cd143603ba0daca1b01ae06d447d86248e9b0f541b08ca7082909860f4818081af017c49a874c80bf017c490879501ae1d9c1d4897b04c21cc402f87e90fee035c3b389210f2a043416e8aab0bae2a143fc8b8b12c61fca4bdc74d12f624843ca80d705ba1d9a4bdc05f01ae1d9c49087951516304a4b1c1950ada142c1ae828f0b82065437987af0ba2243c0fc82010a16205c5b1835f1093212420a8a650d3627a4313405f81ae1d9c49087950a7a24843ca80d70ece2aac3fb818304c21cc406b87670bba1dfc21286f30f5e1f540718c3705961c4c0b6887117161d343f9828f00bd2486130880d0e62248406b876701c624cc389492181ae1d9c564892112c6286c130893d0e61258e06b8767001e2032490c2610e621fdc62b87f884c3035c3b3826111b61d32130c2610f2a26141308795001a1fa406b8c5f0ecd23fe00a8b3d0bf1098606b8767167a14f206bc7f70bb6098406b88ff0fee1d343ca89210e62258c38984ab10221dfc15a88f105861fcc05e85d91739258e5538c3a892b12546394921906a30ea48ac5b10a6123ae2c281ad0a3109863fb85dd0efe09845538712841f161c107851891730c4430dc83708072f1c16d42618fee23fc06b879504c217642018731054e24c44b1426191fe1fdc20182610e61100e20185d90bba1dfc15a82c10bb6060c0cc87f3170a1462201c55b0b0e160c2c587f3153e06645b3850706a6172c20188b881af23fc3fb80d70e6223ac16082c3033202f43f985d9092a2eca130c1b70352005206bc8ff0fee1774490877f056a0b040c181e5122a1fcc2f9874d12f6035c38983250c3609824bdc5830b16258e2ed8a9e922b) (q (ReplayFast.packedGroup 6 0x2252107c0fb108a176c2ec85dd012e276c3be858514960252091c2d30246161428c83e701f617742f582cd0bfa083c49583370101083e42282cd07f6083c04b82df0e450fee0918585041e03ec42285dd0efa1cbc495809514961e4a115c8d30781083e42280fb0246161428c836907ce02f42ee82cd0bfa2b6c10780970f1a31e42ac420f8246161428c83e7108a03ec16685dd0bfa2b6c491877d0f260c044f3874b04a609f419441238bb617640098011117503ee2ed85d9170a03ec28c85850026004442789f7041e14f451140fb81f617642ed8b850bba060c2d0822b07fa048c390881d0e3d048e11585d90bb62e142d083c10bb2176c5c285a104560ff41fd820f0306048c2e288d90e750ff60d983c087f708ac25385d90bb62e1421e8061017a060c164822b0bb2176c5c285a1108a17743ab8ac50e7617141e0422b8bb2176c5c285a10306048c07d8013149a213c384820f13f2070c46c89ea824703ec2ec85db170a175c09185110a2e08ac2c285a103660d44360860908ca1252091c5d90bb62e141fe85190b42048c36085dd07fa048c3bb85d90bb62e1428c81b300261d7c25383fa824717642ed8b850a32168407d84250bae14cc24a85210366004c25381228b43176c2ec803300221666253843c8a43176c2ec84950a662e1428c83c108c9048e2fe8673041e048a232c8450baa03ec2ed85d90bba278c5268679068a213c2cf8709041e27e40e189eb051e291452c8a3b0b7a16fc25a8bf087fb176c2ec85850bf6004c0088b7708961b021bcc9f703e7004c008884e81f717642ed8b8503e614642c285fb0026004421e884f0e1224ac07d8a2283e706fc0d681bd0bb217741bc84a715ce07cc5538a5a86f317642ed8b85087a2cb437440fb81f60ace08680e6841f0de407dc5d90bb62e142ee82b301f61464107858515d6293441a89ea81f717642ed8b8503e610f415980fb017a17740c182c5056a231439042b38bb2176c5c281f3087a0acc635858511d6146401986d6856717642ed8b8503e610f405e85dd07fa0acc28c43fd81c202f40d6888887f7244421e4379821a0afc57885d90bb62e1424e8615087a207c2c285fc81f717642ed8b85057e0de408683fb0a32060c2ee80fb087a207457340fb8bb2176c5c282bf06f204341fd80fb0a310fee2ec85db170a16142fd801101ce10f21bcc5d90bb62e140f9843d017a17741bc88270eed0de62ec81f315e50ace4138aea8457176c2ec85110a2e16142c3821980262672091c5db0bb227e43b284a715e614fa090c3f5068501561da800d07f61c8c06f8709023a06bc2128123024201543cd8425137a02c2090c2190246037c38481af0242035c622822a8243037c38481af0241086609180df0e1206bc10c81210bb608ae434879a84331c8c06f8709035e109410c801700ab047402a822a84330864391422b8bd6020210cc0df0e12124c08e80b0824304840b2808f044a302206bc12104a6035c1284123884a156c39180df0e1206bc10c879b0ad21e5c28c82b302460f9c129822b0026005c24942b3835e14645f58379056622ac3ef42b3823a0ff41158013124624ec06b812a845726a4115826b04a201a41594379878611841bc8399073a111a1fec4650215086639180df0e1204740d78055043217642ed855915861f7c06b893a87f7236c1da43f992fa02c206bc0ad01ad0ed6006873e874f06f442d427f8b420a0c2df40c580fa1adc35a86870d1a0e0c2cc4015883605a400a40ab85be06ac0ee88d30fa619bc02b820a80fb02ac13f80c50ec201f432f87d0815709fc06287610ba602ac1d387d884ff0ed413f43f7889a111a1d0c387089a0e821dac3b50f860fec39586af0ec21dfc3f083f907ee0e44401884706a61d1c2ad86548157071c05543fb876a1f0c357876100fa14d40de89cb0a2e00d435943b5876a1fe43f243b5870e01f43e8877f0fc21c4c22683b38986111a03ec07d04ff0ff43ec407d80fa1d8435786350f8501f613f877f0fc201f41fd83f7099e119c23f870d0757038c21e427f87f20fdc1a9836b07221f0a03ec07d04fe130c53187e4874f13bc290427f8ba2130c3f240ab83661aea042c533089e212c1b5876b074e0e840de81c70155020e299888c80fb1fdc3b08449076a0ecc1d58085010601f422387f307120ff413f8af306d6126c247843b0ece039435d81b30aa614621fec77f0fc20ff41fb86ec8fe711241c387c30ff21f9440683530fe5203621b849b091e177c3b347f987f60ff43d747f78d5e03143e184e7870e2322057c4e7015e138a3f9c3f907ee0e423f4c4a10bf91e8e0dd853c8eff1dfc3d147d58532235a32fc53d0cbd1f163e9833a8f5f174430147a38bae1f923bfc5d10efd1e5619287c48da7125c369478f807a2c3224ac44f09291cc62558a0e86cf0b841b3461d889e1cc230bc49d1311131e263861688a3131c228416b898e05aa258c4c7096112be26384ae89d7131c30e44c5898e131200ac4eb00291396272801489d313a400a44e789ce0052271c4e3002913b6276801482d305a400a44c189820052249c493002912462488014891f123c00a44498892005226fc4df00291136226801489c3138400a441b8836005226dc4db0029136626c80148987130c00a44d789ae005224dc49b0029128e25180148943) (ReplayFast.packedGroup 6 0x178c3f8886f0fa1199616f876285db19bc1a0421d8fd60874176874d0cca1cbc3ecc7d302d20d9a3b1caa505991d363f5821d0e991996332872f0e9b0fbc1c7874a8ccb0b8c2a7c66f06750e3e2b68195051e080428585c116c600741c7874c85db0fbc3a587930d9e24d440587ee843b1fac1f7874b043a1c4449a87ef10160fbc3a583c90f260bb43788a3b14b2153c3f38aab0cca1cbc05e89ff010d153e2b687e70e5e275c615877885db17442e987f105da0c643b187e2843b0fbc3a5810d11da05443c9821d0ba21fc416e82ed06320cec056816a843b1fac1f7874b0de21eac49a87ef101611f42b68a3b14b211b431482950a9e08742e243ef8de21eac3ec877d07de156c3f487ef0bfa17642ed8467009a202c4ed87eb0ba212b425087110aba054451d8a5917ca27c426a47e987de1fa416e8a1119291fa63c987d911b61cbc2f88467174109c60a1815305fa1ab2051c2530496028c13843ef87de17bc3f7427384e6093a1f7c7e9101617f42ec85db13b61284256871107de01343f584670fb21df437887ab0ba2054451d8a5909aa11b44f88629148209f44c547e98bde1fbc2c585830bb6276a3f2c3870a810f3e1e183cf0b191f663ec87930fc30c4416e83f506751f663ec85e30fe21a1437887ab17921c442d28303060a054a3efc169011d1f662ee87ee8fa31fbc5628c348d4f12342ac86a68f87059c19f47bd811a2da427f82b90b9e02e41614799811a0dd458e894709f30ef434884f91931029e053808e852f2e0c14b477f8bca179c4ed47678fa6023c3b1c1eb193904b6247880880eb01d43de812c8ec30d843a3c67f06e918ce3198050841f209c3b241318b2e14a206cc0930c11013602680fb108a177406c820f026206cc0d681b10e8e1dc439f8759106a1c8a3a3c0970eca1df439788350e95083e42280d9009a060c07d85dd038e1d1c04b820f0ec91d1e3b8881d0eb104c62ec85db01b20f041bc407d80fa04c202fc07d00bd06d603e81b4858f01f416340db80fa036a33ac07d0ce9151e03e8546883301f420c464580fa191211ac07d0469037603e80dc850301f4140472b80fa2c2a389c07d1181165603e85948e1b01f453646ed80fa288235dc07d149d1ade03e8ca88d5f01f44c9415380fa054a356c07d10c90a5e03e8296878f01f41e3469580fa321a348c07d10291a3e03e8c808d1b01f4595465f80fa2b5a10fc07d043d153e03e854e8cab01f4533464980fa204a0a5c07d02950c2e03e830a80bb01f402e406380fa018a044c07d01110a7e03e829e8c8301f45d8463f80fa2c9231ac07d168918be03e8b3a8c5701f4324410180fa0402314c07d15a5182603e89948bf701f451445c580fa214a2d0c07d1545167603e869083ef01f40fb458580fa1ab21dec07d0779156603e889c8a4301f4314451d80fa1a32288c07d0d29143e03e862e892b01f4347446580fa1902043c07d010d0f9e03e863e86eb01f448e420580fa18aa0e4c07d1381070e03e88b2824701f445a40d9809a060c07d85db0bb217740918375040a03ec09180d9009a060c2ee81c307ce072423280cd01aa1c42232c2c5056a1df4381847910fd07262ed85dd176e156409f80ef176e0ccc19b84ad03de02f464f83fb02160724017812c87cf03640e18845024603ec1f38765040a1774232859d0e011196370875b07a617540f785eb095a2edc56d808106661f8c16d82550b3e29140e88a77179a28021f3c20501f6048c06c85dd07ce070c3cc84650ebe12543808bb70ec6156224ac0fb123e1d92232c0fb009a060c2ee81cf041d0fee256894087cf03ec091804d0306176c2ec85dd06eb276c4f181fb13f1083e40e877c840b083c102426983ca20ca102c0d9009a21142ed85d9002629345f685110a6a081410388f71405083e026820f037e06b41e0420f82461c7c026818301f61cbc2ee872103f70ad45af4123809a048c11f41c38c2a1fa2091c04d038606cc0e386c3051e083c027820f0716048c02681b3038e06f40c185d70bb214fc0fd81d1193a0d4418b8914845705a43e9420f8246013411f804d108a070c0d981c70306083c29986c0841f280c17d86c3193a0a3c4864123809a06cc5f780d98bb2176c422804d0a1e175c2c2801100260d44304859f0b0e27ac2ad80d9144621cc11f40d98bb617642c280110026211407d89db012e0364384404d81f6048c13485db0bb227e4511851906d2144c1078845045614d42ee87570ba21d7c3b2871f06a6176c2ec89f9009a18545db83e6809b296451d840d072201341cb422b824609a42ed85d913f2288c28c8369108a144c1ba822b041d0f9e38080cf118908ae28e853f05f60b84115404d809a2742134c20f01f6176c2ec826913b6004c008834f0a3203662c385f713d617742ed85d913c60ad416180d913c21f9c41a8a4c84d3161428c835301f6177413482c30b9a0ad4218877c84d3161428c83e7124603ec2ed85dd017a09a415a890707f509a62c2851907ce248c07d85db0bba09a21fdc77d01b21c0a134c0bd019a241c4728710841f03ec09185db0bb2177410783fb13ee1c8c3ac87930ee2161449182b50a320f9c41a873f058602f406c8705119a24ec134812e87f7083c07d88450bba025c3be8acf0e5d083e07d81230bb6176410789f70eb21e4c2c2851906a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c522813b112216f42dd825b013b027414f42978e960b1c3aa8093052e01343a7877b115a0b8430d477b8bba207439e43c3887a00c44834297811a1d0436f875307861c7414b8a591162223c40e85f10bde2aa43a7836b0306065c0c3855b0ade144c29f879908b2220439fca5f13dd0a5e1e1871d0ea61d0436f873d0bce17944f583d3052e1bfc254877b017a1cfa3bdcb6f087a1d3c1a9856916cd1cfe36f874107861c743a9873d0bce17944f583d3052e1bfc39f873c8d3314cc34c473f8bce17944f584a911961a6646287448787024c04682e1078620dc16d873d0b3e074440886ff019a1dec29143c38ea60ad404982e111a617bc161855b0ad202f43a785f108ce1f62163c2c707850f1624382968787177c2f089ea858f1d2c1e183c50bae178c3a9873d0d32178c163873c8d3320744b988ac858f1d2c049831905c2234c55386ff0bae12a43a988270bde22c405e855b0fb21d3a099c5ef0ab604ca14bc473135a2aa41ba4133903a060c28c4093852e1cfc1638a2f0e821b7c4808acd0266024c0ff820109fa098c0cb81d30c5d024e39f8297058e2b3448087410dbe024c34c85fb01da2c7234cc2c7052e1cfc4808093159a04cc51787410dbe2114091826304ce07e4558818714be2a5402786230d31211639f8297058e24040768826871b13bc2cf8b1b0a0a0e342dd43b5889210da163c2c7076a17743a943b5876a22c43a7478f84ce0974194475d86da126c21b43b5858e179439f875d076a1d2c163871d052e1d0436f804d0bce309c3a989eb07a61e3c29a81e50f96145a3c7c5ef1406157c182830302a629142f884550b5e16723aec2c70bc61d52369ca5f0f1e0adc5ae402385822dac59c82b70572008c5ac42c7858e0ed43a542c7852e1cf415a873f0e821b7c163863f85860304549881d0b33095c17e829c858f0b1c026874e858f0a5c39f8753058e1d144588ad90e9d0b1e39e85ef0ab6207415a82c3019a1d0436f825705fe0304068871d0b320b1c3a7861f0eba05b436145998be217bc1ef87410dbe2894235863e852f1cec1da874b052e212c38e42978b321d1443287530e7e211c2ff83b5108a1cec3a586d3009e1d0436f887f052e1bfc41c818311ae0c9c079487f8e9e214c39d86ff073e20e2369c91b0dfe1b4c41c48478eaa1cfc1da874b0e76003c37f814f0b321d14425884690cb16643a283b50e961cec39f85d70bba1d5439e830110961c7448d886503061f52429c14f15f1211e57c871c8b331cfc39d83b50e96211c429887f059617642ed836d0b3227aa43fc73f076a1d2c39d8865029e212c480871c90cb20e437f48538e96212c429871c90b7112c21f4853916e24cc37f4847876a1d2c39d884710970b7c4318815188d211e39f88470dfe24cc38e4847876a1d2c39d800f10721b4c422c7530eaa1cfc60a873c8aff1cec3a5897d0ea6119c42286ff093212b425289eb13f6150c3a086df01aa267c51f843303060d4c2bf874f02e62da41ba484592b61d2a40fc387098a111a369c39f01c61b4c0c1874f0bca27ac254843d0bba0d4c5fa8752902b039436148138e761bfc6468aaa901f07c42de480d86720cec26387de900700dc5d547f985c21f4c33789608fef0adc56a861e8fe70a845a047e996861dba3ecc75d0f151f4636681228f6b0e241d9c44907651d760df87b48ddb2c643764017802e1c123a4c68706e9026e268809b099d14be2cb852e8d1703941e0424390e2090a323c5d10c0e12d4302859714761b6c3838a0303ca29642cd8bf313a227c43ee8b0f0e15153e17086150fb2153a06cc0ef01b203c21f2c52113b10dbe29086b884871b5c0e085f8824b0b840f28bc082332e2c60586cb038e0b52039c22d0b02191c1258519055601ca015c5e507ea00ac4fa8125023a01c436580330e92009c129822707ca02cc047402b82320fd408e896f0d16059c4738117020e0dbc3658445038a162c3ff88050056069c3f8411982320fb4092c5e70889046608c83f50eb90466188811905f2090c0924119820e0464222412587ea239c0924119823a04643654125823a049401986ca8ebb047455682528337066c4f6474d809232e2350c53910d91996519820a84e31f4c4bc808e841f0d5c2828bd90a1626ac2e484f3003e031c216862d08e2120c28840238046008416440438536010c10041c9815a1df43b286f10f56072410787f104e21cbc0acc299065e2a34194881d05fe065c0c381590c5d0ba635085ce84e302b43b286f10f562a4c40e8a5f030609c417e829d0fd625ac2f7855b01290a765b4821f049a0812138c0ad0eca1bc43d58257856a0ba4194832b103a209c52f825702e2087c00f8626841f1df43b282b5011a1bc43d58301100e083c2a6881c83931df452587f112d602b43b2877d056a0b0c046881d003e1bc43d589350be217bc45880bb07be0f1c17e827105320a740e483e708ae19643ae42718efa1bc40568765056a02343d585ef0be20f7c1e382fd04e202ec55482c3103a007c1978a2502b2167431784571531138e259840709c50fbe0b2808e815b0fbc3a580ad126a1fba248c1d10e6902b602680ac855f0bf42e2426b892212844ed421d870214c2056c21d0efa0fbc332831105ba2e6c19e80ad0cde0abc13582da8ccb08743be87eb07de1d2c3c986650e5e) (ReplayFast.packedGroup 6 0x20643b782b511ca0b043f88183054e24c43f385f709562f5440d84ff17691a663f487fe8b2b0d1c3a383648aff112422344e989d213522bac00703b1158e25a860289d31154269442d88d210b21e8c42d0842107c34843c3878600dc00a83d10f1a01343e484e917fe1d7a274c8f107ff17743bb43d187fe0f441e184e9129d143614a889889ff17642ed836d087913a605e85dd0bb2176c52d882713c5118e0d686a087ff26041e143d187fe0f0e3c98037002a0f0c23187e7009a1cbc40587eb002a02b43b2828f0ada0e3c3bc8951102e2d9c2de83d10b81118e02687eb015a24143b243c38f2601343f5856d0786226c48289d703061d94494872e878718443f886150ada0f0c397828f032a1de440b85bd0b82080428583d18b46102400e8cbe87870f0c4788c34866f15cc2dd4037802a00dc3c98337009a1cbc3f583d114161852221c28f0ada17021e8c72f015a1d9441a8c34866f1e4c19b83c38eca0eae1718762866f17cc02687ea83970ad425b4037806e0f0c1e88015009a072c5ff876906271c7c0efc19511b1072e20685d7071612ac0e5876f0ed217442b68b1f0b7617042cb85a304fa0a543f381df06a600c41cb850b072201040c18337025e02f418989d0866f1f8c19b84e883bf12ac0ef8bb90879077e0ef8531088610da0e5c1cb07550f0e255838b08c6177402685db078513a60f1820a88c700542318911096f1774026878088c702f457b4037802a00dc3ac804d0f2e23c41f1c5dd0ee101d60cf850a806f12ac071843d01c60b4c01b84ab0bba176c085807487a300541e883e287e310442e043e389560e2c2ee804d0ee20f8c3ac80e308720a5c098812f09be17f21f1c79711e200521e8c4ab0c2a059c02685dd0bb2176c1e889e3002600443c580e30b8e23c45dc43d1895617f41f183f108c613a21cfc089073d0e9e51f8690873f03545ec42f38bde158c2ba82c10be21ef427f8c7b06e90b1e2248438825b113c09640f586c2008400e80f4852f18740268c54840718542fe41ed829212da0e5c0e307a22fb44aa4131887a1ee40f682d281d7164c28c409d8ab6143409885ba812714144d584ef0b4d00d62de809d0b7500563a086df01260a5c00a82e105ba1c7439d80d5006a1d4c38b80eb133200bc2408a6e81d700d42f78752806b024c00a82dd052e10942bf82e10e3a00d42ee8ada806b0a5c00a809305ba1cec06a82e10e3a00d44c682c8806b0a5c00a809305ba1cec212857f01aa0b8438e804d0ea6209c41e873d0dfe0c442f385e30bca1d544f581cb10d2059c3e1827d006a235c3a28417089a13b201ac297002a024c16e873b0396023406a883d0dfe209c212857f05c21c740c18923025e03ac01a85170fb21a620e5c0d50ab60b0c0e785cd0306290c46f402f8abe0dd200ac093005e0c4439e82fb04061d5400a88470e7500560e580150e8a0b1c0c1829701260bcc38e854f074e1d4c1ab8bf485e7080c3aa85d1005e0bec0498311052e00543a2860503960c5c3ef82c70306109405888d708ce09f41a186150ea616d42f6402f839600ba101c1cb052e024c18c86130bae0cf43a98167107a1bfa0fdc2911939072e163809303961d5418c8c9f03f61cec6288aaa83f7072c3aa82c703060a5c06a82f30bae1d4a0e5c09303f61cf45e081d1058e072c64f80150e8a060c14b86c315761c740f281bf16f21d3a0fdc2c70396327c00a874503060a5c36f82030e3a07ec35786c30e76071c3a741cb8ba200543a282c703060a5c04987410dbe0bec18887d30e7a0244101871d039605b43028a3b118a2d2c132846484070b1c0c181ef10ca07ee0fd82968397024c00a8745058e0a5c38e81cb057e247c40941cb8306207439d40158b2a005416382970126327c361803304061fec55581830e76072c06a82f3009a1d4a101c5d30b2a0b1c0c1820305b607440fc8831073e1d3c277889b0b6a148a418c2c7030631f414b42038b2a0b1c00a8183052e024c38e89a50e762d7c2e682db142a080c0f088310dfd21964d2873a8b2b024c3e9829710ca04fc0b1859490cb024c18c8755002a0bec1638a0301260c643aa83110e7a17443e9809105f6060c14b84250e821b7c3fc871d016215fc3028607147612d41cf874f04ca20560fb8464802b0b1c049802f05f60c6418887550e7a005430a8753108e1cec4328467073e29cc3a74015812600bc3e9844d002a12cc04983190eaa174417d8606805f0b1c64f86c3005e00cc14b8425012621fc30a875311121cec2bf883d0dfe20540974889858e327c36180331556024a43fc29701260cf409f81670b29219614b842501260bec18c831706221d543ef80b10e3a212e50187f88b2b28e437f42c781260b1c18c875506221cf417d88470a7a1cea163c2c705b6024c39d88150672074453f871d04fa07bc14b87410dbe2ac40fc88ad030e01343a98a570bde157c2ca4815852e1d2e09f8c0e85230a4419d42c78a7a024a14bc093052e1cec1638c9d0e960a5c39d8093155614f40bd8814858f0a5c39d809306321d542e882fb0e9618142cb8aab109614f440a839f02f6280c3c187e50a610a5e16382970eaa024c17d83110e7a211e15a808d0e821b7c40e854d104d1fe60f285370ff1207e225881e908b0f741ec839690232f7c40e47d981260c9436f877b9406)) (q (ReplayFast.packedGroup 6 0x3b449e453b8cfa1bf438280930e021a5c38181b10e2a177429d469787521c446348715106a21d456789830e3519f638280930e0219f4381881d104e007c0b687070db62a4c13d825705fa18ba33ec93b0fe90ec61808256812724a438283b10126169e49d87028127024c2d343b192520ec42d3c2df0df90ec6382892907521c442d3811f07620b2c4a28261845209822d3c70501261c0a1d8c8250dad0d862e88a5881270a641d487110db624041948a8d06020bfc51281d30cbe087c04383e70cfa198c368869701fa013c022870b136202142d38715076215141b0809292530ea438882430e0a24a44a086fc928b0394427494192761c0c49a8ac510f924ee49a89318bba1c62494c3a9074a1c42493ca510e01247e4878ae117b1241e2af88688e9727444ef46758cea08421d4c9070e961c0416e891f0752248e2f78718923f1d2c38083a90e3215a438a8b8b059e1b5c01982cc923b15c44344915829217123a5c3a90e321c1c36d86ed122a0ea438c874b044d24561d487190dfa1c1c36d891181aa2b921d4c5dd0e060ea44748700875310941d441f58ba6167c5ca84f50ac6075c2df888b053607d42ae856b1406326c2e24907801a1c120e2c1c503621b5a47fc2c516ce25142f648fb82ea192430f48f7985e12d45e9830a90e30b8c4384435886a0ed2352c1b10d4910d616380bd086a038c4708b6d0edd1e9608e878689db11241da84ed06a61e92365c1c10d95046616e8118817f02fc07748ed954e3312475c2c9104e0644015878691cf02f416348db893e0b1a468c5e50bce07ca467c00d0fdd233600687c69193152444040b98172190a063c421018e10ba463c1c10f591d563aa87ea8d2b290428589030a1215ac34a84f307a1230e0e0884e8eab00343cb4055907a015438243e987d20fb421b40158eaa00521e1cc6d002908ce11983c2806f08cc01b40eb846603aa3f9c7f3002900ae01580148487090c00a407380e60052139c273002920b6416801486e70dcc00a47e18fc20052051c0a30029047e08f801481af035c00a47d78fae0052090c12100290fee1fd80149043208400a421984660862364c6c90029200640080148a2b145400a47f58fea00521f5c3eb002923064e98014917724c400a45ad8b5a005245bccb5002922d64d48014916708cc656437b84660dea456c9b3002922ae60e8014913b254c00a4899992e005244acbdd0029224e5ea80148e871d0c00a411d823a0052446cc1b002922264938014805b00b400a470f8e1e005243fcbfb002921de455801485530aa400a487591a2005228fc51f002921c65478014856308cc158486595da00523edc7db0029064e0c98014909b08cc51743f587ea00523e0c7c1002902960528014908f233400a482590ea0052034c069002909161228014844b089400a42a385460052150c2a1002901de1198076845b08b400a45938466164a2c1c583002916062c080148b2308cc2c8406d80da0052114c22900290a9e1538014839b08cc0e64795904a0052128c2510029093e127801480e301c400a45898b1200522c5c58b0029092e125801484a7094c00a45878b0e00520dbc1b7002906a60d48014835f06bc00a41c1838200520e2c1c500290aae155801485230c441488bc08d8f012456044d192ea14c2200c2e3059d092643b8014846b0ad411a406f81c201bc60842358582209c11a818b033a1002113c7950029043e11380148207092400a409b883e12d41d785d10c06168c53888e30dbe28fc2168b7d01361344102867d0c9a008408780b50c4e2a84081457d8ab21b1c2be4831802a127c1b94813815a1d92352c6a50029202e3e68af30fdd1a7e287869e90130a3c57f47e98bfe207a33ac7f9106d169614a83f08297071c29988c280fb0c0c03e867502960cba181c3030b491f9622788088fb321c400a46d98db200523e1c5ef140615bc2af8303060a054c3baca450be211542ce4763859a0184167425d8b8209742dd475d801a1d62315c5d3118d13d62cf86030b3e10342098409097218ac27a8a0115ba32ea3aac11d093e0fac36a47538a621f94295474f889e1d742e34747838e1b2a3a2c4930e8906c60d8801486a3004c00883508e570234530872a895f1f1c23b87cc837306e400a43c187820f2c25747458e8a12843ba474588b612944f047418ae216f239ec4f515d1103e13481e5081d1cee23382c68e3b15ac2ae85d1081a013c1cb850311ae16d45f386028dff11ac5f2884c86df1c5c1b78a968dbf2f4c04d84648d8713dc0ea8b208423079410844e38bda16ec301846709c51abe04985bc8c8f2ee438045f991b600521d2c1ef10c60e92029c71500a614ee458871880a7014c38a43a5958e17e436b405383de014c380826d158e14f2029c2e111e2005415385d70a9e1c6c323833900a614ec1d2405385c2079446986d702d606dc029464785f61f4c0488646874b2e540e8820d074a06a436b453b809a153c27f85d514760b84192853b0dea1c542cf8a0314b20bec46986d50d5e08cc47483c28d5f0c940f78015006a0a9c659453b8a760e2c15a854f09fe1754530832503de23c42ea84ef0a4a28ec2cf8a591636158c01a83830d0e1aea34ccaa7143113fe2ee85d70f0e20643b784ff0e360ad44ae876e89ff175c40c804d0d32175c2ee8787009a) (ReplayFast.packedGroup 6 0x4fc27641e7900a02d43b7816715521f3c3df86fb019a11cc24382c306ea251c02380f082cf01ac05a876f100a1ce445887ff0a72059c02980cd107a1fc41b585ef12fe0b220b3c80511621ffc0b3879d001a1fc424f87e482cf201403588b10ffe1ce40b3893505c214e40dc82a7042a252a08cc49f00a501ae035811903ce1ffc2e180b50ede31a466241e7801a1fc402981e7152a10d20f3c04d12fa2012099c1e7044a0602035c1190f3a04cc4028053046601ac3f842338f3a1094119881b016a1dbc0158787056a1cc4414413380a602d43b788eb03de02343df86fb14be035406887f1126a22c4554802b0ffe1e1c15a85ef103a20442f8856f030e18d41ba862d0266115c1744119816a1dbc08c87ff03322bea08ccb53016a1dbc3df86fb078902d640c8739023224dc05a82dd059a2e2c3a3411980a60bcc40280b502321e7400687f1126a225208cc11901690bce02680b4849702f407188f3029e014a121c183040320e402940b58ffe08041218819016a1ce2121c79d05ba14f43ec86ca8483059c02942018ffe090440c8739016a206439c811f926602de029887f023e213a05ac28f0ada065444d85bd0ada06543bc82650aca205c21381da812731a44f2407387ea0cfa029c3a90e22014c3808093016e01cc38a83a900a61c0405a86fd0ef20e3c4e78809088607442cb840d0a620e1c385405380e61c542f982010e32090c2eb80530e35090e04983a90c2a185c635858b0bf9014e2ff83a90e2201cc02987a10dfa1c5438386db03ea090c38585411576277c206871d03a20e0429785ba8487112c273881f08ba26d2100c07300a61e8437e871507521c1c36d8b370ad22fd453988170a0e0f6c2e582c500422e1c0e2c62316f6198455d88d7050e076a029c09300e6014c3818311012601cc02987030e2a049417085dd120a0b6c15381e10bc62032073c033039902d604983a9016a1c4205cc5d1056a0bca05bc2dd048502d617183a4813b0d4c502809c80e7080449a80e7016e01cc04983a90e221c1c5288701017204cc05a870282672aa4099881d0bde17c41b581830ade167429f845311322e1205cc9350126294438080b700e60ea438881c501721c0a0e2c093126a0a9c0dc8aa901ce02dc03983a90e0e138c2ad856f0496043c3ef81c50eea1c6a0e2c613108102d6271855b126a071405a44e385ce039c49a80b700e6024c19286db09c6184c3bd871a89c7039c05b807307521c442f1871b0b3e057e22484e281cf02dc03983a90e22057c38080e70bca179c61389e10387126c1da415f816e01cc1d4871101260214555870b012624ac4a186fc81cf1c0c05b807307521c4405cc8270be202f439d40b7811a174438085a70e3502d61d4846b0e2101ce05a80e707521c442358935016a039c04980730b12179c4f040b5907e24d404980b5016e249a05ac93509f6024c1d487110dfa1b2405a870105c6090a05ac70307521c1c36d8827103a17bc2f882b5168e007c1ef80b50386187c2e7816f0a4602e42a28520816b007c2f78007016a0694464865d0c6902de05b870b126a13ec38386db02be1c0c413881d0bde0ad45a3831f003e04242af840d077a1a4427c866d016a2c9c110888088d7309c28c415f81ce02dc3858935009e0ea4388815f03a207fc13e824b045220b436b415f87521c4441686d7024f08a40c040e7926a071205bc935038a0ea438880b706d6146205bc55b137a1662049c70501ce1c54093871b016e31bc0494127824e175c38c40b782be1c6407387150ad20ea4388815f0e32039c38a809309de14141a980b70bda119c1da415f8e0a024c2f5887d0bba057a05bc3a90e2211ac05b8719191214ec38285ad017a0ea438888f90e1602dc38c88cb18d516b605b846b0e320ea4388809301ce1c54169818310d60d4c21e853b8bb208ba05bc70701ce1c54382846b0c82192c1d482bf012613bc2e9815d016d11ae09387010e0a1c1c36d87190bba1c0c1d8887a824f1a5c073c53b01ce161c33e40e78a761c141d487110126039c38d81270e02271c28c8c2702bf292c38141278e361c1438386db0762057c38140e7824e14ec38283a90e2220b4073894510ea260a093c53b024e222438041278e0a049c37e87070db611ac0ac870288d7178c0af41278d661c0429d81b903de1c141d4871101261c1c093870302be24c455485b70d420ea43da871082bf1c1404983a90e0e1b6c38d85dd0e322aa42f783030be2280c2b787c3148a11ac09d815f0b89049e35987010e0a1c1c36d83b10e36049c29d81b90b5a19f428c41278752049c38845a787521c442f085df0bde2e144f0855b0a320ff60e383fc85170a2c37b459987522bcc388453b926a0806026871881270ea438880930e02080429d85990322067c37e87150a6a228c36b45998e0220742d3453b81261c0429d881d0e0624c42cc869791621c522ccc0930e0214ec40e870307521c442ee8719059217c405e846716dd14ee29d86fd0e0a024c38086970e2a1c1c36d88b112621c0c52f8a930b311a5e36487430cfb156c491453b8e0a060c049870103de1e841d4871105321dac38587070db6013c0ff88c501822b344808bcb04c6087a100c70501261c0433e86fd0d2e1c0c14c82010dee0982100c7050cfa1bf414c80930e02060c100853b184a))) (q (q (ReplayFast.packedGroup 6 0x2dcc029800d0176017445880e316e60174458821f0056003405d85dd0c3a1b8c3b9877700f20b042e582b7057209ec1ad86270831087e0158053001a02ec192815d0436087c25585dd0ce62bf210fc053001a02ec071c785023a0a14393405d80562dcc02986f50f66038c0ae805d065e1e0413e85dd023a1ff410f85ef0e66156c44986d481c71ecc37a802b16e6014c00680bb093e0a743fe821f0e66147c071429d8a3e12da071c781023a1b5403683eb01c60fba0f9c14f019a0cbc13d854712360b0c14482b50fa101ee2c4858103e501e652f8b69083201ec03c829c816b183c01540a780da040c05a810f014d0abe3ea87cc83f70384393417585ba07ea0a1ca3f058a240c620837481eb13dc29140d7801a02ee18180bb064a0ecc0ba802b0bae13aa05dc30302ea00ac3d586f1064a1df41d9860f0fde02ec3b2877d0f561bc42f7855f0ade035c02984730d5a268c0a182ae81af0ca42f884670bde156c49a89c70bf2222439782bb01ae02c205dc2b50bde157c2b783c7017617c417e8153002a1672043c3e7010e19ec36880f50d5d0ca634287ef02ea0c3e2eb802a860705d40e4c5e3005505d60ba868502ea24d437887ab02ea0c3c10f872f03720c942f585ff0c3207241b987c304d20c0c2f288d112ca0ca21b9c95702ba014c19788d104fa0ca62c488468607151c029421f8606074c5f0821f0bf60caa187c32502ea17ac2ff86191025095e2c58bb682eb1fbc0ba8c34834b0f541ec850a82eb0b9c18087ab0de205d4397880704ae17e43b24175959e1df2005c00b000a1b9c458827b02ea014c0a780cd1266246c197892d05921b3412d81a50cb611920bac935001a1eac0ba824d0ee61124418424d811a0ad45304175801a1eac45887b31046255c0ae805304f624041e4872502ea1dcc08e889d0a7232420bac3b90dce0ad43954123807600f40fe4015876e00340468b471162005452f85ef0ab615c4126817501a2173c187837302461e3c13186c90a46172c27b861f05810c3e0068b47011a17c40ba85cf01a2115c13d83b706520cac1448147043e18bc59f8947150105d61db8b47116209342f7857114be0b0c1648a2b056e187c00dc01b01e1048e2348373076e2d1c4588015049a17bc2b8855b0be2115422b827b07760ebc006817514561b3409187c30d9105d62ad8a5f011a09ec00680d102ea172c15b86d3061e18c433d83650b9e18bc316814719361a2419780510b6a16e42918b108b9f14bc378430f8ce2257c03f830f148a1b220bac08d0b9e0b040ba81a50c3e196403f86710d2629141874469876e2d1c458824d0bde15c42f8845907760ad440e882705de0bf40688171034a0884334865886e70edc5a3824d0bde15c42f8846708e6014c19283fb089214bc1b98600849b09ec0f78299159a240450e8be10d36087c3c7826318ba26c200ac24d002a1e0439985ef0ab615c42398053023a11a436a4015849a1e04192875505322a5449a832f027e053c00a8052849b17dc40e824d05fa0eec15a808d0dea1ecc2f8845908ae19342e782ef02ea1cfa003c5f7103a043437a87b3049a001c326c2b501a20b0a126c6f50f6608d2003c0070c3e0304413400785fa0bfc15a800702e20bbc082864f0c9a125432f824c8bef1bd43d982568a3f1bd43d983b1005511a63eb889283271f242ee87810d3211a415a80530cea0b143f381830bee0a9c170851f1126064c3f1867d80b61fca234c7c908d219d42ee869900a602f460c84ab0fce0b8421e8353006224e4097804106661f8c4698bed0fe519d62348325006e209c33a44698ed21e8c23446758bba1e02234c76904da1b5201bc0cd01aa00dc029409b88d2026a32ec59b0e81192e0dd8954835306a40bd875287470e1c1d14617825e014a2e1c1b310d916de5ff80528b5b160441645a787ea02922d0c0e50399126624c805287530ea40294497892e014a138c2e104e1166624d88a88a9307ac295453b858614be05e80cd0a43046416344ed919e1e6a261c4c30055138e06780cd0ec9117616d81eb011d111600687ea886b0d5c1ae835f0b4109ae24e826a884f2a9c39043fb8e46003439743db919a1e321d9c1c90f250ea60868744874b005c39140e3836e22aa03ec0e300a5003e39b800f00fa0b74391800d12ae0804397407d934a00ac36e872500fa0e92007c737074a00344ab800e874b0b7439142f3876600aa174c97d058d003e397800f00a50a8657184a11585079e2a489ee816b0384456406b82b62d8c4a4402b816a1dbc150879d03ce2014015806b0f7e0574411827b065e2d1c12d84bf155216ba150c1e7100a00ac0358739098e255c119c7e700a5079e05a876f009a1ffc2ee878711e21a6402985d91036176c1fd844482cf0b8433a402b805601340b380b50ede00ac16082b51989059e035802b0e72079c029854f0f3a00340b387f083cf02d43b788ed0055059e3ff80b50ede067c0b380bd01c2209c3d288bc82cf1ffc05a876f033e12740c1816700e222ec09782a1105d059e2ed85d9088900ae40286ef016a1dbc4028a5f00d61efc37d84fb00561fc437688e50fee073a015c1e700a613ec03580b50ede059c3e7823300560b22119c053093e239a015c49f100a02d43b78a5f0f7e1bec1618827056e1e1c2f785710056187c30c899b008e) (ReplayFast.packedGroup 6 0xfbc180877710a61c821f7c301012e01f416981830bba1ddc3ea8720877f025c193c32706a301f46234327925e17e2125c17f012e0c942ec85db06f2129c465417f84961f340bf87370ffa025c1938350864701f41914351889e0e6451883510f090e6603e811908710d462278b8d09362282193c82306021e143e687bb0df207d42f387e88497025c0bf8737049605fc39b87fd009e272452482d282ff025c0bf832f029e0d420bfc17f064e24b42fc417f82fe025a1a8c07d03de316416743238232253200ac0150e450b961c482f284eb0d442984209853a0a442e341ad859e0b3401980e883030ecc2fe40bb864a0b9400680bb000e06043ab82090ed214d40d68c270a2d060618081808413001c3fa85dd040f21bc3b64181800e174419281e905ce09d41728c150eda181448d85970a56081c10485d914b6060436782250b160c6e038879484eb003405d817f9046246c0bec07d0a41049e0be817f05b609d4191406180c21d6416f87d880c3077403080bd024e26fa137c06900a5028605082c4822306542e886c7150615b44f9828f0ef2110c40b81a5109103c62e88a3b0ada0a3c52c809b0c51029e045878d01e2029c3c486e5054221540b285dd0ee202c456184db09be044403883f30732111a088ca59019e04440a68a7d1029059626e84d7070e111a078c4171585029e3c680a7088620243bc856d0d8e069420a8265102e291c34d40a78116029c067890306a60e82053c3d50bba02c456185d902ca01c404781eb0a5609bc1394015802a1e5c0cc80a701e2073c04540f18dca109401140a7802a1e5c0cc87890dca0b04027831f0b960ae44a88abb06b60964329401587de005418d80830f1a013c07880a70ee103c607880bd019a04645b7431b89f61e24372808b01aa0c7c462831a802b0efc3c6804f002a022c06a80f0802b156c6198797002a161c2f7879a802b0fbc00a43bf8ab630cc3cb831f07de1e24372838b0636022c227812d0ed622dc0308af502320efa18dca5f01aa073c47281970b9a18b42188a7b06350fbe1f7855b083230cc3cb441987de106400b8587109a064446b81f909221e3220cc3ef12ae1e6c57a858687df0fbc3cb841f0116035420c847910c110661f784190f2d107e041878d160e1066026801687df066416082b50ee20b2406685dd002d0086010801912710fae0708708808f16542e28047004227f21f4c3e90f510f9e41e879a87bf056403143d981be1c22057c0af011d05ae53084f8821b04340b5412b821a12c203bc10d00ed014e0958052825304a4029416582ca014a1eac4a500a50f462518052878f124c029406980d2014a036c06d00a50386070805281bf037c0294115822a014a0b1c16300a50eee255805280e301c402943b98952014a1d9c4ad00a5041e0838052822f045c02943b18bfe19ca1d7c5ff098d0c8e2ff832286e717fc2f4436f8bfe18621acc5ff09890ca62ff85b08057184c01543218b5200aa18cc32100550c562d5802a86070c5401542ff863200aa17ec60b00550aee308802a853b178401542918bbe00aa145c74b0c110a260cc88fe850b26441b7428191c61b7a031c5c900c5095e45283d081b328ac06c421f8baa13d210bc34d11f507ee2e9852283e706c423541bf868e1d820acc5d50d85051e20f842c80eb15b403a4133803a18ca097c1b10265047616e82908147085c051410581ca2f1207dc1bf17f9025e04b80ba811702ec3c940798d161ee202ec5bf0b7a10342b887cc802b14bc612400b87de014a003c007009a005400680bb00f201744998053093e240409f81ef143a002c3dd81590516022c3c24079802a002c00680bb000e246c403832b00a601e409f849f01161e14053c2b50a75022e08e81fb07d61e2a02ec00d000e01740458851002a003405d80a7029e014c00586f90f760a043c280fb03f6236a07dc16d00161eec37c8a5f04f6189c20c81c88117005400680bb014e053c029849f0016001c03c808b0f0a04740fd8b6e8117001c00580790df2005400680bb014e051c13d882705fa022a053c00b000e01e405387368117034404540e383921e12053c92d000e06e403c832f05122ad400a827b0016003405d86a10f9a266c04582ff060a0d64015408b8f7608144a3853a80f3003402ec0fb01750056484882305f62894144815d156a2a541e4827b0016001c00680bb064a033410f804d09d61cdc0dc80150d421f342068b1509d212cc09d860d08ca165c35485bb07be123200ac9190d421f32005c00b002a05744118b47144a2ad412d827b15522a54084868d0b5e12fa00ac05d001a002c00a8aa90be217bc2b7859c80bb002c0668a2b03e5001e00385f3000e017425b806f926a1ff202ec7b30dea0a04003cb73001a01742eb80790dea1ecc3fe800714be178c3c082b51526209c0ac881d0be217bc068861f07be05c417784590912041432886b0800f01742eb807916e6014c00680bb02ba0cbc13e80070f0204742f086d500de06dc54a873280df01b408182530aaa171c053806e800f01742eb80790ffa1bd43d98b4716e6014c0ac800680f322c402e85d701160ad402e85d711621eec37c863e80bb2dcc029800d01760c94015805d1162087c24f8079056a038c2ec85db06f201c412b88dd025e137c44240e391621be43dd83b080f3)) (q (ReplayFast.packedGroup 6 0x1c3ea875e83cf0c3c3cd41dd835600341878193000e022c08c876d00fa10e4169844f03060aba0d5c30f035506d64d78b5e8357064c3cd405580aa0b4a0d1c1c90161064e45880528303172c224828881b70d5c5ec850b0a0a26ac00f84f301b6156432c81a280a706043fe805312ae06043fe81b5032606ac49a81cb85c20c44175831d0fbd06ae02981ab03961da20d4c2e103520bfc17089790fbd06d63d981ab0ed206043fe80530e661bd41e24115863a023c0b182ad067101be015824105fe0b84176405380a60604037405383561da4003811503ba014c0c083ae822b1e5c02981ab0ed206043fe87b30dea04543c082b505820b0c2f88b470182034423d833b05c21ccc0b8c18702372aa434841158f2e05c40b1808f07ea046c0c08791021e0be408b8115049e17943e0858c82e306043fe81dd03561da404687b30dea06d43c082b5058217c41618467017a0304068823b0bde04a407b817105dd06d608d879703021ff446081b504261e441988467092e0ee42e38069045a263c12741dd8f2e0fd40c087fd03561da40e48781056a0b040c185ef0ab6094c038820882e305c40f341b580e61e5a08dc1810ffa014c4dc87ea80a706ac3b4800700a606ac3b48797048200ac0ee87eb023206d43c082b505760c1c122811a85d70a9c490411b83561da40c087fd056a1ecc37a82c30bde0304068855f05de046c16042bb83561da415a82eb048b03dc46e8128836b07743f581190f2e09040da82290bca179c2e3874f07ea01c41df824e836b06d407086d484271e4417a826e83bb1e5c12081810ffa06ac2d3876880a706ac3b4800700a506d61ad861680a71e5c12080730f2e09040298781036a1fac08c81ab0ed20ad43e9806911ba185a0dac79703021ff40d587690f661bd411381b50e65014e3cb82410bce17942e3807107a2014c17a807283271e5c0d580070ed106060d587690302001c3cb4181832606ac0c0861515e21da20c9c1ab064a1da40c985dd0f02077441341f181aa2d7c4cf80a1056e0ae423a8b028327060415d82450fd60eec0f88733054e0b840c982a3067204fc0b1808f03c203bc07980bd008210f421c839d042507c60c081ab0ed2185415d85dd0f020d840468a3b056a1ecc37a83e9058a27fc2878689118a11142cf821f070616fc0f88526888b060415d8615048a0fa446287c90fd6107e2ed87e887d309143f583bb0302185405e843d08720d4c49f844b0f9109160c081ab0ed2185415d85dd0f020d840468a3b056a17ac3d986f501aa0b141228733054e0b840c982a316c20ce2151c2fb1095064e0c086150356064c3b4424581aa10944ff8197030e195410289490c4e04fc49289fa83bb06ac3b480bd03ba3062119c5510f6d06b6083826f00a61e4412282f8830306ac3b481ad15e208cc0c041dd806e0eec4a687c883972a9c3c041ad8a9e06060d58769030225c40e582c0830306042c1858b0bb6171a0c0c5d903561da42ee8781056a176c2e3895d030106ae0d681ab0e6506b60ee879707d21ff420f861505ba048429e8183023a07bc46c87c90c3a06b4115c3d504820202090c12104560a8a20fc1dd0f2e107c244873315560b7429e80bd175e1f640c1817b02da0a3c4ff81f9088a2f0464f878105fe0d842e88a3b0e250a2e48c815b051512260ee879704da2ebc32586d4888b0a3c0ee879707d21ff42228469857605d2222c7b30dea167c216c21f0b7d06ae0ee879705c606ac166441f83ba1e5c0a8863a87d307743cb82dd07d10fbe0478163067d036653e80d887d307743cb8aab059a00cc36a8935035d0d6e03686d48683167c3a0433d8ff2210a0d4c66f035105d617f8174867704840b183f50f890bde0b1808e85470cec19e82a30fbd077617b814f125a077217bc1dd064a1d5417b83c902310bde0ee83410e660c943aa82f7146a0b1a1a0c32505ee18940d5c1bb03561b5218cc31905b507761928341156e077417b82d283bb0d0455b844505be189405e894503ba053c3eb866486830c941a082f7104a230c169434192661cca17bc07d0ea90a5e17d88cf000e1db416f81051725092e52482d483530bfc015834082732bc43b641278ffa02ec37c81270272073c01141398f36067c1538139056a1e141708bc117360c440f08339075e1f7a09cc79b05860334170819f011a0b0c47287ef017a0a9c3dd86f903520ebc08c82410c2e0ce4034813883531eec37c83430676058c09cc2fb0f2215343c241278ffa216405d879b024e06a409c82c083530ad40d44139824e1eec37c87fd03420e2c3f78a5f031e18b4344838501761e6c16180bd019a04c417b8139035304943c24139811a08ec09c862e8263046422482411412185a093c08d0ffa13bc1ad81ef01761e6c3dd81270f0a0ad411d86d31729049e17088b8817704c405d80070ed902ee09885d1000e025c192824b0bba1d5c18086cf149618142cb83e904360ec452d829700e2038437480bb0352049c12843e9800e17743ab86cf0b16296a1dfc44907d1092e00385dd14621d5a10dc5fd0bb61764253837882ff086c3ab413182fe092c1df83ef012e208c03e83bb02620a5a018c43d087200c420f4297877617f421c8297083f137c30b44198bb21e521f7c3bf07de2b344038a3119150fbe2ee817e877f092c0bf83bf0bba) (q (ReplayFast.packedGroup 6 0x1cdc30e861515160474115405780ea00cc00e80870f9a0cf407687ef020a113c1cc8271015605a4156841b00ae2384059849b00ed03b602984ef0046167c2b6889b031a2e5428285bd0b762eec0ec835d052a1a72043c0750066153a03ac02301761e3401180bb0e461fec00e80230176014c2b680f5113500ce00e808700ea014c01181ef0ba20b7429e8aab006602f40e68c9f05f6110c30384cb01dd01d604380530046273c05d879b0f121b943c68075083e022a043c01d00461744029856d010e03b439482dd0a7a2aac0c180330d8a05ec44d8c9f070e0bec26840ed80a615b429e81bb030609b444d87fb0d81021e00e802301761c8c16f80870ec6022a043c053004602ec3728789013603b400e82df004602ec3c687890ba2014c30d82fb14ba0dd43438383163614dc0f287dd156609e4158401d80a600740438313004602ec00e80870eb21db4078854e8193032416340f18eb61b8401185d100a615b42068b1f0a1a110c12e85c10b761c7c13e859b024a0b843ab8a3b01e20d544e8839081e3280430384d305f604fc19c401d80a6007404380f1071e1b843ad80530222008a078c0870e3e008c05d87590eda153c00ec02300a606ac4e7801d0dc21d6c3b6875f00ea107c3b240c98d7e0aca03ac28f00a60654011856d013603b407888170aca142c1de88730a1a110c1af866d0b462c8c5008223028a08f200ec0530046273c147856d10e6110c2d18409165e254440b8c6300ea00f400e89b70ca6076c06486808357014c0d585f30ebd06ae01185d100a615b404386e10e3e1db42ee87571476296428682050cc606ac0c681d9172a1fea0d5c0530ada226c3fd4143877e17f2099c7b704661bcc13b8328822f21bc02940f58306245c1bd40ed88ea15e411640b786120812028c4950c8500e608b82f88047064c011805103ba014c01c8133016e0b740768151105603ba076c0ed0b6e1fba076c2ff193a0b74125842503a2066c0f787bb0df202f441d8173118a03bc0b681c903d2018c09f8b33010102de0118039026617e439b4039861e06ac0298143061e1db4011805103ba00e40f78199170e08ec33382c501ea02dc076838b1576277c2a081d1070214b2076c19914820b143338b870f761be421281b703f207f4076824503ae13cc40b85090b7213a40df42458812308c26a41d7833229045bd869116ce16e427441b78f9a07440db40b7817a0a4405b8abb11ae096407c8af8816f0bfc148822f017a1f3412280b709e614241a9885a816f1eec37c86230c4e19840eb81db016e07e2122c1eb062a0e6c21c41d7845e1eec14382650b7e16f4203855b0d76114c1b6845b03ab01c41f940f58eda023411d8667170e06643dd86f9084a226c43583dd148203d45bd86230d222aec46b840d03ae0a6c274814908c903d60ea80f50b6a07e211dc2b501c500e6187802300a21cdc15382ff05c2234c175813f02c6023c0f080ef01e61c9c05e8041007103e611787bb0df204fc0ad81490c2e119403680f8840f0c8429541b789ce0e1c17e853083571db457881dc8287008c02881dd00a60c3c3b686f90f761fbc06a81430e6e0bfc5b082ea833f12644ed402380460a3c0298195033e014417f890d1939008e0cf802300a2077402981ab036e1cdc2bb88690e5e0bfc64e8aab0a7a07a42d041b780a2008c0cf82ff108506ae099819f810e0c3c49a876c816f09f41f7402380a6273c029819f004601440ee81ab016e15b439b82e3189e226a0d5c05300a2008c0cf886f0ada1cdc171889b0306255403e883b0fde247c05587cc833f008c099c46900a1045606f83cc8047014c0118905040d031e18182e10229008e02989cf004500de23c80cf018e0e9a011c05100a6008c27f871e8047174c2778325033e073c1648525006e008a05bc57708fe17d2028c0510355021e2f9805280a302dc0288327047501460ee8053036e02dc0f780d7084a15b42f982930dc205744e6840d082610241968c2104ce021c64d86cd02660064357863700a1051e1ab8147145a11d406d41b7861e06da025c357081a051c49c839100960e144e886870d760972116c35d145906de0ee8193036e001c3b680b7156e0034045815d03de31643128945174e0caa0dbc0b70bf20774029875903921e6c3c486e50ee20e7440e403980da06dc401803883cf162c0f3421381aa084a05bc30f016d050e0cc899f01aa290423a814283a7251416940b783ba02dc391873707f6001c38f800f059e255c03e40b7816e1e6c54a81dc816f02dc0ee847f045902de1da800d01160774029886f016e057455a80070eb607243ab81d3168e2e0c5e78a9304890ed60ee895707490e7632087bd0bdd0cc61f383a483bb0c3c0ee81a906610d6e4f287568663064c39b805303ba00ac0ba876d0332072440e878486330fd4120833e85db090401582ff00e5042e08583cf04a50776187831905da07740038193064e1db218cc23b05d90bd616f876285db0c3c4598193016b1e6c05a82a08577078418c42af890a08b2144c1c90ee107760ee81930809079e2c18a4c83bb079c49981dc848b2a342e2423b801a022a0f3c1e700a6077411d808b0ad208b423384c3058e0ed405e8353118a1e3448984e684771214539422d94e6014a109c199059107760ee8723000e0fec0be871e8413) (ReplayFast.packedGroup 6 0x156c1bf80ed15f20e8c3c640a7803a009c0298093005a008c018809701ee03bc1ea85d1158601c41f9835306fa0e2c07f82d3030621ac05340ff87b20b2c112825081ef070406f82d281df1f641ec82ce8127064c016809301b7084c0294093804e09040168031003a024c00180db07aa1eea049c241062217941d4809305ba1f6a06dc053004600b4541802704821744018800308ce0f541d48be90df21db43c2854314b2036c0768817145a194c311862d06ba1d3428884650612299425d80ff0279036e16e86f9003a036c05e824a81b7014c2b580230ba2296453e84330f4e161435b850314a903660388b8c8103174406c402d832602040118031012e1e6c01683e28113014c04485cd11be140c0e7402d805a008c018809701021d6406a80270ba202b652c80d88103008c04080270482007401680530062025c2b485ed08de120405685a70e3d02b602980810ad2318c01180270482007401682eb044e1b8415180db0ebd02060138241003a00c4056873707aa080c0f381ad010102b60118053004e090400e802d0a9e0bac0e586f90f761db43c282a3056a0e7c3e6409384821db410181ad159500b60118031012e00b4013801d0e460b7c55b82d510c60f6202fc01d054e2adc17587d300d2042c137402d83260074013802d0e6e22341718c5a805b0f5408240278062009c0568765019a014c0168027006202b43b286f10f56017c3f7809301ee066416285cb0a0e17942ad826b040502b6013803101ee02b430a80ee805b009c018802d01df064c3f740a383961df2016c0f70062009c2a7872e804f0abc09480cf01ee03bc016843306a60b7400e80a3003a00c40118053089a23540908387049603a4223802709b21102016c0f701de00b416e8126805b120c238802302520e2c0678053005a26440a68a2b150604c2093c4670046033c029802d0062264454180f7003a157409081430fb6120c23880cf029a28ac3ef816904aa11742e28159024d050e1888333000504a6067805301ee0074094814311f904a63e681290bb612842ec8b308287033c029802d132228ac54180f7003a119c238812912ce083c0c4810082531f342ed8621040500b6157802c81471854090402d81ee0074077802d0bb604142ec84a10a9e2932016c0ef003a1cdc07b82e300a6008c067802d11fa028c46a833c81471f3439486150bb61884051402d81ee00740778467005a04162ed820310e2079a016c02300a600b407b80ef0e6e0b8c151861a81472adc15382e31042028c1a1402d81ee0074077810500a6119c06780f7003a03bc0188a2b1322083c2ad82030e6e2234153802d01d10416438872881df0abc0298129019e264451580f7003a04143b6861502420fd416b898701dd04c640b8127164616ec2de8415050e1a7a094c13101ee007439b81290ed904c607b854f0e3e1774213412983961a6207bc0230062025c04580f70eb220f43cd8aa707c504160678a83136e06645c3856b0aba02244cf82b708e21a4207bc0310046025c00e80f70bf21c8a07bc0230062022c029809701ee00743cd82a1019e2a0c0828467085e10cc4858cb70dca1e241c583df02c904160118031012e03dc3cd85dd0209049e06785d10282047636689e914ba1a4208bc6e50f122c8c44841058116033c5b0800281ef00c441e808a81eb00ec01e8cab0dc1010e4a182c68063014c45884490086008c05d879b093a10e405e861d0086008c05d8a53006103b602980230b3e226c4078b94816f0a6c1f840438326010c00e80f500c30b7429e81210c2a2922021c0430062014c0cc85690302141a021c0530062066400e8023170e2eb45208061089e010c30e811904821be40768785056a0d841628667017a10fc094835301ee142443584f30ca627bc313874d016e0bc2076c119089e179408240438716014c0188023170e06642e88325084a033440e861d058a1be42e582b70a0e14242b58b7b008619dc14385b50c0a180c09d830a80c3014c018819900c20b2405e813080c3014c0188093019a23142ee87cc8063008c029803101da018439141058bce31ca076c031003a2c1430a849d0bb6079c2fe403180a622c401880ed004602ec30e879a81db064c08240318046014c0188061916202ea018c193020a00c407687588063064c082879b093a00742ee8699054200c400e806107d5041600e810510e203d2088c0e10e4d0416011854f024d03d63b68615093a176c56585fc81e30bec17540ed803a2adc312810500c21c22073c17f0eb102ce4a2870881570d64223408789661eba03bc31d00eb0bdc17540578766067a019c08f021e0be200ec11700a600cc0ef801d00ae01d439b8ba90a7901d602b803307160074029856d00ea185403b80870e5e12740a14087921e2abc5ec40778c2a007401980530ada0b8c136891f015a176424e85fd00f2164203ac05700660e2c00e80530ada103403b85bb0b2e01d42a0853d15561e0c073407580a615b4019801d04da10342dd859700ee01d42ed8aab03ca1a2c2ec827480eb014c2b68033003a0b8c48f83aa80af007401180bb0e4601d402b40778046014c2b6838c80eb008c029803301761c8c2b6801d121e060c48b405785ea022a019c02300a615b40198057032a0a3c1c781f918c600f408840578066007403a80570e52))))) (q (q (q (ReplayFast.packedGroup 6 0xec0298035008a007403f8090807700b401b8045006a1bc40208c34806b00b401b86f1004e008c2e88053008a0c9400e872f0bba17e43be876514760d8401d84ef172a167c6648563006a1aec3318575084500ee0228023005a00dc39785dd0efa17440138a3b0de200ec01b802d0e5e079402280230bba1df42e8802706c228ec00e86f1064a00d40368597053e170420687dd0f8d00ee0f282e100a615ac01882da806f009c01180530b6e00dc07a81f500a616dc02280230ba2009c01b80f5007628ec034881706c204d4024850f0e261a240cd8623170e009c011838513be107c3af40698076014c2db803701ea0106029855d0ad6008c2e8802706c228ec00e80490cd614742b18be50b6a115c22c8677048e188c11082bd05dd00ee01b802300a6009c022801d0122066409180770e3a177420f8776806f008c2e88053004e011400e85eb064a00b40208361147600dc277859f0c5629142928563006a15ac2ae8add14021a9c0ad8918806f008c2e88027008a00740208a3b06c20b9c19280690ab600ec36e81e7006a114c20f859b0c521ca414f8b63006d00ee022801d00820b9c03485830b16156c01185d1004e28ec1b0832503ca01b44e880890076107c45f86ea8113009c00e8023006a0a7c2cb862908a609d2036c15b16c603ca034c045003a176404482a700da0c5c03487d28113011400e83bb0bb617645268071119615041fa85d904e6152420c406d85c220da018c0270046174417d87d3185e00c2020c0450082014c01185dd0e420b8430d82fb14050106022801d0112160c2c5855b00da008c013841f07fe10342dd85c100ee166c13e81830bba1c844f182e103ca114c1058041006d02262ee87210bb2176c15382e1106e278c18b831a80ff066403b407d80fa191a03bcb3900a5014610f888a808b009c011805303261be403b81f5004e014c03b8193005a1fbc2db876d0046066402281850df21744192807f00a212d42b181ed17a6133c47b80890b9216cc283407f80a600b43f78027034a133c25984e70f9a013c1aa839680a3009c02980770326007401687ef0b6e1db40118199008a06145c386f90ba2238c049854309e208c4283855b0a8a181403f878519920c1c02840938a3a009c01181850df200b43f785d111c60a042e284b304ca1814273825b11ae1f32022c193005a1fbc2db876d00ee008c01386f9008a12d45228092808b014c01180270332308c5c3802d091a1a9c35584f10a0e15143d784c9008a217a049c0530046009c0c9801d005a1fbc2db876d00ee06646118467170e1be42e884b508ae2f4c04487850bca01fc2ad8817136e2d9c05e80d116f603e458a408980a62e1c013802314760ad412386670c46012203fc0d90072185c1fa81110452093a03bc023004e064c00e809280d301a43ca406b804e12cc2648af909ce1d7a022c04501e5017e2b4805280b30b841888076809700b4029864916f6141201cc16307ea1e44047810f0072093a01bc027081a014c1ca8939070a0d543a4402d80a6008c013801d084a00b402f804b006e025c3cd87230bf21d6406a81730dca022403580db07c5012e3928c290bf21d6a01bc05f0046014c0138037007e01fc36e8b1b0ff6012c3754037804617440298027084a025c04d805908f205440678a1510ba055423e85cd06be238c06d8b230c0a0c2c131825b04be28f42de80370a0605e202cc05f003a0f840298027003a017c05380b900da01640b9823901b7008c2e88053004e28ec52c809b00be109404b801d053e28f42e240598172017c38f80230ba2014c013801d014e01b451d80d301860164396816f172a012c3fd875e80b3030c0698023004e014c04d85d100b101b6626806d191502e6053802700a6008c04d805f0ba2109404b801d01aa02240b9806b036a2e040c781a10a02177406d8b230172296401a40db80a6008c2e8802702e6026c0a4811c8173014c013801d0046174402f81470eee1c8404d8425012e2c8c01a85bd16ea1fea053c01d00be00b4013802301270ebc39b82e1067501b6036887118a501b62008c6680bf008c0168425012e01b43c486e50f36017c1f1406d81b6024c0368a2b08161b82049c0db0eb62b7c5d6406d81b6007402f806d0123313429e85dd035e070442b406d805a009c00e8023075e1db43f0878480bf008c2e88053004e07d404d8a8314b228ec02481f700be0624080842101860af409a87b102e61612024c66108ca012414d80fc80bf2d440fb4059948210a421a8694806302445f9402d804e069c029402780a601640138031005a022c12087ab0de2007402f85dd0fde32542f680ed102e119c0368199170e2d9c2838c230b96199c0e2406d8eca024c651806c8127204c3b2808b035e08a43bf82cd00e20cd4081405f80b2009c018802d0116090402f87ef0162119c64a85ec80bf022c12083d50161016601680310e5e016400e805e80db185c03687ac80bf072c0454059806200b4397802300b21fbc3d586f100a61df402f80b90ec9017e018802d0e5e024c02c87ef0116009c12085ed08ce017a049c02d0062016464a87ee80b300c4016854f011500b60c9802d0046024c0188097180100b602988b10126008c0188097005a07bc013801d0f36036c1ea875900060a8409f800b09be138407b8059014e) (ReplayFast.packedGroup 6 0xec3628077918a1b02007c009006a001c03b879b0dca1e344ab80dd074a06340074077801200d4212803b00ee000439b803f941a1f32000c0dd0bde00fc00086dd0dd6159c2bd8b47028e025203bc03b001200d421280770e6e1f3458380bb0ab6026c118893f081a277c1a985bb070210f42cb811103d214c205dc7cd00761cdc0bf80b3927e0d4c03481790e4d01de41f807680db01b4070843c809701a41a7812f03d2012a03bc00902fe255c01d8035075e01dc0c1881d02f2060c36280bb0d82235c1888039140d01de01d817f00d20d4c0818077069e05b409781e9116a004c19484530a620e040848bc30dd61ca43bb881d1552065c0a0400f881a04c4007409d8e3e24fc3af4095809e0e4a049c10915520c7c31a814100422c72007c095013a024a004c009034a003c3cd807902ce1cdc00b80af85321f3446b892f0485005e39b811f0f35003e0578017053a02240f480b3001e0a4414e801301fa070a0b3c2df02cd02ce45a8194802f02bc05981a7001e0a7400b829109360de2059c0e50165005e21e829101f9003e0078957002d069e0c4829d0522065607e837900f601a2091c1d30e4502be091893503d202241b7803101da04bc45a89570026123c2308449015d048e49a8123107e05fa091c0b3114d01e60418123024e06540c480790aa6164a007c00f003a0b32007c2df001d069600481a505ba05ac0d782ff193a07a40d387cd005a0a3c0d541af805a0b740b5828f006a1f340d5c04f143d069e04180790522164a0d2c04700110686296852903d6155c194404785ba24d40b54003915e000a002c005008d067e00281f08337166400141998b5a000a0cac5c30005064e0f98002813b0274001418f851a000a097c12f000506360dc80028313271c00141858a2a000a0c0c6c9000505fe416800282f700142be41798362000a0b9c6d9000505be405800282d727740014169800a13320b3c2110005052e0a5800282cb103c001415b8786000a075c0eb0005055623180028107020c0014147800a1652026c04d000505161348002825b04b40014143800a187a0a0c0050f3104f63508002826b00140b5413387fa000a098c535000504a64198002812b025400141278a66000a091c76b0005048639a8002823b1d44001410f91de000a086c6a50005042e5b78002820b22dc00140fb81f6000a081cc270005040644c800281ff2fac00140fd970a000a07ccaf3000503de387800281eb2dfc00140ef90ee000a076c8750005036e152800281972e2c00140bf8f96000a05dcb17000502e60028896814f2944001409b8b02000a049c517000502460e38002811306cc0014085800a0d8a03fc00506c901ee2c4800280ef0dc4001406d86ee000a035c513000501a628c800280bf146c0014057837a000a029c369000501161b58002808314e4001402d8a7a007611f800280131db4020893500061d640168009003a0a743af807b0d921c7c6028209009e060c0ff851903a20d4c5c2839306420872004c75912ae011454a8008805b000c3ac8c150eae00b42f3871f00f6020c104818308d50106020876c809722d41948530808324d4001804100761c7c370804b003a0a443af829d13f22e1443a82e907860f4c28c80bd0c8e060c47985ef08e6235c0a0855f0d6d012e4ab80450ebe24fc1a9804b128610f2025c003092e0ee41e189f910ca1462022c00306d6020c3b583c30362125c03e843c808324d401d871f008200743af897d0085010600285d100761c7c37084250dfe042401a875f127e10345d180410eae28ec52c80470b36157c2dd4041800600ec38f875f127e0d4c2f280410c8e06c413040418bce10f41dc89f88077059c0014037853a0a444fc40358006020c2998132802f28d400b40318006271c100402d800614d445187f50dd1009e001876b0a66060c486852a803b000c0968083010a0f0a004c0030e3e1d7c3648801081a0272002c4fb00070024002801d0f1200b43d580230eb60d341a58003004e255c3dd8cc90bba1dca011c2dd155603943ec83448013009c011800312ae02ea002c00500062bc40134005805a0074002808b0eca0b7429e87d9118d0016013801d004600140c9879b0762086c2ed8cc6800b00740028027000605440118053156a0024018853d15560b743ec81c1017a1a2c1e683cb11ea07d43f48b308063009c029802300060544065846d156a11f40fa8031102e00d458a806b123100d6013800302a22ad405f804a8063014c01180270006054455a81f50e3a1d7c013841f00450026013801d000605440118053156a00142e883e10e3e0b842ee835b08fa28ec01882eb08060b840018027003a079446986e905520432002c193003a1db4524853c800700b4001808b004e007401180050bd60eec05d83b115c5001600180090bde0012004c00300be001601180bb0f35000e01680030f560d1c02985b70eb600140048725033221aa004c003003a00b43d585b70eb601641268772800b000c01687ab0b6e1d6c02983b7075a0d341a38009000a1b9c1a58cc90ee6049439281990d1d000e01680270046014c01b86f1006a07d401185d100a6009c01a802d006e1bc402285eb003a00ec40b813500820b9c51d83610e2608140cd8627170e1d94024853d1556000c0d7811500ad01260b187668083)) (q (ReplayFast.packedGroup 6 0x4840f48726801b00940058009003a022c276800d126a012a00ec00905ba012429e817501960244015801d0782068a012c00b0012025c012808b09da1e24372802707f600a41ed804f14ae012c426896d02ee197427e846f0d22030c462404b8012010e045803b83120152014c0250296049c00484ed0bde156c07f80b2804f07940908166804b0b7402482cf059a032c06f8183022a00741e5837306222f0419c81d11511002e0048029011613b441e80090052009401d83db0086002c1fd808b02061d72005c00901161d742768c29004e002c004808b01ae035451586ed00f1010e004802900760f6c045875d09da035c23b83a50f121b94376888700e500ee012804b0052002406b87fb074900a6012803b0eda00a401ecaa701c500a601d876d004a00a414e806f05221cdc22d80430f9a283417640298eda00f4014873700121fbc06a8b98807b00243f787bb0df20e2c3fd8737007a023e0bb8191033d00f6093803d05ee0bfc09082d90fb500f618a8548807700f4047809b005200ea04dc7fb0075023e004883d0ec9010e09380a8807b0094021803d011b24d4176403d9372023400480290f8e1cbc5a3803c811b00a43af871f011e0a74148808c811f00243b28477009e1b84192891902920a2c143854a808700943fd804313720a74148808d12fa090400488e5056a0724642408d8482002438f89f907a2068a040c1c90e421b8c06a864480871fec004872f126a010c02fc241011e0fe2021c0090eca1fec397808d0de2010c3be82b5104e2d1c18f81091552034409a40438bce017a012c009012e009402183e70115010e0128043005202043b687cd01761cda040c83d005200243b287c701761cba01dc83d0135009601d8009012e02dc045879b0eb21e2437280d50dda209c3b880810f1a00944628722804b07940a2813100e60634005889f004a22aa040c009012e1d6404580d50ba2209c38b86e50f121fec3918a5714d202043668117005f266401740818ba218142d18080816f00ec0048241008602dc07e80eb0fde1f3406a8029118a1cda075c00901d6047449a822681d7174400485f108ce02c4075872e81fb02dc12085d100121db407580fc8133174446b8af90132299430440b780120494019811f023609040048097016d047e004812500660b9c04b85d10eb61b843b6871f0ebe013c0498b4d118a03cc06180d314ca15c4147896d1122169427e8a6a8127179c120815b0bca27e41e8811e80671fbc49a85e7048200cc2f289db0126047e03883f50c2e26ec12940438076010a08ec97d016223a439040fd87f21c7a021c1270ba2010a05bc9350b4d02a602984170741023e2f380330bca276c0498053082e075201dc0e1007500a60f2813100520b84054808e807702dc07e80b70ba2002401d80f701d70b840b240b7807603ac09280b713721db408dc7cd020f1cdc081c0d5118902de01d8125062202dc2e8800901d61eac37887ef0eca1f1c39780dd0bca276c1e9807b00720ebc50386ff127e25a4351855f028d02de2f380b701fb26e405fc76d11d21e12054c0bf015102de01d85e708a600243d586f10fde1d943be80b7046a0794170818d054e047207bc7ef168e02da075c127070e068202fc12700121eac37887ef0eca03742f289db00a601ec07b805f02f21eb2070c957027102de3d586f10fde1d94397877d056a0b0416185f1003e061c060847b023502ce00480970e11029646c86c08137002404ac7ab0de20f14397409392fa0ea2041c3c707a227e2019c07b013600cc4ed40798012022c039c7d70149012e261838707ed010e22687ec80670f1c019403d80121bc43d58092804f0c54013403b8012022c06b879b0f121b943ac83310dda21a42ad818506a603545eb4033820e06b40b187910065009e0f18128802301ec04d845a801f00ac18180728013013400487bb001e1d6c003878900761c94011883f0105003e1a3834900f21e7c0b380950e49002600480070022003c49a879a801f004400482bf001e00ec013829d052203f40e1821901d5009e01d80110012005439b8191007a020c2ad828f004e165c439403d91b21f3200ac0dd007a1b740c885f11576119c07c86ea802300240038011002a003c0f28131031a081c01ac29d03290046004800f05fe00ec01a829d00560a4407e810d008601ec526801108b619e41e283188087002407e8069030604340bf881d10cd00d600780350ab601ec04d85ef053a116a01ac03b006a020c0bf804301661f32021c17f05220a740e480fd021a223c42b40358e6e0a4414e81c901fa223c390400f809a003a011c3470692010a007c00f0046001c3c4803b0e4a0d1c1a48035008702543cf4023801e1eec3ad8935004600c43c48079029e059c4808724801f0134004800f126a010c01a87cc8087001c3cd803b141a1cda007c009000e003c046804b0df21e6c01d87370086156c03d809b08b6123c09685e70f9a1e1405b8aa714b20b1c05e88f314fa1822021c0070f3600ec39b80830f9a010c05dc0cd1189010e04187cd00761cdc08c804280970024003800f011a012c00a81450302165c1b7855b02bd012e41f803b0096033455382c91456060c1e2806902061c82025c03502fe00ec08c82c7017a209c05d819302f21ddc390806900960d4c1c080948177) (ReplayFast.packedGroup 6 0x15c41a08a03148a17b41418295027611542878a8680230904004871f001b03c45014001809a00340018001003a004400a401d8eda2e943af40018012000c648800d0a7e000400f8025003a10345778a0d01ba1cda00ec025000632440e4802711d20ad4010893f06a600743f782c1144e060c0808230804310345778737104e20740848aa9168e297c31a8021042e217a013c00319221c843c28081003b24fc2068aef02120072012c00319221f34375872903921ddc413810915522d1c52f831f01a21a4200fc009000600341c486e10eda1d7c38f809d126a10345938109004a007c212847708a2133c2598446803f013c03f86830cfe18f4033809f003e0812012c02111890076004840d164e2aa45a3801d0042051a006c0e1004a000c00082ff05c2234c013800d00520024206827f15de32440208935056a209c1608a5f0042062c31388e50fde1c9c53a806d040a119c0a48918808303743c2402985c20bfc153833905760bda006c02500060b8400082ff0f9a00340c682a70be20ce423384af02c60bdc036867c804b000c170800105fe1db43af840d174624d40c682a7067204fc0b182f7123221e43f984670eca01b402d4011960e004200fc14901e5007647989ff122900564ab87cc8023255c39b40058012096c5014001809a002400085d50006167c1d78c1f00220014006805d163e08dc0e74005801200041d785d50b3e307c008800505c2038419d40118012167c2ea80030dc21db43af801114ae180c483830d081a0b8450085bf050e1c7a002c0051372041a002c42500061f3425785f080030134004801d0002000c1c4845101ee179c0554001803a000c002801515e2000200ac0090baa167c2b18003183e14fc00a86f90f9a1cdc012804f160e156c4228041005205ec2a18230802b00241d7800312ae280c17d810907ea0cfc09f82f704aa04bc00a8b1f1232156c2338029003d005600485d50b3e180c25c8563183e1bac394802514ee157c2e24005801217543ad86e10eda1d7c38f809d081a1bfc52284b902120094593855f0009000600e800108ce0ee424b85f108b61cdc41a85e50f09000600e8003001a000439b88350f0a250c08540018002064441a82c9002a02f408540018e4a0002014c00300da00a405e8076803f1cdc00f897d008d007e39286dd02da064c3908827103a007c0608142808f01b4362403d807a0ee424b89f903320f32020c17900d500f603e802980da1e2a00ec00900060b842ea859f075e307c2b1801101c20cec006805d081a2c7c141829515de15c42b9856114021a9c5be40118012000c3b6875f081a2c7c5d18571067500363e6879f0dd60372005c3d7066d000e0268011007a0074004803d00161eec37c8011001a0e2c01487ef019e000c39b82dd02d605342cf828f02b205dc2de89b10ae61a6c031867f017210c2001c009001600a43f7800d019e00f4020805705c60b442cf80db03f6074400180e88053002401e800b0022011422780290e6e167c030843b051e0394393808900d2156c2de403d801600343b6803d001a002c3b680cd0f7600441c580470fde2a9c3c285e50bce116c1e980090ba6280c52286cd14f2031454b404780161db4008800d025a2a9c3c285e508b6126c07c400b808e002a01bc009090a280c52285ed0276157c2b780cf050900ae3b284e305860ad40e4877c801717c40058011001a12143b284e3012a17bc1618571056a028a008c00d0022054401b802b14721fba01bc139001900ae02280f908be04ac1f6813300d100a602b813c8023255c006c00d0022012c004802d014e0a3c1a0801d805605d2008c00d0716007437c87bb0eda00a439b8011032200dc06a8b5f0b9a0adc15c80a102ee29ec024403780a21fba008c01d001a1db417680090ba601443f780d5064a004405687848023179c06c85e500220ea422d841700a60fca014c0090ba6090403782e10b3e181417d8a7e803b003400e893504820e2c0288029006e00e619285a6806f014402f402984821d6c3708765012602c423383d10106150c52b803700122fa45228a0302b204ec14280d30c5a00e412b401d801a007449a8241064a00a402880558b4e1cba028c045089e046421b401d80120034192875b0dc21c7c00e80510eca01bc2b88341148a280c2f68295050604ec185846f09021cf42e24051823225340aa807c803b00a438f400d801a00744dc804b85ba2aac065883a803b007400680bf13720032024cb01010900e6341808480530104153818d05c2083410a81e10fa601d200ec01d001a0e2c013891d0df21eec3b6808f0e6d009e06382e1063a0bdc1d78366803b002400683110bce01644dc86f90f76004439b8039003a220a006c00d004e0b7455580cb1945009e00687ef0de21eac3b280dd004e1df440e88270be217bc5a38a5f003e11ec2ad802902e21cba014c041054e0b8407d810f0f59009e004800d0fde1d9437887ab01ba0c4402c81c90bce179439789db00f600e400ec3af0b3e087c50385be801b16dc1c5800d00161db439b801d106a1e142f2822f02dd0076022838b003a043424b816e804b014400440158ee60052006c155001a0076088818e801b20fc07a400b92fa03e2004c04d00160034004801d011620f4276401d804e002402387ef0e6e033c5cc80470296))) (q (q (ReplayFast.packedGroup 5 0x2c0c4801314060cbc18085ef04fa0a64390855b0492048a009c5f900170024001800d029e001c3ad86e114962c4c3ab85dd0016054c1828a02801b000c000804d0f361e244ab800c8007000c00e80130046035c149804d003e329439b8323015d008e0008723109a007c010c04d0f35007e1a08008803b004c00ac057122d004e0018935002301340054005800205541f5894c80070004001808b012e0134276800500761d62002c0010012000c045804d09da295c2cf80970dca1e242ea80d50e2e209c00283fb005e2242002c001031a000c04580d5012e209c3b885e50bce04141bc80710fae094a001c031001201340018005000200242ea859f183e0e940038a1d180a10b438f40038012000c002c051071200242cf801e80070004001800702ba0042001c0010012167c3d784b903de1b940098003081a16fc53a8005053d004e000815507d6063a008c0e70bca00f407685e70025003e00087890dca03743ac400b80021db4003879a800700043af80070f19000600082dd02d6000c016853d0196060c04880a48003002c0008003002200540d4800f009a007439b400f8006013417687cd0e6e033455388f3001e1e1200ac04d0ed9004600480030002002c0088389107a0bcc01540118002002c046400f827e003a005c00b0002000c0088015009a007601f876c802b000c026876d0f9a02ec0048325000601343e6804f0df2167c2e98605148a326c25980250fde03544a48a970d721af438686570b7e10440b040118012000c005802300022914008800d126a12cc01282410bd600e401983f8802300240058a450966280c0018159004617ac0008389064a1b843af8015003a15fc120876501261d5c058830708ce27545f4816901310036004859f0ba6181452284731552121c010400b8012167c00885d30002003400580cd0586172c50181fb0b1e307c164819d0da5002e026800b004e24d439b400b8012167c49a87ef01aa002c61887af1406115409d84bd09161aa435a4027809a112408c84390d7e02f46608935104e10ac3c2400d80220004026800d00521cdc41e8027012900a60068001009a004401480370be2121455380a280530034000804d002200a401bcaa703961e12014c001004f11242f88467019100360048001009a167c00883250482003439b87af09660154012c2410006112408c802503361394155841c801b0024120800c804b00241c484490232066c35f8cc101de330c260857e804304ec1f2401f8892021c22340158dc200543b640118002004400ec009000201343b680030712291401b84b30afe1d92008c6e1009a1db400880158012) (ReplayFast.packedGroup 3 0x3400ac00305ca00040c48045025a05cc0ca40138002004c0008759000a1b943c4804d0f360f1400080050eb20334372878905860adc15c82c90036050a002c001000a01343cd8935000200c4021400580021d640028723001a1b943c48003009a1e6c00a891101150056004800f80a20b92002c0150002000c0068759000a022c06a8827051100160048119000a0b92006c001001a022c0268001189500360068001009a255c3cd400d8002003402683a4801b002c1a8800f0021002e0c680030522000401a80038006002c497800c802724d4010400b8002003406b80130016013400b80090002000c00680d7029e)) (q (ReplayFast.packedGroup 2 0x53c3ad86e1065e246c239825b04f62aa424381530ab2326c36681370c72006405e80650e76044a001c0090006003c002c001000e002c54a871e80030004002800d011620f4010400d8002004c0068003009a1e6c2b885f508ce03e41728008802700040068003016a0004009808b107a0012009c0090026) (q (ReplayFast.packedGroup 1 0x140be8002800b0134002800112ae055c000890106560a5c39b4005800a00c4001c00101ae004449a8002800b0f240004003802200040018005000e) (ReplayFast.packedGroup 0 0xc06b800080070004003892f0012001400a8002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459268 : (runProg 6 (evenMask 217) (s2459268,get4 s2459268 0) p2459268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h94 h107 h122 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u61 := (R u125 Z3105 125)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4160,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z3231⟩,⟨(R u7 Z314 7),Z1184,Z2346,Z3639⟩,⟨Z618,Z1557,Z2551,Z3962⟩,⟨(R (R Z859 u89 89) u113 113),Z1765,Z2786,Z4059⟩⟩,⟨⟨(R u1 Z44 1),(R Z1046 u5 5),(R u57 Z2074 57),Z3318⟩,⟨(R u71 Z361 71),Z1209,Z2369,Z3701⟩,⟨Z689,(R u91 Z1597 91),(R (R Z2615 u52 52) u179 179),Z3983⟩,⟨Z884,Z1865,(R u56 Z2813 56),Z4080⟩⟩,⟨⟨Z141,(R (R Z1102 u30 30) u150 150),(R u107 (R u75 Z2203 75) 107),Z3384⟩,⟨(R u12 Z443 12),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u107 Z2409 107),Z3769⟩,⟨(R u12 Z759 12),Z1657,(R (R Z2699 u120 120) u124 124),Z4003⟩,⟨Z907,(R u101 Z1890 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4102⟩⟩,⟨⟨Z264,(R u7 Z1145 7),(R u125 (R u101 Z2316 101) 125),Z3500⟩,⟨Z484,(R u91 Z1425 91),Z2481,Z3903⟩,⟨Z782,Z1734,(R u56 Z2757 56),Z4023⟩,⟨(R u91 Z948 91),(R u101 Z1932 101),(R u125 (R u121 Z3143 121) 125),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1014,(R u56 Z2025 56),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z321 71),(R u56 Z1191 56),Z2351,Z3651⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1569,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3967⟩,⟨Z868,(R Z1814 u67 67),Z2798,Z4065⟩⟩,⟨⟨(R u65 Z64 65),Z1054,Z2126,Z3324⟩,⟨(R u71 Z366 71),Z1220,Z2373,Z3743⟩,⟨(R Z701 u94 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3987⟩,⟨Z891,Z1870,Z2843,Z4084⟩⟩,⟨⟨(R u12 Z158 12),(R Z1123 u94 94),(R u107 Z2250 107),Z3390⟩,⟨Z450,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2439,Z3813⟩,⟨(R u12 Z765 12),(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z4007⟩,⟨Z911,(R u101 Z1896 101),(R u57 Z2926 57),Z4108⟩⟩,⟨⟨Z287,(R u71 Z1158 71),Z2330,Z3517⟩,⟨(R (R Z488 u73 73) u76 76),(R (R (R Z1469 u30 30) u61 61) u157 157),Z2485,Z3912⟩,⟨Z804,Z1750,(R u56 Z2764 56),Z4028⟩,⟨(R u91 Z958 91),(R u101 Z1937 101),(R u125 Z3155 125),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1020,(R u56 Z2030 56),Z3294⟩,⟨Z334,Z1196,Z2358,Z3666⟩,⟨(R Z674 u142 142),(R u91 Z1580 91),(R (R Z2588 u113 113) u122 122),Z3971⟩,⟨Z875,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2802 u120 120),Z4069⟩⟩,⟨⟨(R u65 Z68 65),(R Z1075 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u71 Z370 71),(R Z1232 u120 120),Z2379,Z3749⟩,⟨(R u7 Z707 7),Z1637,(R (R Z2646 u113 113) u123 123),Z3992⟩,⟨Z897,(R u37 Z1876 37),(R Z2856 u120 120),Z4090⟩⟩,⟨⟨Z164,(R Z1127 u94 94),(R (R Z2275 u76 76) u124 124),Z3449⟩,⟨(R u12 Z454 12),(R (R Z1338 u89 89) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z4012⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3000 57) 60),Z4114⟩⟩,⟨⟨Z293,(R u71 Z1169 71),Z2336,Z3606⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),(R (R Z1473 u61 61) u157 157),(R u57 Z2493 57),Z3921⟩,⟨(R u1 Z817 1),Z1755,(R u56 Z2768 56),Z4050⟩,⟨Z971,(R u101 Z1941 101),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1025,Z2052,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z342 7),(R u56 Z1200 56),Z2365,Z3690⟩,⟨Z682,(R u91 Z1586 91),(R (R Z2592 u113 113) u122 122),Z3978⟩,⟨Z879,Z1847,(R u56 Z2807 56),Z4074⟩⟩,⟨⟨Z87,(R (R Z1097 u30 30) u150 150),(R (R Z2166 u105 105) u122 122),Z3372⟩,⟨(R u1 Z396 1),(R u57 Z1245 57),Z2392,Z3754⟩,⟨(R u7 Z720 7),(R Z1653 u94 94),Z2689,Z3998⟩,⟨Z903,(R u37 Z1883 37),(R u56 Z2875 56),Z4094⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u7 Z1135 7),(R u37 Z2285 37),Z3488⟩,⟨Z459,(R u91 (R u75 Z1375 75) 91),Z2469,Z3868⟩,⟨(R u12 Z775 12),Z1727,(R u125 (R u101 Z2746 101) 125),Z4019⟩,⟨(R Z938 u27 27),(R u37 Z1908 37),(R u125 (R u121 Z3136 121) 125),Z4120⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1175 71),Z2342,Z3613⟩,⟨Z602,(R (R Z1494 u89 89) u94 94),Z2511,Z3935⟩,⟨(R Z833 u145 145),Z1760,Z2772,Z4054⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),(R u125 Z3187 125),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4161,(R u1 Z5 1),(R u1 Z5 1)⟩,Z997,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u7 Z315 7),(R u56 Z1186 56),Z2347,Z3641⟩,⟨(R Z620 u5 5),Z1562,Z2560,Z3964⟩,⟨Z864,(R Z1787 u43 43),Z2788,Z4060⟩⟩,⟨⟨(R u1 Z45 1),(R Z1049 u5 5),(R Z2086 u43 43),Z3319⟩,⟨(R u71 Z362 71),Z1210,Z2370,Z3703⟩,⟨Z696,(R Z1603 u79 79),(R (R Z2616 u52 52) u179 179),Z3984⟩,⟨Z885,Z1866,(R u56 Z2815 56),Z4081⟩⟩,⟨⟨Z153,Z1108,(R u107 (R u75 Z2205 75) 107),Z3385⟩,⟨(R u12 Z444 12),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u107 Z2414 107),Z3773⟩,⟨Z761,(R Z1658 u94 94),Z2700,Z4004⟩,⟨Z908,(R u101 Z1891 101),(R u57 Z2920 57),Z4103⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1146 7),(R u101 Z2317 101),Z3501⟩,⟨Z485,Z1431,Z2482,Z3907⟩,⟨Z798,Z1735,Z2758,Z4024⟩,⟨Z950,(R u101 Z1933 101),(R u125 (R u121 Z3144 121) 125),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1017,(R u56 Z2027 56),Z3245⟩,⟨(R u71 Z322 71),Z1193,Z2353,Z3661⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1574 u27 27),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3968⟩,⟨Z869,Z1818,Z2799,Z4066⟩⟩,⟨⟨(R u65 Z65 65),Z1056,Z2135,Z3325⟩,⟨(R u71 Z367 71),Z1222,Z2374,Z3745⟩,⟨(R Z702 u94 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3988⟩,⟨Z892,(R u37 Z1873 37),Z2850,Z4085⟩⟩,⟨⟨(R u12 Z159 12),(R Z1124 u94 94),(R u107 Z2251 107),Z3415⟩,⟨(R u12 Z451 12),Z1328,Z2444,Z3818⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z4008⟩,⟨Z912,(R u101 Z1898 101),(R u57 Z2927 57),Z4109⟩⟩,⟨⟨Z288,(R u71 Z1161 71),Z2332,Z3519⟩,⟨(R (R Z490 u73 73) u76 76),(R (R (R Z1470 u30 30) u61 61) u157 157),Z2486,Z3915⟩,⟨(R (R Z806 u76 76) u79 79),Z1752,(R u56 Z2765 56),Z4029⟩,⟨(R u91 Z961 91),(R u101 Z1938 101),Z3158,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1021,(R u56 Z2031 56),Z3300⟩,⟨(R u7 Z339 7),(R u56 Z1197 56),Z2359,Z3668⟩,⟨(R (R Z676 u30 30) u142 142),Z1581,(R (R Z2589 u113 113) u122 122),Z3973⟩,⟨Z876,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2803 u120 120),Z4070⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3352⟩,⟨Z386,(R Z1233 u120 120),Z2382,Z3750⟩,⟨(R u7 Z713 7),Z1642,Z2676,Z3993⟩,⟨Z899,(R u37 Z1879 37),(R u56 Z2862 56),Z4091⟩⟩,⟨⟨Z179,(R Z1128 u94 94),Z2276,Z3469⟩,⟨(R u12 Z455 12),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨Z772,Z1712,(R u125 (R u101 Z2734 101) 125),Z4015⟩,⟨Z918,Z1905,(R u60 (R u57 Z3001 57) 60),Z4115⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1171 71),Z2339,Z3608⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),Z1487,(R u57 Z2497 57),Z3925⟩,⟨(R u1 Z819 1),Z1756,(R u56 Z2769 56),Z4051⟩,⟨Z973,Z1957,(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1028,Z2055,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z343 7),(R u56 Z1201 56),Z2366,Z3691⟩,⟨Z683,Z1588,(R Z2593 u122 122),Z3979⟩,⟨Z880,Z1852,(R u56 Z2808 56),Z4077⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1098 u30 30) u150 150),(R (R Z2167 u105 105) u122 122),Z3375⟩,⟨(R (R Z410 u11 11) u137 137),(R u57 Z1253 57),Z2398,Z3756⟩,⟨(R u7 Z725 7),(R Z1654 u94 94),(R (R Z2694 u120 120) u124 124),Z3999⟩,⟨Z904,(R u37 Z1885 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4099⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u7 Z1137 7),(R (R Z2299 u61 61) u173 173),Z3489⟩,⟨Z460,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2471,Z3897⟩,⟨(R u12 Z776 12),Z1728,Z2753,Z4020⟩,⟨(R Z943 u27 27),(R u37 Z1910 37),(R u125 (R u121 Z3137 121) 125),Z4121⟩⟩,⟨⟨(R u7 Z305 7),Z1177,Z2343,Z3632⟩,⟨Z605,Z1553,Z2541,Z3937⟩,⟨(R u65 Z840 65),Z1761,Z2773,Z4055⟩,⟨(R (R Z993 u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u125 Z3192 125),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4167,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u7 Z316 7),Z1187,Z2348,Z3644⟩,⟨(R Z621 u5 5),Z1563,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3965⟩,⟨Z865,(R Z1791 u43 43),Z2796,Z4063⟩⟩,⟨⟨(R u65 Z62 65),Z1050,Z2117,Z3321⟩,⟨(R u71 Z363 71),Z1213,Z2371,Z3706⟩,⟨(R Z699 u94 94),Z1606,(R (R Z2618 u52 52) u179 179),Z3985⟩,⟨Z887,Z1867,Z2824,Z4082⟩⟩,⟨⟨(R u12 Z155 12),Z1112,(R u107 (R u75 Z2214 75) 107),Z3386⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2432 u79 79),Z3774⟩,⟨Z762,Z1659,(R u37 Z2703 37),Z4005⟩,⟨Z909,(R u101 Z1892 101),(R u57 Z2921 57),Z4104⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1148 7),(R u125 (R u101 Z2322 101) 125),Z3505⟩,⟨Z486,(R (R Z1446 u76 76) u124 124),Z2483,Z3909⟩,⟨Z799,Z1737,Z2760,Z4025⟩,⟨(R u91 Z952 91),(R u101 Z1934 101),(R u125 (R u121 Z3149 121) 125),Z4130⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1018,(R u56 Z2028 56),(R Z3262 u123 123)⟩,⟨(R u71 Z332 71),Z1194,Z2354,Z3663⟩,⟨Z652,(R Z1578 u27 27),Z2579,Z3969⟩,⟨Z871,Z1819,(R Z2800 u120 120),Z4067⟩⟩,⟨⟨(R u65 Z66 65),Z1058,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u71 Z368 71),Z1225,Z2375,Z3746⟩,⟨(R Z703 u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3989⟩,⟨Z894,(R u37 Z1874 37),(R Z2853 u120 120),Z4086⟩⟩,⟨⟨Z160,Z1125,(R u107 Z2254 107),Z3443⟩,⟨(R u12 Z452 12),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2450,Z3820⟩,⟨(R u12 Z769 12),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z4010⟩,⟨Z913,(R u101 Z1899 101),(R u57 Z2928 57),Z4112⟩⟩,⟨⟨Z290,(R u71 Z1163 71),Z2333,Z3524⟩,⟨(R u12 Z557 12),(R (R (R Z1471 u30 30) u61 61) u157 157),Z2487,Z3917⟩,⟨Z811,Z1753,(R u56 Z2766 56),Z4032⟩,⟨(R Z966 u67 67),(R u101 Z1939 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4135⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1022,Z2033,Z3306⟩,⟨(R u7 Z340 7),(R u56 Z1198 56),Z2361,Z3670⟩,⟨Z679,Z1583,(R Z2590 u113 113),Z3974⟩,⟨Z877,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2805 u120 120),Z4072⟩⟩,⟨⟨(R u65 Z70 65),Z1083,Z2158,Z3353⟩,⟨(R u1 Z392 1),(R u57 Z1242 57),Z2385,Z3752⟩,⟨(R u7 Z714 7),Z1650,Z2677,Z3994⟩,⟨Z901,(R u37 Z1880 37),(R u56 Z2863 56),Z4092⟩⟩,⟨⟨Z183,Z1129,(R u37 Z2278 37),Z3470⟩,⟨(R u12 Z456 12),(R (R Z1340 u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨Z773,Z1724,(R u101 Z2736 101),Z4016⟩,⟨Z921,(R u37 Z1906 37),(R u57 Z3010 57),Z4118⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1172 71),Z2340,Z3610⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R u125 Z1489 125),(R u57 Z2499 57),Z3927⟩,⟨(R u1 Z821 1),Z1757,Z2770,Z4052⟩,⟨Z976,Z1958,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1032,(R Z2060 u120 120),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z344 7),(R u56 Z1202 56),Z2367,Z3694⟩,⟨Z685,(R u91 Z1590 91),Z2594,Z3980⟩,⟨Z881,Z1858,(R u56 Z2810 56),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1099 u150 150),(R (R Z2168 u105 105) u122 122),Z3380⟩,⟨Z440,(R u57 Z1254 57),(R Z2404 u43 43),Z3757⟩,⟨(R (R Z728 u11 11) u143 143),(R Z1655 u94 94),(R (R Z2695 u120 120) u124 124),Z4001⟩,⟨Z905,(R u37 (R Z1888 u5 5) 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4100⟩⟩,⟨⟨Z247,(R u7 Z1139 7),(R u101 Z2304 101),Z3491⟩,⟨Z465,(R u91 Z1421 91),Z2473,Z3899⟩,⟨(R u12 Z777 12),Z1729,(R u56 Z2754 56),Z4021⟩,⟨(R u91 Z945 91),(R u37 Z1911 37),(R u125 (R u121 Z3138 121) 125),Z4122⟩⟩,⟨⟨(R u7 Z306 7),Z1182,Z2344,Z3633⟩,⟨Z609,Z1555,Z2547,Z3960⟩,⟨(R u65 Z843 65),Z1762,Z2778,Z4056⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u94 94) u122 122),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1011,Z2011,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1189 56),Z2349,Z3645⟩,⟨Z635,Z1568,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3966⟩,⟨Z866,(R u107 Z1799 107),Z2797,Z4064⟩⟩,⟨⟨(R u65 Z63 65),Z1051,Z2124,Z3322⟩,⟨(R u71 Z365 71),Z1219,Z2372,Z3742⟩,⟨Z700,Z1614,(R (R Z2619 u52 52) u179 179),Z3986⟩,⟨Z889,Z1868,Z2832,Z4083⟩⟩,⟨⟨(R u12 Z156 12),Z1114,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3388⟩,⟨Z447,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2435,Z3810⟩,⟨(R u12 Z764 12),(R u37 (R u1 Z1666 1) 37),(R u37 Z2706 37),Z4006⟩,⟨Z910,(R u101 Z1895 101),(R u57 Z2922 57),Z4105⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1149 7),Z2329,Z3506⟩,⟨(R (R Z487 u73 73) u76 76),Z1447,Z2484,Z3911⟩,⟨Z800,Z1749,Z2762,Z4027⟩,⟨(R u91 Z954 91),(R u101 Z1936 101),(R u125 (R u121 Z3150 121) 125),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1019,Z2029,Z3293⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u56 Z1195 56),Z2356,Z3665⟩,⟨Z653,(R Z1579 u27 27),Z2580,Z3970⟩,⟨Z873,Z1831,(R Z2801 u120 120),Z4068⟩⟩,⟨⟨(R u65 Z67 65),(R Z1073 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u71 Z369 71),(R Z1231 u120 120),Z2376,Z3747⟩,⟨(R Z704 u94 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3990⟩,⟨Z895,(R u37 Z1875 37),(R Z2855 u120 120),Z4089⟩⟩,⟨⟨(R u12 Z161 12),(R Z1126 u94 94),Z2260,Z3446⟩,⟨(R u12 Z453 12),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u12 Z770 12),(R u101 (R u65 Z1692 65) 101),(R (R Z2722 u61 61) u181 181),Z4011⟩,⟨Z916,(R u101 Z1901 101),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4113⟩⟩,⟨⟨Z291,(R u71 Z1165 71),Z2335,Z3545⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z2490 57),Z3918⟩,⟨(R u1 Z814 1),Z1754,(R u56 Z2767 56),Z4033⟩,⟨Z970,(R u101 Z1940 101),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z4138⟩⟩⟩,⟨⟨⟨Z35,Z1023,Z2048,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z341 7),Z1199,Z2362,Z3689⟩,⟨Z680,(R u91 Z1584 91),(R (R Z2591 u113 113) u122 122),Z3975⟩,⟨Z878,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,Z4073⟩⟩,⟨⟨(R u65 Z71 65),Z1089,(R (R Z2164 u105 105) u122 122),Z3359⟩,⟨(R u1 Z395 1),(R u57 Z1244 57),Z2386,Z3753⟩,⟨(R u7 Z719 7),Z1651,Z2683,Z3997⟩,⟨Z902,(R u37 Z1882 37),(R u56 Z2869 56),Z4093⟩⟩,⟨⟨Z186,(R u7 Z1132 7),(R u37 Z2281 37),Z3475⟩,⟨Z457,(R u91 (R u75 Z1373 75) 91),Z2464,Z3866⟩,⟨Z774,Z1726,(R u125 (R u101 Z2740 101) 125),Z4018⟩,⟨Z924,(R u37 Z1907 37),(R u125 (R u121 Z3132 121) 125),Z4119⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1174 71),Z2341,Z3611⟩,⟨Z599,(R u125 Z1493 125),(R u57 Z2503 57),Z3929⟩,⟨(R u1 Z823 1),Z1758,Z2771,Z4053⟩,⟨Z982,(R u37 (R u7 Z1962 7) 37),(R u125 Z3186 125),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1041,(R u57 Z2070 57),Z3317⟩,⟨(R Z360 u136 136),Z1203,Z2368,Z3696⟩,⟨Z687,(R u91 Z1592 91),Z2607,Z3981⟩,⟨Z882,Z1861,(R u56 Z2811 56),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1100 u30 30) u150 150),(R Z2169 u122 122),Z3382⟩,⟨(R u12 Z441 12),Z1288,(R Z2408 u43 43),Z3765⟩,⟨Z758,(R Z1656 u94 94),(R (R Z2698 u120 120) u124 124),Z4002⟩,⟨Z906,(R u101 Z1889 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4101⟩⟩,⟨⟨Z261,(R u7 Z1143 7),(R u125 (R u101 Z2310 101) 125),Z3495⟩,⟨Z483,(R u91 Z1422 91),Z2480,Z3901⟩,⟨Z778,Z1732,(R u56 Z2755 56),Z4022⟩,⟨Z947,(R u37 Z1913 37),(R u125 (R u121 Z3142 121) 125),Z4123⟩⟩,⟨⟨(R u7 Z311 7),Z1183,Z2345,Z3635⟩,⟨Z615,Z1556,Z2548,Z3961⟩,⟨(R u65 Z849 65),Z1763,Z2784,Z4058⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z3211,Z4157⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459268 ok2459268)
