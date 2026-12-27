import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15033171975) (lf 548883) (lf 548883)) (lf 130303739125901) (lf 102157552558725185994768402) (lf 16175194289)) (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (lf 34638307581975) (lf 14967087323) (lf 16711950529)) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691372719) (lf 15504023779) (lf 3391797)) (node (lf 106113677861009) (lf 119310502125765) (lf 1925227) (lf 3318163))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 11879702695) (lf 121510330671253) (lf 17114800375)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 1107989974220062870) (lf 15101305051) (lf 3178761)) (node (node (lf 990879889489035404) (lf 136354743648356) (lf 990879889489035404) (lf 990879889489035404)) (lf 35738356228145) (lf 130307497681093) (lf 3277119)) (node (lf 1315106069726666786) (lf 1925325) (lf 59930162339885) (lf 3424615))) (node (node (node (lf 10537279629) (lf 123155772080156) (lf 10537279629) (lf 10537279629)) (lf 11215908654132681342992) (lf 9076798002144061571222) (lf 136905775456473)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 105015911276699) (lf 53332690001951) (lf 3227927)) (node (lf 12819095707) (lf 55530505183301) (lf 9076870068535266394310) (lf 3408201)) (node (lf 11879637157) (lf 15906480269) (lf 62129856929895) (lf 3457393))) (node (node (node (lf 113261375897744) (lf 125355869110316) (lf 113261375897744) (lf 113261375897744)) (lf 417827) (lf 123709622493337) (lf 1720444884026638398)) (node (node (lf 10330428900450345582600) (lf 14362992726) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738356244535) (lf 53332689952801) (lf 3178789)) (node (lf 53330676293661) (lf 56630687899719) (lf 66528037642313) (lf 3490133)) (node (lf 10994520702001000833058) (lf 62127843385361) (lf 9372026984762097385646) (lf 3383707)))) (node (node (node (node (lf 1351817) (lf 17046683655) (lf 1351817) (lf 1351817)) (lf 1062944631225090188) (lf 1744981) (lf 1007667)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 14967070875) (lf 3195139)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 1876069) (lf 3522869)) (node (lf 8265006124671624773776) (lf 128107668906181) (lf 16040960235) (lf 3473761))) (node (node (node (lf 1188989885118226438) (lf 136349643374616) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 12819226795) (lf 990909030104334484) (lf 17114783927)) (node (node (lf 17044108140563) (lf 116561118134336) (lf 17044108140563) (lf 17044108140563)) (lf 8120639543) (lf 15101305045) (lf 3162383)) (node (node (lf 6375612447) (lf 139653412798566) (lf 6375612447) (lf 6375612447)) (lf 4362477601) (lf 1062975421309026468) (lf 3440961)) (node (lf 15369347237) (lf 128657491869900) (lf 15906726117) (lf 3228009))) (node (node (node (lf 13758603405) (lf 136349911810076) (lf 13758603405) (lf 13758603405)) (lf 16174686383) (lf 123709622509781) (lf 8523833435)) (node (node (lf 117658348617879) (lf 13893173320) (lf 117658348617879) (lf 117658348617879)) (lf 104466155454618) (lf 105785658228184424664121374) (lf 3408153)) (node (lf 14966841503) (lf 117111747322053) (lf 9076870068535266164902) (lf 3539273)) (node (lf 15637733513) (lf 778319) (lf 69826572574767) (lf 3359091))) (node (node (node (lf 5435957257) (lf 139649520484396) (lf 5435957257) (lf 5435957257)) (lf 3959840787) (lf 136904298930377) (lf 2089201)) (node (node (lf 119307817394327) (lf 15302516836) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956087) (lf 1585320401323032608) (lf 3309863)) (node (lf 53330676293649) (lf 127008023060679) (lf 16175145191) (lf 3424599)) (node (lf 129205167055019) (lf 132506252353737) (lf 62129856913489) (lf 3506559)))) (node (node (node (node (lf 1613965) (lf 102264782405656) (lf 1613965) (lf 1613965)) (lf 4228259887) (lf 1531274456545771588) (lf 1666398938913718322)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 105015642742935) (lf 53332555817045) (lf 3285391)) (node (node (lf 88521223397525) (lf 139652339056726) (lf 88521223397525) (lf 88521223397525)) (lf 140200551833775) (lf 55531981545509) (lf 3473719)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 15772442795) (lf 3375461))) (node (node (node (lf 13490135177) (lf 102265050841116) (lf 13490135177) (lf 13490135177)) (lf 16040583343) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 4362543129) (lf 121510330736797) (lf 3293455)) (node (lf 6375596055) (lf 12953460897) (lf 61029808365639) (lf 3547567)) (node (lf 56628540203047) (lf 7315628109) (lf 16175177901) (lf 3457387))) (node (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 123709622509769) (lf 1933532)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 483373) (lf 140202833862815) (lf 3522841)) (node (lf 53328528793629) (lf 14295834821) (lf 66527500755045) (lf 3260747)) (node (lf 127555161342116) (lf 1827023) (lf 110620845065368920025317422) (lf 3506547))) (node (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (lf 3825623061) (lf 9150593986187843240136) (lf 17114734817)) (node (node (lf 972865490711134356) (lf 16643981391) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216705583) (lf 15101272273) (lf 3309867)) (node (lf 123705863954589) (lf 1646665) (lf 16175145189) (lf 3359067)) (node (lf 1417261) (lf 8855446076609906966728) (lf 62129454063665) (lf 11543085063)))) (node (node (node (node (lf 882795696851353736) (lf 10201194520) (lf 882795696851353736) (lf 882795696851353736)) (lf 7449468967) (lf 1531274456545656852) (lf 1859795)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 855784546461073558) (lf 53332555767837) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 13134568226422340206628) (lf 3244349)) (node (lf 1351717) (lf 876621) (lf 62129722712109) (lf 3506533))) (node (node (node (lf 13490069641) (lf 10469629980) (lf 13490069641) (lf 13490069641)) (lf 62126769446959) (lf 119311441649815) (lf 8121024568)) (node (node (lf 84022336846697872777953286) (lf 1695811) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1531963) (lf 1826911) (lf 3424531)) (node (lf 10805829783) (lf 680003) (lf 13208337187768711561254) (lf 3227975)) (node (lf 15503581351) (lf 15906513101) (lf 130307497500845) (lf 3342703))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 119311441666201) (lf 69826438225983)) (node (node (lf 10330320810210796666888) (lf 139651399532616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 532509) (lf 9371954918370892693662) (lf 3359007)) (node (lf 18143888220177) (lf 15369609413) (lf 66527500755017) (lf 3375445)) (node (lf 127555161325704) (lf 62128917192781) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 3825508373) (lf 6376104027) (lf 2040001)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 96111964126363120197550110) (lf 7181475939) (lf 3211569)) (node (lf 106113677893785) (lf 12101424440460528091144) (lf 16712081641) (lf 3342685)) (node (lf 7315267629) (lf 6107603027) (lf 13577312605488242360368) (lf 13422362631))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15301640199) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 792728653582860428) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 14027202705) (lf 136351656640566) (lf 14027202705) (lf 14027202705)) (lf 11437260579666835947558) (lf 14832853203) (lf 1144050660901912768)) (node (node (lf 10404369013426501156891) (lf 136353669906516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115691372703) (lf 15772459235) (lf 3424565)) (node (lf 123705863905425) (lf 128107668906183) (lf 7449976939) (lf 3375457))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 990910679573217476) (lf 16712130791)) (node (node (lf 14295441557) (lf 109964048269376) (lf 14295441557) (lf 14295441557)) (lf 9076653868811560468630) (lf 14832853205) (lf 3211529)) (node (node (lf 1302559) (lf 139653278580836) (lf 1302559) (lf 1302559)) (lf 35738356228129) (lf 1062977070778040516) (lf 3350935)) (node (lf 1417381) (lf 1794255) (lf 13429720636300764741676) (lf 3457383))) (node (node (node (lf 11611021453) (lf 125354795368476) (lf 11611021453) (lf 11611021453)) (lf 11216124826914795126800) (lf 9076770979996205891734) (lf 16712016089)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 105015911211163) (lf 69825498701855) (lf 3277079)) (node (lf 14966579355) (lf 55531042054213) (lf 9076870068535266394278) (lf 3424585)) (node (lf 11208532105) (lf 1695823) (lf 69826572574827) (lf 3482023))) (node (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 417811) (lf 136903762026697) (lf 17114718399)) (node (node (lf 88520954929301) (lf 15033172047) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956091) (lf 1585320401457348688) (lf 3211559)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 13282196222757368004680) (lf 3539285)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 1974385) (lf 3408255)))) (node (node (node (node (lf 1613961) (lf 85772107743256) (lf 1613961) (lf 1613961)) (lf 1062946280693858444) (lf 51132995625029) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 109963645616186) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642841255) (lf 14698569883) (lf 3227907)) (node (node (lf 119857371906203) (lf 126458199326806) (lf 119857371906203) (lf 119857371906203)) (lf 140200551866551) (lf 57731139264581) (lf 3359031)) (node (lf 8265006124671624741008) (lf 128107668971721) (lf 15906726115) (lf 3490145))) (node (node (node (lf 10268844169) (lf 139648178307096) (lf 10268844169) (lf 10268844169)) (lf 16040452267) (lf 990910679573102740) (lf 16577781975)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 123709890928797) (lf 3211535)) (node (node (lf 2080595991) (lf 136355548954736) (lf 2080595991) (lf 2080595991)) (lf 11806208975238511067168) (lf 1062977070777794724) (lf 3473729)) (node (lf 1368103) (lf 6241787981) (lf 15906726061) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 119311441764553) (lf 8523833403)) (node (node (lf 117659959279767) (lf 116561655005256) (lf 117659959279767) (lf 117659959279767)) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3424537)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 9076870067985174806694) (lf 3162443)) (node (lf 11879620745) (lf 909391) (lf 69826438324327) (lf 3391859))) (node (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 12550856883) (lf 123709622395033) (lf 2089185)) (node (node (lf 119307280507017) (lf 15436734566) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956079) (lf 15101321433) (lf 3326247)) (node (lf 87045020344130017658339344) (lf 117661570236615) (lf 136904835915977) (lf 3473751)) (node (lf 128654538801323) (lf 123709085524113) (lf 62129856913457) (lf 3539327)))) (node (node (node (node (lf 1351829) (lf 105563317338136) (lf 1351829) (lf 1351829)) (lf 7449485359) (lf 1531274456545771540) (lf 2023651)) (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 135802505322663) (lf 53332555816989) (lf 3293443)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 140200551833759) (lf 57731139018789) (lf 3506487)) (node (lf 3422871587) (lf 8560262138234951729288) (lf 1071986469458690218) (lf 3391845))) (node (node (node (lf 1646729) (lf 105563585773596) (lf 1646729) (lf 1646729)) (lf 8781505959783715651750) (lf 1540278906820018198) (lf 991336)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 8120705081) (lf 14832803997) (lf 3326223)) (node (lf 6375858207) (lf 106115624206496) (lf 61029808136231) (lf 3178821)) (node (lf 10846928735012479320070) (lf 100344827939109294114897932) (lf 132507057627309) (lf 3178861))) (node (node (node (lf 385055) (lf 11543273516) (lf 385055) (lf 385055)) (lf 12953460881) (lf 136904298930391) (lf 2089087)) (node (node (lf 31338296188951) (lf 126457259802696) (lf 31338296188951) (lf 31338296188951)) (lf 483357) (lf 140202699612375) (lf 3195163)) (node (lf 35736342749209) (lf 15369576645) (lf 57731273498697) (lf 3342667)) (node (lf 1044931881714614408) (lf 1958095) (lf 132507192090799) (lf 3539315))) (node (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 417829) (lf 9150593986187843141784) (lf 17114734785)) (node (node (lf 972861642219094152) (lf 16644694136) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705567) (lf 15101206689) (lf 3522861)) (node (lf 106113677910169) (lf 40136939708425) (lf 136904835899593) (lf 3178845)) (node (lf 3288703019) (lf 8855446076609906966672) (lf 13577312605488510992464) (lf 12214255623)))) (node (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 7449600047) (lf 121510599237843) (lf 1859763)) (node (node (lf 5704458261) (lf 131953878499386) (lf 5704458261) (lf 5704458261)) (lf 1107989974220161190) (lf 53332555702301) (lf 3449251)) (node (node (lf 990879889489084564) (lf 139653010145376) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362592313) (lf 13134550210374361710628) (lf 3277117)) (node (lf 3020202019) (lf 12175328519692063703106) (lf 62129722662989) (lf 3539301))) (node (node (node (lf 13490135177) (lf 13892812828) (lf 13490135177) (lf 13490135177)) (lf 62126769446957) (lf 122609976533143) (lf 8121024568)) (node (node (lf 84023517438318590189256710) (lf 14227767363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228341803) (lf 53332690034775) (lf 3522835)) (node (lf 12819112095) (lf 811075) (lf 13208364209916567142438) (lf 3260743)) (node (lf 15503646887) (lf 14832738501) (lf 15906480301) (lf 3375473))) (node (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 136903762043033) (lf 1720444884832075870)) (node (node (lf 10330428900450345598996) (lf 14227767375) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 368669) (lf 1843297) (lf 3522847)) (node (lf 35736342732825) (lf 15369674949) (lf 66528037642341) (lf 3391829)) (node (lf 1400875) (lf 53331750395921) (lf 9372026984762366017742) (lf 3219847))) (node (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 303125) (lf 6241869907) (lf 1974497)) (node (node (lf 32437539397651) (lf 123159530176596) (lf 32437539397651) (lf 32437539397651)) (lf 106115691405495) (lf 6778806307) (lf 3244337)) (node (lf 123705863938201) (lf 12101532526851584983048) (lf 16175145161) (lf 3211615)) (node (lf 90673421184014633310388236) (lf 5704933395) (lf 13577312604388730732592) (lf 1695751))))) (node (node (node (node (node (lf 1155209) (lf 16107044871) (lf 1155209) (lf 1155209)) (lf 1062946280693907620) (lf 14698586323) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 139650191573046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579666835947542) (lf 14832853147) (lf 3162371)) (node (node (lf 102815008792731) (lf 139652204838996) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117047) (lf 15772475619) (lf 3473717)) (node (lf 123708011454617) (lf 119310502125705) (lf 7449960547) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 990910679573217428) (lf 16712130775)) (node (node (lf 14295474325) (lf 12885549120) (lf 14295474325) (lf 14295474325)) (lf 4362543159) (lf 121510733455517) (lf 3227913)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 35738356162593) (lf 1062977070778040484) (lf 3375425)) (node (lf 15369347237) (lf 1925327) (lf 16175177963) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 9076798002144061472918) (lf 136905708339416)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 102816351084699) (lf 69825364451415) (lf 3326231)) (node (lf 12819095703) (lf 55531042086981) (lf 8781695141208057757862) (lf 3457353)) (node (lf 11879637129) (lf 663631) (lf 69826572574823) (lf 3506545))) (node (node (node (lf 2214731785) (lf 131952938975276) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 119311307448473) (lf 1148553160883421374)) (node (node (lf 119307280507029) (lf 15034081376) (lf 119307280507029) (lf 119307280507029)) (lf 35738356211759) (lf 1585320401457348640) (lf 3227943)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3359063)) (node (lf 102816082665643) (lf 123709085556937) (lf 62129856946257) (lf 3441023)))) (node (node (node (node (lf 1220749) (lf 94568200896536) (lf 1220749) (lf 1220749)) (lf 1433647) (lf 51132995624981) (lf 811059)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 105015642841239) (lf 999920078253867162) (lf 3252619)) (node (node (lf 119859250970779) (lf 131955757547606) (lf 119859250970779) (lf 119859250970779)) (lf 140200551866543) (lf 57731139264549) (lf 3408183)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 15906726059) (lf 3514795))) (node (node (node (lf 1187977) (lf 94568469331996) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 1761367) (lf 16577781943)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 15101304989) (lf 3244303)) (node (node (lf 6375596059) (lf 139654083887216) (lf 6375596059) (lf 6375596059)) (lf 12953575601) (lf 1892455) (lf 3506497)) (node (lf 30239724199971) (lf 6241755205) (lf 16175177957) (lf 3391851))) (node (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (lf 11879686289) (lf 136903762043093) (lf 8255266875)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 102816283967642) (lf 123710025195735) (lf 3473689)) (node (lf 1318945) (lf 13758963909) (lf 1908841) (lf 3195211)) (node (lf 15637717129) (lf 1712335) (lf 69826438324271) (lf 3424627))) (node (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 466995) (lf 136904298930329) (lf 2089153)) (node (node (lf 720660063086346376) (lf 16107044943) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956063) (lf 123709890961617) (lf 3195179)) (node (lf 88521357631641) (lf 126457663258823) (lf 16712016103) (lf 3490135)) (node (lf 128655344107691) (lf 132505178546321) (lf 62129856716849) (lf 10200743943)))) (node (node (node (node (lf 1613973) (lf 10201096216) (lf 1613973) (lf 1613973)) (lf 4228243499) (lf 1531270608053633044) (lf 2023635)) (node (node (lf 5704425491) (lf 123157785346106) (lf 5704425491) (lf 5704425491)) (lf 135802505322647) (lf 51133398294557) (lf 3326211)) (node (node (lf 88521223348365) (lf 126458870415456) (lf 88521223348365) (lf 88521223348365)) (lf 9371810785588751483038) (lf 59930162274341) (lf 3522871)) (node (lf 6644097059) (lf 8560262142083443769480) (lf 1941613) (lf 3424613))) (node (node (node (lf 10268844169) (lf 10469531676) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 1540282755446259734) (lf 8121024568)) (node (node (lf 47832446984211) (lf 136352327729216) (lf 47832446984211) (lf 47832446984211)) (lf 8120639513) (lf 14832738461) (lf 3358995)) (node (lf 86441664369572614550798358) (lf 565315) (lf 13208364209916567371846) (lf 3227973)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 15906676941) (lf 3211631))) (node (node (node (lf 9961593105864873607174) (lf 109962706092076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174817457) (lf 123709622509721) (lf 69827243663455)) (node (node (lf 31337759285257) (lf 131954818023496) (lf 31337759285257) (lf 31337759285257)) (lf 3959791645) (lf 122610245099679) (lf 3244315)) (node (lf 53328528793625) (lf 125908377247941) (lf 66528037642343) (lf 3457357)) (node (lf 127554490237064) (lf 1712209) (lf 140203773485287) (lf 3252619))) (node (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 466981) (lf 9150593986187708924056) (lf 2040049)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216672815) (lf 1859683) (lf 3457327)) (node (lf 123705863954585) (lf 44535120437257) (lf 16712016101) (lf 3244381)) (node (lf 3020251173) (lf 1728595) (lf 13577312605488510992432) (lf 12482723847)))) (node (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 91277957943850287122169894) (lf 121510599237829) (lf 1728691)) (node (node (lf 5704491029) (lf 136351925076026) (lf 5704491029) (lf 5704491029)) (lf 1107989974220161174) (lf 12839366271999406604316) (lf 3514795)) (node (node (lf 990879889489084556) (lf 126459138850916) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362592305) (lf 13134568224772871192612) (lf 3309885)) (node (lf 6778298403) (lf 1695949) (lf 62129722662957) (lf 3359079))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 9076798002144061571270) (lf 16712130793)) (node (node (lf 84023517546408279781031942) (lf 14362001475) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341787) (lf 69825498701915) (lf 3162391)) (node (lf 14966595743) (lf 1613893) (lf 128108608413863) (lf 3342663)) (node (lf 127005875364007) (lf 15906480325) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 450611) (lf 123709622493385) (lf 1720444884832075838)) (node (node (lf 10330428896601853558792) (lf 14228774996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1423172670513840156) (lf 53332690051153) (lf 3178785)) (node (lf 53328528777241) (lf 1026937276964864197) (lf 62129454227529) (lf 3424597)) (node (lf 58826892337187) (lf 62128917192777) (lf 8855513644349823500462) (lf 3416479))) (node (node (node (lf 14026940553) (lf 125356540198966) (lf 14026940553) (lf 14026940553)) (lf 1387139474911428628) (lf 6376087579) (lf 1974465)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 106115691405487) (lf 7181492323) (lf 3309873)) (node (lf 106113677893777) (lf 12101532530700077023240) (lf 16712016073) (lf 3244383)) (node (lf 130304007577771) (lf 6107619411) (lf 16175194349) (lf 14227767303))))) (node (node (node (node (node (lf 1220745) (lf 16643981319) (lf 1220745) (lf 1220745)) (lf 1062946280693907596) (lf 14698602707) (lf 1007699)) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (lf 11437233557518980268054) (lf 14967070931) (lf 3187075)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309487) (lf 128658297356515) (lf 3506485)) (node (lf 8264866511433774596240) (lf 128107132035269) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 1188963496839159814) (lf 131951596797976) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 11745452199) (lf 972894631594852500) (lf 16712130743)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 14832853149) (lf 3260685)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 4362543153) (lf 1044961022799544484) (lf 3408193)) (node (lf 1876133) (lf 1925339) (lf 132507057873069) (lf 3539303))) (node (node (node (lf 11611119757) (lf 131951865233436) (lf 11611119757) (lf 11611119757)) (lf 12953460911) (lf 9076798001593970114710) (lf 8523833451)) (node (node (lf 100066162573463) (lf 13422420040) (lf 100066162573463) (lf 100066162573463)) (lf 104466155454634) (lf 69825364418591) (lf 3375385)) (node (lf 14966579351) (lf 11953940561512800755778) (lf 9076843046387410583718) (lf 3490121)) (node (lf 15637815463) (lf 647239) (lf 62129856897071) (lf 3539313))) (node (node (node (lf 3288473609) (lf 136350985551916) (lf 3288473609) (lf 3288473609)) (lf 3691405331) (lf 136903762026649) (lf 2089209)) (node (node (lf 88520954929289) (lf 15301640271) (lf 88520954929289) (lf 88520954929289)) (lf 35738356211743) (lf 1585320401457250336) (lf 3260711)) (node (lf 53330676293657) (lf 98531217821735768159698950) (lf 15638257893) (lf 3408215)) (node (lf 129205167038635) (lf 123709085556881) (lf 62129856946225) (lf 3473791)))) (node (node (node (node (lf 1351821) (lf 100065759117336) (lf 1351821) (lf 1351821)) (lf 3288719399) (lf 51132995510293) (lf 679987)) (node (node (lf 1677893651) (lf 13893058618) (lf 1677893651) (lf 1677893651)) (lf 100617327796375) (lf 1810525) (lf 3260675)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 59930162520101) (lf 3424567)) (node (lf 2885984291) (lf 7969930299079227113608) (lf 16040943787) (lf 3539297))) (node (node (node (lf 1253513) (lf 100066027552796) (lf 1253513) (lf 1253513)) (lf 16040452263) (lf 1540282755446358086) (lf 16577650871)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 14832804045) (lf 3260687)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (lf 12953575585) (lf 57731273252903) (lf 3522881)) (node (lf 56628540137507) (lf 7315497029) (lf 16175177933) (lf 3441003))) (node (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (lf 16174686381) (lf 119311441764505) (lf 1941725)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 532539) (lf 123710025195679) (lf 3490073)) (node (lf 18144022470681) (lf 125908377215173) (lf 62129454243941) (lf 3244363)) (node (lf 96768164659336) (lf 1695943) (lf 69826438291503) (lf 3473779))) (node (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 3825623077) (lf 136903761928345) (lf 17114800353)) (node (node (lf 7969714099905612644488) (lf 16107823216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216705591) (lf 15101305049) (lf 3244331)) (node (lf 106113677910173) (lf 126458200178887) (lf 15638257865) (lf 3539287)) (node (lf 128655344124075) (lf 132506252353681) (lf 62129722499121) (lf 10469212167)))) (node (node (node (node (lf 1613989) (lf 109961363914776) (lf 1613989) (lf 1613989)) (lf 4228243495) (lf 12544200348022960848916) (lf 2023603)) (node (node (lf 1946361877) (lf 125356808634426) (lf 1946361877) (lf 1946361877)) (lf 135801968320663) (lf 53332555767885) (lf 3350935)) (node (node (lf 720662262378037388) (lf 131956428636256) (lf 720662262378037388) (lf 720662262378037388)) (lf 9371810785588483047582) (lf 13134568226422340206660) (lf 3359035)) (node (lf 87650737709102135901454371) (lf 8560262142083443753096) (lf 62129722712165) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 122610110881991) (lf 991288)) (node (node (lf 47832447049751) (lf 139650862661696) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 8265136760400524181660) (lf 3391763)) (node (lf 10805829787) (lf 581699) (lf 13208364209916567371814) (lf 3211591)) (node (lf 12282355879) (lf 14832771277) (lf 15906676909) (lf 3285391))) (node (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 136903762043081) (lf 69827243663423)) (node (node (lf 31338296188937) (lf 136352864600136) (lf 31338296188937) (lf 31338296188937)) (lf 532525) (lf 9371954918371161129118) (lf 3277083)) (node (lf 53330676293663) (lf 14295867589) (lf 62129454243913) (lf 3277139)) (node (lf 127555161342088) (lf 62127843418185) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 14026940557) (lf 116560447045686) (lf 14026940557) (lf 14026940557)) (lf 466965) (lf 1794139) (lf 2040033)) (node (node (lf 972865490711117960) (lf 17047347326) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216672799) (lf 6913040483) (lf 3178801)) (node (lf 88521223381137) (lf 12101532530700077023300) (lf 15638241481) (lf 3277149)) (node (lf 3288703013) (lf 5839167571) (lf 13577312605488510795824) (lf 12885426183)))) (node (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (lf 11879702699) (lf 121510599237781) (lf 135255098540210)) (node (node (lf 10537345173) (lf 139650460008506) (lf 10537345173) (lf 10537345173)) (lf 1107986125593821334) (lf 12839352759550854397980) (lf 3547567)) (node (node (lf 990878240020267148) (lf 131956697071716) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362592289) (lf 13134568226422339960868) (lf 3326269)) (node (lf 6778363941) (lf 1794253) (lf 62129722466349) (lf 3408231))) (node (node (node (lf 1206988891270283277) (lf 117658213859356) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 62126769446929) (lf 8191327264458147414166) (lf 16712130777)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 3211543)) (node (lf 10671579287) (lf 46734412161093) (lf 131407143526599) (lf 3375433)) (node (lf 126456052433063) (lf 15906611405) (lf 1957999) (lf 3441009))) (node (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 483379) (lf 136904298930389) (lf 1720444884831944766)) (node (node (lf 10330428900450345598984) (lf 14362001487) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1564735) (lf 53332690051105) (lf 3359011)) (node (lf 53328528777233) (lf 1630279) (lf 66527500738633) (lf 3473749)) (node (lf 58827831894059) (lf 53331750363153) (lf 9372026984762365821102) (lf 3359103))) (node (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 104576584825608357357961242) (lf 1843393)) (node (node (lf 10404224882845128286226) (lf 126458065109076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691405471) (lf 6913024035) (lf 3375413)) (node (lf 123705863938193) (lf 12101532530700077006856) (lf 9150666052579048063176) (lf 3277151)) (node (lf 130303739125925) (lf 5839151123) (lf 16175194345) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bd61ee85fa95e714042a04a5d80662972578c0a709721102577c60f04e21052576c58f03d52bae0d3852495d3095c573c03903ad2b96022817702411a163ec868500051cd63ea873495c7083c1414ae1841e17d256fc2a910d92b762ad863295b706ec56cc03b03ad1a963ea86a495af155c1b08377085e1d9439f4ad58886111420384d695a70d0c4914ad1896610a4215840308e51d4e3a9839a959f16543284acd84ba0a1a565c463155d2b2625984249373100c22584248957128c246445d89561174215422d853e0a7411689b8958f026c0704ac5804606640e74ac387ee0d0c20a87970a2d2b06237857d00760e4a55fc4fd09fe1c0a55ec60708252aee05780ab12952ae612e827c956f06ac14f4a9586862a5255ac27d0c1e104a559c45708812ac622b8aaf8afa1912556c0b305092aae2ba852695530d8429c417f848205fc02a4aa782ba13a2365c6cb0fae2a963c38a968da31f5c365469f8d3e1b42551c2b1116d1aae355805495430d8454fc4f70a692a762dd8a76953706ec14d4a998cee246a4a6c3dd02ce0dfc195894d0e852a5e1ee84e893430d7c2a3474f8e9e0e6a4b1c9a115091d6e4b1875a952b13dc28b4a9388de1912548c4df01b52a3e1a1855d0a3d2a360b380da950f02745434a8b8afa23624d1c9a30a352a261a189aa950f1264542c34308312a0e053829c95030b3c44f4a7f859e22da53ec09b082929ee061829c94f3039c0e7475185a221a2348c39b0d221d4253bc04b041529d609f810c8d9f1e343674a7386a6149a538c1e7041129be0d381d50016149a4aec17512b929b6061829e94d7188c2b58a3a94d3153428b851f09ee067c2b6886294cf007400f828694b3128c52c4a658b8a12fc2fc842f0f761d963f0876494c709ac17d82c894c3121408547218d5e1edc3904a5f8aea29760d381d494b704f403f806094b310142144a57834e0d6c2934a55899a101c21e4a53834e149a528c0bf00c1293e2028422849309240304a4d8a06148a525c0a3084d1d2e018835107251a1e343874b073529262e284bf0cc1291e3ed8688948b08fc521c3e30bf529061b7856f06d528fe16484890cc928f62c485df046208ac1634a3b86d2274430c85469473019c032832a8b0b06340d945838b06161428b4a378286122426b4a3587ee10c2519c1ab0376249c518c4f70a6d28be304865e945b08bc11281d68ebb1f5c3ae44f3827213ca515c2ef050928a612281ce944f286450580609433079450c4a25845a075a511c34f0a4528862e285f2943f0da42234a1d8cf2204a50dc74d0735286618382c6942f199c4154a15854a279c40746998d321d6c20a4a138c520a72187c9c503ad0c36186830f00c12846457855b1165283e05084b308061092506c26b1417041418482c8941320bc503c2a90c6d26fe17e89be940b12fc32f4a03826e2782500c2df065527fe159863693c30b24166813b13c127f6185829c93f706dc183829893f30b6c43349f785b621424fac677115927ce30c842493e30b5c167884e931319e4451479d93121e724f7c2fb053927b62be89e693d706dc03049e988ae10541fb881e93cf189c32249e58492075a4f1c24f034a07624f0c22900c1277e16b886693bb140429149db8b6e14924ecc5010a4d275e2d6852493ab093c0ec49d38376075239dc7b70e7527461b4862b0885273e32289cd8c4618941b749cb8c261492279c4f3031127261a78526938f0aa44cc49c58a9a18ca4e1c2a90c7127062a88632937f0bfc03047978f2e1f0c3af49b7836e26dc18089bd8c2e0a824ddc223137304ec03049b786020a624dac247036e075a4d9c3cd079e0e524d8c24700c126be3de87938fba1e4a4d6c499134126ae1fb8414935313dc45849a78ab618d24d2c3690a8d1b4e3ed86d29347182c20a49a189d225f64be875a933f267c125824f1165267e428825510c91bb63ed86ec933b154431a43e987d20e524cdc46f08ca240a4ccc5550c69265e46e8060932b18dc48147958fae1e524c9c66b1159264647d89050cde240a4c7c46f08b2243a373c7b70dcd1af639987d90d79263632d898b8fbe1e0a4c4c7e10f75261e177865e930b036c385c70b0fc21b1a4c1c05507361aac3ed874c93030a6c14f814501911e2e3c6878a92ff119c322497d8fba1e124bdc403088525e63ef87ba8f431f5c3d047158d3e1c523efc7e10fbd25de3d087d70fc925d628085670a8525ce09f80c692e312fc272496f896619424b6c7e50e1f1f5c387496b886225a63f287698fae1da24b3c4050c3d1c2634f870892cb100c21e49638fba1b224b0c69d0e0d257e0cc81d892bb060c03047c98f9218424adc05500521aa43ec86a092b3011410546b38e7a1a5e02a86970d65255e19e84148ec3116c466469d8d3a1d824aac79112a71f843ce49518e4a253e3f0870a929b1f5c394494b8006015434487db0d551a36001868b8d1a1a2a4a4c7c30f2d1cbe34f872e928f1f743ad4945868a1c0e001839b0d161f543a7469b8d361c0a34ac0030d2e1a524a1c10705991c063ee870092830154121817f8d521f6437b417182fe05c4030493f8ad206ec0eb493d9116225c4488343082124ee0d885c70a6d24e61ec849b09d124de24984bb09c924d61a78422926724cc48e8555123d24ce2ad8551124924c643e855b1101) (q (ReplayFast.packedGroup 6 0x1a243714bd38cfe19f448b4bd186720cd420a4bcf91c619ec4764bcd979a22dc33488b2979b19b433e892c979721a44918bc98b6e19425e3c1530262036a5e2c4bf017911fe1fc8491097a11fa5e1c3f707f6291c05e4bc1824e04a432f4bbf87960f2432d4b9f8c96130c5cf4b5b8bf617d41ec8b5a977b192c17885c90cb92eee5d2851f068a1cc25dcc5bf0a852ede36f87e4976b166c3a74bb385c62d9a5aec15d09320f745ae4bb196e217e25d7c573175b115c3224bab8b8a196a5d4c4e7174f17b43304ba58b2e13e428c4ba387f212442094ba18b86165c2fa4b9f85e6197a5cec5330be92e6e11885de9733008c0704b978b5219425cac0a705452e4e45383a8972318843138884971f007400d80dc96e72dcc2214b8d86be16fc2a046d78b321b5a5c5c7390f9a0d8c13e85350eae1c125c4c4c301792e1e17582ed0d252e163c9874097071d7c4a4851a970302c451a4b7f8c960b8c5024b7d8b1217725bdc87507512de63c584e496ef1d943634b75935e17d25b9c0c509ae10f25aecb5d0bf12dc63c587c496df026424c841296db192c5024b6b8a0215942924b698702148a5b3c64b16ad2d965028878845f15042a3822f0bbd2d8e32d8969085d2d861a1851a96bf124424b875296bb1f143c584e896b7170c3984b598a021d143b885fb0bf216542df85230a820cf41af837696af171432e4b558d261ce41b24a9181660fdc37f87070eca1b3c34e8a9096a71d0c3df4b5189ee14e2548cb2b1522104a378c00f02411b5e2cf8b4e83c705040a4848c8203015435786f10dae078c08082be969f12f426189828d6b0fec05586b4969b21644328b4b8b5e0ea25a4c3fb08252d1e33c8b458cce22da5a1c45711452d0624b84e8967f16745474b3d8e8a1b3259dc3d913052ce600186f103c52cde1bf8b35881e13a2520c5950bf51a2e1b4838e88fb11f434549f58cf227d250dc3c70d660d9a4e7c0a7035629aa4e6c13f01951f8602282028fbb244c0ce87db917e238c400894a8bab175428285928fb3093412280608faf0bec3eac24b06651f4e21f84410c560db21f6c03707da02123e8c20103fe00623e7c10714c51f3613082630d191f2e0848a628f870efc1de84288f8300b404247b780c2041416547b18c3a10a23d7c25d05091eb612e82828a8b151430985488f5323743d447ab914e1ea60f383a88f470f3c4e74781879e29022fec2310bf91c8e1e789cc86df0f3c1b7436b879e0daa1b6c3cf06d90d9e1e3836686cb0f1c1b24363878e0d8a1b3c33706cd0d9619b836486c70cdc1b1471f8e461c7a375c7230dd51b1639186c480ab1e0402a40038f02000a347c7b70d1d1a9e3db86a68f1b1f543d446e58faa1b92360c7d50d811ce63ea87388e631f6c50d46898fb61a22354c7d90d5104d6398813481171cc404546f38e621bca36fc7d70dbd1ac63eb86b08e871f5c3a146db8fba1b6a35cc7dd0d711ab63ee86ac8edb1e343b647478f1a1d1a35dc7c30d750ece3e183b2843b1f0c10e47718f861f023abc7c30f451d163e187448db31f8436c447f8fc211fa0cbc7e1032d1ade3f086b68d6b1f8435a46118f9e18423aac7d10c211bd63e986108dbf1f3430846db8f9618422c3c7af0b0d1b663d585868d771ec42c346b98f5a161a23fc77108fd10063ab840087671d541d9421d8dea08720cbc6df032d04d636d81348d6f1b6409a408b8d76022a35ac6b501151ac635c808a8d5b1adc04540558d620152354c6a900a91a4e356805480071a4c001468f8d1e000a2fec6630b1217f42ef4abb803a2aea513c26b144d27a623789e887370f2c1cd4abf86762afa31dc5610c7528f61e98a3c94070174501495b8036256a51dc62b14752ba62bd8ae8895710142554a6b88ae29aa3a5c4650e95161600d858494e316ac5384a1984d62862599c26b13f513ce04084f29457099451549e38ae2278a0d9c01f036502e600e80b8836b007c0da4401867210021a3c335068d17461e585d089970f2426544c987921322014c01b0051009e00d802686cf00841b3436580420d921b1c02106c502f600e80bc8177007405d4b19879a2c62390c30b0e41296e1e88a5a87e70f341f943f1879a0fc2598c227037d17761e985dc89af0f4426b45db87a6176a2efc3d30bbd17861e985e089b30f4426c4aed84562bb251bc3d1146d2cbe2e28a30965b069444b4b2b87ee02cc2184b298d861abe3578054948f000c52386be8e4318a433242f98e420be24ecc56713b126ee0dc82328d131a2400147c9805a073a38bc7e10e2d1ed603f89ba8e9b1f843e446d5867a1042345c10100061a2c36a439b873617443a687db0f692c9e01780f4964b18bc062829c9647068c0e74b21818610fa58fc26b163b079c16346dd8ac218ca262c4c7098a260a0b5c05502d61aa43ec86dc888b0694295443f887e18542224b1b8c560da422247218e420152357c7b70d5d2c661db83f2962f16541054b15890a0b22589c895113e12fc4494b1185520ad44074b0f83460762586c36908792c2e02381a304112c261fb8412960f0f4c1e7854893d70a7414d80bf13d52c160db829a960715542b088d28907120c240843c960315543194aff807603da4d8c30306020182189c25313610c46188831300c12bf606180f495f700d40424af987ee10ca57bc00b039d) (ReplayFast.packedGroup 6 0xcf41a18897129a22642808a52929b0d0c44b833f067a223444487f50cee225433a889b0cce227c33c888702ce25345ac83dd081a1eec3e38b3712a61cbc1b98c3d0a6a13f45a7440d8bf217cc11d8595088a213a0c9c88d11121fd433b88950cea226c333889f064a2c4c22b888b089a224433c888708b620440b3852f0c8625345ac83dd097a130c60481930e8a25243b8837f0bf2008c11a823b0472076442786ab033206945dd889683270f740b387f51112223439587890fce30f427486930d56125c372873118ee191c27e82df05d221ac623837f0046064c29b89530f7617e42f982350476165c59681d883271b340d581b30542064c0538611081a036a623c4fd0e7e1d0c4a987bf0a6e17e42f981ab046a08ec2cb81d1165b2cb44274c4586ee14d44a9873e9813223444487f516b20f7426184bf11323024395878909d2125c61e8a1b169e0ddc3a187bf0bf217cc11d85950b2e213c44b8c43834a2daa61ec2eb04720caa604c7450ee20ddc2fc823914352d661ee84c3097e17142e485c314362d3c24b833f09d230f41bb494d87ba059c11f8025166e17e42e2865911320cac4a6872b06862d6444b4b378f8e1efc3e2869f0e861e2c59b80e0864b19dc33c88870cea199c2978645064a310a5dac7391763165c5da493d87c62ec2192c6670cee19e444386750a5e191462283710cce227c33c8887127a0bac16f8c6b10d619dc33a852f0c8a153444d8895111e1fd4444888d0a5a17141b6832509722c4c4b2843f087a2244062861d053606ac2ba81b7112e018463a84f70686018c5a785370b2e1e7c3c98c08864b17141ee82eb05da15343fa8889111a0c9432d86470c922ec44c18c75188d2ec60b4823f1762139a192c7e90fce1e2c3b884e7064a17e249ec6670cee19e444386750a5e19142a6889f113622543fa8889111a15b42be857511320db444588970b8a13dc1ee8c6d127a08fc11c8c7518ee1fa43f3878b0eae1dc429b85f30356165c6398b4f067a0d0c2718891091e31e6201842298ef17145ab86610c8e2d3a63ac3dd09ee166c1a08a21135e145a49ec88b07ba17142fc87bb0f8e1ef43ef872f128e2d5c330832b0c0e12e426f8965127931be324898298d7199c33b8679110e19d429786450ada199c33c88870cee19d429786450afa19d444d8667113e22642e28679110e0ba433b852f0c8a153444a888b06da31b463a8c6b18dd31d62e287a70f421c543f28b570cc2182425c8285014e10fa637c89111160f7463785c505d215343fa8889111a24ec29b81ab0aea225c1a18c7316ae198430486070c8e12e421f80a7050a1c34388894f128e1d14392893d06fe125c51c8b4e98e71f8c3f487e70f261d1c3b8851b06fe17e40cc8c71804608d40e74c6f89ee311a636c89f0b8a22544498b1314920d843f487e70eda1d5c217860b0a6931ae333889f12f6259405384b90cc21fac38a87ae98d3141430f4c678146109c00580f298cb128c2124c638c92196a630c7a10fca196a525c35114952cee1f18b3a8a5f227c31386230c4a1c8c31e863f10d622644498b1305d214ba4afc95f0a3514be44a889b14921fac38a87e90eda317440887e70ee21d5c2e2825d050614bc217860b07ee14d444885570a9e222c44b834f158114be0d583610a5e222c01d839503ae0f5462fc2350bf131760598aad0c1e10c262dc4310c0e281262cc35f08691e763ce85f892a30cac4a887ae98af251c209479d8f3a14d262ac5350f4a1e843b687e5085e314e3038c1892c70f7404c815d0932258a001c00305b93146143870b01b9313e4488c4d88ce2042625c49907ee104c2178c49928e1d9a623c575112d31162b68898988715f44454b7788622ddc06d4c4182ba036a61fc76d0f492dc65b885fa987b1d143c44c3b911e30e62d485b5075130de28085468fa7029c25c87d2986b187421249d78ae2275a619c7710e552596312844d12c9304e11381ea84af2ab46098b2a8493095c1244c3186c212fc29a84e70f161e92617c25d05d20a124f7c26b13dd30b61b187390e9d2bc6367878b01b62bc42724c2b8d660d8a614c7570e21309e2118c25802a1092611c6090cb929464d8829b053a06f452840ad816202b44a54c21869e149c30c8426983f196c60ec9790be5306e3688786983312fc32d4b8d8eca1f7c2178b8d0cb5305e20c8ba3067e260a3adc4150eb6037260ac5170c161042609c76d0e2530464bc85f8931b26342714c0f8136104a5d7c625175d30363a2875e92db0bbc1328b6d12da2ab2605c3fb08290496092813109c909a613483fb0db5302627c8516980f182c29c4c058e9e13ec3464c0184ca3002601c2ef0cb9300617782be97ff055405780de97fb170c32e4a13860a284a5fdc3c50792138a5fcc3c5079617ca5c7cb8f17a2260a5fbc4070c3d287e3158a1e97eb170429a4bf3808e00625ddcba51776166c3984bf18b36165c28a87530d2a0fec048841497df12e432f4bed91ba0ea25f5c33d0a512d2e5f38b4a97d316c42dd8be497cf16b42da8be591de0ea25a5c91f11d22d2a5f1c2f705ea1aaa5f0c15f09d12d6e2fd8b5b07c61aaa5efc49109c92f76336867f1235264e4c988b68e3b1c74496867b12351c763358669122d000e001871c97b70f141e484e697b30f6424b84e297af104c1d6841497ab))) (q (q (ReplayFast.packedGroup 6 0x26325b5c679110e19d433380ff0f66190c1b88a010c361414152886b037615145cd829a966f140432186670cea1ace359822e94030dac22d840c8d6714042d48b6b002e148a0dec19f151d064e07f8667113e19d444d8679110e19dc44a8053009a0bb426181930f061e1c3b287df0e8619842e288990c461acc0de87b38ada19120dec3dd113e130c44382ed0cc2171444c86230b7e190c0de8b370a8615742808896837b0dc444f84c3110e0bb433085c51132188c2df87b31126281430381bc8f67116c40882ab037621aa0dec12311260dac2188541014e02dc30d886b037a0c5414e46b39132188c445856b0d6619120c9c667113e19e444382ed024603fc33a889b0cee064c3d98a010c4e188c31287230c7a21ac44c82ab102231b44458ac100760e541da83f301022cb606580f4940322540ab889f098619142be888b129b0f7427347b38cf2221c33b889502ae199c44f84c301fe19d444d84e707ba222c2d1c46f081b0ac440841938cf2221c33b889502ae199c44f84c305da19d444d854d032619843f4876d081a191427383dd111611bc22b84631022224c5c08890881b03fc33c8887075f189c192c2a510d5064e2f484e681ff199c44f8675113619e44438677112a0c9407f83af081a064c17684c302ae14bc27385f1188e1c94195452f8f061e3c3ef872f0cc217ac195440d81fe0c9432186770cf2221c33a86670a5e227c44d889507b21034589845b08ae1134408888b1122059c2ae8557092e225c44c84e90a02310c3c7894d109e1cbc11d832a881b19dc44a867511360f641928679110e10345ec84e71122059c626440d81fe0c9432186770cf2221c33a86670a5e227c44d8783129e1f7c2d18891089a118c445836b0aba155c44b88990a0210342a345a38f0a251c3c187df01fe0c9432186770cf2221c33a86670a5e227c44d88950b46224c1fb8ba717ae222c237809b1021168e22b888b0aba155c5d388971132181c280894d0cbd0ebe07f83250c8619dc33c88870cea199c297889f1136225423b84bd075e1ecc3c187850b46251c4498457089a222c448855d0aae12441fc8897113210442808c3b067a148a3d9c4e709c6059c2488c4e8b470ff425e86490eca1f7c2188c19140a029c2e282df05d222644358b8d0c360a721d7c4bd07ba311c445878308de118c408889102ce2f7a0c9c0ff064a19dc33c88870cea199c297889f113622541d7888b08de115c231881111262c4c448816707ee168c2e2854f0326191c27e8c190fd61f8c3f4872f0db61db43c5825b146a2cac27380a710d617c4500829c832717140b387f51112223434387310f662cb4273878f0f121cbc3b88c3d0d5608fc0c94b2d8fea22244468c4716761c9461e45a39116118c448845711260fdc237881102ce1fd4444888d0b461d3c39c8365165a1dbc3b2872f0f0630f459d84e68b47191c2e18c1916c61fac3f483650e5e1e2c39c8c3d09ce0f8c34943af81fe0c9432186770cf2221c33a86670a5e227c44d889507ba15742ab8897113214041d786470b86168c621884f047617dc3dd87df1832224c22d894d1022059c6354c438b6e310a635c32b186617da2d1c5950b322dac0d2884e875f226444b8501112a0f741b8889f0fea2224446874f0d0e1cc439c87b30b462c4c25f845b089a0d9c408889102ce253459a8b4f0b9208e461e83af0e552cd60b383dd047e009419587290e5a1b443a1878b01c22cd41bc494d85be0ba443581bb054210e42a345a3912e14043fa888d0b461aac0b4823f09ce1e0c3c7894f0fbe1cbc206832b0a8e0b7c174836b10d610e415045a385d6172411c86610fce0ebe3b881938bee0b5c2d140ff864a190c33b8679110e19d4333852f113e226c44a87f5111222340c983af02ae059c0b08169102211bc22d84671116224c44883dd07ee2e9c60886930d561a94369894d01fe1cc2608c2eb0b9208e46088660974f125c19f8bd916b325f420840ff8c92124427187830eca11fc51a808901fd25361ee86470b8630643f487e70e8e1dc44a68ab7804e0dfa1d7c7f5111222341d783dd07c60f64445846f08ae118c408889311220fdc62387250f0630f42728491156e1acc3b487e516b20bb45d3832a96b32d644c183650c8e170c5b146b39116115c4498463112211bc40887f5111a2cb451a836501621aca55bc3f70fea222444685c518d61fa43f387e50eda1d5c5958a3510d6029c05889830c8e13f436f853704b62ada635c5c51492306417686471305311e1ee888b08ae224c231889108de20441ec83e30fea222444687650fbe2cb451a80b116b20d942e28a4918320bac604c64718dd2d6639e87390d2e2e1c2e48660875f139c3c18787129e1d943ef8743075e16fc2e28899081a2cde2a185450a020d7c44b8b2d11160dac1bb844d06862242596c45708c6224c4488ac787ee10ba206c1ab037621ac1748a2f05050ebe273878f0e5e30f43c487710f0e1d0c34f87830fbe254c49e86610bf20ba41768235047621ac4278b2d00460ebc445846f08c620445638890875f17cc3fa8889111a0dfc19e83af129a10344488897089a165c44989830c923062596c1d703b206ac0dd81a5113228c444b494d867a0d0c206889683270c9432186770cf2221c33a86670a5e2c4c22d8457089a204444588910326) (ReplayFast.packedGroup 6 0x207c1fb8645097e2da40dd88250b8a30643f187e9128e1e2c1364a538c360d4c5294b698fea0a7c14d85c516d220924f4cbaf0c4e2b2c40e857d0c8a192c07f86790cea09ac4f481bb053e2da414d49e9904e09ac40f83f7097e20941b785c50fea07040e2822114e6148435ec3530a5514862db852104b2020c1c842718afa3472136c57d0cea209c333882b0b8a19e440982a5175e207c25f8acb103a2f641fb86450a121fb440c837118321f8c3f4876d146a1af4248827113d20cf413686db09ea0b5c29381a5101934862ca85f69a3f0d1c399868709fa1b7c13182610d0909c604a8271157e1b6a35ec4130822049404a83470d7a02e2669c2a50cf2334a68ec0331a37069c0ec4d1987720fca589c16109322c4a68bc9af0a3134563258b7f04ca2eda689c675122d3446034895a9a1f199c4964d0d8b7e1512685c67512013426455823b10b9340e1fb8d029a0f199c4344d03897e340c2e281ab0fe93416457823b10c1340664c8332870b0ac45a382b10afa19e41c288b10b8a00240eb81ab1a01340e2e28cd518a61e8405387e5053a0b7c5244d018332069c0d188af1a0221421c2c57d0c4e19140dd81d7070a3302680ccd50b3a1e7c3c98cec99ff19e433a88b299fb313c06c4cfb8cf2336267cc2a7110933de33c88a899eb0bbc5b34cf3854e21ea678c2b1115133ae675880e99df2f8c35584c30cbd33b627b854f0a3133ae33c8ce9854a204a589cb1309c9339e2db852a99cb0ac44594ce388d21912670c2b11155337e01981d899bb0ac44534cd98562336266dc2a717213366669886c99af254c66a4c53897e171466a87a50f421db43f28c530861335627b854f0a6d334e153881299a300ec0ec441786720cd420b4ccf8afa333601c81d88db32cec2f686d8999718a4317892f097e243a664c13f0191331e2a183830a9532fe0508465085514f629e836c96d314042a38543087217f45b4836a8c03151c2a286010cc501ee0e8807b03a92dae14f8439130108260dd856d0c8a08246628b6b05360a6430d854706d632fc23781d503ae28b406481a30c02015c33c825896d715b43228cc5037608c429f854706d632fc23781d503ae26043008b6a8a7f06ec2b6853f0cc6330430081d6998b06ec2b68b810a860dac30d846f130108262b68645198606ec10481d503ae28b430081bb0cc6151c21c829f05322dae135832d16d6068c02b82588cc7186c282829b0cc6177a661c1bb0ada2e042a184390c360a7a2c7c3430aba17e43de89470f26268a104c56d0c8a06ec5838cc108720a7c14c861b0a8617f43318231001200b400281d1136218042ef82590b1e0822660c1bb0ada2c1c5c085470c360a7c14d8145046200b40304cbf870a0daa65ec83b075126f65ac84e28f67188c3d94299937a0a6265dc6070cb531561b084bf18aa18143058b62987323cc61c4cb991e616bc2d283a88a9318ac2b783690a9132de1fa860717de123265ac4150c16145a659c51517e20fe420a488b81fe22744458811056a325a658c493097a1392200c74f0802191c3a64cad84b609f2621c1ab039d222e16c888705b6213c12580ff113a32b4445803b0c6603fc44e854d0aa2310c0eb488b81fe22744458caf8abe18ca656c86b01fe227415482d9110e19f44d3889a99570f742714c0589f23012150c253048e26c403080bf054132a624984bd09c529463168a50994f02fc07a4ca581ee04e40794ca38dca1a4a650c213041e14da64fc343082932760ce868c8b4f082c10185a703dd32660be8c9894ef093c53b4c9b8cfa226a64cc16f00c1325e07f86371139325603380690bf5324e034806509cd32462268644991f100c2268424991b075c645c00903a132260598361191210cc307860b050e30a429c4c898ede1dac38a8757050e183429c4c878d3e1faa4c5c65f13161392642c403089a18941924c8381660d8457c4c8181ba02443444b5396a60dfa63fc0a1085531f63128ab098f7145c5c2cb8506ed31d630a842698df188c2b2864498db008c0a680ec98b71d5c3af4c4f814e0a7a626c48f0825311e17582ed1305310e0dd8898987717242e189829863001c00981d4981b002c00b81d497370f742ab8a20971b068c023820b040616340f74b818ada15225b5c663166f08c418a4b2f981a0dfa589cc570f092b56313846d0f652a8604380b8953f153c2e28a9e94cb153c5974a018b8a2a824c2c5750c8925f6053814d01e9168e60c896908690ab61568634881b30fc21a43af930a1eba192c443087a051c063432396ae181429a43218bda2cec323865c83271c4c387876d0fca316a07fc679110e03fc1d780ff0cf2221c19286770cf2221c3338675113603fc0c98899064615342d1888b06420db4321888f111a030c206488d887e110c56a861d02922c922d1c57d0647199c0c9889901fe19d444d8679110e19dc32285a31116155c158881108b60c8663683230aae22541ee889f0b8a224c636836118620c843058a648b4703fc33c85a3110d22264be84e48feb0a6c14f82df014e25ac330419381fe19e44438193111615ac2d186448327064c07f8667113e19d444d8679110e19dc44a87f5111222341b883dd0f66190c5008b37112e1574158881108b6119c4498b1311220fdc6088ba716d6150411785bf0b0224f44c186490922)) (q (ReplayFast.packedGroup 6 0x9ac2a38543113a0d7c2df864b0b4526962b7862d0376269213ac8d711e623c440384bf0986332c4878c3704ea2da44338ac5124e15bc4d2c369134a151c1298247160d2b162e2854f1a56350c3c8879507c6254c3df8a9f158a30aa13ac1ab0376249c2e28cd50f3e1e4c13a8cec986f12fc4878ccb0972235c47985950b3a219c5b48033036e092c0d181d90416010c0308d3d018a187462f838308812da61258033164526960dd856f16d22692616c4bf097a30b252ec57714b92da630d8613037615bc6624ac58b3a08dc2fa4a4d869e28562bb8a4c92af0d6c29486510a06128c25783a88b1f159c61b40d581aa19e46488957003e2da468f85570b8a34cc15883dd06e231cc26d86531142229450a88ab09ee349c454809b0686163c11a8cb31442165467e875f0e8a25241bf8ac50a3533f66978a8499671ef43df89470f2634ec5dc458f813617e42c787bd0f7e06744a38cb3177132465b485570b8a34cc15883dd18e6189c2ba8d41192219e4454809b191a08d42fc8cfd05be0a6c30d8a6e99fb155c2e286270f761f1c3de89530fbe1a7c4a3865d0cc22d9c302860701fe14d4209841504d60dcc26f8cfc92af19e46398b691a7234fc6a085751922155c15883dd1152026c4ab4d3f856234fa6a4c7a10fca2d9a69fcd3f06e2347c2ab85c505620f7426d86530cf23354455879f1a4e1e4c4548d3b1529351e321843c9a732da42ab85c51a660f7463986270eb21d7c4a987df0ee214ec29b85f906be181411a865b0cba12e416f829b0c3a350421e8643191934ce5b483dd035603542e285571a7215d469987590ebe254c3b88537144213d42ca8aea9a670ac46398d390ca6136c5b483711a82349c67b809b0aea03542ab81ab07ba255e2e281a712ae14dc4a987bb144217e42ca82351a6614aa4abc4f50c16255c2934d39856234e469fc679115d34e633c8d389a7713dc2ae809b06862f4462289a300420f1c6714d3996d2157463981bb03560ac41b884db0ca622843fb88a519a617146a08cd51a4e1e7c45489470f26026c1a18a951346338e0ce8cb299832d8c69e4c8b8086082a62fc61d051e111a583c61b1a79198e4da81b7048e322a06acd391a8234fc1588b6918e6189c2f1852d0ada06ec5838cc31a76191406a8547198228b433140d58b7e189c21c829f05320354671802d13610356648842d07ba285445480d50f7e317c6464d4196d20dc463980cd1a8e0dac6a04d4785622da433c88ab1a3e334a6a2c2db1089350e2ce8d2b135e28826a0c6270ada06ec2a3861b130134fe5b4855d1a7e19e450a46b38a021aca69fcb690aae15346398d3b9a7606ec69c4d3d93622c940304d3b9a6e34e633c8cd29a6f14045374d3584d606dc183829a9a67002c0ec4d318f1613a4697c48f0ca134b63cc878b12992da6066826d0cf22da2695c19f0b3a33b2694c253005a0762693c6271922100c226856d06da25945b98481191e00542114c7398e6349615382b51105348e0b28c3a98e7033433c8b6a94a713dc3f38c730eae294a68fc5570b8a31525dac007186200540ec8527044214040df40d586860f742ae87430eba1e541bf837701aa0cdc1e38367196a2e8c5da4c918c4a32425a8c55316a12d862a984f716c1330e3138cc30c8933ee1ef816909d12aa62a984f7155133ce1ef837e99d7229c40d82ab10e933a625f8a050c0e10ba66ec29f028a0a6a66cccdd10352dae66c8b6a965f0d0c1ee8b2f1509333e3b68798977315741a1875d0f2a2ee465a4c078082045a5dcc279151d2dae674880e9287295c1ad89430a0612c425283a884b3074403d825896d30ac44514b63849a00b4587494394ae029430c8428870b301c219426d84da0e1433c8667154518060f58942870b09b415886010c4e2b2c67b838513e9180667d826c870b09b41c2864b01fe31f415886070afa189c135867919ba191467f89a105be0c24183806100722d8c0418b6903762dac3004b6999c2334c1b78a4907221f8c19e894714f92d8e1588ccf19fd2686135829d19920b221c2c26d070a33ea290c03306a60e421c2c26d16d219e43138acb19e20e142be82b119fe31f4322867519c212fc1fb8b6301fe09ac2908a151a0622c40dd89a10b7e2dac2a2452199c20fdc25f8bb919a60dbc2e28c190fea1f8c0db81c1038a251c53e833d0a4e14842954bb9837614045dc89a096c7097c15888a50fee22843138acb19e215f41b88cff18fa191467084bf07ee33ac45881bb16c533ae1fb809b0b8a30643f187e5128e1b6c53e8bd7174613dc68f43858afa0ac467f838519bd338e145832d03ad333e1c28cce998b0a6c0eb803913612da6662862716d1334e15888b0998b09b4679868119b12da61368b69056219e44564baf84d60bec14e829b036e34041298061027e298a5b4c57d19c5294e0d58cd4942b0ac4457426d8afa09b441084690d022854409426d8cce20ac13688230cea209c675862715962074529864b01fe09ac63e881f1a0608244124a53904e208c52988250376189c565881d0afa31f4322881f097e0fdc5b1c9a10b7e33124d0c7f516c6186c4d04a538c4e2b2c40e84f70b8a31f440f83f71832340c3f1825b0db527a60c881b284e30bac2e7865c84db09b433a882684db15f4669880f14a6199c41582710c4e2b2c40e89e9175e) (ReplayFast.packedGroup 6 0xe5427980f28bdf33e42d1c0b3188114f61ee855706ed10e602b803516590e064688d1f121101ee2f786d880ef19e403b888504ba23dc04d80cd04da15f445b816705b20b3c16b884b01fe21a463e891101662a441d78a8d04fa0b7c36386c90332253c4a38287161206ac24781d100f6194412281fd0f6d01de03b80ff0cf229fa03bc6790c4e15f445b8077175a244203bc1670afa0334136809b04d6189c1c081bb1a6a23dc1b8842d06de01dc3b1872f0d3e036c07080a701620a7416f830900c2018c21c84878cea24b221cc16711ea0cac11c895a80ef34d447b84db07ee026c2be8b6f14fa104c425833d091e194433a807700722834030407787220ee41f98077010602040ec801302410e0669a88f719ba0a7c61b829b00c2029c45b82df0072059c54681d70da208d4394832a84af240c201890e829313dc2a9851881b3052424384d681af12fc12b40d38bc6194c63980d505620ad445a88f301a6248406b889d05f609ac1c0862f01b22c9414d829d175e34d449380610356029c424815d012e069c69485db0a9a235c21c82c914c2194221cc3dd0b8a23c4403859514421eec3df87c512a61e2c29b894d196224e4274860d0c1612e455f84990d62240c07c84ab18710e0663980d5056a0ac445a80d31242136c2f1890f0cc612fc2d1836f034e14f206bc0d5056a31cc0698921056222d426d85e30702035c33185a306de14f415a84388a7b15dc29e86a98aee0d4c2908d190a55198e48788d706d6347c49381ed837618b42c740d78702192c06a82b518e6034c49082b1116a178c329862f01b2249c0f685c5175606ac0db87e90fce1d1c3c587570ee210e42ed88d707ba155c4a68a210a6e035c2ca84f517d60dfa2edc8f30aee14f469e861b14e514f61298ccc8703035415a8c7301a624841c08439834a0e0e16888668703035463982b5056222d40698921199612fc48786530bc603640f681b7097223cc21c8d3d0c36187462f828f08820db41c083830a4d10e606a8c73056a0ac445a80d31242332c25f890f0ca6178c06c81ed0356249c2e284c311e2201c461806304a600b40ec854d0aee235c1ee843909ea14dc4a987a10f761f9451085f9177a1aa437b86d7048110e6066865309b631cc06a82b511e612e466584bf121e034c49082b1116a094c2f180d903da00b40ec85770a7a10e405388d707ba153403181ab124e1714261825f0c9623c440388c30bb60d6c294859514421eec3df89530fbe14dc5ab8bbd0c1613fc3558689011e0af435845db81aa31cc26d82b5056222d40698921199612fc48780cd0ca6178c06c81ed0972094c01681d90aee14f446b83dd00c606dc47988f1100e230c4818475087a0fd42038c390a520cf4008835914fa0fc41d487590eba02142c087df0f0e053464c8bbd09d2212424d8b4e8873111c446840308e907b615c85e30ca607b2119c5b7041507b647981a7046626c414c80c50536018430d843903d908ce12987c883db069c12383010466073c00585290b1a16dc0f64439834e17842ed82470b12073c005852881b306ec28085670cc6150c0d385df181a162429540d3856a0ac445a80d306e20f742ae86df097212fc665890f160e06ec61b889d05a2219c1258ccb097e243c1b883dd0aba12e458381bb158a03140538ccb0aba0f7447981a304ea073c4d880610046002c00380050536186c30e8cc50a960d7c21c837d084e1d24481869f01362cbc26f80d8960f142447985e3124e0db42bf8d430cc6219c1258c8d18be330236fc0d30dbe0ad42ae87e90e8e0f743c5894d01ae0dfc1a18903067a0574424837109b603340528ad08dbf2c1c06983710a120ad447982b1116a178c0668c6110ce092c648889d0c962eac49381bb0dbe03342f1850906e2324444e864b1756249c31681bb0496157414d861b0c3a068c0e780230016001c6594cc58456080a64fc09b193d32ce3258bab124e0f741b888f1100e230c32d8b9f0b7e152c1af836b08720df421387410e86240c4a3878701362f645d18d231299324612588f305f609ac199813914c6286466480610c5e2d8c14d81bb0afd3186069855d07ba0ad415888b51a86249c0dd862d05a2227461bc2fb04d60a6a583c0d30aba0f7415a82b1116a2c1c4338d43124e18b44f782d11139307660e8660960f2c1c487862f13de22743258ac5035606ec49385c518c23352562c24b11e62b12583c24b11e6347c49381bb158b0a6436fc9b104eb068c3e440d3856a0ac445a80cd11ae09d42d189270b8a153c56287911a56219c583890f01a61b7a615c2d310911b7e06685a3124e17142a78ac50f2234ac4338b0704961b7c5fbc29916d30ccc567c13901911b7e2d189270b8a153c0668ac50f2234ac4338b07121e092c3c184f711e60b7c4d882fb149200e444e87e5039e192c12f81990dbe33b41fb85951206194424784b309ca057442440d3819a17142a78ac50f761e0c4788807118606ac5198c530f42034c05887e509ca139c32d8661091e191c3248b3b04222b3c2fa4b078a1223cc3178b6914661e843f2865b0cc2192c16f889d04d6298c58f8baf164a141c5fb810a958b254c3ef8a330cb6198432582df113a0a641358a63053626963178cc88b4723cc0dd856f134a243c2d189b10072094c0eb45a38c5a0a6414d80a70c36)))) (q (q (ReplayFast.packedGroup 6 0x23dc3018679114e22e43fd83c310ea33ac17480c708ae232422988e502ce0f7438585c50aae17cc60e8c6b0f761f14261823f04721f7c3c5869718ee13a41cc8b5e81ab238433b88e5103623dc3018679114e31f4464870b0a5a17142ab8d2701aa180c33b88e518fa23241ee881b02ce23dc6998b73046a17e469887c49a67180c1ee816700be0e9442c823b18660b7c171888f03d634a613582c696e70f441e7867712ca0e8c1ce865116e612da693c6030cee239463e88c907ba206c33c88a702ce23dc02f887519d60ba40638643186608d40df8c8c986730cc195470b8c060f7440d83cf07a223844b288dd0cf2229c0b3862511ee0f4c4758cc114c21b7c2b688e910ea33ac0d58541068615741748619088e029c144870b0e221c4c4a780250e8a1e2c3928377129a30f426186d69a4721d447b8cc3114d34762cd8992992315bc6484a7b8c5e09ac53d4be187c62f82684c3f7013a104a156c55b055929860dd856d14c133f6023811e934b0a6c4d2829899f305e41994cdb8c0e2eaa590c3cf07a2116c5904cc58bf62ee43df419789f6065a063c3cf00ba0f440634c33986617e2660c5651989320e2cd8752818f031c21f48ef814e10d2301cc8311de15e43014c8399b6180e66088ef079a0f4c301867d049e320c4534ce38c5e29ea66dc9c511e52dce0d18b7297cf068c006820a84cb09945f34cc1874618fc47788590cfa33024d9c03b1365332e15a8636998b0f3c1e9862315e5330e152825d05d20a0a660c2d7114d32ce1548874992306ec5304c89894e148a641c2d710b131862e28c6110be31ce11d8b7498c317146398b7518c22172639c31904763424630cd1f10a90e0648e8381122523de33388f698bf0b5c4314b758b3a34ac2a78b7498b7337469a806098a32a3c2ae87950f7e0f742f94c3b825e036a5e1cbc319d930b63f1865c844b08942ef468b88ae1a2a60bc6850d412a8604d8828948f291c5504bff84ba2ab25fac8ad1166228c45b8d1f11612d965b2887a97d70d44052842697d3116c237836a97cf0bbc141493588c624d25eec09b19c609f2048c0911691179632484bd0cb617942714bcb85fa0b2a5e1c5c516e92eb63df85f49723041c08e4b8184aa0cca5b9c04704152d3e32f821b0cb52d3617e81e9058d2d1e4a38ab4967707941014b2f820e0b22596c58d058d2c1e0be8ad380820482562c6af0d8602f2555c92305d221f2385c0df0e160a2254ac7150f3529fe083811e8a47041c24643c58c32148a190c3c506411ace31186b2913b0cdc44e47c986721f2253bc56d1985099e0488266841318b41044a61879e0f4c2a2407b878a01ea20bc417182d286e2ae8b2e94070f2c61d4a01878a2cea1d7c2a7075d25461528950815b007405644c5879213124c9c3c9169d1aa60d386a8913b0f2461647c9803a2f0a3dbc62f16e51ad62a78a008b6716cc53b426784ce1ad213ac24d04e91d6e2a98a948a4315dc29047238aee347237bc0cd16d51b7e3118b8088ff192423f46d78042286a358c63f16991a0602b8a028cc7189c665463f8b562fa231ec5a917cd18865ee8992890f23cc1d443df81fe2272155c8f70751088616b8bca82670fe41fd86950e7a1d4c1b18bf480ef18841ef89050442026c1108cdb0c4204cc45b807707be2414312891104422e4412e827d15221a0448d41339722088415580770c420f7c4828625122202cc311892911ea097404d827d0dfe1c1c4a787650d9e0a1c5958c8301b603745e381b1090d01de110862107be241431289110c4624a45c8807711ea04cc2be857515a6236203bc2210c420f7c482809b17220a9c12e81990c4a244405987230c4624a447a861302660cf429389230686236431e8c5100460e4c2348077123518f631088d9035600cc0ea413381360a9c12e80b307ee1d6c53e87590ec6253c3b2869f155a0a1c5958c8301b606c4099848780ca256a110c62110561c8c31286270c7a088446c8a9909b62b04237803b072a0ed424385e307e6020421c42218c7a1884415863f124608840d286628443188c31382208c7f1884312891107be24144158623125218fc219834306c20fdc33a8677125a246c29e8741128e09ec20a464189ee0fdc1b083430a7217be62d841488670d841fb84f70aa60d0c28d87910f321d943a3869d08660dec20a80a7004602340794221805e297c0ec8221037d13263c8851a87fb09e428d43df8c420f7c66d882b08ce1b7a1efc6210dae1ac449186251222188c49488f5101223145c883fd0c82118c233845f11b220ac48d83610aa6322405981ab036206bc0ea802307be132436380dd17fe023c4a544c9929e1d943d78435086604cc3db43df87be05941be83ff967a037a1fec6210d62248c39186251222188c4948b910c4e185436f882b01661bdc04680a5002a001c42584230f92253c3b287af07fa23642be839287fb02cc47a8809118a0d842a98c89036206bc21a843302660ff41ff86890ef61aac26483df004a17bc59e837c8f931b1c2f784a912351bde31086df10561854213835100161bdc46c47b787fe252a37bc6210c4624a45c8862512221ac44918553191206ac36b863d03a91b7e31286270c2a028c0178c670db3329406546d78c2a005c009863f084d1ac60d3835b0c262aaa331c86905ae2d1a279c03b01ee) (q (ReplayFast.packedGroup 6 0x18b42b485470c360a7c66e80eb127d01d629f892f123201d44248aa5131e12fc6c94aa58a7e2464481849902c206ec31688d708e2030c14f8a6f1a9e24842b48a8712561fd63ae8aa480eb14fc4818919037618b403a80c308b235dc14f809f11ae186c5378d4f005e3584490854d0ad203b41a1892b02da1ed41ee8061039e08c40cc81a30a96219c1af8b85167d01d629f8903123206ec238803b0ade075c03a893f017e05b46af40758a7e243c1fb892f097e06ec316822506be10bc3b487e516fe0f7c135805d00be36543fa807501ca16fc09087810a0a3302112c5470a8a1414112453f837618b45f4856d0a7d366646686b3106d365e48488430d6712fc6c845658aca1aca6cac0e91b15364e4818d9187ee361a65cc4b304d61a0c505865109b232e46c7c4050a4500ae0bb802b008236360908019096a0d726c5c1770459362601781ce98cf030c2278c6694df186c0dd8a6e9b0f02745894d85859e224a6c1c2cf102136062dd820a9aff12d41d446d5891e1b526bec3d506ed35ee0dd82a09af306ec15081d69aef06ec14c4d75830205cc0304d73818627ba6b8ccc1109135be1a684869adb0d0c4de4bf3813e2fca4edc1a513b535ae2278a0e9ad303c407b80c1006a01826b3c17700c117560f385d49acb217c6b1c5ab075135860bb8d5f813e03b2561c08d0b3a2b0a49fc249127d35766a682988bb317643c04c7f896631fa6adc5b70a51356618888f29aaf069c02080189aab01640c44d51805603da01bc0371aa1354e01b80609aa305dc07b4d4f805e06ec14c8c9918621ed40764a6f8ace29ba6a6c02f164e03cc3da8013039d352e061888d13ce35062b6857d06d934fe16780fe9a7b019c4c9453f8a8e151430d829b046214fa686c1ab06be343269dc8b105b20b5c167884510c603fc0bb88e49a7322dc16c82d7059e212c434889f1a6f0284699c4b31a632b944724d2f8b76349e25a86508f03152c3c085429a4716ac2434cd999b220c616c82cf106134564548d01859e2242675c4a7096a2dea66cc88705a620ca660c4a7096a121a65ec2db10c532ce2d48528993306ec6464c918a02295a643c4af0751316e62d891f0abe235262dc5610ab623425d7c1b700c104e608d811f027201cc0c5444988920d6c63c4b7385b62122590c66d125d0d5e258835693fb09ac4fe4a9997922142530c35108551dee344877b0995295647d8c9f1225294e491866f122529460d582df0531289e3338a9893d7199c48249e9895e2e4a4f0c58114010f161a783c51269017602e8c5a8627017418949bf80ba34024abc05d12ad0a8602e82a0936701745d749b180ba34f24a1c05d1285223602e888c935f017464c495d80ba2942124c05d04910ea602e83a88fb301743ec48f780ba26c23dac05d0f690c4602e8310861b017418648f380ba27aa116c05d045923ae02e895c91d301744f048e580ba289a2dcc05d137d018602e806082e301740b843598b720d621abc0a506ae10aa1acc1a906b214aa470c05d162a0ea246ec2d107bd232616983de9173026c1588a8c914f068c0e9800b000e10aa447c2df0cc111462b38d3687cb06ec2b7845106d229542a3850507ca121a43ac3bd0ca121662f186829077128c257848690370b3c1ef43d3859e0f4a3fdc0150022047a3e8c67512491c2e33c88b080fb01f404181d68dcb0b644174603880e148a1f2c34d07ca0e321c7c015071d0f4e13583de87a30b5c5e48866879f0b6441f43cd85b221121d5c675108d0e9643b84b3105d0e8e42d8bc911f90e7648184b310910e6627283ab09cd0c5e25984a3095e32f2089c867125616c432840c7814e017e135829e80bb180c02e88f30c6e18cc580856111d623246488cb280bb1c2c06388f70c0619e445386530bc60f3c02f805d074a0e741e984bf073223ac6608a610c4615b42a088e910ea0c5c27a861b0746206c08983c311920d7446e83dd06860fdc4de8d15091e1264447883b0ca20b1c2de802f013e1f421d1c39911d6298443a80c701660e8a1e1c56d0c4625fa1d1c679114e23dc1cc88eb14c221d417483cf07a61b7c0d580c71a46064e25f81928733031c33c88a711ee180c1e783cd1a3e23242be8113103609b40b3839911ba118c1ca89e7004621d405982e901be321c52443998cf2229c30188f7018e347c46481131036059c13685c5097e22e43fd83c307ee0e641e88a4907461fac3f487e70b2a1cbc3b6878b0eae0cac61e843109ce139403785f1016212443498a010dca191c27e86bb13d214da1e8c60311ee19e445380c71a3e2324089881b073221d431383f702ce09b425f82df05c6223c135829d014e026c5bb43a38c0623dc33c88a7018e347c46481131036059c25f8a490fd21e2c69784e4873312fc1748b2b12d22922089c57d08de26ca063c8f70c0619e44538653079e0e8c02f805d07a20e7447089650c4a23740638b2108b631f418b89850c8a10f4464867711d20d742a6856d0c3a23941a188eb07ba17145298bb3111e03542ca859d10b20b24328810b0226027c0d1802f003103563ad89af0be5031e1e783d111c2259446e867911ee0f4c06a80c714ee23ac63e88c907321c2e33b88e48733180c2ab85c50b2a206c45383dd0be61ef43c9875b11d233642db8d32818f03542ca881b079e0f44470896511ba) (ReplayFast.packedGroup 6 0x1ace2ba857912261ad448b46118526189c23386a511f6116c48383f708de233c03a89151b2600bc44a8d8b0c96097c2ba85791226245c27b86b50eae1842352c29308ce11bc22d80750d4a1acc45888ab114622a425f809f06c2312c41946b388ce18c404f88748d4b0a4c233846f08b601d435980a7017e03ac35288b11156228c5fa88a9097e0d842bc8249146a075c0ec876b0356069c3ab8b51115d1a9614980750d4a372239ac5791b621b5625f83f71b32361c68f88468d4b1acc07480bf014e0a4c233846f0c4e116c31880750d4a23fc469890b07ee12fc21887650ed21e0c3f28b7f07be34d40308675124a32ac2478ad28d4b1acc07580bf014e0a4c233846f00ea1a9425f86d51196347c1b08901086a15e4124876b03ae07643ab81ab034e2aa447e46d5897e03ac07480bf014e11bc313845b0c620fdc51a87670ed61d943b489470eae1e0c3f28b7f07be09ac69a806100c62d4c14d81ab1b7a1b543fc88c7170e010433a8735024223542478d0317b20d1c20846d587ee2aa436a4dbd949236f4554867511a936f61fb86d58cea37140208d570daa04825a9c0bf0c4e18c405384bf146a1da43f28b7f07be34d403080eb05be0a44524864303ae092412682d710c91a9607580bf08de116c3218dbd0d4a0a3c0ea81a31b991a9646687ff11be189c066829b11e606ac0318b63008237340ec8019046a09246e5833d121a2e1c2ab83dd0b8a1a942fc802716a537360d386751b85372e11a8249121a155c1ee85c50bf21eec4a987df0a6e18145ab4dbd8522075c111824900c2093452f8dc28d670a4c237845b00ea1acc45888ab1146347c67f4c4b813a312a6c5c0ed1abe362c0b68dbd175d3726233863110e936c64658d1f1201355624c87f5150d21d616c8db110791ace149846708b601d46e0802f10ea23fc48586b3108921d614988751a7d0c5609d8d55062921d60768dc10526189c03a826b053a08b43da807310e9365e6cb88fc90eb119c2378dc9003207642ba835d077621d26e4c46708de116c31881a7034619d46e28c611b62342a6e0cd931b81371e5bf83610fd21db45634dc58702247a6e1c90918c224326e0c9f11b5f00bc37885af848a068c183c1b7039d0a4e14988ad060e030c07280e901d616bc2a888ad13ca36bc45649f786a6355c4fb86a89b5f0b5c42f88e5008a0934042838b16c516be4568471059e0b6444a85af10810c1e1838daf1b6f027c2a84db385ae217a6d7cdaf007603b41678895166615446d6cd5f1b5936be2388daf0aa129463ef8a509b5f36dc4f2c2cf11290c1e167889504d60c1c2a8c2d910810a4e14988b500ea22c44f280c3017e36bc45a840908e218cc5808551116622bc4fbc2490e45279614988b500ea22c44f288331b6627dc6d74a518eca254c21786070c16197c528853893ef22d42048471007618cc5808551116622bc4f189f693cb0a4c45a8075116227946d7c8a908ca36ba4f2c293116a01d445884091b6611c401d86331602153445986f1036e27926d9c075116211646d7cdbb11451bc6017809f0de136b60b68060852701d414989ff124e240c4cd844f11ae36b41b084bf1b66029c21a87690fca2dfc1ef82d91b5e21226d9c9031b820b646d94dc19b6e206a2d7c4b30ca2046c34185af0b4a041c1d44db78142364e6af8d929b470b6441e4d93966628340304d5f806a05dc07646f181da0f4e0b68d66860f027c6db4293881201d46d1803b0526029c05f80e501d227fc493898f097e364c51a88490eca1da43c187e516fe0f7c13583d300c206dc18382c7043e07a40e78cc10de10f4e25f8807118623c403183ed125629245d58bd907a50fb601d857b04920fb400781d8988f06640ea43d38c8e192462342939b4600ec204807507a627fc493898f0cc60fdc6c988491abe00ec0bb816d175e018414987b51666075c1ef85770c96097c5bf89210fc613dc36d4dbf891e36726cac2d710b90f4e6d1803b081227fc4c784bf1b2621241e98d951abd2ebe5d782989b7b09ac14583150446075a5f7c3f50c0e2fbc2234da380ea368c6d880751b460f346dd82d9106d36ee2ac86329b47027c204847106da368a6dcc9ff124d368e061862f1b6e1874135844713e228dc017804701da047c0b68da29b6f030c3178d951b6b00bc0764c2d8db630b26d9c84908ce20f26d8c2d91092211422d846f107e366468f83aa9b5f32e42384dad921e119c47c4dab863e13926d2c16d022d368e25384d68b5b19442d686829aff129c6bf4d09894e046a66ec4991a11031e45584bf037618b43b287df1b4a181c3258431018e221a03ac0751b4622b445b81bb0c5a36ac4558cdd110e097c3258da50fc61fa43b686330a9a163c23288a907ee2b1c36d835f09ea151a66ec075037618c466e4dab818627146a7458f91460dac2af858f115d36a60dd862d05b20b5c66c882d04d6369e13a805c9b4b12fc0dd862d140a196c16f85bf0536186c3c04da393fe01d266ec62d04d6017c66e80eb127e1a0a6d0c501115d2b1e25f8ac696ab0f1c5aa4d9f8b761942674c7df0eca0cdc67488bc98d300740108af90ffd02e613180b88837128c257841b18d20ea26cec6511b3716c43414049896a01240904b8582ae139229fc4bf16da25a451a40758a7e22d403a844f08ca0dac3418aa58376))) (q (q (ReplayFast.packedGroup 6 0x31ec6228953128e165c2e38aa908222d7c3758584862b01fc27e41c986a606a45f9418992a61f7c29b8605175501fe03a827f062a189c4c287b300fe22c445087f7115e07244548189004600ec1b688a313d2021c45541c98f66189c4bf8acb0af22d4a0c4c627155e1ecc29e88ab1152189c4c288af11622d4c45184330332067c1f6885080ff01d418a87b30c4e261413f8189117e200448989150a7a241c03f8023006a00ec467808711f625fc2bc81c90d66245c3d087e517662254098c26b00b9021e1b08553019a0fdc1a1843306f6067439f87410eca251c57c842f082a04c40438a4680ff01d418a87b3031214f44838627130a244c48a83e112fe2b2c2a68579119e245c3598c610f421f945d988951a6e028c652807e87c3189c47d83e1155e233a1f0c7b30a7a241c31389150c8a0f840468a11013a21021f6c57913a9062601783ec80ff171427b80a3034603dc0c4807f00e609d400c81ab067a33543cf8793162e145a1f6c3ed062a01d4279858f0c4e2614565897f0a9a15e46e28b37017e1cd405380a301ee062469d896b18a631840d5827492d70b6442347359b8a20fc46f87ff117a242c4668dc3121a0f742e284f702c2028c0d180f70312018c0398275003206ac19e8cd50f3e1e944a987930f161eec28b894d127232a42fc8597098608e44c144f387da0c5403a853d06de1cd42be8ac1002a13ca39ac3150c4e01d44c283ed0a7a365c33a86450e6a20fc47c88cd121a05846aa4735897e1cd447f8d91108914fe66b87588a7b189c6a543ed805e01d429e83150c4e261429f897f159602841f68579194a03dc0538177159201841fa81b71a6a2c8c07f84bf12d62dfa29fc075062a189c5578075062a189c29e8977017e029c4c2853f1a9a018229fc627036e34d407f82e318ce2c8c25f8b7f0a7e1fa447f876d13f52c8e4858dc3048a2c8a633c5791b09284665280f702ee0b3c0308d35112927062a681d892fb336c218458f8806319a18ac315115a27fc48c43ed814200bc079431580ea0fb445a83150c5a06ec63988ab097e18cc2c7803b142220cc4be88a9138232e2508c977138302fc4e9893f14210c5603a88b1062a0dbc4e0497d893233743ac875d0eca1e1c51a897d09c932e601d8b37814603ca4e0cdbb1146361c4e04977813e03ca18ac8b100ea18bc4bb853d06da18bc03a83151383270445743ed966e36a41f649d38ace069c4e94b3780ea0fb43168c730376043c4ff8d5d121e029c05f8d5f12060e740508ac9197227cc30e8781166e0a6a6afc4bf037618b41fb84310ed21f945bf83df04d6017401a8d4d82ee027c07b4c738376030c6a68d769897171463943ed87da312a4fbc03b0ae30d3c2bb839287db0fb4317861500ea2b242b88d6713fe249c487890309ee0fdc6af803b0c2e282c4fb82970d0615ec6c2c24903ad359e317807513fe249c46b890f1206198c2a98361068610cc1fb88ef033e1d644338dbf082115c61f6862f06de01d42b8803b13fe16b66c289208ae30fb4317861313fe249c49088d7121e347c49585ad0c9e15c45754ac981422b224fdca35086a0d8446549f78c2e282c07a89fb1acd0fb64fb83ed188e0f34264c2b313390fb6264803b13ee01d429e83ed0142184401b8ca500c234d44f843ed93fe249c487890309ee0fdc1f68d5f87be192c12f8bb716fd0fb61358d351a06282c495806102ee0fb2264cc4b13ee01d41b689771abe01d463f833d0c2227fc49388d7121e219c27b855306c212fc0cf88ef0991357e4ff892711ae243c4818d5f1a3e10cc1358d35125606640cf8a0b0492219c03085b112b127de4fb8c4a9b0f00ec6c2c57706a60e4a18ac03b018603d46c38d850629361e01d80c301ea0a7414c861d036e110452d87229b0b00ec06180f514f61ed43914c4b93fe311e16c884893ef01d46238c4b007614f404f836f194a27da29ec09f0a79311e6238c4b93fe2482623c07518961a0c1b68977188e250c6dc8d8513fe357e46b89031b8e0f7a625c5710d0521d643a8862988f15c41358d351416018412480351a352946281859291df1d944778a5097bf10146134b5386da2fd44f488aa881b2aa41b0840c95a721144238d1f106d297e68f88f893d3189c4bbc0c3111921d642e88551a3e2192352c4a313d118466cd896e825f04bc21840d981b20b222f7c1051b4914f631780c3111a03cc018836c87af01bc2734293897a2f7a147c9770cc101d603a8293123622dc49483d7122217bc45b82d91096027c23788d906c2119c4828611014e03ac57c87670ed61e4c3a287570d320a3c49184f70aa60d0c554851b0356311a147c0bf0c4e069c52f81d905220a3c12488f3125a355c19e853c8d3315d42bc8923125a0d0c29e461188de23641b0802f1abe189c233890508de23640768d8b1b5a05b42a685750af206dc5d78923125a1ed427b834307ba073c63d81a30b3a21a22f7c29309fb22dc4ff892e87af0b64425809f01863702149c6a5115a36dc14986a500ea245445683d70c221542262c3f7068617bc35a43e187ee15d435989130f3e0d0c34c43d788b6241c23788cf06c2119c47d8801117e029c05f80eb15f21dac3b487570ee21f943598875046a092448b85570b8a14d42fc860509fa0f841eb8271098a2eaa43ac1d703b206ac0d38aa91225) (ReplayFast.packedGroup 6 0x1ecc1b7816d00ea02d401d857d15820e541da843907e502d616b836b016a0c5442e40b5862a02d20d6c02b1a7e00ac31286451a8215b42a6898518fa05b4152867505d201d40d687ef107220d441b8847108621141ee85c5068613dc06a85950b36194424783c7014e1ebc38887130e1e1d5c3c587e5127633ec63b43c7888610fc1fa84b9137906b631286451a8215b44c28c7d054a19d417480d9014e1ebc18a82d710aa1fc40d64315834621aa0d6c70f0fca0f243868947129e0c54432886110c628a45ab860707c1036622180d9087d03ae69f82a517d211bc22d82e901d612fc54980a705ae06b433a88370daa211c42283dd0ada14f446f8d970e7e1d643c183430aba2a24273837f011a31b20d6c2e9054a2a4c053845b17d211bc0d680b48737027c54e40b585d20a9454980b5097e0f1c1fb825d0aca21541e58861062a0f844a78a1107350f8642987590f22104424784970922194460285950cea145c2ae8864879719d429e8874873712fc3b287df158e19841b085bf0dbe218a075c45b08de20fc6ca81ad013e03a407581a303520f820d6c09f03522a720abc107094e163a015c16d15ca00ac077c8b5140e05b205bc5030b521492044c18d0369014e1958a3b09d100ae0b682a505d200ac1e582d91092014c48784bf07ee2a4c05b80a705ae219c2c1892101121d643c1815708261044272808d0686053446b803b01dd02262c1892107ee12fc40388c311e205b4174894f0eca1f7c6618ac70cbe19845b685330c8e192410c83df0736270404488d7091e35b2029c3cb02da0b64424802b05ae219c2c1805302af123c40d80898b06270401781a3013e011c00c8d9f06b9014e4908867085a0b6442480530e4a1cfc3ac878313d205a404489d702ad022615282e9185e0224661416989862e120abc70f0fca0a94490886705d20b644248807118623c446b8343150a1044046860707f2197405d814d024b00bc0d183e081770cac27482130df9014e152892110ce10b417482d91092253c3ef8c2f1986014c3c787850f0e1cbc4a3874313d202242618157173e262c1ef83431382235a044c807118623c415280cd01761afc36186c10d121cec0d681af0d260b3c1b3816914720f7c19589c100de235c1a1837880a7253c66182a5185e1f7c0668053054a253c617812519861f7c43382e905b2212440388c311e2025404489e908fe1d8c167870907be2ae44e08199005e027c1f0814d09d21cd451dc20f0df9014e09281ab014e10b440388c311e2014c5a981af19f6249c46b856f14752d4e02980bb035a2ca259dc169065601bc274402b82da00ac572c8a9155e240a015c16d00562c6a514c0951815014e34a868f0d121b0c05d8053009a0494677864716bd00ae572802b08e20f2c16c884913af206c4e0c03b0346011c5388cc10b1e041c04f8d6f0031160e0d289d6805705b41748ae508b20f2c59d819905b221244eb8583145200ac661458385d20a9416c88490f5e00ae38787e50e1a1e4c4a38921033a235c1a18199100e230c47882cf04f60f7c5d18a85082a123c24b860707f6163c32e868d005e027c01581050e9e01842c182451381275e2db89d6967711641e588d702da0a94572825d167624845a980a71452330c3868701128e09f4543808d10922a7601781a3008e0f8454e80189453029c0d582d9109200bc0d1809f14512d4e15282e904ba0b643d788490e1a1c0413e808d169300bc0d1804707c200640748a9d9b5a0d741228a9c967706942db82d91092275e3288cc10a06275c34143cb955e05b21e4c3cb07921982514c3e1145236b259bc8a916470b5c42d4ae582da2b9416b8b1b940e22d2572c16d10a2219c557c2a50c6d272e2e28b74887305dc21c486b90d600bc04f8047194a03dc079801902ee032c0308c7d048a36041ae486b930a15d42db81a5139505b603a886d05b22abc417884d059e21ac0d1809f008e29c4675812115ca05b40308b17848a2cea557c2d710d92a5625f8caa8fa71f4c32f47b98c3a1014163835703ce0ea20a0c2c702820b322e8cac907b725bc20285bb1ac50e6e50085d107361ee41ed869691c3186c47041898b8a0622549c1930f5d237e4a787650fbe237a533ca0318121972523c6610cbe19245014a118356330a4e7cc2f139e330a4fdcba9065527a604a8b489317262c272860716b105060a0810a93ab19d448f49d18cea06a4432497f8ad62a4a46fc7ad158e343433043c7878e0f2c46f8ac712d219822b2c5650ffd25de33a886483532f2425384b5008e06a453883a892d7083c1098c2305051bf6037805506421bf412147358e5e0caa359c01707251a6658d89d101b328dc30e80d88b1f027c67e41c9806207222c2c4a3190d15e62a0854509ea06ac28b8a950f59159600e819314cd14f633a856489fb0ec428f44f3820e34221ebc06b07ad0fb62df81ab0a890f860238d8c862b21841a18854841b0ba4171886a80ff005c213407580fe34e403a4087841a018203ac07f00ea241418a87b31252189c4c28923118a202413f83e1004600ec46c836d010e27a448843e180ea01fc18a862707c22a2c32243e180fe241403a83150f6614f448883f7123624a43138985124613dc47a88c5101209fc043855306c210cc1a18199033e21a41f68645125a1a641ee873f0e82)) (q (ReplayFast.packedGroup 6 0x13f440b865107ba15742ca8cc480a700ac16c880b05ae203403482cf01fe014c0a684fd03fb19442dd85ab0752041c023811c80a701a401582d7059e03fc33a88270fda205440c81fd101e09741908ab90dfe1c1c34d894f0fbe1a743c5872905062e8c61e832b047e2ea402984c3098b125c533432185ae203416c880b011a13f409dc6510b7616ac1d4810709e6047c0228201031604ec16541fd80560b5c40682cf01fe19d441382d9101609ac3138a0b0642123c5e486510e6a208c2dd85ab011a0ea408382c9059a07fc0fe8201023a062c03c81cf03b206ec1488d410afa190c41280d9102e131440f43218fda205439d87430e4e1e143f18c3d06560a4c0b4832109d11d0e3808b468e770b6440582d7101a023427e873584d6282c328853d0b7616ac0c583a9008a29fa1bac09b083213a41ba8d108e1f026c5d181670562303c0b486070e1d1b5651c80e08b9b191c4a787df050619742e581b48af3191c17485cd0cba1fac397871515c60caa034c9ff00d2123c0b6c2d702d903be36386d10fbe1ca43c389fa8153026c0b382b101c202a439287df196e15e2054c1670562026c0708a8d033a0cac61e80ef0fd21e2c4a6895b005202a460b40ef996e2ea42bc878280eb183c1308263193e1a24351802880d327fc0158829120624640b382cf07be0ac440388c305b20b5c424886701de248403481990e6a1d643b1875d129e1f7c397878700ea1b54472888305d2014c66146d5808a29c436a4735833a00ac41489190136201c46188f11746024420c868d068a1d3c2c086d599823672034c9ff05b2212416b886701de248401588291232240c04d81670562201c46188f10daa1d643b1875d0fbe1cbc384869f0f0e01d455c827d151a03840b484e909ca18241318069097e02f43608b870e1f02ec32e46d58136059c15888f1181e2c245428ab507ea181c48788d70dfe1c1c3ef86cf0f162a34070816909d2139405380690972287c493827112b51b160708c7106551afe42082cf112a026c40088bf11c62ae413e887b0c12183c4728bd700c61f343ba8b87093a11e432f4373809a0dca32bc18d041e2aea308c339093e1ddc34886470cbe197426185cd0d5d16ce0c68aba8b1f09ac14e45838b06281432e80bd04262ca22c1c4970c8e30245af82130d8a2f1433043738c1e09841318a7d0d121a1435f8733068e0dd41b984e7158e2e222bccc9f14fa00a428886a30e9a191c398404d8c1e09841318c9f0d121a8c35f8029009a2f14649405382d22fec0294565896a129c5f687a90b56081a29ec047024113f625a84a708730ea41aec5ab069b079c58543398c9212f432f431586720cd445d8a7d102906b61d684fc81df0b3c0d483de81d700743fe88b90fd901d632484bd1b56197a015c02b01d601d423388b705b20b5c42585d110d101d601580eb00ea22dc16c82d7059e212c434889f03520c5423781ac81d700ac45b82d9109622dc16b82cf10d2227c0d1804714e2055c15585b30d0500ae075802b115a03bc23382d710be0b642e88840864717144a987df064503be01580eb115a0b6416b88410c22217a075c02b115a279401580eb115a154401588ad1b6600ec04f81a3008e29c400c834d0752041c253811e81d700ac45682d905ae0b3c420885f112a027c01781a30352011c00c835d077a349a03ec503196501ae28185a915d500ae035802b00ea10e445580ef08ce0f0c33a80eb00fa2fd2299c40518c903be03580ee887f281c43644398056113c1cd802b014601ac015844f141e100c21284a3095e2e4c41982db19b221443d585ab0d06093c0d1820487c30acc44143cb95a620fa035c02b00ea01ac23383c30cea03ac1cd807d08ce0b6416b88750ba22b4c1e743c790fe220443c8d1f10e101f6233803b0afa2b041ca834900f90e6e07584030c4a25944bd814709ae128c6128c7880d700ac035840905b20b5c557839d02db3674433406b80ea00ac20482d905ae0e946ce884c805701ac45482d9005503ae6a087a2805701ac015816d073619d43d988ff120222a415282e9107a0f1c47c836f1526347c05388cb007615f456080eb07290f1e035883d005619d43d988ff120201d43128c7d0c8a2614465854d11fa0f746a1831510b50e6e45482a505d2116c47c8a93014e368c23788cb08b623e45f48d0b1a3e23fc29e8b3708de0e6a1dac8ab010331f4451406b80d6020401580750cea1ecc1e388ab06de2fd401d857d15820e541da807d87e601640df807c878f0204015867511661ecc45885c50fee22840b6862518fa19144c288a30a9a22bc1ee80d509ee350c2cb859b10a20f1c4198499013a2a1c50d87590ebe1d744a987710f0e24ec2fc8d3d19550f1e03a831480d70204015816d04ba228445280cd08b611bc5f488ab114612fc1fb867511662fd41ee856d0c4614f44578343137a123c328859500d60f1c24c8851035a20ca1e3c19f18a22cfc2df86570f22150427a874c835b027c5a4406b897e0f741fb8343137a12442ae8ba7183a16fc2e185410af21cc427a8bb90d46145c3c387bf0f3225342fd874700d62ada075c3b507e605dc07a40b5906e31f441f408185b205b401580eb005619d43d9816d035a02d41b782a505d220fc4228a930daa029c01d857d158203d41ca8081076a0fca05ac02b0cea) (ReplayFast.packedGroup 6 0x26c15883210e4e1c34364832b151a02ec440825d015e0a0c10789408177059c158809b0d9203840118a8d014e1c9c19582350f0a0b3c07f89d113aa19d447688c1100a189c13580bb033202c43cc829d03b21a74472857d0e1e1f844ac88d5091e0b0c31f8cb7193d02ee13f81670f0a0a4c158809b0d922a34393832b0cea23b44608805064e1d8c384827d0c12098c517865d0986160c05d432782ce0b3c07f867504d609fc158809b0d92038454687850e4e27444ea88ed11822014387804d091e09f432887050c7e252408380b103fe0b32190c167059e03fc16b811513a2275433a88ed1182201404d82b1128e1e4c0548ba3033209cc0ce80b111020ebc0558abb0d1a1a542bc82598e9e2d7c0c7c345083102c64e889d50cea2394022824d04160d942ca863f0fa2129c083875b023a235403c873a81531c043a1827d091e18245178651140a12e431f860312190076034805302ce0b3c07f81151a5e026c158802b0162007405487eb0fc61fa43f3872f0e121a7c38a89470f1630f41958a8d01c20c545ed806703fa09cc0c7821d8b660a0a0c7c1670562026c0708bdb17462a3400e818f091e125c5e4865110fa16ac0ce8b7b015a041c1ba887883fb026c1588ab9064d02a6029809b02ce02c400e8069059e03fc08a8d2f056218c401583c9015208fc1f1832b0e4e1ca4395872d0e02251c36887710f160c545d180e109d2009424784970ca2165463585fb0b8a170c3a7878d0f9a158c13e819d0a2628a434640a98792026c0b3801d03fa02a200ec01d075e1fca0fec16701360ac419b833510de2f4412e83af015e1d643b1875f129e1cbc384869f0e8a0a0c61e832b157203840d5895b046a066401181d307ba15341bb40a98792059c15886eb07920b5c0b3809b05621c044a381fd04e602a41d780ab015e03bc39287290e5a253c368878b050603840c686890d2a2aec351857900522d7c54b40ef81362e8c1e48167056230f426280ee8153026c5d183c902ce0ac412c87290e561cb4368878b151a03840c7848f092e2f24328887d0b2a16ac3458b7b098602a20c7c09b064205a40c7818d0472172410e425981362e8c1e48167056230f4077848f092e2f243288a6710fa16ac261825916f502a608380a881df059c1588c3d0792026c38784130f1e181c34f865d0cbe03842e184c3082e256a058c06900a6059c16780ff022a026c158802b04fe189c13580ef0dfa02c43f587e30fd21cbc34f89470f1630f41958a8d01c20c545ed8235014e008c193819902d2123c5e486510b560d940ec85071a8215f4321861f01b20fd41c08c9f033a02b446643758152101c25c852282d3059c5ed816906e91bf603188e481630f2413f816701360ac4058833700022f443ac87630eba1d94397869f0f0e2b1c61e832b151a2ea42618ac481630f240b382b101621bae393878505260dce1b98379892e0f6427440b18e02251c05840ef8042006c07586c70d9a1d943a28c6918fa1fe40d483dd06f20d0c40140b181362e8c1e48167059e03fc1358627022a0ac40fe819911ca0114126895914e216542db83650a0e187c1fa8c0f14fa2f5c34586fd098624740778343151a234c0588c7d12150d962b681bb03a1096608380ef0151045616b897705ae215c429816701360ac408a884d04ba035c1d7885d0c4a0d94380825904fa1fac397869f0e2a30f419580e10506019c2d9436582ce1c9c36486d506c9096604d8167075e029c158825d01ae217405788570fe2214c380894704fa2e8c12c848f092e19442ca868b009e08fc1f1832b18d61c942e285c3129e2d7c14186eb01111a2e5018a670d16291a12cc8570fe2104c3038bef16ae19741af88630b92170c1b48855166a105a08ac5e30fe2214c0b382cf01fe026c158827f0c4e09ac5058d3500c2018c1b28947064e066412c88630b8a04543f587e70e5e1a7c3ab832b01c21b1411a80230356076466a85751a09045642b87f110a6059c08a848f092e19442ca86fc84b315b40dd82588dfb171463b86610d1708e426e8c6a86e730f41958a6709862ea208ac4131612181c42e8b570cba0454431436590ae1fc442987270f0a1f8c61e832b05262ea42618a670dfa2d02193c16701360ac438089470e8609f40fe84970fd61fa434f876d0f162a341b980e0864305a43e4841283fb2e8c13e8ab50c1228bc24b865d0247130c50141158b7e29da029c06900560b6416b82cf1016203407f8d2f00a60b7c174880f022309ac58f8b2f0751014e034802b05b2202c16b880d059e03fc69783210352208c33a882700a609ec27e8651027607f42ca85ab022a04441d48477029a06740cc880d0fda205440c8327092e0d9411a823f0472080c0ed868b0fc61fa43c587350246130c0c5894d00f2205c39dc57d03b11cd66048983140613e435c468b847208fc11a87ed102a206463b88250ada299c091818b00f207621b2c477029a1fb440a881906561c94393872b0eca1f7c4a38771196e105419e83430a26205c5228ba10bf617d439883d51406171439b8123104a0d940c58ac700f21a2c40f4327864e30f4195823f0e6a1f8c3f489470f1627a40b4894a8e6b11dc65b84130eba1e1c27481690df90c9e39287270fbe251c65b841286430b6440582d7101a0b3c07f81a9104619d4413826d064e))))) (q (q (q (ReplayFast.packedGroup 6 0x123c47e86510aba290203cc069003a34bc00088fb0c4e09ac0548a191416265c022824d0aca19442d58bed020e02ec166807903fe07641b281cf1a8215f432188ff0522232c06c8a5e80a71cb43c587250fbe0e6430884e4803b2c8c000c00100d2344c0008069003a0b7c17482e310f603fc16c82d7108202a442f401d80560004410806905b20b5c167885f01fe0074393870d0f3e1b243f188411a5e0ac4029887b185e02ac05780ef029a03ac21c40ef81360ac440088bf11c630f4195823f087211dc2538107196e299c5e48bd70fba02f63b187091571014e4208d2f01360ac413588e5008a014c0a680bb0871021e0238a70809f16ac0f38204803b251c380806900020b5c42f82d910820b3c07f8d2f0056208404d82b1117e238c027887b04ba2ae400e87eb0fce1cbc38a8771155a30bc1418907015602bc0c680bd029a058c19480ef091e19442d583a90176101c29187db008a135404340ef900222fc471841308320fe434287db0dc217240d08bf10a2617d205ecc3d065608fc55d401d8562026c4a388411a5e200445f88e3003a0ebc617814d02c6054c38986cf01ba02f424786510b560ea4075c047017502f604d84130832181c1fc865d0b92280c19f895a803b026c3808ab9128e21046978801117e02ac00e848f0ca22f242d589130752067423b8107196e2f5c24e86950ef10076023801c809f01a400082d710be0b6442082cf01fe34bc015882101360ac413588e5008a013c3f587e70e5e1a7c3ab8053029a02ec1d485ab14e219440cc848f0e8502ee2538b9080a7189c19580db046a029c14f81ab037624542e28cd512260694119404f85ae217c16c8841059e03fc47280450152251c3808d2f01360ac400e848f0ca22f242d583a90d7e041c0cc8cb7023a29543da80790e76233a00ec9470e86104c0cc83f50c0e29c432f83a909723222000c01d05d60ba416f806900a6059c16780ff01360ac401580010fd61f8c3f487e70d3e251c3c5877101d62a340708315009e02f405d82d7009902f60b382b101361fac34f80e10fd21e2c3f1894702d1013e05382e905be0b3c07f82d905ae0c7402740bb89320eaa058c0bb0e9d000600e82e905be01a416780ff05b20b5c00083ab009b0134028c6751101013605489768003007418e82d705b20bb417482df00d2014c0b382cf01fe026c158802b009a1d9c36487850f7a03ac54680e117b6029c0588b870d820004027c051009e20ba000c33700022b1c05e405185be059c0588bdb05260bac17682e900a202a40d480ef155502c61f18c93016213a2077c69701de2d6c5d08c8281df15744ad4051909a013e313858e809b007418e82d705b20bac17682e905be01a40298167059e03fc04d82b10056251c18a804d105a20bc13582c9146e013c1f180510d9a1b443b8878709d2139c058c48f0cb2348432840518c4e2a0c546404f859e03fc13582c91432189c3f7809b0562013c0cc8209053a332409f8c7d00c21f64085836d005a07642458d46809b007417482df00d20b3c07f804d0fe602a43f8404d80d2014c16780ff003a0b7c0158947062a0ba404d82b1009a014403183e3016234bc054804701de06645388ceb16f6041c164811d0c3a062c09e852281df251c5d187010e8609f4247849704b6182430687cd0ca20b1c3a7859503b602ee2e186b88163251c04d82b1109a189c13582c70162123c32880b5965a304c14d40b182ce104c27483f50f1e187c34f8591151a304c5ca404d859e03fc16f809b128e2e8c17582ed05d20ac4026804f015206a4555819d10e6251c17582ed170e1aac3768bf103c21a3439a8497012102a66978110809f251c5d187010e8609f4247849704b61824306865114060b1c5df859503b61ae44c1404d859e03fc4a3809b10ae213434b862704d60b1c5058d35053a07ac064858118fa2d7c20b8854803b01a4029816701360ac416c82d7003a1fbc41c88350cea211c02687eb0fc61f9c39787090d3e1c543ab8c3d06562a3411f81fd033209cc027821d105d013e19580e1004608d410486c503b221140d585750b8a3354421404d82ce19d4423883510721fbc158804d0e4e1e141958293047e0dca026c1670cea211c41a88390fde026c1588701128e2e8c026882f04ba0ebc0558ab90152013c11f83e306561c94396894f0f160a0c274818d092e1a34344874f0dc61732054c09b02ce0ebc05780ab04ba2e8c15880ef0e4a253c141818d0d1a1a5455d86850af21b843a78b5f031e0682026c84702ce026c158804d047e0f8c19587290e5a1b443c580e109ce009425f80b4809b026c4a38ba3108e20d441c87ef02ce0ac410488450b8a2d5c52486610c0e191c05a84c317ae260c1ee8557047230ca00ec2d700d2014c0b382cf01fe026c15881150cea007446088ed01521fac3f187e90e5e1c2434f87150f160cac54680e114720134440825d0506195c55c404d8f2627444ea86751182201413f804d033202c2026c9470136013413e40a982ce026c15880bb01521c9c36486d4815302ec0278167059e03fc16b811513a2275433a88ed1182201404d82b1128e1e4c0548ba3033209cc0ce80b111020ebc055868d0d2a1a2437182630e4a173412c4263809e059c51c80e10d8e1b442e6878716be2cea05dc167022a19d4476880505ae) (q (ReplayFast.packedGroup 6 0xe4c4b98015027102d613580a9016a0b1a07fc27d1572096c43682c7165a189c0548d3503d501e60008003005622b406b88a9102618dc45a809b0e861e1436480ff1066057406d84e909ca029c1ee84bf114622ac2be84570c4a279c03c886d0e0e2ae207fc0d7102618dc45a82df013603ac45780ff110e097c13e87070d3a04065848a85076903fe06b88130c6e22d407588af021e026c3a1879f0fee228415c80ff0ec61d7c384894904fa2ae412d87cd10da0b2438c89a505ba06ec69588b081ff10645848a85067a22ac451857d0066115c1c9835f06d22a7c45840eb80d6221c1688851034a2f2405b811480d715d403581a7022a03fc328408f8b6a1942001c0010006020667f800100d101d605587ae80d300ac45680d700d1000e42c8001115a00ac06b80751152204c1398003091e023c443864b05a221445e488af033a03ac3f189470c96067407587e30f26124424b87f7114222945f880ef180a1b6c1fb840b1156145c2ae808081df09a42888a2881d7026c3fb88a1114a1974077865f0b8621b426f8b5f075e02ac34a408f915a000c24c88330922125c247827303321fdc45088a50572194407f88af033a067c16e87190e361a3434883fb0c8e13e42e18c2c800709cc456802b01ae204c3fb88a1114a000c443864b05a20b4c04787590eba253c38b87df0f0e2e7c5de865d01de197c2e1886d097a28045158283015613a40c681650201023e428864b0332026c3fb88a1114a2e8c209841901222c2404783f50c160cf445587e30fd21f9c3128771007e22bc0ce8a8517e20d1428986950d1a228c3a986fb08ae170c35c8ba115e2077c0b28240807f15d467340038056204c45680d701361fdc45088a500061d643b1875d0fbe1a7c3c3803f1066057465880e109d224e41f183dd01d600a432386870d4100fe34e82b904e622b40cc87f7114222940158813021e021c328859501fe22bc0ce819f10a20b7469785ab0e321c6c38f8b930d1a1a9c01f847707f61d4c32384f90ea900fe3ae87870ebe0f641a284e90766059401f40ff8aea16a42da8b93020e03fc30d87fb0a4d03fe2d485b51726041c5e482cd022208a416440878332045405b88af033e021c42840b78aea02da001c02b102622b406b827301362e8c209841901222c241fa86070c160cf44558625011e1fa43f3878b01fe000c419815d09d22bc41ee8b4280070ae445687f71142043c08a86510b2a048c457819d033e000a091c77103321fdc45088a50aea149c5e4850110a222c40fb81f5033617142fb86bb0d2a0f643a940ff867a06643fb88a1114a160403e88af033a2512047cb0911561894209860708322d5c32e80ef01fe023c45885bf10da1e0c451894f06860a0c45781ab12e9045625a84a71725035e40982b501a6339433a88b480eb0004454806919fe00ac40988ad00d2026c03a86ff0e0e1c14384894f0fbe1b3c34e878b129203fc08a886d04ba00ac40987af015e029c456809b00d203fc24c8833092e123c5d188a1114a035c14188ab0356054c4438651024616540d088af172e16d45c98107080e32dc2468a7d097205a432f87330c8e1a1a0d0cb3f19da228c53588b082d31fdc45088af172e16d45c98107080e123425c8a47068e05944a641538fee22843258b670cbe197407588b109be16fc2a480e1004a228a091c8511066228445282b90ca20b746978bc90b561c6c4578b930d22041c32384f9196e1bd208ac4991066123c3ef88a1114a189c07786070c96191c328888716be16541358d350e3e0b740f88111115e327c67680c7914622c463e80c681ff2e8c3fb88a1114a104c58486071156197c32e8625098617242e1808f1402228c2748165082d01d60158813115a01a404d87f7114209f455c825b0c12183c12f886d110e189c69a80ef0fd61f8c34f89470f261d0c5b7848f10661944505859500c2018c07f81f1022222bc6768075116203740dd8c4e82232e5c2da8601172503fe12f87f711420b743e6871881df281432e8b57115616fc53b88b081d71974091865e811f104c58483f50c0e22ac32f8b5708ae12e458688b080f31e2c34e8413161213941fa88ab09722aca034c6371169007664980de800301a40008d0b0002368c0008069003a01e416f82e905c621dc05480fe80f3000468a800111f600ac40e8cf100f221dc04788f901b302cc549408f805601a4000801d00f221dc697881d19e2189406c8235011e232c22b80eb01de19442d58bed020e101c24684b9064a0d7c1b488ff0b8a0a3c54f40ef808e1592075c1f111fa0e8c2db81a5094e1ea4102408f80d20004015881d19e2007403c887711f6036411f8239085a059c46d88bb0ffa06a447e808f075e03ac0ce8aba81d70ebc0558ab901de1bfc3ef80ea811f157411f823902ce09ec04780ef01d61f8c3f487930f162e944a68a97035a264a075c55d07ba03ac32f865d19de12f426185c30bce1a2439886d709f60d0463d40eb8aba0f7430280eb0bce1954696851881d7191c30286611a3a03aa077c55d07ba171427b80eb0b2a166c2cb865118ee264c24787e90f1632aa075cd170be5036631288fb02ce0cac4a887250e561cb4053894f12a61f7c3b8878b01d6232c2be89cf08ae23fc06c85c506be198454f84b911fa110430c89da81d7059c1ee8a970352) (ReplayFast.packedGroup 6 0x12cc17c804d0ca221f443c887b07ba16542ae84bf16e2139a193c67504110c8e43a885e841320fc417884104122b4a190c65306320c5633b800085f3189c054826b09660b2432882c719922cb460982a285e709ac58f8b2f090d0bc6201836d12ca1edc2408c2685db0294090401b8042006c1be42898fbe253c32587d3145509be059894f04de0fb414442eb8aee028c61042bd8b7616ac5ef848682770af409d88290ca60c64015846105ae0b6443385d110910b0e0518a60857b04ec15dc05d12050a3e0518d50827704ec18c86530cee00aa13dc46d005504ee18c80eb103a19dc16782d705b22044406880b09fa04ea0b8c2d9101504ee052813a803f008400f853880bb01740b8881a816302c464b417180ba05c213cc62d03760a8a0b8c2d9010203ac42489df095a011c13c824d048a01840b88105023909e60d18047009e080c10581e50b7605c405d848680bb0174139c2b70c6d09c62c8850684df253c3ef8c231559098e24c87f484c3133401f405d80ba020407582d90c6e20a4424817b095a277c096c09f0a7904ae3ef894f025a04ac517828484b3003453841398ace04e2099c3f7026509263168d78848318a46ac41a186320682114c62f1ae5088e2a78bc281ab155c06a421d889a0e6a10ac33b180907fe2b38d4e83fb069c5da41f78a9e350a0fac62f111907863168d7a83bf00b46ab41b380422d520d6c465149506860878cd882d315cc1e241638c5227f20a9c54d12662b6c62d41398a02276a092c0c500c1048e0b1823f065504563178a6c82231e4c53441018b16141a077c701128e2f7205ec46913d902e600381ce816b15ec1248ccd00c10176158805d01d60a941f04091818203d202ec2b301de0c6c04080b50c5a06ec56a805d11ae15bc01d83e5012228b46188114812300ec0dd856f03ae18b43c0861b053630c4111811480bb020456a862d03760dc40808d5d018602fc048836b07ee07b44908343022224ac2ae80bd0172181432583df04d634d402e88eb006a09d407b8ac310cd0446017893e82030dc40408ad50c5a06ec22a809106d60fdc0f68aa5124224ac1a1855d017a1d9405c864b07be09ac02f805d014e28d413a865510ce08ec2ce8bb9175902f61b8836b03da248420487590f222a24046809d04f2212459f817b024a219a05cc7df0cba16fc3c084f50e9a09bc5c18aee816b03bc18d8081017219dc49388d708d600ec088862f01220dbc1fb81011256048c05a864b07be312c4338a19017902d6235803b020224ac5ab87e30fce1d5c05a4123807611ac2d640b58f2611ac01d81011256171427b854f1a5628cc36d886704be02d41ef8295166602f2088c03b010211ac4938111018602441b785ad07ee040449581230c960f7c69a80bc8247153c2e284f716ae1f8c3f387930db61d5c695825b04be28cc4338da707bd04466ae80f5036e23aa05cc0ef010203ac49381390342048c04883f706c202e408887590f2205a40d6892081730c6c05c892107ee02040a98759035b09dc62683d0834303bc040845501220d840d6808101de115404881a1017302e43ac879102d102e627b836107ee09fc4a987df0e9a02e45a8827104c21b0c37381b2835b06b4088c60512a604444774139924e155c09c41ad8eb21e440b481a1924213bc1e8416989ee0d0c1fe8a8882a70d8419181398cf624aa091c0c31aba06dc4758b2681730fdc13f876511de1d3457c84c70171045623588eb01e203dc05f8d528223195429a41018af60fa207fc337067614d2077c0eb056620a2075c677010102d60d180b4818f154c32040bd91d611ac01d8ca701ee01841f5838e816b0a6405f87d91b1102c615983de81230acc487408f86c22be461f853a810f18b454d40818ca60c64204800080d725a45174069896a023a033c5750b6e111201fc4a70c05000e4c182f9017a2e8a000c001010201a4001802b000222b442c803f19b2221c17780d705e20bcc12f864b05be204c45487f71142229407588af00d6123c24b84910ca2165403382bb010d019e2488497033a21b404d87f71142229436487e30122036c03380a70f921d6414c874d037626a2048c16509be280c32d40678f7a1b240ce809b01b603843e48a7d193e144c4ad806716b5021e0ce864b128e03bc3468c05016101ae0cf819d05e60bc412f864b01361fdc45088a502021d643af89470ee202440b286ab02fe1a241fd874d0a1a143c15e847f16b500fe45680d7102622a43fb88a1114a0ae4035883302ba126401f88af033a067c048870104e6021a048c78509ca13a425f83dd0769021e04d89471746104c20c809117ba181c30583450d1a1bbc3a785c30d7208540f0403f83320b7c16d8a99016e15d416d8851007e276c1dd88e080d70ae445682df01ae204c454809b0fee2284452810f00d622bc043819d033e194442885ab0b7602a40238b9310da11dc08380bb04ba0bdc17a82c9029a1874291813d0316018c3558abb0da61a2406d810307f61ab436440798b762e4a034c00100f233fc0344079800222a401588ad01ae01e442c84991066123c00182df1026026c07588af016a221c12f82ef04fa21b437f8705129219442ca8ced151e031a05ac813013622b4328859501fe1c144a48ced151e22c445186230ada00cc05a886d152222ac22b83690d32))) (q (q (ReplayFast.packedGroup 6 0xebc0b680ab015e044c19587270e521cb438089470da21e2c55c8ba301c206740ad868d0d0a1df435084cb192600a2089c18b00d60b6442586771236026c0b3803f02da0b5c43482cf113e06a44918675125a231447a8809047e044a0c5c2b10c6e062a0c9c2d7031d02de24b8491081e02da0c6c195031a14620c7c63f0d621694432418b8cce0b3c1ef82d710ce0b64424809b007e19ac697891902d2059c091890f02da220c18582f282db02cc1d7416986ba121a0adc7250e4e1cb44a78701128e1e2c3d68ab9174625340c6877a8227059c04d803f075e02ac057823902261a4c64e8ab8805b00b40d180188207125c0c740ef8c7a2d2c2d2891e81770ffc1bd40ad86160a6a01fc2d901760c7c18e831b007e0fdc03580ad118a23d440482df109619dc48d809b05ae0b3c434889f0cea02a44968885035202cc12e8a91124622e45bb827d0d921b344a380ef0ee2303c53e84dd0a2617ea05dc0ad00d624bc18d8636807f02b4035891111ea202416f8319019a056c3278aa3013605a4513867705b20b5c1678221109621a444f85ab0b7602a41558885008e11dc01f810701760b94173825d09aa0b2c0c581db00c61a4c35586d3020605b40ce8ab90dfe1c1c0cb86cf050222e20b6c06b118a23d4404868d1576099c36388b882d302b4035831902b6193c48882cf113e0b6416b884b10d236742d585bb04c20aaa0adc0ad00d60b6416b82cf0ca2212c434889f096a129c1a682aa815b199c18f82b102b60c7416c82d7059e18dc21682b1019a212443383df035224840b480ad02c505a604d888304ba02cc06d86c70d921b344a787650e02251c3b8828715f22ae44d58a890356066428a851311ae00cc0ea857b0ade24ac5ce892682b70ac40ad8637121d056e1588637059e0b6442483df02460b5c43382cf07be0b64424813b808e34bc1d481a314e1044e0b387070f161a74367809b056201ac08941279a5e0ea2091c4d3007d044e357877f17460384265894d12b50446135827881d7049c61d40bd8b7e1c8205bc2150a3501ae1398038809b013402e881d05b220f40bd84ad05ae04b442d406782f612b4096404d8ca60c640158081103900e601c8067081202dc026405185060a140d881af1575013601c8653063205b401c8067009a0b64028884880cf00e415d40538aee250a028c0a506a2117201cc0390c4a2ac40264039807201340338623159500e6026857d06de019c231867700a20d3c33a8571071a00e458c8d1902d1014602882e9017a013409d80cd04da0364026806708c60f3c16b885d07b62faa028c06b00a202f40358879097e04ec43e887f10de1fcc4398167009a019c23180eb019a09b42be85c50a9e312c49e884d02221b9452482d900a612cc3f3832b0eae08d453281ab114d0446035887f18962134026806708c603ac16f820d05b220bc1d28110817b019c026867708c6154416b84b310be194469785ab014a14cc1d4406780d603ac026813b019a09b443b88f905d202cc33b82e3097e019a035c04d0c4e2b2c05e806a82231ee461340ad941a0322035c65306320002026c04d00d6194c04080ad05ae044c05bc2d9073902b618c885880d7206c026805d120612a432882d710ce0af42d585bb09d6121c2558107188d019e0c98aad00d63172026c65306420874190804d027602b433b867502220ac42ba8c9100ce0bc416b80d90166217c0ad81a5179202dc18b40679b2a019c0d28bc906aa02dc25183a8822315d41b581ed13ce19d408882d706450446033841d179102b6190804d027619dc40d867505620dac0888209024602b4486891701b22202091c23b10e102b6104856d0c460ac412182f902ce0f7425f894d0f061e3c3c2852f0eca1f7c1378ce90e5e1e4c60883c916ca198443e81230656181430380ac85f3194c16c884105ae12cc052885f0ca234bc2d5822f0752186429184f3027a1362121c653041215b431182b1117a1ffc484890710f2059c16c883f096619442ca82430b1228f430d822e84870f742ae856d0c461b7c2a081ab09ea330c38687110e26253c3c987710f161c9428b85f3148a253461e83410b86264a104c62304d606ec3d9808708361b7c2fe865082230ac46e2811105e208ec104890d01b2245a11dc8cd01b2233a104c2b1041202cc06c89150f5e30a435a42098aba241c48583dd05ae171416c885d107e34bc25986510b2a16ac60e83a90972363a088cdc50562033413f86271a6a09ac121831505b2082425982f90ca20c243218595020201844b380a506ae0104090842b0752053419e85ab064608ec19581110e4d090e15888d5121a23044768917124a059c25f855306c2315447785cb0b9e1c943c1832b09ca0e6416b83d70486123c43286f90ca218fc23b8730862b189c69a8dc5062a0b641e582d7141a21d45b18060862b2454625885f05b221045b188e482b7056c04b83ae85e30f1c43d42e381d623ea056c5e70a3210c40ce80ac809b04ec066865305be0b8c17483df009a15d418a832105e23214648836c862b0c6418a83270cee21ec33a857519220f1a193c0cd064d0c56329831485e3100c226862504d6187c28082f109521122026c653009a0c8410ec6770439013617482df019a013443883278c4e2682026c2e905be0334190831d063e0b5c16c8677064e) (ReplayFast.packedGroup 6 0x249451a8767128e3374319884503be24ca194c2e3050e249c15988b1064e242c25f803b05d224940e4848f13de26dc44c8d750c9603b407a808d083e23fc58487590eba1f7c3c3865b09c617a431943278076030c18d89b71ae90c8e143892705d21b7449243218fae28646ba42e385c62094190828789b60a1a171c1c905c619e4190c637124d0c7e17d8d2885c722c401f82d911fe12cc42241c98392249c33c866705c50c760bc803b08b203da179c66d125107260e482e9126618ca133c1a51ab507260e4826711fe0bcc422806904e503a66ba80e9136d0c5623289f684cf072420482f3108a18dc31884db056a0acc1548825116221fc0bc8267062a00ec01a847111ee03c405f831319f10c56133817901da03dc05f8471062615dc68d42f3979232f2133c0c3136e35d46da41c9862a249c174826703922f244994267862a099a0e4c315124e072431941fd9406048c2fa41c990c60724168889883930c5449382e9124a24cc17988ff039215344318b970ca216d41d482db108a1f3c0fe431b88b22bf218ac4db050e0bcc47f8825007e1c2a143c679050d0be641282e9124a034c333892885e70bcc10bc825042e332c49342178c6219e410b42f385e6218c0508d4485e7029442280a3104a2f2417982d911610bce48e82e905e6249210bc8b119a6085a179c679043a249a174c2e90cfa22c2178c403089e1092174c4db05b20b5c42288630b6225bc47f80810cd224a2173c64b130d053e057814f01b507d60fa8b3e85cb126455342e3925200e445842e1808e0bb20efc5e30a9a136c0ef41c9916200fc41282d9108a178c4998b030392317a0efc03b06a6027c0d381df00ca3464354839708b20dba15ec2b30c750aee33c8677050f199c0154273972e0d6c52c83a884cf18cc49342398142048210bc03900d624a20eac4b1069232fa075c03b0ade0752044c55f0aba33fc45a40658aee1af202ac0b3013609743ac8763129e1d94384869f17fe0a1c57c827d01ba036c075821700ca256c02a83610dd20222117c25f0c961d32112c569193105265548955029108862bb8a56824f06ac3d640df80f22142068c7650fbe25f2067c4db0ca6000423188a319fe09cc4558d1f1162188c1b585e30c86033c4578501045e16a41ad89dc819f136c329800108c609cc1b58643114633fc4558d1f1162188c40980d10e2a1a7c38480d701be033c2ca8651083608e465640df99fe347c458865301ae204c2f187f7114a06640ce812710da097406c80b305ee0bd414380df0441049e31181bb044a0742067ccff1a3e22c425f855d07ba033c60f81270b7e221c2a281bb04cd033e2ae86090c0a181c13e85190f221e643b2878b0862033c4a641278aba0f7460f85bf0a8a150427a861b0a0a14643c887990fbe1e2c32f894d05be057416382c91066304c083812681af035c5a242898aea0aec33389e718de19dc14442bb8576186428186a512690aee1a78a23139216a400986a508550a26451802b116e22b467f88b106da347c64288aa850b0bbc14442838c96300a13cc6770cce0002139c44d08a6000206fc02502ca037a137c0970b4501e62d580788003000445b426790da1bdc4b642618c4625fa121c05d103902b631480ac847f16e4596423b8072241401f882a8473026c04b88a9096620ca110cca3036908762ad820d856a18d20d8c4b3084206c44194209873e0e9c2de41f58f2e2a22091c65b0cc2084460440d1897e10b43c7876f11460dac54a8d1f129a22c40aa81650246034421841238c461fac3cd87f71142181c305847b0cb616fc50183ad0762048c28b88af0ada2bca091c54d0aba36842a040d1897e1e3c451894d1a3e22c4311816502aa2a541ee842d06d61fac3a487f7114202cc068886d02460b7c52381f5075a14041bf855d115d048e311812283eb1fac3a48661148e16fc1d685410a9a0dfa0d8c8ad0ca600ac409815d0f1e123c4b888ab091e1e3c456815d152e228c20f848f0f4e1e3c45684e909ca0f5425c896506be0da44588a9f115e15cc0038396832f00e4433867910a1065636c80f282db06e42ec4167830635d4015406b8cce01aa091c56d0376021c30d854682230d2c1d4406b80d600fc06689030cd6048c088808d012e0e74328815b0a6629641a88472822319ac48c806b0246243c334892b007e240c06681671106206c185862904d6286458f82c910763324328811102b6177451f416782ce00fc48188c3100e02cc0b680db05ca0b9c17086d107be1e1c0ca848f073a20ec274893713c10656328815b05b221240c5c0a502d3041c67e407d834a01f2091c81b188e34bc091816882b716ec691406b8cce277a01fc31900d6062c551803f00d6062c089c637125d00fe035818b05b2212c33b891b05ae21a40b382cf113e026c01f8113110a056c3b1872f0656062c03582d710d219d44968113110a0b3c44f807705b2212c33b891b0136056c3b1869f1172029c02f81bb12521d644a981ab0352248c66a85c10eba1e1c472806302ce231447a8809047217b427484e716be2f1c34b415b91ca06a4491815b12222a245458b6282b702a4472815b052209d20adc07700be06ec472867718fa0db40fa864316c5044e0c5806b05b2212c16b8869059e227c0d489230cee246c33a892d02ce026c4628809007e)) (q (ReplayFast.packedGroup 6 0x2020bac1750101105e2508080830b0614040440f88aa0202205c46b01010ffe276808087cf0f9c04043ef87de02021fec4f101010fae1f5808087db134404043e9899e0202179c671010105ee0bd808085d712b404042bd89d60202155c4610101096e254808084b311b4040418b8cf602020a9c66b0101035e22f8080819f19bc04040018cd219ec000402b81ae054c463802b066a05044788ccb10320bac50388728057229406b80cf027200aa067c8e7028223c431986370ab6033c4764153831622940a9823b8cfe02020c5c14111e20af40c541b1856618d20c5c153179d033e0a080cf11e1054e0a088f109b6054c32980010dba19f4476415391ea050447886dd0cd223b20a0c6770281035e06b88f106ae035c47884db028319e4333800081bf11940a940d781ae2c0447640d78c6e033e159867d114901e6060814a80570b5c42b400187d200ac000823b007224bc16b82cf05b2341c1ef884b12de12cc69785ab03160aaa000c3e9116a33fc2f1802b0102000445b807905a20b6c1ef8833096625bc06780a5184e27cc647842b0c3a0fd430a88ab067a28f425f835111460dac1ee8ad706760bca03cc081116e0fa445a8001005601e425981410002037c4b7407990a200041f488b5116e00ac0408cd901ae01e42518141880a033c61341018202187a06bc0010ca212bc25186a50f56035c027800f040d035e1f488b50002020401588b7019e194425184af0f561a9424788131066057404b8cff01ae050412c87070e121e2c0d88a9712e2228c455840306a2109a12cc27d1572096c43682c706121f620a0c7ab033229c40088259084e18740a043e9805618dc1f2c2b50566204a1f0cd75036e29e44db434f869e0d5419243db8af633421e8c32b186d0f362df8314879715dc53943c983023542194c33505d700ec1244221865219120a9c1a705d502061ab815307960f440408357123208841ad835107910c8600b8af68443217c11084b306410c0630a861d1aea060418088f2844324644568bd307b618641f0822107990f8636e88ce87b7028c21443cb87a202041ab88ad079616145e4867d122e24641e6cadd1225056617a85c915c21eb206ec0e101ba056455d41b584ca28ac0da80ab17a90f2e456867d0496245c48c83cd03ce013c18f81a5079621ea1ebc55b13850f362d5896f079a21021e8c08105b221044f28db312de12cc69785ab014a05a41d443cd85a622521e1c5b905910afe12f809d012a2ce423e82be82a7054c48c408186ae2464040815399962082040c081115a2f4c33e835712322c040a94393865a0c4c05f829882a722b448c83c302a60e4a1e5c2a9134e244a0a9c39703c2054c31943c3915a24641e182a910f60d9401a824906820cd41e4c913195e233a1e1c3c30c690f1619982c9020a0c4a1e1c8ad0a9a1584467803b04920e4e503887a810323ec1e18081123600fc41082d905ae210442f8d2f13ca217c0ab83a91aca0e4a075c1bb01d50f0e1ab891911f6020438e82b313310ed63788385817e01821abc631144e00e44fa432185b62102157c76512a60e12151c25315f506ce189833281df03bc44d401d897e136c06c80b305ea0bdc21a8431003a06cc1fa837108e6108a11fc32b0545087e3d88b07047d03be07788b3063e220433c8a07125503be459858d078619e449580ef04d60bec531821f17ca10141578273085216f41a8832118b6083441342af8cf20f1210fc58d073e16ec60981eb00b6087c085818f99f22692077c58d078622041e4839f07820ef42dd80ef031e304c57683b50cfe19e449580a506ae048421481790c3218544138ad1055e26741b443c98b1a0f0c5f284050cf224ac1e2827308520d4462d8632878f35d457d85b90fa90f1649580a31996209a1e1c4af09462f921ddc5b900c21a0419943b585b6211a1d9c4c317821392138c097188105b6296827080cf05b4033426184c2019a075c0eb00cd08961128066876314b45be41018a5a0402043c08700cd07b60f68066827304e403343af93b2019a1d5c52d07950e964e9806683c30784033439b92ea019a1cbca6f00cd0e4e2ea8066871f3264033438d927e019a1c0cd7700cd0926124806683ff07fc033437b8f02019a1bac3c300cd0dce228806686df287c033436d8a92019a1b4ccc700cd0d964ae806686bb26ec03341b98372019a1aac36900cd06ee0dd8066869f18ac033434d8c46019a1a3c56900cd0d062b38066867715b403343358ade019a195c62d00cd0ca62b58066864714b459841bf8a5a06fa18ac54b00cd0c3e2a2806685f3150c03342f38a82019a174c52d12650b8e29685e0854b140403342978a5a0dba10bc52d0afd077e296836c803b059400e41c9807e0132033c1c9122a077c16b83cd10c6085c0e4806712290a1e60989a483bf19fc45841c985c6072441282f9056a249a0e4c2e3039221fc15288b1055219e449341c985c60a1c49382b311620c8c469803b03be072414b80bf06260c3a0e4c2e3050e249c15988b10646234c193890b03be18a449484bf06de00ec17481c9091e26dc6ba80ed01ea023420f88ff16121d743c384e30c660f54290893283bf0b8c1438927056622c41798287124e0b8c15988b10646234c193890b06de0ba449284bf0652029c0ef88ff062a2b7448e41df85d2) (ReplayFast.packedGroup 6 0x13405082d7059e21746998892830b003416c88aa8293091418340f1801a27fc45140e980b206c2073c02f161d01662ac855500022352006c00d00b2072c0e180e701d102d61f7821680b301644da8d75001a004c0e680bf062602d40eb40598a9a18cc00440178eb23372004c6790012235c00b817900b202842544059802e240c04f801702f2016400681a71242002446b8327121e00ec0e684cb017e0c4c67c88f7060a0a34148829515d224bc681892a802f2124464800911ae003400b8149002611940788c751a69052600681a310ce0bec42481a71242002446b8327121e00ec02c8903002607340a4818519ba24bc3af8673129234ac49541cd936e35d407641858012235c193890f12060fdc0538149097e33746248430829306140e640098012030c11489b703860f7c6ba80f501da116c04f8c2a81c719f410b40098cf2078400681a71242243c05f831306e2066402c81a310ce002449786731256085c2ce8c8d03560522004c679001a002402c819903c2029c48781a71242038c48182ab1a3e07d633e892a83db0b541ef40e386c22be46678b60801319e400481ed03c2038c180800d033201644878017034e109c0fa89208013002400641f58866240a0f6c00d002603da0f0c1e1038700340e1803511ee0a620f0c9b71aea03b4009800c83670eac4254115931e1d8446b41118076102c07a40b585220cca006c00d022206dc6ba811501ea00d40e280b4822b04440db8d75017e0a440d940f19aea0f241c280f082230e4c1f081cf01d300d405ac8f706650036088803b001a0e4c0e7400d801a04444cd898f00b211bc205803b01d204540d581b703c2029c05f80b506261c8c495892118a62c820f0c3f700b2284c076892f013e212466e8759085e08bc1ef87d713f10446006811111ee0bec196803507be073c0ec82910c863584615411181d204440e6c0bf0365044608a8ce3047600340748059053a284c313892f11ae243c68f8b811255003611d863101d20454088800d0626094c1c980bf0636071408cc0ed01461092006c67d022203a419988f7006a073c14880ed001a1f041f883b9076e1942088c11104aa0f6a088c059064e119401d80e9022a0464189825307260cb405f824111e6071c076861302222c044864111811a016418c86330aaa0ba449689010222149c1fb87cb067a12c44d5864b04be1d64217874c823327146684115822a04640e783e105160cca0c0c0a312050466336831302e6045405f80ed0c2e0a840e3824b04d6186c04f80150a4e04643a8889e8233185c15081ab0496095413583190232226c168899e82330464135889705a2218208cc0590b8a09ac66a879f0f2634ac42782d31059045630b8115038a0a8208ac03511ee0f841994059837607846c481e100b207341c74059837607fc08a8087060a0cac14f81ed03020164124833b0a9a0e940cc81e1044a0f4419480170026003c0d187c101ee08c42ef83a1074e0fc453a82ab07fe04641b5863311ae2484487890310ce212404e81f486d7226c43282d5108d08c60c080f704920cec0f0822503760cac194837b04620fc41fe42318c320edc1f38429084907fe0f6818103fe0a3400980ec83ff07b40c081e1066507b60f081bb06560d9447b861b0c3a0e0400b80bf018601841bd80670b7e0ccc0618249067615340f0822507a20ca40c2817901c603a421381ff03da24aa0ffc633125e212446b83df1206243c32584bf09320f744c641ed91aa18cc62d8559024b07b41d2839b03fe0e5c043836b006a08c409244b7810205d4030419385ae04ea088c54d0c7a12dc292852b0ab2140c08888d482770b3c44d886505b2211c0c98901007e209c0ab813a832725bc259819302d2028466584c48997102c57f44c782120b2a262c0a510150f2e31884a4861f069c1e5406d80da1392140c1ab0502316418744b7854a1492217c7df0eca12fc305842f0c0a14c460c44b19936221a256c67d104d12a601d846501ed01b603684e288bb117435043d183760f42128c251191511562268c8108a91296000841a831f0bec0c78a62863718bc47b8b05136108b618d80c302ce08b2250c9470f26305224fca2112f22d9a07ec667120503ee07d80fd08f9127624f845d0ee5122e31888a9007227aa1cdc32b07351226244818288bf055422f407180e2073a240c6311a4a18da06ec2f1032900ae01580dc80ab00ac02a447f80562ec2091c02b024502de01580b688fb00ac381405180560142001c02b000511ee0158c08842b00ac10a416b805605aa099c02b026511de0158bdc82ff00ac0bf44018056100223ac02b16bd11ce0158cee88e300ac63b446d80562fc2235c02b17c511a6015898288c300ac5dd445f80562e3a22ec02b0d0d1166015873088af00ac34b445580561aaa229c02b0e9d11460158abe889b00ac55d44498056256a222caa112050e6e0dd839a88830b4440842798cf209e20fcc3dd0b8a2e6c0fc85f88873122c30f434d8b8e08dc2fc4221869a08820fecbf903f90156153805484df0a9c137423982f208e20dec59d03790a8e0c082a2886b12946c7416780b2059a161c4650585000633e8000884b136c238442389b611d20c3c4db030d108626d84b6883f136c239441b89b61a0a1f9c4db07e50fc626d83f08307136c26b40818306)))) (q (q (ReplayFast.packedGroup 6 0xbec13589bf047619b419983bb063e0b24424892f029a01cc24c80d300be07ac0318233041624840b6815b14ca10e43d2866316f1018e0cc81a50e8624843cf8a6480bf0bec13583a1074e2cb42108650808706dc15c82d110ce2e346154013802e016400480070026240c222804300be23dc41482df060a0bec1ef800100c624841c181a500e208ca031c92b125e192c12f8807118613dc2a7823b01a62d9c3f587e30fce1c244a387930db61d5c13e810308ee06743ad813280bf20a414c829b014e18bc48783f706660534314892f0c5e243c11d80010cc624ac0698b76808709ac1ef82d1002e01641908007191a010c071861b034e14a42db8866808709ac1ef8033039e068c1c1401380b2005c00480270532010c02f8bf7018a0c8400983330966061c12d405f85320c6c5b44043804e015c14c8043186e0f7c13a8382808718bc064402785f60f7c47b8409004e219c1698849073a05f402282ec804f0bec46e4017801220a4021802711ae08d4003825504960c4c12382531256219c02f81c50382071c03180171241018e4e58b20802f0c0c2ed801706a601941878297072216d461c86130c320fcc1f4829d082e04fc246405f800e009c46b824b10ce095449582350cda24bc4e58a5d1241009e003805904aa092c4338313004e24ac1818b25121e19b44978d1f0475016600480431051001e0048829000e010e02c88b480271ec400980b8805b0c0c47b831315cd001e0048043000e00b443340078376092c0d181cf000a082c0d888f7049606ec0d181cf001620a4043824b0376068c0e78005000e008c14c80a70c360cac02f834112420cd446b854d07a216ac0ad823b0cda0ccc1018a59125e05340f7822b1206034c18a834306be02ea02fc24b071d010e0dd892b068e010c1278c8c8087219c00488290086016601c82b100d624ba021c8b5005b0f4446e40178c360c3a004c01710ce002416b88b4804f09ac46e4017802e00bc0d18149004e12dc02c892b005a11940518351194a0064021806080b3093c1ed402d9206016402f81a3004e03ac00b802f02920f4c424814d001222d401c892f0102018c13a81ab0a9e0fdc27b8039125e201c4618cdd013a00b43ac8b1307be254c25c80bd19a9020602f831100c202fc09e8299030a33740d585bf0a7d016602f842d0346009c0758297005e24842d68577010614844f1840b06b20fca013c017005e068c0a483d31092053400488b500be235c02c892113c6009c49580811206098c66e4081805e002445a8039125e028c1ad81670086090430d826680b3235c00488b5007224bc02f850900b209ac0b180ad0482029c0d581bb16c6103410b84b90bfe1c8202cc50911ae00bc0d18149002e002445a8039125e017c0138059046a093c52d824d12560614033854f07ba16fc1b084f70f39016601781a3029218a40e780e70376085c02c831100c204f42ff866480b3010c2d3402d87ee097c66e809d0eb21d7458989530e9a1e1c26084bb0a6e19341bc85c708d1005e01781a30292005c02c8849013e011c1da80f7005a0e245b14017801222d40408275035606ec46b805f06c210b400488b501022d8c2a6802f004e0214481842501ea03dc053809f055e005c424408580be0d845b1854d005e0a3c05180ed014e0214157873e810300bc0d1814900be10b403080bf194e04640134059801222d401c892f00b2090413581a080b3017c21681a301d60a5c0178009116a09340218b6301062bec05a83d5070e05840168181135a3372013c027010205d4045402780be009c02c8039011e03d4076811104b20aac04688d7120624bc120831100ce186c00a8299175e004c0d581b707da031c0c2892105e60ec4294408f817e022a02cc02700b2329c045c5af00c1016601380cd0556016419581bb02620134540806783760cac02f842d04820c4430d829900ce0e1202cc40b01d1009e013840b01160acc04780590c71023e1598057074a0e3462d8634811706c412c80b50816096446b8039125e0aac481808b014e058c6b08c2b07bd022e12681a5039e06ac4f1892b0aae017c1b083f7100e230c57c808f055e1dbc3b585c10e7e1d643ab85390c1a13fc04280ed02c6358404683df10922c245eb849508a203ec0454085849a0394021802d010a0cf46be4027849a018c02f80cd018603dc053808d019e278c0d283a5039e07640d5854d0aee15d407888c30146240c04f88d712560fdc047804310920d842e08085055e0f5439f875906fa2c245eb8027092a1172078cdbb01e1033e06781b1837609d2067c0cf016b093405a40cf8c6200e4529805f01ee18c401c842d052e06c4067808d049a070c0518990838710cc0638199188506c61f5857d0729033e06788d8816b2d8c021808507d602d20c2c629062219920b3c35b034e0062061c035010203d202fc185036218bc061800d0386221c1358a7b02c634d402f83090376018401a8167045a03d413d88b500b218ca0e1c1b10186003415c82d119b236bc42841b1818606c44f88daf106106c631780c314f60c2469a8061006a058c006816701ea09ec252840e830b003445582d7030a003445582cf1126058c05f826b04820c2c42e8b1f0fb2010c0d183cf0416027c5978d31077e0ea2041c723010614820c2c185107e244400688ab019a) (q (ReplayFast.packedGroup 6 0x1d2a06ec64717f901a60348366815300b4503880e80d7253c3ef82650cba06ac1e6402d805a20a450b802d1052009c50e402d80d6204c256806b015200b436e8816805b204c016867d1602209a054c06b102619f44138add104501ae167881105ae004c013882b06160b64054880a805b00b40354027804e033e01c86310ca60c64252402785ae360c1218013019e16ac12d8d9f0752090c202825b01ba309401340dd857a090c21a817081af2f2400940cf84b61942064c5fb042617ca063c577034a3342062c2ff098d030e4448cdc817f13dc5db8baa80ab026c25f83f701b202cc595825d00aa2a4417b8b770ed61da413e841517ae11dc5d181650ee21f9428981fc817b130409740b9861a199205ac1bb06e502b60ae809905ca306c06d408f8d1211aa044c0890cf22122045c4f706860d14099408994120034665880a80d31ce423f4063800219b449686791602002202cc23b0cda003413582fb07a219f418f8a6300b2269404480630026304c1d083a70b522e5c281842100d2293416d81b2811319e400483d10cfa0ba4319406985f609ac53180590c5e2c9421c810a80c72f24125826b05f6298c02c8b15066604dc085401d803a13a2029c4bd18c5007623c84e6802f1244208400b88220fec1fc847c800f0bac5e44005800e002c002801711460074034808b0142332c40b401d91a2007415a82a9102e00de0068870803b19f44d388d4802f005c005801d000202b4459800715ba22ba00ec017000e002c009867d003a02b4031896f017e12cc029861d15ba21f46658b011046119401b836480f708f45214063815a028405e80130cfa018c050896f0b7a163418f807b056a110203dc2d1134e225a031c2d101de25ba00eca07000d005e003800b03aa005c6658812802f0d240ea86370742005c588839f096625bc1e0801d065e0c0c086811c803b029421480630241005e5888a63063e09ac17d8286800f002c0028013011e01ec45a88d7011220a400b801d000e01a4056c0a50115007625980a51371001e0098921033e20a411d866d000224bc259890f000e0f7c056896f07420d2405a80b9058e0b2451e8c1301863324046823f1106007455c40c3869210ac3e186190c2a0da200ec6ff0e0e1d94367878b003902e605287b0816b0b7c17d80d9110502b6336892f047612cc4b785bd0b1a0c7c44180ad05be0362056c2c70c3a0294029c3510851001e4b680071105005e46e88d7047619b4000892b125e201c46180591106005c029892080f7023c00580050026022433c87f71142228c67f88130052118c3338289116e22bc1ab801713da21b200bc5c5139634ac27b81f70a9e08f411b81f30f221e6c3ca83d912a61f7c04087bf153e048c23d807b0976005a047c0050112023c004805e811f09b44c440898576002c25980050586235a005c0051152232c044800b12060aec1364089915219e44ca40178b8a0d8c39e8739002e28842fa806f07b2115c17b8470802f16642cf889d18c6114a002c005002e22a467b808880b3016417d826b07890226481867d0c76240200bc8a919ee240c005c00b056a2072005c00d055221da002c005001608ec33c84b30026005c02f8009056a022431789b3088102260048371083e36ec05281bb065630d44c0405f9a4a2c444144017896635ac0bc80a1001a046c4e68db480170014259808f0016005c63f84670159005e40983e5116a199c45b80d3014a035c215400b80260cf41ad88af0112167400b87910f2a254c3df800b0356017c6b588ab15520dd40dd8adf1169017e5b583e500be06ec45a85c51689002e1ad88af0112002c05284b30642303405a881307ca22d43338c8f067622dc35a8ce0816b08d425980b51592037461a80f70c2a1ed414d40b595ea0aaa047c0011165005e044859d0169001605c808f014a25bc1b886790966005c1398004817f0b44077408b896609ca00bc4b3077a0f043e1842b0472022a002c3710cfa082433c84b30b7a005c214842b0806107c11c81790236082410f800514ea03b200bc5890b1a0dc433c866d09660044090811f047205bc4d7832f0662005c0868b4d063e185c30e8c3512e6107c22381df06b902f6240880e8177002444140b98002050405688b2816b067c28f40ad8dba22d2047c23b031622cc1ab863b1169022e201841e810f0bf4164408583722b62040c15505ee0202041c403069d0206057812b098604d2039c09f09e5005e0a184888027004c4268a07002d01c6154863a80db17d403685f280b30c7c1358331135e089c0c7401380b2004c31b8016805b06ec19a802c80db01bc0bf406b865606ec1cb829a80bf06ac51881ba80b3005c4ff8850808712f43248293169e01b41d9816a8027005c15a80128053118c11040278946293a00bc8670cce065c4344013801a2032004c0590cda00044978009000e005c02c80130086240c495805f004e0ccc03180091052004c0db8059135e212404b814d0476034c00380170052243c035826b119101ae31781a3063601cc1288233020100a600981ab002e001c00488291186347c25f88d70e4624842a78a6503121e8436387830fca038465883991756324c014864708b9018e30e861508062b3c14e405f836e010c4818027137e2dcc4334043800220a404d8409036e06ac495804307be) (ReplayFast.packedGroup 6 0x4140a682cc80e701cc4114117808a0472087c4b9014e0dba050c0a105e103663ef8765016612fc06c84310b7e32ea06cc765129e02cc25f80d905022b32068c0d10d8d033e2218147019d012e02581368057025c015410b821e042a044c1170111047608e8088823f047c044411b82360222022c0450111011e023808880830104044409f813e0222052c0a5011104860be8088823305e4044411589660222025c04b0111041e25a8088820b041c04440fd820a0222079c6530835033e32981828173194c17140b58c1604ca02ac2a700a902c617a896a80cb05840d0401787f2005a02cc2f70255015e0d380648033006467b404d8392006201fc5a914a1009e0c5810c800f12bc0d2400585ae0b640448005009a016401c8631007e12cc003896f00ae062405a400785ae013402c8039000a18c416c8089004e000409d8319000e0b3c10e8896809b001416c8089059e0b5c0268163027e0ea42538667007e02c402bc0a502d100fe00c803f13fe20a2026c96f003200fc4ff86671051001616c8089059e0b5c0028057008a02c4026816702c6068c0a1404d85b202246bf82d705b2022400281770259001616780b1019a0b6404482d7000a02e40cb8163061a25bc026805881730b6404482d7019e041c05c40cf85b2022400282d7019a0b24474830d00b2013418b8192816f19b467a8058812310b41b8803b022a334418981730121019e000810c8033340400c8da300c6061a00cc2d700320434067866900b10066079881d01fa019c31885e3023221dc05b809f005e04c4023814900320ed41e9812f02e21f041c38216823309fc16782d91122022404f802f0262011c0c785ef003206fc0d1832080cf03f4079881d11fa033c02c806710ee0464156810c823304641a380e680cf06ec0ba806682230edc1f840fd92060c6424540f3819e016407e88fd019e0164334810d056e269a067c2d7016e00e406780f30316043417589a7074503ce159803881cb19b402c4073801a21f2018c031032901c6090808880d7129c044405d8c2a1864325806a806f0aa401b4049867e11f2002c26b0c36027c03880e505760514002840902ae012402e80f30cfa054418786370c660aa4498405d82ae0514135843e809309ac0ab80e5028a0014204807100e6027c02483a905d6054c5cb80590316044411d88af07ae01720abc145057622d40ab823a82bf091c1994157813e01c40a282bb116a19b402c80f301ca0014135861b02ae00c433e810d061e0c7419980ed1242032c4e6890f046a029c0cf859d03b6045c25f803d146a07ec379876e82af0aec038809f028a22d407980e5000a10240a8c02f066603b407b8313018210920a2c2d701c903ce2dc82c1180d0396023809f00e2045c16285ef034604c4072407182f209ac038886d05762c6a038c07105ae055c05cc189075101c61e981e90c3605442c985a502be05dc0bc809f04d6185c066802f021a06e41bd831505f235ac1b6833b01720164026805d028a01c445140b9817210dc21d80f282bf0f4c0f4861b02a2164c0bc826b02f6016433386690b52058c0db888302be21b20dbc10d05ae271c45a418f8262063a0bdc17b0ca60aec1e981e90c3605442c981790b4a106a0afc4c910f905461e9817b02f2174c2eb82bb08350176436805d10ed051601c88b48227182c285841481eb00e413c40c3897e171466e80c302be1d643ae81510fbe1e1c60c8a4917b20bd423d40cb939a0b2c0a280ca81430284044405980b203d205ac163075100ae0a780e900563254224407782ca3254070406385ae0b6c002808880b3281c44280b500ee016444f8063066a0b440b0838e80ef06dc41580b5022622dc01f8905094a01dc56541b78576221400684a5022502de16c8088816b22140e080b512462364442855f036e0c6410680b6836f0f2c08940b5816a221403181b70383050400441b7916e18c416c808905ae001a031c063110902d605a88848227221408981b7001a0d5c45b82b3125d06de089882b05621882089c3570225001e252800681d303a42fa820f04221eb20acc15902fe17ea009c161002502260448833036e27fc42441b78cf218c441980390cce212a0d9c6cb01c106c60df81d6816f22dc006882a81270fec049841280172e9428f89a30a36166c05b84fb0015031e0ae89711836168a009c0c70025039e0738012800b07c400241498292004a0d4c2330025001e0038012834b367c00941a38fb2004a0d0c3c70025065e58e801283270b84009416982d2004a0c7cb170025056e0ad801280fb01f4009412d825a004a09cc139002506266978012809f013c009415782ae004a0c3c1a9002506164ed801283032f9c009417584ea004a0b8cb63002505be0f88c12808b0114009416d8402004a0b3c1e70025058e2d58012808f011c00941618496004a0a6c1f103d5050e10380128097012c009413f8b76004a09ec205002504de1058012826b16dc00941318346004a097c24d0025046612780128223240411d871d039222ca086c111104e0434665892a822304344958193116600345038880821b19e445986310072343a080cd4914c903ee02d81731ad103d60a0892e81e3079400940c3893212fc06140ef839e074401d821681d70b4c44540e98432086c3d640e58406004a071c355066a))) (q (q (ReplayFast.packedGroup 6 0x1f7c040893b00a611a200ec15300ba04342e28003009a047400588290176240c40388c302c201cc00f809902ba153c1538177033a007200fc1530b8a20a400180090176201c461807300be026c12e805502ee243c0cc819d0096007c1ef804f1ae200862438105080e123432884d5022e0484197806101e20b2a00ec499003a2dbc20c8ba308da022c3d389530d3e1c543dd802a803b153c27b87590ec61d7c3ae89530d3e1dc43c3893b0039007e0a985c500e6153c27b864b0506007c3f187e7092e1b6c3ab80b4803f054c2e280730a9e13dc32582830fc61f9c4a386db0eae0522005c019028201cc00f834300420dc40a9804d023a230c05d867d021a04ec1ee800b09322a1c3af875d0e8a1dc43c3837717c22a5465484e909c60d9c09481568017054c1b8804d023a19f4001816102320ccc00581190b720bf404f804500ca0444038400b8006058408c833305be0f740a983710cfa04ec40388c300e60d0c1ef803500460dfc39f87410e2e1f7c4a38793173e0b9c19c80dd177a28a4023819d0015011e51481530c96000c03982bf020611f201ac09f008e050a010c02100330064481402182a6013408e86790069005e03984f70686154c0a985c507ba311419b802101aa165c2cd864b02020a0c0d787e3128e09a400b847c806b01cc00f83430aa613dc0a9804d023a000c0b0837101760174086821707ba00d404e8499150e286c3af80231292257a01ac00d02c204641998175004600d41bf85b90e7e0f7c3ef80b680bb054c026867d0239007e0a9804d00ee000c02e801f02a6013408e8161066a039a02ec2bb1205007e0a9804d00ee054c026811d001a000c0b0817b00e600ec00f846f131e230c40380bb07ee12fc061825d017e0464325833307be05d42dc838b02f9007e15d8153009a047402e8499000602740b0817b0bc601cc46188070176030c487801f0332067407781ab14ca1e7c3d287a1128e1e2c3f28abd01262f840478b56803f054c026811d00ba000c0bd8089003e165416983df011a03ec1e480610b7203c41658651090a042a046c1610301007e03984f702a6171467682230f221e544a987df0f7e2a7c07f801f1942014c510836307b20f8c065405d823a046403b803b00b90226001854d02c2039a03dc14111ad01de4c488d680870544033400380ce05440a0812d0006054c01c803d84760472001c9030006235c03383dd02a600f403983430bc604ec4618039023a1674021819f037a20a462887990f2a0b6c08c85c90b861d1c34e878b0f7e0ddc1bf801700f6008c02e8425085a0d9c36b873709862f6422c405d813e03da01ec06700e6054c481859d0006235c3ad8039023a1e543df8b9b0475000e16d81530072047411d812d007a000c0a080439206033422288071186019c0a980d300e6067c2ce80bb001201fc37f87070e0a253c3ef86cf0d3a25243b88ba30a3201dc07484610c0a11ca001c03d028201cc033854f0a9a054c06980cd033e0dc401c859d1186201c48184450176002403f80550dfe1c1c382869b121e253c3ef86cf0d3a1e2c4a4877106aa040c089805d0a3a0cf40018089011a17dc1ea84e10189000e02180950bd20f8c32d86610c8e0bd417b8002812b2e8c2fb84e70b92170c0b2845e811b16fc32c812706d902262618237047a17ac4c9817108f607742c34043847a17c42f584e702aa048a01ec18906e2054c01c811d007a02f419a810f001a098408c803b100e240c48783f7097e02240a984bf00e6067c033859d011a025407680a7139a28d408d87670eca1da42478793029a1e0c3f2804302f102f6039819f02a6019c2ce81f70b8a13dc67689cb07c60f643c882370eca254c3ef8a9f003e03fc029847101960d8c25f8c19017a048a065c7370e7a116422b864709862eaa01ec06700e615342a7810f031201cc033854f02a600e408e800d04c2046401d89030176243c12e84bf07ee062c01e82770113027c07680a7139a28d408d8767091e315a01ec19f0b3a09f446e808d01da029c4e680cb146a046c04481db0ede1d94247803d0de61e0c27185f103f5062e25f8039023a046437f8765146a029c04f80ec821f0d540878189828220a2087c42d02a600e408e898f012200ec359405d8fbe253c17782e714560174087414d892e16840a6418788b211aa0c1c903121e095c225834e82fb0114151401d81b602ac226868d00ee0f8c00e847e82f719f40864179842a14620bbc54f09ee2ae4383870515221a744a4810317462e945c58452810b00ec19a899b09523294189808482a703940a9407f8176017c2228ab8805f00bc03f81d882eb28940d84171889211520b6c1470c6502f630380bc82a700140a98bcc82d3107c61341578dae1ce423f80c882a704740a8cadd00e505361a284a08293022c20c414780e6156c086411d828222d2039c073000a22ba039c6791242332c08e8072809704fc025411d8cf2281c4904117820a045c08e85b9028b05b4165404981361eec3de87df128e1d0c02989e90832066c0244143823201c4076808900d629d207ec3c301fa0182007c143001e04f209dcc5b021a24842ae88d6826f011c04f8070810b02146ba40e3822a1942041c44b01c6020a099c2b315bd04be2258082818b2e641c8405b874e016c0a680c4825b1024031412b874e) (ReplayFast.packedGroup 6 0x243c06188dd0062009c01a401d800e10b401040138026001a00dc045000f08ec00380e480330024007c0150cfa002e580810c800f001c0048007005a05ec00a855501a618d2003c00700be05ec00f800f05b6002c02b801a801f003c00c80270062237200cc00b088a240c328848f1ae20064015801d067a066420c896100fd007e4cc8014801f002c0178051001e01ac00f4007801610240318051000e00bc251801e806f018c01f403399ea0052010c00b121e008404840318042005408283a70016016c189803303a606fc0b78bca801f04c4005813f001d007e00c83a8802b050400a8009002a007c00a8ccb0059007e02e803b0095006e00f81310035008e17e815e802b00dc00a88dd00a9005601b805505b6010c00a8d71004600c200ac651004e04140108039002a004408f4031807a00c2007c00f003500de01b81330c6d00de31b867d00be043401b803d008d00de36e803680d3101c0f1817301821354084814a80cf04ac082808680cb0454050403f822a0142001c03f00050176092800280b301f400140138026000a02bc1350005015609c800280a3035c001404d8352000a025c3a50005011e1878002808b037c00140438682000a01ec2a5000500e61d78002806b015c001403195d6000a017c185000500ae50a80028053255c00140279872000a011c5a9000500860d38002803f0d4c001401d8a4a000a00dc52b000500662818002801f0d2c001400b8aee000e0a98043003e00a40018043001e0022001c043003a002c0158003001f054c0218679003d000e007804302a6007c013801d000605840fa8001003220a400d88d7042e347c12b890f089e028c017401b808600644148043004e266c00d80a30061006e20181ac803301cc00781530086007c0fa854f003a201c00c815d054e025c01a890f00360f7c01088d700461b1c37f87830f7609c455c8cb112722e6c055819d0b2e11f201ac153003a006425f826f01660342010c37100860a9c00e801902ba01cc0018153003e07d42a785c502c2201c01c842d006a1bfc38289530fbe1dc454f805306c61ce423f802109860bdc05780590d6d00d622584030032010c04b82a700062ae40cc804f1076309a007c00f0057010c0a08882801f01cc00c80eb0282054c021801f0006009c00e81610cfa001c0158829014602141f8803514b2056c2438167001d00d60a98043003e000c008818f00c900ae0a98043003a0064066815d054e025c015890f097e09bc05980c70d8e2ddc24780d907ea0cd40b4402b8032010c04b82a7003a05740668153003e07d433e880700e610b4097804d02760f7401186c70dfe1e0c3dd80db01c2053c55c8939196202ac012819d140611f42cb85f2804700740a98043003e000c0fa83dd0032025c153815d02c2201c01c894f00462a5c0d9878f0f12009438480810ee22ae40ac81990b2a013c41d865080471f7c4a7801d07ba006404b82a702ba054c247849b092619442ca802b0d921b3436887010ee21e1c55c85f3129a008c32c80748057253c00e83dd0032025c153815d02a6097403980430072009c00180db01c2053c0558025042a05643e38709006a2ae200dc2d30033054c00c801f003200740a98631000203ca00cc019003600a633c88c28033006402186790011006e33e816c8033010c00c86791105006601580430032000c02280670096011c2ca8153003a034c014801b0282201a014c15305de097c00e8b67093e1fac1f1871500a1006e0018043003201140a982ef0056019c00e80d312da012c0238163027e165403980cd0632009c014804d07ba015439f87830f221eec064801b0fd61c5401e401b82a600741ee85f30b8617ec064802700062e7c19c801b02fe127464a83ad19e501560a982ef0c96000c4a787170fbe09945158bbd05ce037405584b9075212ac07c8c0103222ce2026c31900ed00a601481828097054c00e80d300e6153c2ae807b0052220c4b68083121d011e02180e30031011608a83df028219440ad80a5022e04141978145023d00f6132818d0369006e00e800309d203242fd816502fe006c3fc4035833a32743478400805700ac006802c805700d401e802b015100f633e8035028e009c4e18876806b062400c802b822a000c08c813680330064013c06702a20074204800a804701cc0ce8153193a1a2423e847f0b8603745d085f300de11aa010c00302a601cc27b85c5127601b200fc03902390076002803d00e62b7401340178906033c21e400b801603d40a9400b82a6013408e800302c2002c03988c3100e240c05d80091052005c33e810d003a0d0c2ae896300be026c12e8055121e007c2478491092e008c01583df0042066402282dd0b8600d2010c04b009e0082022c0730006314416e8597006b1c7c23a402b87ba2e7c14182e71406137c01280e1167a0dfa011c09b0fd61f8c38489470f2611dc65a401f82a601cc02a809b07ba15741a18003150a286c3ac87630ebe1d74012894f0fbe02043a287710f0e05641bb85e500d1007646b8153009a047419a80030262058466f40179206002c41480090176201c4618153009a000c039805d021a171400e83dd12c603542cb805f0136007c23a871f05ba054c1778016803f01cc0a985c507ba03542cb859b0686153c27b841914361d643b1802512a6)) (q (ReplayFast.packedGroup 4 0xcc00d83df0f8a008c3c580b91956000c25c801704a6010457d4017823216e407e8061058a01e2009c0150232001c46b8d1f121e17143288595004e2e6c20387bb0fbe00cc1ef810500d2123418984b9111e0cca008c00d002a015c0b08131027a0c8c6c44009801e002400a8007001e235c009817b1052102422280d300220b6c2ab85c51186201c00b848f1ae2160402481f8802f00540078883000e235c009817b1052102422280d300220b6c2118d1f121e077c3288595004e2e6c20387bb050a0f7c03386170649004600a800711ae0f742ab85c5100e0c64028848f0022057405682e516ba06cc3c18025129e1f7c05d80af002d00460288d7102c204c402c80110099005e058817e802700640098015000e05ec00f88d71206347c00e890f04ae01940f680a3002a113c00381df05e203ec1e4883b002e018430b8b4c803f0054003801f1b76232a00fc063003b015c0988028803700542e2805307ba2e6c2fc834d0b3e166411e818708e1004e00a805f000e004c00d882911ae240c441815d02f6347c12b8063002a001c46b8d1f121e01440b08131091e20ec54b804f00b21e0c1ef841d0509006e02f8636802705ec00980371205004e00a805f1331001e33c823b000e003407280150026003c0bd88830036240c4618807003a) (ReplayFast.packedGroup 2 0x50002000c08e4001802a000400540038cf208ec072800f02f60024006801111060b6c00a80cd000e235c1ee85570b8a201c18c8013091e000c3f487e70f161dc42748cab0bf20d34261823d02d5000e00a80070bc6004c08383f11ae2123c08c88d71a3e243c2ab88c3100e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h66 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3925,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1112,Z2086,(R u128 Z2894 128)⟩,⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1358,(R u101 Z2304 101),(R u128 Z3309 128)⟩,⟨⟨(R Z621 u5 5),Z4136,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1584,(R u121 Z2516 121),Z3564⟩,⟨Z801,Z1846,Z2700,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),Z2161,(R u121 Z3026 121)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R Z1392 u92 92),(R u126 Z2358 126),Z3351⟩,⟨⟨(R Z704 u94 94),Z4155,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1611,Z2573,Z3610⟩,⟨(R (R Z887 u2 2) u20 20),(R u101 Z1892 101),Z2772,Z3787⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3973,(R u66 Z284 66),(R u66 Z284 66)⟩,(R Z1203 u20 20),Z2219,Z3086⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1485,Z2389,Z3425⟩,⟨(R u71 Z745 71),Z1724,Z2641,Z3653⟩,⟨(R u84 Z997 84),(R u101 Z1941 101),Z2807,Z3829⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4011,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2262,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z572 u44 44),Z4117,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1554,Z2444,Z3488⟩,⟨Z774,Z1773,Z2664,Z3713⟩,⟨(R Z1044 u5 5),Z2030,Z2857,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3937,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R Z1127 u94 94),Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4051,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1366 u59 59),(R u101 Z2317 101),Z3319⟩,⟨⟨Z641,Z4141,Z641,Z641⟩,Z1591,Z2541,Z3570⟩,⟨Z808,Z1858,(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3957,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨⟨Z494,Z4070,Z494,Z494⟩,(R u26 Z1398 26),(R u126 Z2367 126),Z3382⟩,⟨⟨(R u7 Z714 7),Z4161,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1620 30),(R Z2592 u122 122),Z3616⟩,⟨(R u66 Z909 66),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u126 Z2784 126),Z3795⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3977,(R u66 Z291 66),(R u66 Z291 66)⟩,(R u84 Z1215 84),Z2250,(R u57 Z3117 57)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4104,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R (R Z1496 u94 94) u125 125),Z2406,Z3433⟩,⟨(R u71 Z751 71),Z1749,Z2645,Z3660⟩,⟨(R u84 Z1006 84),(R u37 (R u7 Z1973 7) 37),Z2815,Z3833⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4016,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1254 57),Z2266,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,Z1560,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨Z778,Z1799,(R u84 Z2680 84),Z3719⟩,⟨Z1064,Z2054,Z2865,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3944,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u7 Z1137 7),(R (R Z2138 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z444,Z4056,Z444,Z444⟩,Z1384,Z2330,Z3324⟩,⟨⟨Z679,Z4146,Z679,Z679⟩,Z1597,Z2551,Z3577⟩,⟨(R u1 Z823 1),Z1867,(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3964,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u71 Z1175 71),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R u26 Z1406 26),Z2373,Z3388⟩,⟨(R u7 Z723 7),(R u128 Z1652 128),Z2606,Z3620⟩,⟨Z935,(R u37 Z1913 37),(R u126 Z2794 126),Z3806⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,Z2254,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,(R u30 (R u26 Z1505 26) 30),Z2418,Z3439⟩,⟨Z762,(R u66 Z1753 66),Z2649,Z3666⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2829,Z3840⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u26 Z1291 26),Z2270,(R u128 Z3298 128)⟩,⟨⟨(R Z595 u92 92),Z4126,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1568,(R u128 Z2478 128),Z3524⟩,⟨Z788,Z1818,(R u84 Z2686 84),Z3733⟩,⟨Z1076,Z2058,Z2878,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3949,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u7 Z1148 7),(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z453,Z4060,Z453,Z453⟩,(R Z1388 u92 92),Z2342,Z3331⟩,⟨⟨Z700,Z4150,Z700,Z700⟩,Z1606,(R Z2563 u58 58),Z3601⟩,⟨Z864,(R u37 Z1876 37),Z2757,Z3782⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3969,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1191,Z2205,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z514,Z4082,Z514,Z514⟩,Z1447,Z2382,Z3405⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3645⟩,⟨(R u84 Z950 84),(R u101 Z1934 101),Z2798,Z3825⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1232,Z2258,Z3231⟩,⟨⟨(R Z568 u44 44),Z4113,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u30 (R u26 Z1512 26) 30),Z2433,Z3460⟩,⟨Z769,(R u66 Z1757 66),Z2655,Z3707⟩,⟨(R (R u84 Z1022 84) u92 92),Z2025,Z2850,Z3866⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u26 Z1302 26),(R u37 Z2278 37),(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,Z1574,(R u57 Z2493 57),Z3546⟩,⟨Z796,(R Z1840 u44 44),(R u84 Z2691 84),Z3749⟩,⟨(R u30 Z1091 30),(R u57 Z2070 57),(R Z2884 u64 64),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3927,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1123 u94 94),(R u121 Z2093 121),Z2908⟩,⟨⟨(R u71 Z370 71),Z4047,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1363 u59 59),(R u101 Z2307 101),(R u128 Z3315 128)⟩,⟨⟨(R Z623 u5 5),Z4137,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1585,(R u121 Z2519 121),Z3566⟩,⟨Z802,Z1852,(R u37 Z2703 37),Z3758⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R u66 Z481 66),Z4067,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1393,(R u126 Z2361 126),Z3352⟩,⟨⟨Z705,Z4157,Z705,Z705⟩,Z1612,(R Z2588 u122 122),Z3613⟩,⟨(R u84 (R u66 Z902 66) 84),(R u101 Z1895 101),(R Z2778 u62 62),Z3789⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3974,(R u66 Z285 66),(R u66 Z285 66)⟩,(R Z1205 u20 20),Z2220,(R u128 Z3095 128)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1487,Z2392,Z3427⟩,⟨(R u71 Z746 71),Z1726,Z2642,Z3654⟩,⟨(R u84 Z999 84),Z1958,Z2808,Z3830⟩⟩,⟨⟨⟨Z334,Z4012,Z334,Z334⟩,(R u57 (R u26 Z1245 26) 57),Z2263,(R u128 Z3246 128)⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,Z1557,(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨Z775,Z1787,(R Z2671 u20 20),Z3715⟩,⟨(R Z1046 u5 5),Z2031,Z2859,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3939,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R Z1128 u94 94),Z2122,(R u57 Z2926 57)⟩,⟨⟨Z410,Z4053,Z410,Z410⟩,Z1378,(R u101 Z2320 101),Z3321⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4142,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1592,Z2544,Z3572⟩,⟨Z809,Z1861,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3959,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,Z1400,Z2368,Z3384⟩,⟨⟨(R u7 Z716 7),Z4162,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1631 u64 64),(R Z2593 u122 122),Z3617⟩,⟨Z917,(R u37 Z1907 37),(R u126 Z2788 126),Z3801⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,(R u84 Z1219 84),Z2251,(R u57 Z3118 57)⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4105,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R (R Z1497 u94 94) u125 125),Z2408,Z3434⟩,⟨Z754,Z1750,Z2646,Z3661⟩,⟨(R u84 Z1008 84),(R u37 (R u7 Z1974 7) 37),Z2817,Z3835⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1274 121),Z2267,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z581,Z4123,Z581,Z581⟩,Z1562,(R u128 Z2467 128),Z3506⟩,⟨Z779,(R (R Z1813 u67 67) u97 97),Z2681,Z3721⟩,⟨(R (R Z1072 u69 69) u81 81),Z2055,Z2866,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3945,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z447,Z4057,Z447,Z447⟩,Z1385,Z2333,Z3325⟩,⟨⟨Z687,Z4147,Z687,Z687⟩,Z1598,Z2557,Z3578⟩,⟨(R u1 Z825 1),Z1868,(R Z2748 u125 125),Z3776⟩⟩,⟨⟨⟨(R u84 (R u66 Z183 66) 84),Z3965,(R u84 (R u66 Z183 66) 84),(R u84 (R u66 Z183 66) 84)⟩,Z1177,(R (R Z2194 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,(R u26 Z1407 26),(R u126 Z2374 126),Z3390⟩,⟨(R u7 Z725 7),(R (R Z1653 u92 92) u94 94),Z2613,Z3632⟩,⟨(R Z938 u20 20),Z1931,Z2795,Z3810⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4003,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1225 84),Z2255,Z3211⟩,⟨⟨Z552,Z4109,Z552,Z552⟩,(R u30 (R u26 Z1506 26) 30),Z2420,Z3443⟩,⟨Z764,(R u66 Z1754 66),Z2650,Z3670⟩,⟨(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),Z2836,Z3841⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 (R u26 Z1293 26) 30),Z2274,(R u128 Z3299 128)⟩,⟨⟨(R Z596 u92 92),Z4127,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1569,(R u128 Z2481 128),Z3534⟩,⟨Z790,Z1822,Z2687,Z3742⟩,⟨(R u30 Z1078 30),Z2061,(R Z2880 u64 64),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),Z2144,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z456 26),Z4061,(R u26 Z456 26),(R u26 Z456 26)⟩,(R Z1389 u92 92),Z2344,Z3333⟩,⟨⟨(R Z701 u94 94),Z4152,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1607 30),(R Z2565 u58 58),Z3602⟩,⟨(R u26 Z869 26),(R u37 (R Z1888 u5 5) 37),Z2765,Z3783⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3970,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1197,Z2214,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R u30 Z1449 30),Z2383,Z3410⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3647⟩,⟨(R u84 Z952 84),(R u101 Z1936 101),(R u126 Z2799 126),Z3826⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,Z2259,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z569 u44 44),Z4114,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u30 (R u26 Z1517 26) 30),Z2435,Z3467⟩,⟨Z770,(R u66 Z1758 66),Z2658,Z3708⟩,⟨Z1023,Z2026,Z2853,Z3868⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 (R u26 Z1305 26) 30),(R u37 Z2281 37),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z605,Z4133,Z605,Z605⟩,Z1580,(R u57 Z2497 57),Z3547⟩,⟨Z797,(R Z1842 u44 44),(R u84 Z2692 84),Z3752⟩,⟨Z1099,(R u57 Z2074 57),(R Z2885 u64 64),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3931,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R Z1124 u94 94),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z386,Z4049,Z386,Z386⟩,(R Z1364 u59 59),(R u101 Z2311 101),Z3317⟩,⟨⟨Z628,Z4139,Z628,Z628⟩,Z1586,(R u121 Z2525 121),Z3568⟩,⟨Z803,Z1853,(R u37 Z2712 37),Z3759⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u121 Z3028 121)⟩,⟨⟨(R u66 Z484 66),Z4068,(R u66 Z484 66),(R u66 Z484 66)⟩,(R u26 Z1395 26),Z2362,Z3353⟩,⟨⟨(R u7 Z710 7),Z4158,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1614,(R Z2589 u122 122),Z3614⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),(R u126 Z2781 126),Z3791⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,(R u84 Z1209 84),Z2221,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z538,Z4101,Z538,Z538⟩,Z1490,Z2394,Z3430⟩,⟨(R u71 Z748 71),Z1729,Z2643,Z3656⟩,⟨(R u84 Z1002 84),(R u37 (R u7 Z1962 7) 37),Z2811,Z3831⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4013,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),Z2264,(R Z3263 u125 125)⟩,⟨⟨Z576,Z4119,Z576,Z576⟩,Z1558,(R (R Z2458 u44 44) u64 64),Z3501⟩,⟨Z776,Z1788,Z2675,Z3716⟩,⟨Z1051,Z2048,Z2862,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3941,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1129,Z2124,(R u57 Z2927 57)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,Z1379,(R Z2325 u125 125),Z3322⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4143,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1594,Z2545,Z3574⟩,⟨(R u1 Z814 1),Z1865,(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨(R u84 (R u66 Z179 66) 84),Z3961,(R u84 (R u66 Z179 66) 84),(R u84 (R u66 Z179 66) 84)⟩,(R u71 Z1172 71),Z2170,(R u121 Z3040 121)⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,Z1401,(R u126 Z2371 126),Z3385⟩,⟨⟨(R u7 Z720 7),Z4164,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u128 Z1641 128),Z2594,Z3618⟩,⟨Z928,(R u37 Z1910 37),(R u126 Z2790 126),Z3803⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4000,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1220 84),Z2252,(R u57 Z3123 57)⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,(R (R Z1498 u94 94) u125 125),Z2409,Z3436⟩,⟨Z758,(R u66 Z1751 66),Z2647,Z3663⟩,⟨(R u84 Z1012 84),(R u101 (R u71 Z1988 71) 101),Z2821,Z3837⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 (R u26 Z1289 26) 30),Z2268,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z593 u92 92),Z4124,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1563,Z2472,Z3519⟩,⟨Z785,(R (R Z1814 u67 67) u97 97),(R u84 Z2682 84),Z3722⟩,⟨(R (R Z1074 u69 69) u81 81),Z2056,Z2869,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3946,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1143 7),(R (R Z2141 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u26 Z450 26),Z4058,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1386,Z2336,Z3327⟩,⟨⟨Z689,Z4148,Z689,Z689⟩,Z1603,Z2560,Z3579⟩,⟨(R u1 Z827 1),Z1869,Z2753,Z3778⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3966,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z509,Z4076,Z509,Z509⟩,(R u26 Z1410 26),(R u126 Z2375 126),Z3401⟩,⟨Z728,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3635⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),(R u126 Z2796 126),Z3820⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4005,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1226 84),Z2256,Z3225⟩,⟨⟨Z560,Z4110,Z560,Z560⟩,(R u30 Z1508 30),Z2421,Z3445⟩,⟨Z765,Z1755,Z2652,Z3675⟩,⟨(R (R u84 Z1020 84) u92 92),Z2011,Z2843,Z3854⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 (R u26 Z1299 26) 30),Z2275,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1571,Z2488,Z3540⟩,⟨Z791,Z1831,(R u84 Z2688 84),Z3745⟩,⟨(R u30 Z1081 30),Z2064,(R Z2881 u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1151,Z2154,(R u121 Z2944 121)⟩,⟨⟨(R u26 Z459 26),Z4062,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1390 u92 92),(R Z2353 u62 62),Z3337⟩,⟨⟨(R Z702 u94 94),Z4153,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1608 30),(R Z2566 u58 58),Z3603⟩,⟨(R u26 Z873 26),(R u101 Z1889 101),Z2766,Z3784⟩⟩,⟨⟨⟨Z247,Z3971,Z247,Z247⟩,Z1198,Z2217,(R u128 Z3083 128)⟩,⟨⟨Z519,Z4087,Z519,Z519⟩,(R u30 Z1450 30),Z2385,Z3422⟩,⟨(R u71 Z740 71),Z1712,Z2630,Z3651⟩,⟨Z961,(R u101 Z1937 101),Z2802,Z3827⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2260,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z570 u44 44),Z4115,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R u30 Z1524 30) u62 62),Z2437,Z3469⟩,⟨Z771,(R Z1759 u97 97),Z2659,Z3710⟩,⟨Z1030,Z2028,Z2855,Z3875⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4044,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u26 Z1312 26) u58 58),(R u37 Z2291 37),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,Z1581,(R u57 Z2499 57),Z3550⟩,⟨Z798,(R Z1843 u44 44),(R u84 Z2693 84),Z3753⟩,⟨Z1106,(R u57 Z2076 57),(R u128 Z2887 128),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3933,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z389 1),Z4050,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1365 u59 59),(R u101 Z2313 101),Z3318⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,Z1590,(R (R Z2537 u81 81) u97 97),Z3569⟩,⟨Z806,Z1856,Z2722,Z3760⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z3956,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,(R u26 Z1397 26),(R u126 Z2365 126),Z3376⟩,⟨⟨(R u7 Z713 7),Z4159,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1617 30),(R Z2591 u122 122),Z3615⟩,⟨(R u84 (R u66 Z906 66) 84),(R u101 Z1901 101),Z2783,Z3792⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3976,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u84 Z1213 84),Z2222,(R u57 Z3116 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4103,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R (R Z1495 u94 94) u125 125),Z2401,Z3432⟩,⟨(R u71 Z749 71),(R Z1735 u2 2),Z2644,Z3658⟩,⟨(R u84 Z1003 84),(R u37 (R u7 Z1971 7) 37),Z2813,Z3832⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4014,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1251 57),Z2265,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,Z1559,(R (R Z2460 u44 44) u64 64),Z3503⟩,⟨Z777,Z1791,(R u84 Z2677 84),Z3718⟩,⟨Z1058,Z2052,Z2863,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3943,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u7 Z1135 7),Z2135,(R u57 Z2928 57)⟩,⟨⟨(R u26 Z443 26),Z4055,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1381,Z2329,Z3323⟩,⟨⟨Z652,Z4144,Z652,Z652⟩,Z1595,Z2548,Z3575⟩,⟨(R u1 Z817 1),Z1866,(R u101 Z2742 101),Z3764⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),Z3963,(R u84 (R u66 Z181 66) 84),(R u84 (R u66 Z181 66) 84)⟩,(R u71 Z1174 71),(R (R Z2191 u44 44) u59 59),(R u121 Z3041 121)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,Z1404,(R u126 Z2372 126),Z3386⟩,⟨⟨(R u7 Z722 7),Z4166,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u128 Z1642 128),Z2604,Z3619⟩,⟨Z932,(R u37 Z1911 37),(R u126 Z2793 126),Z3805⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4001,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1221 84),Z2253,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R u30 (R u26 Z1501 26) 30),Z2412,Z3437⟩,⟨Z759,Z1752,Z2648,Z3665⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2824,Z3839⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u26 Z1290 26),Z2269,(R u128 Z3296 128)⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,Z1566,(R u128 Z2473 128),Z3521⟩,⟨Z787,(R (R Z1817 u67 67) u97 97),(R u84 Z2683 84),Z3724⟩,⟨(R (R Z1075 u69 69) u81 81),Z2057,Z2875,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3948,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u7 Z1146 7),(R Z2142 u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u26 Z452 26),Z4059,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1387,Z2340,Z3328⟩,⟨⟨(R Z699 u94 94),Z4149,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1604,(R Z2562 u58 58),Z3589⟩,⟨Z833,Z1870,Z2754,Z3780⟩⟩,⟨⟨⟨Z185,Z3968,Z185,Z185⟩,Z1186,Z2201,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1413,Z2377,Z3403⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3644⟩,⟨(R u84 Z948 84),(R u101 Z1933 101),(R u126 Z2797 126),Z3823⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1227 84),Z2257,Z3226⟩,⟨⟨Z563,Z4111,Z563,Z563⟩,(R u30 (R u26 Z1511 26) 30),Z2432,Z3446⟩,⟨Z768,(R u66 Z1756 66),Z2653,Z3703⟩,⟨(R (R u84 Z1021 84) u92 92),Z2023,Z2847,Z3861⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4041,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 (R u26 Z1300 26) 30),Z2276,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R Z598 u92 92),Z4131,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1572,(R u57 Z2490 57),Z3545⟩,⟨Z795,(R Z1839 u44 44),(R u84 Z2689 84),Z3746⟩,⟨(R u30 Z1087 30),(R u57 Z2067 57),(R Z2883 u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),Z2156,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u66 Z477 66),Z4064,(R u66 Z477 66),(R u66 Z477 66)⟩,(R Z1391 u92 92),(R Z2354 u62 62),Z3339⟩,⟨⟨(R Z703 u94 94),Z4154,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1609 30),(R Z2567 u58 58),Z3604⟩,⟨(R u26 Z882 26),(R u101 Z1891 101),Z2769,Z3786⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3972,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1202,Z2218,(R u128 Z3084 128)⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,Z1473,Z2388,Z3424⟩,⟨(R u71 Z742 71),Z1723,Z2632,Z3652⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1939 101),Z2806,Z3828⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2261,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z571 u44 44),Z4116,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1553,Z2439,Z3477⟩,⟨Z773,Z1765,Z2661,Z3712⟩,⟨Z1038,Z2029,Z2856,Z3880⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,Z2299,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R Z620 u5 5),Z4135,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1582,(R u57 Z2503 57),Z3563⟩,⟨Z799,(R Z1844 u44 44),Z2694,Z3754⟩,⟨Z1109,(R u57 Z2080 57),(R u128 Z2890 128),Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
