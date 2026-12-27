import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893025846) (lf 155653) (lf 155653)) (lf 102816082665643) (lf 1744981) (lf 68727664902236)) (node (node (lf 5436088337) (lf 123159530176596) (lf 5436088337) (lf 5436088337)) (lf 3691421747) (lf 68725987057749) (lf 3162391)) (node (lf 720660063086346376) (lf 35738356211743) (lf 4353927054535982366758) (lf 10201653272)) (node (lf 11208532131) (lf 44535120453641) (lf 139104127393965) (lf 14227767324))) (node (node (node (lf 188423) (lf 126456320278586) (lf 188423) (lf 188423)) (lf 1062946280693858444) (lf 531476438915366982) (lf 141304358756543)) (node (node (lf 15944596496403) (lf 131956428636256) (lf 15944596496403) (lf 15944596496403)) (lf 34638307680279) (lf 1008927827197329612) (lf 3309873)) (node (lf 3394345040695296950284) (lf 140200686117023) (lf 57731273269289) (lf 1105999)) (node (lf 99517145063587) (lf 876635) (lf 8855513644349823500462) (lf 11274936360))) (node (node (node (lf 79791760533807327459983364) (lf 139650862661696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941189365801) (lf 136904298930391) (lf 141304224751809)) (node (node (lf 12080840853) (lf 138555109113976) (lf 12080840853) (lf 12080840853)) (lf 8254906427) (lf 1843297) (lf 3195211)) (node (lf 14966579355) (lf 106115624206496) (lf 132506789388457) (lf 16912449543)) (node (lf 56628540137507) (lf 14832771277) (lf 141303419363505) (lf 109962706092076))) (node (node (node (lf 9961593105864873607174) (lf 138551887888456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494649641645491159056) (lf 9150593986187843240088) (lf 3285391)) (node (lf 118209782161559) (lf 8389140533) (lf 1925349) (lf 3318163)) (node (lf 35736342700049) (lf 125908377215173) (lf 15906726059) (lf 15302066200)) (node (lf 26940786663433) (lf 62128917192781) (lf 8523800631) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 15302311990) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 46734747664404) (lf 140754468831452)) (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (lf 3691405347) (lf 68725987057693) (lf 3326231)) (node (lf 972865490711134344) (lf 69823216705591) (lf 131407277777063) (lf 11275395112)) (node (lf 1368227) (lf 360328107062231048) (lf 62129856929839) (lf 15435874332))) (node (node (node (lf 1237127) (lf 12885450816) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 122610110881943) (lf 140203706269886)) (node (node (lf 15944596496389) (lf 15436906598) (lf 15944596496389) (lf 15944596496389)) (lf 531458844581576726) (lf 69825498701915) (lf 3277117)) (node (lf 2080595991) (lf 140200551866543) (lf 66527500509225) (lf 14362001415)) (node (lf 99517413531813) (lf 1925339) (lf 62129856946257) (lf 123156577386536))) (node (node (node (lf 110512261177481) (lf 1867843) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 136903762043033) (lf 141303956250849)) (node (lf 17044108140563) (lf 104466155389082) (lf 53332555735073) (lf 3342667)) (node (lf 1318945) (lf 1153027620231053472) (lf 136905372803273) (lf 92369177608216)) (node (lf 100616656707747) (lf 14832738445) (lf 974931) (lf 117659287601196))) (node (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 6376104027) (lf 3211529)) (node (lf 1253401) (lf 3557138461) (lf 128658297356450) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 1630279) (lf 62129722712109) (lf 138548666662936)) (node (lf 468396903785332744) (lf 62128917192721) (lf 2039929) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 3984712917445207425036) (lf 121510599237781) (lf 69827243663423)) (node (node (lf 7674638256168252833928) (lf 15302574166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 105181121517887267174711324) (lf 3277089)) (node (lf 10404369013426501148690) (lf 106115691405495) (lf 131407143297191) (lf 12080701492)) (node (lf 29139809902627) (lf 110514274869385) (lf 69826438324271) (lf 17046683676))) (node (node (node (lf 22541666164741) (lf 116561118134336) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 122060287959190) (lf 141304359002305)) (node (node (lf 46730922074117) (lf 17047519358) (lf 46730922074117) (lf 46730922074117)) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 6375858207) (lf 7084410014100092207262) (lf 128108608659625) (lf 1867783)) (node (lf 810742502202319010) (lf 6241787981) (lf 62129722499121) (lf 136350717116456))) (node (node (node (lf 900812294652502150) (lf 13422420040) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446957) (lf 136903762026697) (lf 9482770506746634698944)) (node (lf 47832447000599) (lf 8389140539) (lf 53332488618016) (lf 3178845)) (node (lf 53328528793625) (lf 680003) (lf 8855486620552901755048) (lf 102264782405656)) (node (lf 100617059360931) (lf 778319) (lf 679987) (lf 131952938975276))) (node (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 14967070875) (lf 3162383)) (node (lf 13745371906056) (lf 11658630516849915559964) (lf 1062977070777794724) (lf 3244399)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 139104127639781) (lf 12080021532)) (node (lf 1044931881915957412) (lf 8855446076609906966728) (lf 16712007896) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 120960574849172) (lf 572024230804963390)) (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 1482900) (lf 123709890928845) (lf 3309863)) (node (lf 2214830101) (lf 106115691372719) (lf 62129454243913) (lf 12885426183)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 140203907735783) (lf 102265856147496))) (node (node (node (lf 40133852274697) (lf 126456722931776) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 123709622509781) (lf 141304358904033)) (node (node (lf 46732801122309) (lf 139653412798566) (lf 46732801122309) (lf 46732801122309)) (lf 104465886920854) (lf 140202833862871) (lf 3227975)) (node (lf 12819112095) (lf 4362477601) (lf 136904835915977) (lf 16107044871)) (node (lf 30239724216359) (lf 7315497029) (lf 508967238012370992) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 15302459464) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446929) (lf 136904298930329) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 3959791645) (lf 9445746397716005191888) (lf 3342685)) (node (lf 53328528777241) (lf 11953832472922519257092) (lf 7449960491) (lf 10201194520)) (node (lf 8486285992611741450374) (lf 1827023) (lf 8121147479) (lf 100067638165556))) (node (node (node (lf 2214731785) (lf 16644694136) (lf 2214731785) (lf 2214731785)) (lf 132503030800529) (lf 68725987057755) (lf 3293455)) (node (lf 119307280507029) (lf 1564735) (lf 61029808136231) (lf 3252619)) (node (lf 1008911880453030032) (lf 1035945575865442438) (lf 139104396091597) (lf 548892)) (node (lf 1044931881915941000) (lf 6107603027) (lf 8523833451) (lf 102266795671606))))) (node (node (node (node (node (lf 286725) (lf 116560447045686) (lf 286725) (lf 286725)) (lf 102815948431523) (lf 51132995510293) (lf 140754468831452)) (node (node (lf 5436219409) (lf 15302557780) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 53332555767837) (lf 3211543)) (node (lf 7969714099905612644488) (lf 69823350956087) (lf 16040927463) (lf 229383)) (node (lf 11476967587) (lf 44535120437257) (lf 8855504637150434525356) (lf 14362001436))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 3288719399) (lf 531476438915366934) (lf 140754603065566)) (node (node (lf 46730922074131) (lf 136354475212896) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 1135028616763703500) (lf 3326257)) (node (lf 2214846487) (lf 105015911309487) (lf 66528037642313) (lf 1695879)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 13892911144))) (node (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622125) (lf 123709622509721) (lf 141304224686305)) (node (node (lf 14228324501) (lf 139654620758136) (lf 14228324501) (lf 14228324501)) (lf 12752216234) (lf 53332690051153) (lf 3244363)) (node (lf 12819095703) (lf 140750441922736) (lf 136904835899593) (lf 16912539772)) (node (lf 56628540203047) (lf 14832738501) (lf 141303419314353) (lf 11543371820))) (node (node (node (lf 1187975) (lf 139651399532616) (lf 1187975) (lf 1187975)) (lf 106114751783085) (lf 9150593986187843141784) (lf 3326211)) (node (lf 118209782210711) (lf 4362444829) (lf 1876131) (lf 3342687)) (node (lf 53328528744465) (lf 125908377247941) (lf 16040943787) (lf 126454038577176)) (node (lf 26940786647049) (lf 53331750395921) (lf 7986798679) (lf 12080242740)))) (node (node (node (node (lf 1327238) (lf 126456051843126) (lf 1327238) (lf 1327238)) (lf 3288703019) (lf 414377900465750036) (lf 16980476124)) (node (node (lf 14026940553) (lf 138552693194836) (lf 14026940553) (lf 14026940553)) (lf 3691405331) (lf 51132995575837) (lf 3195163)) (node (lf 972865490711117960) (lf 69823216672815) (lf 128108608413863) (lf 11543085063)) (node (lf 1400995) (lf 468414498119122952) (lf 69826572574823) (lf 16107044892))) (node (node (node (lf 1368199) (lf 109964048269376) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 119311441649815) (lf 141304359002361)) (node (node (lf 29139004497941) (lf 16107995248) (lf 29139004497941) (lf 29139004497941)) (lf 531454995955236886) (lf 69825498701911) (lf 3326269)) (node (lf 6375596059) (lf 140200551866527) (lf 13282160193960348811304) (lf 14362402902)) (node (lf 125905692598437) (lf 128657491869900) (lf 62129856913489) (lf 15302197288))) (node (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 123709622493385) (lf 141303956250817)) (node (lf 30238247673875) (lf 4362559541) (lf 53332622934096) (lf 3178833)) (node (lf 35736342749213) (lf 140750441808032) (lf 136905372803241) (lf 94568200896536)) (node (lf 100617059377319) (lf 15906480269) (lf 974899) (lf 123156845821996))) (node (node (node (lf 1433735) (lf 15033172047) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 4501428942933745877018) (lf 3227913)) (node (lf 13745439023113) (lf 8389042221) (lf 15906709733) (lf 3244397)) (node (lf 106113677910169) (lf 56630687899719) (lf 13429734148749316948012) (lf 139648178307096)) (node (lf 468400752277372936) (lf 101553310987325458780586000) (lf 140754200363224) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 130304007577771) (lf 120960776315076) (lf 69826438225983)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 123709890978005) (lf 3178789)) (node (lf 14631026843) (lf 106115691405487) (lf 1071984270166769830) (lf 12214255623)) (node (lf 29140078338083) (lf 128107668906183) (lf 69826438291503) (lf 94569274638376))) (node (node (node (lf 40133852209157) (lf 117660629778496) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 118761685827734) (lf 141304358969585)) (node (node (lf 46732801155093) (lf 131956831289446) (lf 46732801155093) (lf 46732801155093)) (lf 12752183462) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 3468267126628559306774) (lf 1581121) (lf 136905372803303) (lf 1867911)) (node (lf 1368103) (lf 7315529805) (lf 508967238281003088) (lf 138549740404776))) (node (node (node (lf 24740152582149) (lf 116561655005256) (lf 24740152582149) (lf 24740152582149)) (lf 35737416572945) (lf 119311307448473) (lf 9482770504547611443392)) (node (lf 47832446984211) (lf 3959857197) (lf 141302345490653) (lf 3195229)) (node (lf 53330676293663) (lf 1613893) (lf 9150666052579047833768) (lf 105563317338136)) (node (lf 127005875298467) (lf 909391) (lf 67078128812082) (lf 136350985551916))) (node (node (node (lf 1140957193) (lf 16107044943) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 122060556427418) (lf 3211535)) (node (lf 17593863946248) (lf 11658900736126495391788) (lf 1892455) (lf 3285391)) (node (lf 123708011454617) (lf 127008023060679) (lf 139104127639725) (lf 12214255644)) (node (lf 8560081976655523119240) (lf 8855378520966094717072) (lf 140754200363224) (lf 136351522422836)))) (node (node (node (node (lf 2508919334607006007301) (lf 117660227125306) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1062946280693907620) (lf 1761367) (lf 572024230268092478)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (lf 12148048020) (lf 139103322218709) (lf 3326247)) (node (lf 6241394717) (lf 106115691372703) (lf 62129454243881) (lf 12886007872)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 132507192058031) (lf 105564391079976))) (node (node (node (lf 40134926016521) (lf 131954281152576) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 119311441764553) (lf 141304358772929)) (node (node (lf 83417800140907063963435012) (lf 136355548954736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465886920854) (lf 140202699612375) (lf 3260743)) (node (lf 14966595743) (lf 35738289045536) (lf 136904835915945) (lf 16107233392)) (node (lf 56628003282983) (lf 7315628109) (lf 508966138500743216) (lf 102266124582956))) (node (node (node (lf 13691388045) (lf 126457259802696) (lf 13691388045) (lf 13691388045)) (lf 91880723694654925561987088) (lf 136903761928345) (lf 3227907)) (node (lf 84023517546408279781031942) (lf 8389091373) (lf 8302034753247350751392) (lf 3162463)) (node (lf 35736342732817) (lf 11953868503918561476612) (lf 549499634927362090) (lf 116558433779736)) (node (lf 8486322024707295297670) (lf 1958095) (lf 8121147447) (lf 102266661453876))) (node (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 53332555816989) (lf 3326223)) (node (lf 88520954929289) (lf 35738356244535) (lf 531485236149411910) (lf 3187075)) (node (lf 1335331) (lf 1646665) (lf 139104396091565) (lf 13422362652)) (node (lf 1400875) (lf 5704933395) (lf 8523833435) (lf 105565330604086))))) (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 50583239802948) (lf 17181941996)) (node (node (lf 10805715085) (lf 126458065109076) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 68725987057741) (lf 3227927)) (node (lf 972865490711134356) (lf 69823350956079) (lf 15638257831) (lf 1105948)) (node (lf 1351843) (lf 57729796874249) (lf 1957999) (lf 15033171996))) (node (node (node (lf 581639) (lf 138550948364346) (lf 581639) (lf 581639)) (lf 4228259887) (lf 531472590289027094) (lf 140754603065534)) (node (node (lf 46731190509587) (lf 138553498501216) (lf 46731190509587) (lf 46731190509587)) (lf 279253416822489110) (lf 1826911) (lf 3195197)) (node (lf 4228128799) (lf 105015911309471) (lf 66528037642281) (lf 14227767303)) (node (lf 99517413499043) (lf 1794253) (lf 1974385) (lf 116559507521576))) (node (node (node (lf 92919001391241) (lf 14227767363) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 136903762043081) (lf 141304224686273)) (node (node (lf 14228553877) (lf 139654889193596) (lf 14228553877) (lf 14228553877)) (lf 12752216218) (lf 53332690051105) (lf 3260747)) (node (lf 14966579351) (lf 140750441922720) (lf 136904835899561) (lf 17046757502)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 8892402629997261095088) (lf 13892943916))) (node (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 9150593986187708924056) (lf 3350935)) (node (lf 819742003801809030) (lf 8389140525) (lf 1925351) (lf 3211625)) (node (lf 53330676293657) (lf 125358017413317) (lf 1925291) (lf 131951596797976)) (node (lf 216195324652584968) (lf 62128917192777) (lf 7986798647) (lf 13893009460)))) (node (node (node (node (lf 872488965) (lf 131953610063926) (lf 872488965) (lf 872488965)) (lf 3288703013) (lf 50583239688212) (lf 2089087)) (node (node (lf 11879587985) (lf 139652204838996) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 68725718556701) (lf 3244315)) (node (lf 1269787) (lf 69823216672799) (lf 16040911015) (lf 11543830572)) (node (lf 1351717) (lf 468418346611163144) (lf 69826572574767) (lf 16643981340))) (node (node (node (lf 1630343) (lf 12885549120) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 122060287959238) (lf 141304359002353)) (node (node (lf 46731190542357) (lf 16644866168) (lf 46731190542357) (lf 46731190542357)) (lf 531458844581478422) (lf 53332690001951) (lf 3211583)) (node (lf 4228112407) (lf 140200551833775) (lf 132506789404901) (lf 15033171975)) (node (lf 125906229469349) (lf 1679437) (lf 62129856913457) (lf 126455112319016))) (node (node (node (lf 756688309946753158) (lf 16643981379) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695672361) (lf 136904298930389) (lf 141303956119745)) (node (lf 30238650343447) (lf 4362559533) (lf 53332622934048) (lf 3211601)) (node (lf 53328528793629) (lf 565315) (lf 132506789159081) (lf 98966247473176)) (node (lf 127005338443943) (lf 663631) (lf 1007699) (lf 15302230060))) (node (node (node (lf 1433759) (lf 1867855) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 14967087323) (lf 3326217)) (node (lf 18143619751945) (lf 8389042205) (lf 15638241477) (lf 3309933)) (node (lf 123705863954585) (lf 98530627489893313900199942) (lf 13429788191944845393964) (lf 11274616860)) (node (lf 468400752277356552) (lf 101553901283135817486237712) (lf 17181909224) (lf 15302295604)))) (node (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (lf 130303739125925) (lf 120960776315028) (lf 572024230805094494)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (lf 29140413874196) (lf 139103322218715) (lf 3227943)) (node (lf 18143888236565) (lf 106115691405471) (lf 1908841) (lf 12214919222)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 98967321215016))) (node (node (node (lf 40134925950981) (lf 123158187999296) (lf 40134925950981) (lf 40134925950981)) (lf 11745452199) (lf 999917878962077846) (lf 141304358969569)) (node (node (lf 46731190509573) (lf 136354877866086) (lf 46731190509573) (lf 46731190509573)) (lf 12752183446) (lf 123710025195735) (lf 3227973)) (node (lf 10805829787) (lf 4362592305) (lf 132506789404873) (lf 15435874311)) (node (lf 30239321546787) (lf 5436448781) (lf 508967238281003056) (lf 139649252048936))) (node (node (node (lf 24740957888517) (lf 117661166649416) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446953) (lf 136903762026649) (lf 3162371)) (node (lf 47832447049751) (lf 3959857181) (lf 123710025179297) (lf 3244381)) (node (lf 18143888220177) (lf 46734412161093) (lf 1925227) (lf 10201096216)) (node (lf 127005875364007) (lf 1712335) (lf 8523817079) (lf 138550008840236))) (node (node (node (lf 2214731789) (lf 16107823216) (lf 2214731789) (lf 2214731789)) (lf 106114751733905) (lf 1810525) (lf 3244303)) (node (lf 17593863929864) (lf 11658900736126495391772) (lf 61029942616135) (lf 3309935)) (node (lf 1008911880453079192) (lf 963883583378350214) (lf 139104396091621) (lf 12482723868)) (node (lf 1044928033423917192) (lf 8855446076609906966672) (lf 140754200363224) (lf 138550545711156)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 1062946280693907596) (lf 47834326425623) (lf 572022031244836926)) (node (node (lf 3025491222364862709779) (lf 15302656096) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148048020) (lf 139103322218701) (lf 3309867)) (node (lf 6241361941) (lf 140200686117047) (lf 66527500755017) (lf 1105987)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 140203773485287) (lf 11274838056))) (node (node (node (lf 40134926082057) (lf 136352327729216) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 136903762043093) (lf 141304224751857)) (node (node (lf 83418980840616371454885892) (lf 138554572243056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1531963) (lf 8265145767599913156766) (lf 3342663)) (node (lf 10671579287) (lf 141300197744817) (lf 128108608430249) (lf 16643981319)) (node (lf 56628540153895) (lf 7315496973) (lf 132507192107241) (lf 105564659515436))) (node (node (node (lf 253969) (lf 131954818023496) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 9150593986187843240136) (lf 3252619)) (node (lf 100615985504407) (lf 4362510381) (lf 9445746397716005191840) (lf 3211615)) (node (lf 53328528777233) (lf 117111747322053) (lf 16040960235) (lf 117657945423896)) (node (lf 1384489) (lf 1712209) (lf 8523800679) (lf 105565196386356))) (node (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 8855234388183685070992) (lf 51133398294557) (lf 3195157)) (node (lf 119307280507017) (lf 69823350956091) (lf 531485236149411878) (lf 3219847)) (node (lf 2617548835) (lf 44535120453701) (lf 139104127590605) (lf 647196)) (node (lf 58826892337187) (lf 6107619411) (lf 8523833403) (lf 109963377180726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 50583239802900) (lf 17181941980)) (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 53332555702301) (lf 3277079)) (node (lf 972861642219094152) (lf 69823350956063) (lf 131407277777095) (lf 11274616839)) (node (lf 11476983971) (lf 468418346611163204) (lf 69826572574827) (lf 1867804))) (node (node (node (lf 1122439) (lf 139650460008506) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 531476438915268630) (lf 140754602934462)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 531458844581576742) (lf 53332690034775) (lf 3244349)) (node (lf 6375612447) (lf 140200551866551) (lf 62129453998121) (lf 14228185172)) (node (lf 125906229436579) (lf 1925325) (lf 62129856946281) (lf 117659019165736))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 119311441666201) (lf 141304224555201)) (node (lf 1237015) (lf 12550750362) (lf 53332689952801) (lf 3293515)) (node (lf 14966841503) (lf 1153027620231053472) (lf 128108474212521) (lf 10200776728)) (node (lf 88859811120685952419553286) (lf 15906611405) (lf 1007735) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 1794139) (lf 3178761)) (node (lf 963857191877664902) (lf 8389140509) (lf 1892515) (lf 3228009)) (node (lf 53330676293649) (lf 125358554316997) (lf 1941613) (lf 136349643374616)) (node (lf 468400752277372964) (lf 53331750363153) (lf 7986667575) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 121510599237829) (lf 69827243663455)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3178785)) (node (lf 10404224882845128286226) (lf 96111964126363120197550110) (lf 15503777959) (lf 12080021511)) (node (lf 24741763391523) (lf 468418346611146760) (lf 69826438324327) (lf 16912449564))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 999917878962077846) (lf 141304359002337)) (node (node (lf 29138736029701) (lf 16913301628) (lf 29138736029701) (lf 29138736029701)) (lf 105015642742935) (lf 69825498701855) (lf 3350935)) (node (lf 6375596055) (lf 140200551833759) (lf 136904835916005) (lf 15033491552)) (node (lf 125906229502117) (lf 5436448837) (lf 62129856716849) (lf 131952670539816))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416605713) (lf 123709622493337) (lf 9482770506747171700960)) (node (lf 47830836387863) (lf 4362559517) (lf 53332622835744) (lf 3342673)) (node (lf 35736342749209) (lf 581699) (lf 136904835670185) (lf 100065759117336)) (node (lf 127005875314855) (lf 647239) (lf 1007667) (lf 126455380754476))) (node (node (node (lf 927837191354318982) (lf 1867983) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 14832853147) (lf 3178765)) (node (lf 17593863946260) (lf 8388976669) (lf 15906676901) (lf 3211631)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 139104396091627) (lf 11543085084)) (node (lf 792726454291169416) (lf 123709085524113) (lf 17181909208) (lf 126455917625396)))) (node (node (node (node (lf 4630683653) (lf 13893058618) (lf 4630683653) (lf 4630683653)) (lf 130303739125901) (lf 118761551593620) (lf 572024230805094462)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 1482916) (lf 139103053766869) (lf 3260711)) (node (lf 2214830107) (lf 140200686117051) (lf 66528037642343) (lf 12483354682)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 140203907735787) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 15302393920) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 122060220711062) (lf 141304358969537)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 12282282134) (lf 140202833862875) (lf 3211591)) (node (lf 10805829783) (lf 4362592289) (lf 132506789404841) (lf 15436144742)) (node (lf 56627600613411) (lf 6241755205) (lf 508967238280806448) (lf 98967589650476))) (node (node (node (lf 9887797112474236461060) (lf 123158724870216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695639569) (lf 136904298930377) (lf 3187075)) (node (lf 84022336846697872777953286) (lf 8389091381) (lf 141302345474265) (lf 3277149)) (node (lf 35736342732825) (lf 46734143692805) (lf 7449976939) (lf 109961363914776)) (node (lf 6715398561535624495238) (lf 1695943) (lf 8121147495) (lf 139649520484396))) (node (node (node (lf 5435957261) (lf 16643981391) (lf 5435957261) (lf 5435957261)) (lf 132504104607913) (lf 53332555817045) (lf 3260687)) (node (lf 84122774184073) (lf 11658900732827557789724) (lf 57731273252903) (lf 3342703)) (node (lf 1008911880453079184) (lf 1035941177416278150) (lf 132507057823917) (lf 12885426204)) (node (lf 1044931881915957384) (lf 5839167571) (lf 8523849851) (lf 139650057355316)))) (node (node (node (node (lf 73735) (lf 15302344762) (lf 73735) (lf 73735)) (lf 1062944631225090188) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 139103053717709) (lf 3178801)) (node (lf 6241361933) (lf 140200686117039) (lf 66527500754985) (lf 13422878792)) (node (lf 95119098552483) (lf 876621) (lf 140203773452463) (lf 109962437656616))) (node (node (node (lf 79790579942186610048679940) (lf 138551351017536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 119311441764505) (lf 141304224751841)) (node (node (lf 117110136316053) (lf 139654083887216) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 9371954918371161129118) (lf 3162443)) (node (lf 12819095707) (lf 141300197744801) (lf 136905372803301) (lf 16644104312)) (node (lf 30239724199971) (lf 14027432133) (lf 132507192074417) (lf 11543273516))) (node (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (lf 91882494649641645491191824) (lf 8265118743802991411352) (lf 3260675)) (node (lf 118208171548823) (lf 4362510365) (lf 1892581) (lf 3277151)) (node (lf 53330676293661) (lf 125907840344261) (lf 1941739) (lf 123155503644696)) (node (lf 22542605918217) (lf 53331750395977) (lf 8523800663) (lf 12080144436))) (node (node (node (lf 3288604689) (lf 117661971955796) (lf 3288604689) (lf 3288604689)) (lf 8855301943827497320592) (lf 53332555767885) (lf 3277077)) (node (lf 119307817394325) (lf 35738356211759) (lf 531481937547149350) (lf 10200743943)) (node (lf 225203073663139875) (lf 57729796874311) (lf 139104127590573) (lf 1695772)) (node (lf 10994520702001000833058) (lf 5839151123) (lf 2072701) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a2441b44a3874e128a552c5d715112a8e2e6840495430fdc2124a9f856a2a76014800a9537137c4044a9989be227a54bc2b3039601bc54ac0dd05692a4e44f8a9189be2272547c1cf056d2a3626f88b2951700a401684368e2f1c5c0374a8989be20e2543c0c7150b129421845638ac6081a024c279009207da253c3fd094e1082541c5f70c311ad637c86b49503088c2da466b8df219aa53fc0d1084529f645c85e5102529ee44d85e7102529e6135834287930f2402d494d8a962532364c6c9074529de2f885ef0a92194253ac281055504e615b82b5047204e24d2c745134929ce05980f494e3031c0774a6f88b6153c025839a94db12042034a6b8a92115c2f94a698b9a101a533c0cd01961972532c2950ba2101a531c4a5086d29863268a5f888217ba0dbc1b709fd297606885e70551237e138826300dd096e12d88df00c1296e0ac84d08ce719cc0304a5980c21b2c37d867094af073c1594a5587ee101a529c1af053929460568a40949f18f44764a4d8c7e229a525c3e509a11b0e36183a294930f241104a4781c210ca522c16501dd290e22485ee9483056451e4a3f8a8617aa51ec03d01e928ee22c85ee9473175c45c4a3781c20ad251ac0b3081103ee07d81ee9467072415946c5832e07b2330c3a30cc21b1249bc03d01e1087e224893682e3081410f416d82da05c2518c0e1056d28be2f281bd054d28b60108023055528ae29f864b0bd928a618882c4944f11bc0894a25811a01ba511c0dd00dd099e133806e94331c1450c4a218e0a287e273800a943b1e1c50dc4df0f1128664788786942f15bc50ac57907551afe046823300dd195e32b86bf0745284e2c584ab0c35284637e8658941f09641f485ba941b0b142388628941715742d1823d046e0b0a0bcc5e102eb162c28d88d680cb05d40328178941301ec03c833a8283050423884be8c3b0fdc211461b8c3a171c30d4a078b96173c30c4a05847608cc0fb48f391e60a72501c2e70ed928060d787aa93ff190c4b549eb84060b0a4cbc20113d50d7e1af899693fb11d420c49fb83f60b0a4fcc58b0b6527de2b3860a93eb18c430249f386e610da4f8c1a901860a724f7c6c1074527b60d6829c93d70c8c16149118e3624424f4c329065601ba4f3c8370aea20ea4f2c62f13c712e431349e1882a1f9a4efc32505692636189898c93bb12ac30c48ff91fe0b0a4edc1cb06460ac24ecc5490bd5275e393891093ab0be415a48eb8f0a1e3c3c8876f0c5e23aa4e9c2dd05961eea4e8c1f7030207e24e7c6410bd9273618882b4939718ac2f549c985c21da24e3c2030435271619382b493870b7417087d493830b8446049bf834607d24dec5430f5526ee28b89b98f5626de26f87ac936b069414e49b385c61e4a4d8c1a5052d26be31985ea92d325a43b048e78312002a1e2c60309c2239a1e1c3c50786180a4a5c457129526b62ba86029357166431249a98af6180a1afc98107360e741af83f48d771bcc35d493992721cca4d3c367072d269646d829a93470dcc21945118a2218a24cbc997077d268617187d2933f0c7415a499d8e0224424cdc4510be1266638d88f1106d265e1ce839b06ba0fd24cac2810529264e0b984590211264618e8624931f072400543cb8432086c1e5805a931b0c54037498b8e7e24424c4c02b0015260e0e58982930f07241584139827201ba4c2c1c9056d260e18c82b093030f541eb839c92ff1c3447887cc92fb0994037497992f21fb24bdc5750c8a18124bcc71111e125de0d0829692eb0c5c1624973862e189a4b8c54f0be10efe1ce839b077e0d9a4b7c173020525b61fb840892d715ec302496989be1d8a4b3c4df0fdd1a2e37e868a92cb1cec00549638e7e002a4b0c4750829257e13581a903dd25764ae826b04de20ea4aec7bd04ee1f424adc711001525662bf860492af1c340054955833e002a4a9c4830819254613581ee929f15fc30545f588b617d24a6c63d0be9252e31f85f492931c9c433806e928f1c6c00549458e2e002a4a1c1ad052d25063238606927f05cc084493d84ee07da49dc45b088e225a49cc547035a07d234bc6f30d2d24de29785ea8d031bec34049358282044a499c3c306c924c621e85ee925f002c496c185052d24ae0c0800a92530c2430c492780c20e8c33989258dfa1b02491c2b3056e050c07349218a7e17aa475c6050c0e15cc475491f8a7e17b248ec52f0bd9246e22a85f0923306bc14b455389be154a48bc0bf0531245622784149227120c0af84cc9223236c14b490f858624360c5800a921704f407249098b1616d2483c4ab099924160e782b30a26139411e85a282e305c4037490380c2010c33886fb0ccd24062f284fc91ff080c005467b8d7a199603086650cf523f624484cc91f7061c0ed48f9813e0a6247bc49309320eaa47ac4550bdd23ce0d2800a91e3138c00548ef830a13a2476c54b0bd9197600380610cb21bf4339465b800e197432d48eb892e127c1d548e98aea1812473c495093a0eaa472c09f0539238e00383a30cb61be436144a38752128a331c0070cca198a470c06104ba237e33886fb0d3d23760d4829691b7068400548d98306002a46bc1bd09f923562f380d10849234e06a84ad0602234621185d10551233e1f0848709a1233640585171019232e1b08412919322a4463c5171155) (q (ReplayFast.packedGroup 6 0x2f4620383b708111b4633086d7091d11a623486710cee1b4436f84b107ee25b420383b7091d107e20f84fa979f046c2034bcd88d212c25e5c351069a10225e4cbc9108218b441d4bc98c62191445f4bc7859e0b2c3b84bc584a6058419d4bb9829e04bc077446987f211a4203428f851e2ee25e1c94f0fd92f061fc8477095211aa492c3f707f6249406d4bbf8ce219cc358865907f6101c20483b706b12ef609281270c312eee1a885d296e716ec2da83e116e52ee61fd85d28f471e8c1d54395929e1eaa026c39b072a022c0264bb78f2626c437c4bb585fa18625d9c8af09c629fa5d8c45716d92ebe14b87d5034a29fa5d6c457147d2eae165883e9753162c2ee8614974f133c2d7861a974b0fe423b8406898f16e4263861a974715ec3054ba18bbe225a5cfc8ad173b138c4b14b9b89be220a5ccc34b068a0c6c46f442b88560ada417c82f07552e5e1658822972b06543e64b938042007c07840e381c610ca543ca8701dd274e4e9894f103d2e4618283070cbd2e3e1f686570d952e362fe82fd16e11f963f283aa97170acc15b814301cd2e260b281570f09200640083aa970f0ad415b8239170b06040ec40e381c60f642164b83834e251a5c0c0ad16ff120c2034b7d847207625bdc5fd16e12de62a184450be12d5e12a8b5696ef11dc23f86c896eb0f9c1ef8b5a96e7161c3634b718bbe27725b7c44516db14e42f84b6b8bba162c30b4b6989be22da5b3c65f0d720dba5a4c54916912d962228a3e96c724b453f4b618c62181a5afc8b516bb137c4564b5b895212bc4934b59806e058c07a4b57807a149c0f64b5589be22d25a9c9b512c502761fd80cb013928563e28a150fa12d461fd8406969f19043158840967700c459d4b4d888217aa59fcb3f059a1f525a5c539169311142f54b47916e2d1626f88ae9687018437a8594968314fc4574b3f936229fa59ec9b112c92cee05880f496730f844934b37894a2cd61b4842e9667059419d4b318c7a14cc2f64b2f831a0a5a596c1651657095419d4b29831a2392593c9b112892c964d8870496471fcc590c9b112c52a1e54384cc963f06e40da8a0a8483282c0dc824103d52c760da818f03d10dc61e7867b06e12c6e58c876f059a1dd258cc2cf05c61eea58bc63d0a6617aa58ac6410c0d2c4e2f082a69623199437146e18b421b8432e4b0f833e072415b82b301ba0c8c037804504da07ba54ac31106822a5446f428584d60d02141c283050a196a586c32705852c2e23782c696130a041544b078406251a475c77f11d528462f38a10960b1cbc0054a7f8e86002a535c7010015299e38a800a8e4f1c9c00549ef8e56002a382c70500151bf6399800a8df71d1400546f98e12002a379c71f00151b9e39183aa8dc31c8400546db803a002a357c02d0015168638e800a87af00ac2d0437987ae0de21bac3d706e90dde1eb837686e30f3c1b8436f879e0dba1b6c3cf06d90dc61a7837086df0d3c1b7436d869e0db2355c6af0d551a8e35786a28d371abc34d46898d5e1a22336c6af0cd90e8e37083a280c31b8403040078de6001a369c6f90dcd1a5637c86948d0b1be434246b98df21ae2363c6fd13dd196637e86588d671bf436946a58dfa1aca33ec6fd0d4919e637e867c8ce31bec33846758df61b6a1d1c6c70745018633c80608ce319c4030465f8cea0182003c65f000d282e0108a6691a7179c46946c187a61b021edc3db1415240e00f89028093153402441718ae605c206bc02101ad071601181c4838f008c0e343ed879a0fb21acc34d06b116561e9859489670f4425944b187a212c21adc34d06b5010e00f80428083007c020403f803e00fa1b8c02506e10dbe012836e86db00941b643eb879a0faa06dc02101b5036601080d891f70c9c31446bf8c9229aa1f9c3db0d7d013e013804e809b009c02643d587aa0fca1fac3d507e90fc61ea83f081cf00a407340e5805203922d0c23511f5076601581d8897f0f6c2d041d78056075a0edc02b03b50f661ec84be8b470f6c2d144bd87b212f2028c02700a1158e11b856282830f640a0490b8052242a508c3f714fd19de33b8060924b001c50886828dbb0e8c49286dc8cb319640034b038a4a22aa300c4810c011a4e14082a68cab12dc313419d800e067432a86fb0d25144628882ba96031c6c47f46c18746165436086fd0ddd2bfe252842c95fb0bb450c4afb88da189a38bc8170e2d25564aa821a95f317dc3004af783a6002a57ac02915e700ac1584af181662992577c55d0c492bb618b82c28aa7154c2784aeb894a2ba62c2862895cf132c1be842095cb1cac252842e95c7137c39b468f80c205a433886fb0d1d2b862bb8adf835613c256ec2ed0f212b6e2c584fc95b30b5c1768774886b0dcc21a4acf959e208256bc0b3080d2b5626f87ce95a71f3c26f87cc8cef1bcc33b4ad1883e13fa567c4df103d2b362c28512844306341104acb850228ba564c46f05892b1e2ec85db10092b161fb8404958708141614ac1816e1dda55fc2ed0eed2af626f880a95771cdc0054ab99166137c4554ab789be22c255ac4df0ec128e62ea8a389567137c41b4ab186360c640374aaf832a1eaa556c02b005a144a555c4b908592aa655485290a3a1eb2554c79f0a3e216a4bec7090a521c7a197c0b714a909d613a897c865b0cb4197806e954f) (ReplayFast.packedGroup 6 0x187c0054d4987ce059c2684d4787ce133a6a2c3e7071d350e2558b710b9a10820a1c2b702860aca6a0c5f70c29319e3138623047b08f463384be9a7f263c15b4d3d92ee29fa69dc6250c46051c25e49339266105a30fc02900560ada044c1f1011209fa2cfc59f0c3d34e6162813d0569263e015898e9a6f0ad409e8a289a6b177418285930c2d34ce4bb8b049a630c245bd4d159a2a0aca0d0c1a113dd34be0d089569a5b0a5c0d08a669a2334441594d2b83422c12694c8bd0c5622fa693c83304a21f22692c7d50c561f5a691c83704a21f32690cd210c96190445e4d21907618f441f4d1f928e192c4b24d1d86220d0a68dc62b0bd934662f08bf30ce612bc30c4d1793a2076a68ac1c913dd344e2ef89dd110134460e48a7e9a1f012c0fc4d0d86a20d34205455b967216bc2ad413d827a039a685c0af006603d2502c50b06ed248e2468a54811307c404481f48b83073c50282b30a7617c4491823d190e073c29d861f1a1617040fb4923839e14ec65f8aad06ea116c4914c5385da314a502c53b0be2343464381cf1a1607dc50285c1039e187e27282b30c3e168a686c1cf085632fa685c027143d1dfe3bf83aa9a130dac2ef84fa9a0f17541818618944b04d45124a1790f2285a682c53d06e6144a681c00b13de1abc01484369a031b9c00541df83be0aaa67fc47b0952133267ec3e509950ae606e82b899f7038421f843299f3046408e84d099ef11ec25484ca826f0374084410b821604dc0834cf584ee07c2679c82312f6207a678c56f0c09333603d807d0b750fce18e8345068633341f94c7f88da2bec63f862280f301f403c84ce99df173c52e4ced887a17c2632cc65052d33ae32685f299d30dac2134ce7837206d432e41df83be03c2212c5e501a20dac21285d10555075e29981d699cb120426649ab989619ca0ebc5991356144c273823903ad338e05180b10cb133861d7892699bf18cc4764cdd8a8a17c266dc53b0be1336629785f099af116431a85ee99ab18dc47a4cd3863a264428482b299a311444ec4ccf8b7e2642666c1370569332e2a285ec9993189c21482b4998f0c14662c307124d266e2a7899a998716342c389269983056447e4cbf8a76144a65ec44512e132ee04980d6997314cc2f84cb78862188415a4cb5874a11b46274cb38a9217c2658c36f094d32be31b85ee995b074c15d4cab87ca133a072c43301ca10b2654c5810c1503960a280e4994f162c27d4ca58b5e2ce42fc861696e70cec30d8b7102a6059c2c685870bf6249c5b98b390776132a651c2b305f2186a650c6710cde015a64fc2590675324e2fc8c92993b0fdc2104c9b940e0a9a64cc305192f092419d4c958b7627de23a89f6992717ec4934c918ce619f417b4c8f892e105259cc3e9167132360688a5d0ba2108a645c4230b9a2dc2644c369084d0b062e885c90581321e29d85ec990b188c25284ce99070f9429385b89903125c30343c7878e181a63fc31f097d31f623a860698f717346204c798906295263bc573075531d622685ee98e7120c1f2815f09a131c60d3829698df059451e4c6d8c7e2d32635c15901dd31261b58c4898d3126c31f860698cf15743024c6583422512631c62b0bdd24ce499841487870f0c1b24c618936181a622c453082d2cfe1688c44818b031408346ed967e0b2c3fa42db902a1bb416d8c35986a1ef262fc43d0859316e11a8c5a98bb27ac53f4c5b830e081a133c27904cd316632485eb0a6615241bb4c5785020c0c1544c5588822aaa629c2df107d314635c86c28cf713f427d81bb0cf60db2627c3650825313601880a901e9288e2e7861683ab2ac415982b503aa288a625c28905161962624c5210bca06f427f4c47817e0a72622c2e105ca1f6c621cb270f7531062ef84ab0c2930fe2068ba506aa249a61ec0ad02ae28f261dc89f14c2224a61cc635175930de31b85ec986b0a5c0d2894698670c7431b834498631f8429c87ee985f137c616c4e31575048e091812f099930ae34486e29827304c3c34c298b2e188a613c0b10cb530963818779124d308e40f84e3128930062eb8c008ddb0b4416b87dc8ad7304c44143a387461bb42b54c1b98362272610cc130f99307e60988aa8b23164430b4c1d89c6259260dc4e3160930660a880cd01e5305e2c38616982b137c51c4c13852e06bc0d3895698230f341e884ca81d703ac0f44c0f86a20d342024c0d853a06bc3dc4713945a1c4a605c31d13c5302614b86f9034e1eaa362c18f0cb600c4362418f831e06d40f342c1854e2c7c15442bf857e0b042e94c07845607aa602c5d716d1032605180c901dd296652c83ea90fb21f41d54c039106300626f888490cf219c1d54bff92ce1fb20aac03702aa03d243ac57b0b0221d41d54bfd8fe215d43f64bdd8af62f725fdc5d90c392fe63e885750f992fde3c585750f0d2fd617c862497e70c34185867297e305445f7c12d01dd2f9601b8be493a7274c3ed4bed82ba13425b9c5bb16e60fa433946d197a21b425f5c1e7002207aa2c4c6590cb619cc2c486c297d311dc2664be78042007c0794be582c203d25f1c62f0c5a22825f0c3cd07a616e25efc3b1075e10325eec57f11552f6e0b28bd8851b0a342e94bd9879a0f442674bd786b225b21dcc3b908192f561ac8031003207b2126c24d03d52f4e1f0847f0995))) (q (ReplayFast.packedGroup 6 0x2e52710c80b0bce224a557caaf1131387e3e485e30f9d2e562f18804955f178c45b4723955e2e543c941438e46050a13ac72304e931de3918c7691ef1c8c47b4a258e4628920eac72303a9099e391826697331c8c5cc48df8e46237a587c723161d0eae39183aa952b1c8c54a4ab18e462ac2196c723065927a639189e8952f1c8c54b41398e4604e21e2c723078905b6391816c931b1c8c4c649058e462412037c72300dd366e6cd88b69b3b36744084e199c220b8470c4e1d8ff6179441c4e1b8ee617943c44e139c260b7c70cc7fb0bce20ca70bc7d705d6231270acabb1c1f137c37e487d9c1e18dc313887d08e20b12709c7730bce1e0a708c8110bce226243ec62510fa0bb43b9877f0bca16743c4487d902221f42f2859d116d383e4f580e30df52eae4e1883f05d61ef216dcc2305b62eaa706c2e118b9382e629878f05c21dda704c0e3116134065648d009c0f181c1e38605092a1dfc2b9876e85a721045a78d850c0e1814703882f0ae615843de8b0d05a6308a703cafb064e38165aa877691ff0b2c6118af511fd380e6eb82050edd38060598a4487870f0c2094dff85c222626fec2cb184537ee21e8b8a8117022c04781f69bc70b2c3cc4dd985be1dca61dc2df0ed92b6617088b694c314ec67642c985da1e32071c5d51bea038c2ee88a901c617844048a6101c630ec6ec88371bc618346b28ced05922b626f1c5df01c6224261dca611bf6038c61d843d0bde190445742c9887a353c188850b059130ee2ef85e101d2201469b878316ab0b5461140e38bba17540718b54867f0cfc15a4b158876232a071cdd90bba2a2453085df0bba183458a8d6509be224c21e8ced16f20ddc62f80e308da13b258ac5dd0bc2177c530880b100a14bc6764a618bbe17746f18dfb14c2221461d8ddf1bee11d458a88b694c32e6c26f8dfd0bbe22446fd8de314c222726fecdfb1bc637dc457864118fa377a6fdcdd90bba2a9a6fcccd9115537de2408dde9beb17745af4df383a6258a6f8c4df112137be2ee8b549bdb0b7c3c14deb91822294220889896830b7c3c746498c922d026f4c2df0f11379e16f87869bcb0b7c3c24de38bba17545af4de197ba1f542bb88bc9bbf172456b4dd985be37626eecbdd0c0a376e31e878a9bb3177450e43b1899a0ec42674dd7892e127c3bf4ba391821f4c5d188ba9bab2f743054a9d89ce10ec54e89a29ba70b7c3c64dd18a76246a6e7c4490859373631f8a5e9b9711646e4c63f0bdd27de4fb84d097db0fa45f64dc78cc61af26e2c449085d076e0c481da9b87034c32c431386260b1208ec11d023213326e0c5830c1536fe2b382109b7b12ac30e4bcf82322f3a6ddc5cd175136e60b28caa9b6f12ac4894db58a722e126d9c27d069521be06384268e471c8c478886e9b63059c3324daf837a0a926d6c41d09fd36ae2c786c69b5306240ec4b1385020c0c5894cf58a8206b467a4da783160b0a2adc55b1151369627188b083471f3c16e87ee8113068c2a280888287050c191806e86eb115c22083748f6b1ed43d689090f5d368e44180b30ec10ab62e782a6854b0ab42e582a49b43177c3f44d9f981e029c32c44c7898e0cea6cec2e10ff5366e17088389b330b843f84d978fe209543ca4d9585c21fb26c9c5f716e136463f88d8f101936262d28d890f55363e1408a5c9b1b20ec41588410a3220e263bc58118ed36063cf87a71b021eb26c5c7f116d61fba6c4c8ab0a4e21626c3c44908b60dd26c2c62b078f0f1c3024d83908218d441a4d818f5e14643da4d7f892e127c40040a381462d42048c257048e2602028c051012135f65338c71101135ee1bb84329af311b43114d778c3208b430a4d7582c600dc0794d6b9ad61ee26b9c18b14cd06c62788185036135c60c18a669adf080c5334d6d8ac20b0a6b5c1a514cd35a633b868701b524361818808859310cc62f8029028224341644d678c3e287a6b2c64d18e9358e0cc81910cb5350e4308425168d343661c88ae999f281c5174b41968217aa62bc5e118ad051e0a383d8988b0d846224ca5879a32921f7c06707dd24961a88924961f0024587409d814602725b9c4ab16e52efe5e58bbe89470f342514c3f9a1a30fa234c3d108d10fbe01683ee8b130f4c2c445c38b86333a4d5c01f13552dd61e88b7499cf177c6a14c7f875231fa661c3d319852ce61e68b3891a3179c4684c8d8046339a160c35105812d6e2f38c8c8dc3179446b46db8db61b824c0c3d116b50d7e4c0835e924b00844924c258efa309209cc61f0271075e31981d698b300b462c4bf98c8a181a04ec28b013926be29989ae85b72cfc16d4bc18bf62f02376c2d10dd90dc60128370942b285443ac57310e92f765ee8bf8935319144d447c58f8a0eaa40bc817075521e643c83aa940b00ac5024379805a0de21bbc02d06ed35860c381d89abf146c12a81e6935700dc01889aa9abb18f44b54d5b840a0b1a6acc5730c09355e0688c6a884b06f421245b18fc214643f4455b90b2146444844a38b62156a1f7c4bf06ee0fbc25184d886270c4c1638183040d16de040807f0b6d3556161820312c5354e0d984fc89db13b42094d51805200b42194d37862234da1bac02d06e9353e18882b28647072c19182b2996b33b421e85450a760ddc62f8cb501c5353626f87ec8a3314642c58d089a97) (q (ReplayFast.packedGroup 6 0x22e629488588b7f13542df8c01110518e627386fc86c70d8c1d545bf8b7e135444e86390f0e02ac52088588c73175c31c88a88dd7165c1d54639952610ec4d180c7117205643c345bf89aa175c54c85bf0c7115f62be86028c73175c26f878902b238a22dfc5d90bae03a4148836109be224c21d8e2685a7038c16984d5811a0fac26a88ac8b3311d45b044d581c60234461842d11820bac3e982d718460c5c6aa442d8c6225643e982e90f190fae1f5879b05c210b41f585bf07de17643d385db0f2e1e6c3d9862f136e278a1f5c42d0bae2a9c17085bf098210b447583eb0bb2175c1f7863909aa12e437588ab0c46166445446eb8bae18e437588e916d11bae2eb85d909aa18e42ed880d13c60c9c5cb43eb8166176c2e482550a4a0b7c17082dd17ca2b5c51a8bd108ea0fac01e893703d6031c0d982b71b3a123e404894f0f710fae5ea86a50d6a1b3436a86eb07d6123c2dd83a10ad92a9626f83769527176444846398c5e18e445e48eb85c210b416f85bf07de1e1c16f84c101c6301431782dd11d638820e9c1d3171516fe21685d7152610b42df8aa5106d279e4f3860494e30b8445745bf82ca10b45a782cb07de10b42ed85bf110602cc404881f064e29c415a4b4f8bae0b7c50d45bf9c1602342df88ed8f6223b43d549b7864e378a476c5d7136d16fe47685bf085a175c41c889f02ca38a2586cdd3107923b626f889d07de16fc26f883702ca23b431685990c462bce2528add98fa1332476c85918de22ac1498b5690c702345ae45bf90c6175c2df887d9bd220e22dfc5bf087603a414889a3018e21f441b889d02ca22e607780ab0f0d21f621d886786c2389a431c5bf011a22b458a8621893e125c27088788b7f10b42eb85d909ab37c4449442d811a20f4214c08d1ba50fbe071808d11860b4e55b8a3884fb0ddc216423387de01ba046c0e30c4217bc5a7808d046622e413e8a5f106a227c2f283f3100d09f631085ef01c6023411988b91c4a2d3c340827d172908ce0468621123a08cc52f889c84fb0c7461984d50c4d08ce31085ed169e24740718cc9116102365aa8b4f0c42038c169886310ce023443385ef199620dc1f98e3105da386a046c0e30c422d3c43185ef0bda23b41f98e3105ae308c18b8625068616fc3108b4f01c6218c4768e3105ae308c18b834506860234312823304fa12fc1d3887c87e70c744c8862707e610a457948ed9c3a0b6c1938b0d0566189411b8d6090cf2abc1768e2c90c72b7446242d381c62d3c5aa82d319a6188430383c70982218c4338d1111da22c463f84a09a23219c1bd86210c0e11d430285ed0aa238242de89911bbe38ba433c6210c0e11d41e38605123e15c46888c7f1bbe219a169c2d31c3934460718ddf1119334e5a786210bde03a421e86811c5a0b546118d371729218e31080e316aa2d3c43186210bde388c222885890c7181c1e386050bda247c2a185711056218c63f83aa999320dc65accd31c552d56310891d16aa32d42e48883016629b44574cb58c42181c23a891d16aa172456b888296ab18845a7891d0bde10f45aa4c8587e626425aac0e9106e38ac3c38d3716a922e645388b9088234a25a7cb4f066618842f785ed0bd2038c1708c85118a37ac20d8aaf0a123862642c0e30c422d3c17082dd05be23ac30384751bbe1e025a7c6210bde13042f68b4f0a9e03a4688845f196a321417082cb184635e47188327199135e665a8d110c4232142e4860708ea2b5c1658c2305ba38bc3e388ff864e23fa65ac621169e332c7044b4f990a18842f68b4f1c1232d42a882e105ba22bc692c5a50c0a181c2de856f1af22852688cc850c4217bc21e82df1c5932d66428b4f0c4217bc2228e22969f18842f68291123e150c65a8b4f1b3222f416e89590fa12d3e17082dd1a222d3c3d989590f25344643089590f8132d631080e305c20b7446289590fad321631085ed0a66247445586210bda14ec48e85391c1221643d58b4f87ca059412a8c850b0a320a284c2cb18460c9c15985090c49293609680f28c4318842ff8a4d0c6e382a526ce0d0c41270e69488b88c43188471c862b168a38c2310c0e30c4238cc4e18a4d0c5618dc41f82dd1a4a0b6c530c32718b9293607188c5169e0b7469288b10a8a17242bf81ab09e20d4c51a46219386038c3108a4d0c5638445308e30949b204c2f285e71172298444d462181d2038c4e18a4d0c56360c45b85e31132266c1bb8c5f0c423442526c99b149a13043a28cb51136178c45c8d8399b6073c6fd49c39386360c71d863705c21fec2f28aa69b07038c4e18e3d1b0638ea71ec9c31bee38ec31b89c31c7e38f2721c1b31c830be41584e3f8bfe0b8417582db0f7a0c9c5868997056614146b04e3d81d238ec31b89c30bfe0b8416d8831064e33b469c4e3b938638360718adc9a53178c44d49c381c6293471c862b0c6e18cc41f87b31a522cb44e182db05f2383271cc0e3118a2d3c71bc2df0f21360e31b82e11b05293671b8a4d118938de3158635114938d609e82c49c672234315888a9c6322dc2f288109c5f200c2f288849c43222c4ac87c6972b2e5471046819066178c41c405980b2036c340866e9c5b1e0c2f187889c5720242f388909c53216c3c480ab1479389e06084169c4b227c2f1888e9c4722442f188a88787126c1e14b958bca) (ReplayFast.packedGroup 6 0x38c3ed4c7d9bfa1dc263bc87d18c71edc62ec2e30ee1314615d82c3046a0762619c4ab17f530b638282e714fd30563828c0b859e2512603c6170c3617dc2558898865f120c1974c0582ba351a1d0c6d90dee12441d08594980312ac64e4b67879e2d9a5d5c34f19ce211a5d0c021004a2a843944b9589562dc46738ac5099617e42fd836f075e31425b4ce0b16ab1fd4586c2e70ee12bde2e18aae959b197c5c882450675170e24b85c2867317a416f82dd0f021dec3b687790e061df43b7843f0a521e0c19c8ab788ea2abe5578606867312ac6a484cb099a0f7c19c8153066e2dc4673861b19260e046034ab585be2882557c60b155715ec3294a9987b210da549c4e71c1d28e61ab8404946f054c2664a318c3e2bdc15b4a05922e22224e6c0e11be60ada4e4c2e71149270e173888a933f222c4c8c5f713b923fe17c8c8a917f22fc462c2df0f01230e42a8db70ef522fe4488db70f0d21f616f82dd0edd218e3d387a50e4736dc3b64655971a308a31dc5f10bde14cc32845d7911a177c43f45bf8df6177c4f7423b9742230a046c0471b421fda023c0470bd208ec2df85d70bb6202c046876301c228e44cf80470bae08ec41c823b008e175c6f446399aa223c22f1c6af19f50c76165881a847708ec02385db153508ee11d85e3063a18e431d80470bb228dc44c82ed0f0518ee11d85e30c62011c2ed863b101225643dc82e90ee518ee18e8af50c75178e55982df1431170e24f83f389ca0eaa1c6c431094a105423a84cc8477011c2ea8ab6843f0dc41c64047811a011c3b3821f047616fc45a85dd0bca230c407831d146d08ee0238b5c83ab0384219850f056d05ae0b7816b00dd011e10f804707e628ec10f80470bde07541f98449011a1c8c5ca85ed063a187c15a89910566189c07080dd047612f403783a902de12fc2e1834887e702340ea85e30caa1c8c1f985ee8e472a4c39141d58c72290c0ea84df196a30dc0eac08d123a075443e85ee867f22fc2ef889483ab24744314047843e023431b81d50e46209453e844901c210cc0168377056a0cfc5588047021121f6224876090c722c42ef889083ab075410f468181c210cc5028a3083ab18dc320808d09be075445782d718461d8434088090bc222c2340c0e113990bae45385df111d075631b864105b6023454c8a7b05ae0bac6118d4f005607540b78a951c2e177c3e442db918a177c44c421f961a0b6c431808d043e38745ca86550892318c34046558e9e17943b14639811a2ad210fcab310c60b6c17086551c262d14315821f0c711a061708e308cab02343a9874f0bca1d8c4e4808d0c5624743b042db85b62c32284c49910f10b6e43182db0a121a0432a844913862b342f946818a122d54315887c8a13142447f8680937f15cc1d548ff85ba0b2c70f88ff1845167e0e489be8a13142464381cf0c66336c6c3859f197d142629d8d1b10f90cb622084b918da0fbc2838aaa85b7218c046829105b62abc284832d0ea5142655782910a1221f4196c9c3065a0dda4e1c449148d0cb65b480e10892187c15a89c306592da60708449196e23d2284c509155f1a045b482e1155d2da604685e30c56318c2f6845b16d2154416e8d2496d318ac16e89591c3d178e3ae85e30ec5298666c88368a1318ac5218c0085b72da429788370a12218c16d8bab05c22982284cb6910c618ac2844c01811a16725cbc04700dd2da64318d1b1c15218e4318b6914fb29f42ee85e110152da655b85e1153529ee53d85e10bbe20123b5c76b0bc21d3a5abc5c110492d562248b4f81c210cc59bc5f1159b14ec2a78376957b1274680486390c62af44564ac783660da45664abd9bde230a476c8ed19d92a663b585df0eb92a4e521882490fb023443e4a338e46209422480e1086632cc1bb49c3808e031243ec9c90ea5218e431887d0bba26de71b884090c7218c32a89b71122142e22480e10be2142c21949b790c6177c45848ed99f6142e2858a3091d737b44194655811a1952431c08d09be1c8c412844901c22de46bd4825938617742ef88928e471dac2ee87628cab1d4c2cec2df0e8d0fbe317862285932eac41f82cb0ca9038e6fe8e04811b038c1f7808d0bae176c164859d10160c745198aba8b3b023416485db0b390b2604685d7059221f232acc5d104910a641882e111150b2604685db15360b241f78327143e00244a382cb12890b2604685db15362bd450f408d87de023443188b50bca203c214883d0e7e0b24460863b8c6232122e5c0c7166d16fe2df85d70bb2224a2dfc8970bc622d22cec3ef1536038c0e7831d056515f661688a889ab18b4303442d85a622aa1f5c32705750b4e291885881c7038c04688ec81c72bf416983eb01c610b431d857d0bb2176c26a85db0c7616744f1831d101116762ce849d0c76181a2bec0e3011a22b2216c3eb05a63824071c0e3085a18ec2ed85d909aa18ec2ed85d70afa16744f1831d1579167631d85d90bae2b1c449831d132219542ce83aa8afb12742be44d59022302c44c442d982a038e04680e3118610b446042d389aa0b4c44e44d589aa175c54c82d38b7e37dc47588af11d60b4c1f5863109aa16fc05985db0bb217242e5889110120c7431384bb052a2b5c391847518ee1822475c2d309aa16fc1f584df0bae22dc31889590c0e1f3c23a819515e1)))) (q (q (ReplayFast.packedGroup 6 0x13e430a85f916ee1b0c34486b519762f5a06bca85122501be2548be88093035c02482af00de03f418788b10b3e1bea187c54511610abe02480d7055e226c453830f0fee211c229888d07ee230c04f8b7f0f21230e06b8049061e26943fb484788ba02fc4d2430f809226da157c0e100df261437d4049809201bc06b8a93113e2b64224888f08b6215c1b584551bde2202136c4ab1186244c28c878a80df331c063804908aa1124549806f110a36f4449406f998e03f406e80290092115422d80d700de09b44298519110e152c4ed426d89560c3a118c4ab108d02262a580f880df03f406e84491a12345401482af03ee08c4133806f04da224404489ee9a1315144484cc781ae2614663894699d316c43f84cc781ae01244c28455089227bc3938db70e0922fe45f87ec8ab714644b240f98ab622aa024c0d70092331c68480f919d134260248ad901ad33a6695829a998f012406b8b0f8fd620d458782cb10392c3e41a82dd0f962c3c5824ad9930a2c120d0c1a10535277e3c482e7116d261e1738898898f21fc4898782809335845498049098e1294255883301c2111c6c344c780922a4c41c84c7018e038441989871062114c674882a930f20cc5fd883c8a0310842e686191c8613fa263c04901ae26144a34049809210a66e987f280e3163c620404980e22a4c02484290a02031c07084c7130e1fbc3f08ce90fd1261e6cd8dff084e0dac6d2442988a610a43f34501809201c406b8a930a02261c263c4ab098d261e4c38ad90fdd261e70589d4809301c406b8a930092031c01480e101ba03f44c3845310fe221425584230b9a2ea4443854d13b7099c4e88726930f1a8c2558d108d4737a44ea8ded084e104616f8d36809301c406b8a930822111c229887f110a2e3440c89db13be252439381c9130e012417c8a13110d104603884110956331c6884411952637a403880d7198e11744ea8dfd13aa1a8c2088bb505f2261c15886f313de06cc662c36b0a3a13fa5dac61b0b160b7416f860b0f1615ec3b749d58e1e1f7c3f187e10ee21fa41b5851d02be34242c7859319ce129c60283b119891a8e4ea814703ba186430d85f90bf60f4c2c58593176a04040a4833b099e0ec404186c905ba1a8c12e4bb593b6009c022806f064a261c3798bb513dd331e21f8d2498671f6c5c687e8976b0dac6734501887e261439344c79bfe1fa218ec31d06470b7c17387f4863b1dc4170878e80e3383c69f80c700e236f449d407181ae383c69f802901ba2a4c22380c700e230cc449407197422ed425587e9063a12ac1e8837b064601bc0388e13112a162c28b84c705f22e4415986b903660db428044c78b1612ac2638d27161e27ba5daccc700de2fec1918bb51035331e038814717422fec4348e13112a162c5d48bd30c3617e42fd8cc69c27012c2a6826713a227ba69fcd3f01ad384630b8d350b1e2602307c60f09f9383e70780d69bd337a43f74e0f880211746d4c0e11a7d2ed62fe8bb4979f13345e78da89c1b2c144d882e30f9537ee2248299052e03e46fd89ee9c130b9c3c04dfb83020ada6fbc299017e1c9c3c089b105c61f1a6f9c8c1170f0b9c3c640d781ae2a4c5c34df1818e12ac14f80e9052e244c3c4870519da06047204d6185320a5c07c8d60970f0a6414b80f9170d377e3c189ef05c626c43e44d61856e06046a540d79526035c6b0883d108220d441c844908b61154419882b1bbe20c26b0cd611b0537be0638aa09ac3035c5498d610fe61fdc3f7844908b611546f1c7e90fc21f9c6efc4ab07ee0dac21048478902211a6b0cd611c152df615b8b7d0569369617088609ac338dc06b8a931ac20b7c6bdc78d08aa1e026b0c2df05ba1e343c4876f0892116c3c188c30a3235743c5423585860acc11a8d608d5b18f448f430f818e187216bc7d30ca6256445640d79526035c6d287dd108220d441f82ed107e17dc41c8719105220b414f80e905ae377c41984ab1b2631046bb8da90b1e121424084790d8e20c43568453061e35ec4154ddf8bee1c6441680e901c210fc223883106ee12045318da99aee13342658bbd01021a3a6d2c0d716d1211e541833709990ce603c81ec828f0d3c1a888470956108206bca93053e03a419c87dd105a1c64420879b106a20e428f8777028e20cc255832f1062114c415836b1a12301421384210b2617341ff8b71025a19dc34380d6828f1ddc54980e1088e0ddc07182e9106e1ef44a784e3086e11b40a38c50905f13844174d8786ee10da642c60b0c0e15d432943399b060ce471b87f68673321407080c71526361c64280e1018e369420084530671369668884ab17f623126d0cda50df5361e3f787e90956109c5fd836b0fce114c3f04d839bca1faa6bdc12d19d135e60c38c509aab30ec3ca4d4789562eac5b88ce70c3617e42fd83cf196e34040af8d378f120dac3bd4d29804200942134ced879e0d3c1fb84ab14262dc430d85f90bf6164c6768d009a4b23143f34d119bda1fa2680c3cf06760ec45c7824506d61b0267dc799171a1e9a676c15302ce3322669c31d0fd13326649867717a21a1c65d4b8f86760ec42678253171d2e5e0138b96996f09542928b72996b0b743e34cb398220c1c2558a5517f6133465d816719171a145c84c85856e2a4c15a82391b51061e15d8187058531f663e8c7f859e) (q (ReplayFast.packedGroup 6 0x124038808901ba03144b88cdd19b617c41bb854b148e03e206ec0f7020d03160628ab3018a20f441a8071009220e406e804b10560ddc24682b6818b0224038804902ee009c07b8a1f018903de02580bf053606b449940c5809201c40bb804b06ee291c0448267113a012c022802701ee031432a89630392050a062c4ab02722214062885282732a5c17c8139157607240a18b7b104104e625580c5027103de4f7898501ee0682133c02711e105de04480710092041c6b380dc820f02fc083829b0052236a06ec0dd009201c430f861d06f216c40bb889d1122167c25588ad115623242c58d53194505de2d8854d077d04e6489877a826f05dc08440dd86ee01240388a4701ba227c4408857111e0dac55080c715b10376024807106ee291c30f808901ba03e4271855a81bb104406e81f913a206b437e40dd84ce09e406e8139026d10462a088a90a8222b42808890811301c4024841119ba20dc02480710822336c66e80891139038666e87ec811301c4208804919ba212c48d899b01c202222adc9ef0de6156c55d484b80e210440248cdd169e22fa351c2dd01ad1a2630285810ae6181c24b83aa8bc736ec21140e181c226142f1441180e22c3c208883d156601c441c8da9106612ac062882b0e3616c441b44119ace10422a3c04b06c2151c1cd4681804e041a2cfc8a90a8e167c55d441180e2187c20885b10ca3379c3f6441180920ddc5238d11082212ac3f989d50fdd10466e984ab0d46031c15a82f90822339a30ec0e1148e261435745b18096151c2cf800a8a032164246c4ab018b14741b580c4859b33a43f740d781ae1f3a038c18900e2360c41a407180e206264968d4a818b21bc2804071818a01c470587dc80e301c402480c514c201242f7863d0be206241bb8d8d056f291c41941898a8620da062cb6900e203140c482b7059a1fa425588f50c7a1fc4279891b18621dc40af8caa871b125c24f84e50fc90b3603880c503120b3415b430f85be1e2a166c04900e233646f342b7856e0b345e38c22859b23d431e87ef0fe21fa411a82f914250ade48d82b70a86379a15bc8f50c7a23ac16f81d58f121e2c28c877a818b012403885f1009201c406281d10a7e1fb429f8a7083a319442f740c580e201242f880c503a214e4340886283a317bc31e85f103a226f46c041d18be2291c4de8376818b01240388d670be214542f7863d018a074439a884b10e21fbc459889305960954611823505f22dca0e8c5ef0c7a17c40e8863d1a222314255891304da150c3c341d18fe216c42a187ec818b17bc31e80c5184617f417e82cb1b15035e3e487c10a321f42038c07101ae359c44f413b80f207aa06bc0d700e22a9a06bc0d700e2012409d80bf03a20adc0ea8ddf146212ac5c680c70c3a206215bc789059e20820e8cd670f1222140628913030f12ac449413b863a04ec03881410ee21fa40af84ab1119050655a8de8827701c402480e108661abc2738de8820b0fdc5738ac481af0a64082815f0092035c25584cd122611d416f89e081af057c16f87e901c2035c1c687e6820b01c450e40fd88021394157841480e301c441a80fd103a0b2c3f58103960a0b344d887ca81fb0124038883501fa027c6f287eb017e1e14440810314aa11d424688a5190a2272081c4f3018a223a07ecde505321faa038c07101fa062441981050fba040c7024105813e02fc3bb8c791061040e25580490fba1ddc4a38e0b05d205043de80c711fe27aa07ec07101fa040c14d8b83106d040e07187dc81fb01c441e8049113620cc25580fd09e604ec30c82f9046903f644d883317f6031c082407181fa01c408180bf18f9040e07e807109e60124081829901c630ca07ec07101fa02fc5b480fd00e202fc0c48d1109561a240c3418981c20adc30f88e681fb03f414c842881fb03f414c8b6881fb0a646aa82990092226c0388d110956100407e81878ee2057c44640fd8532226c68884ab1a52051c63b899701fa031c47f830e81fb226c07e82b480e3061c0388c2303122e3444b4189830e01c4070818912c501c645388c3053e03a403881d1116101c667d8cd300e22e343ed48a78092038421980e10d5e06260c482b68e4722641738782830f13cc02480c5030e225c44484ab12261e320c3c187118a37dc3f34187809213cc062818703a21c8c3d341d189e62e846ef84ab0c3a37c46004187809213cc062829f01d22e840e887e90f2a12ac30e8c01018e33b417c818712b507464538862818b03842198b7d056e0ad41bb81d103020c945cb82970189230e43f8b8d103122c63cc87a70bfa0bf44ee48a781d201c4688489b81c204160838105010e04e20a0c14110660ba43de820313d60b1c17c8325144e284c305857b10750e465138414827720c42e6842106d620ac62288368207038421983770862105420b846d07220f6409d8102911b133423a884785c6181c3058aab0f6d0506218818b02811e4604184ce8d13344416f84ab18ee1c1410189eb058e0be41928a27176905060a082c6861f0b7416f82c30f02380c20a42af9bae1e0207ec4ab09e60be41928d4716e2284c673861b172e17e42fd8d010292040a038cc01079e12ac5fd8d290836051c1fb8ced060e0c14659833508fe11dc07e8079199201c449340fd88ee11fc28f836b079e12ac0f681eb0332) (ReplayFast.packedGroup 6 0x20240d78d6f04350416074879106061e343b681050f1e364c0a18a1c820b1e043b6878d0ef21e4402480e9086a1e0c2558141020910d63c380e90f221db43c6841b02ef050c50d4105860615045d58ccf140e0a9c0dc88910c360f4c30c85fb0bf205dc65b882b0209050618185410c360f4c1818619140e186c2e685f90bf60a9c642822b08ea132c2668405075e050436441e188362e6c0a18884808307ac5f58040800306e40f08c0f0001094e1728956843f0dcc21a80c70f7d00061e881b9036a00040f0c4c509860cec12981e1043d00062a08d49000219cc1548c4b0ba228e2415c47f0d811f0627087a28f7f0aa457f8a068f2301243b940f78f7227ac53340a58092029422a843f01ee201c3d488350f0a228c44783030a02272441a82e30f962bdc44f40f7814a10fc229804901ee223239ac497093e20ba07bc0a508aa114c21f840100921e4407b87a10f3a1c1c3cb87b10f4e1e7c2e1c4ab0606057c68385cf054e234c19d8c050762088c64940f780920294200843f08a611543c887bf060603dc4c3886f1322230207bc049014a115421f845308021e443df815f01d220ac181815f01ee312439a87c102be12ac65585ff05c6170c5d147c189560c0c5958d070b9a17e42fd8bab0f811cd645a87351a8d03de18188970a5203dc44982e315ee1f22415c84310a2217c42a84ab02711f062108d010c351efe0af88050956133447e847510222abc17187b88f231dcc6bd876d0e061df43bc87830ef60c0c2558c490dc332dc4698ce716e2281c30d85f90bf6218c15340a5814a163e41a878505be38343f5441184a6056c19d40a5814a1e6c4188777082211242c788328b270bbc61a458f87ee120c197840711f21f72208c04910621ddc24187fb0e3220a44168411061a0c2c2c7882b088e20cc25583f7158a300426684cb080e0ebc0ae811519262fcc5b38bc11b5618522c7c0490ff61044184881506160c3417c883d0a6a184c294883709be235c41c44c7816e299426384068a6b20c43bb84830e3220a441684cb180a0f7c6498615106e0b140868bc1124e137c2c78838898f0fec6b14411809220c43bb84830ff620a441681c9088e20cc25583f7158a13345038407002e05740a68410839320f402488310eee120c3fd882b016a14d40ae8837105a20a438c80490ff620f44158529098e18646678a070c36132c67e85f90bf60a9c1ef81c88a6b20c44158529016a120c26684d107ce14d441b40b5816a0d5c4a945358e3220a441684c7951206f451786e10c1e312c2c98d18814b02943b6815385be1e541718bb6814b0124052844902a6131c29a83030f22267c43f479185ce36dc44c44c78ee61e3c3c183031b25054e22d844902a6131c18188050f222022263c4c71096057c19d82df0e4636dc6ef472398ee35746cb44c782be200c4028483120d054e22d84490ee61e0c3bd8c49143905060a98db0814b01240528df30282131c181853585ce2042263c0e905ce222c40889130956226422388610a5203dc118cb4513bd050607487730f021e3c18182310e46111c3bd852901ee28844ef40a5814a1e340a088a70606057c19d824b03472c843e940a5914e0c0c02480e9014a106c255845d06f605dc42288650f02057c09cc3031656341c2fc85fb171d029645383030092029422e88690e5221fc3c1837b0906057c09c8b2b112a0cec26384d10a6a08fc1298245049612bc1ee87c90cca15ec36785c507da16141d780c59546185a052c447114e0c0c0d1815f17b22cac19d8253048a1504062884310a6120c48984d1095e199433986cf07da2f7c05a80a5191a0efa062c8a7060603a40a084470346057c19d824b018a14a407b89b11c2915060108023054903160af8bd90e161efc3e08529018a2b4a0d1c447114e03a4381877d0ef21dec29480c51439050621488a7060601240748141083611741bd81771a490506453830301d2344422381410fce1f846a68529034615020a0c30315960502453c0490ee6226e16f8d7d0fb122363fd879b106620ac6248aa690e31e5c3d887a70f661876255861c90df12ac1818bab0a0234a44698d9316e2339c503861b10f617e42fd82a7196e218e0dc82b702ce340242dcaaf0f99212e43f88531892300a410c30315951e463fe84df10161464356880c8cab20dc642883e8c3b17dc68345b182ce0ada2cfcdc706dd156e1d7840482ef05dc1e741398272224a2a0c0f71151068e07b873510e21fbc42d81a316121a4c4a781b9036a11d4000cd49024619cc32f82670d0a000406c4501837a147c6678ad11b5d031618181bd145e333c6d786e105120a2c097859301b21a0c34380c50cb112362b987b880ff01fc3c8438796ea0e1a208c2a70552034c64643cf88362eac6008b71079e0dbc2fc85fb172a1adc23f86c6877f312c15342b79a0e281c30d85f90e260f4c5a1429b834a27ba13cc1a50df9099e607865918960fec1548093080d07260dc86c08343174c30884fc82ef12ac6948b7119ce281c2e68a2f084633b4401413981d204e4223893b100a1e9c0a1c51f060603da09cc7fd0f3e217c1818aa901ed041e18182fd0ff103de0de8a2f1b5e1b8427f828b140e00841e98593069e12bc06c86830d0e312c062c67704a62faa044c29d00e3069c37c4049831201244db87f68093))) (q (ReplayFast.packedGroup 6 0x105c00080e9014e21f21e8c1670676020c26843cf92221f72149c4e10fc9099e18184ab079e300430d8a0709f20a9a12ec2e30f19031638282e312ad02ee2e889770532027c20384830e09024e05c8093080e173412e86170d0e08ac33b40938172024c06c86830d0e19e433b80bb0456005c062405f8cc6001c32c868701b2017c02e81231a3217e45bb41bf95820a52053c0a71bcd02e61e983d10c35029e5898c57060608242bf80a702fa1504149860b08ea087c091840d01b200641338682814f2c4c62b83030a820a040ee82950172029c30584751822303c091814101b212a434186871b3e06fc33b81670676069426841c989561a4c30d81c909f220e2280c2e90eed131e16787f8882f012400084170f72131c46e87d8898f37643fd44178092000420b8d2d0fb1105e16e87fa882b0c0c263429b9bca20d2000c0010b1d05de2558cfc800300044cc415387fa11aa0a1cb010f7902964a3877705d2038c3de8aaf0406125c07e4001814a00040a18153122e1fd20a9c2e7122e1dc20a1c0a51c1504fe42785f7177502960528001122e355207ec2c3027e0b1a052c001122e029402480fd0fb20c0c3b8815f0e460cea07ec0491bb2208416f8a1c814b0004024815301fa02944388df302ee1054074814305360c0c2558d070b9e17dc5d582a7145a21ec46981b903a232dc2d8429b91320b943e4829b188d10563fa861d0fd105de40887d9017e0a741728d6a814b03f40bb80a50f421e7438387b10f4e1db40af81d189560c0c68385cf0b9a17e42fd82a711a6108430d84cf045613e41f940a582a6000405281d10fe50fce59c85950d821bdc1f1866483a31e3417181d0814b01240bb80fd02a6000405280e90286105c05f8501017e1e1c0af841508ea125c24f890707e6224a280c30314a6286c0af841105c60cec3e4824504aa12ac46982b6882f0c0c38787df0fc61fa425586e082ef054c00080490fb202fc024880914a61ee4171877281fb03f40bb838d94061eca0bbc0fd009237cc0748177028628641738b4682ef2044173877281fb00040a980fd0f2a02263d580bf011103f600080a502a603f40bb436389c235fa0bbc7f302ee22b20e8c7d3017e2d4a0bbc0bf0c42105207ec0490002054c05280e902ee050c07e81d105c60d8c6a887cd017e23ca1b1c7ef071a211a0e8c17701d2050c07e82e312ce02fc20a841714a6125c3e784e506c503f63b88789017e03f20bbc7d90ee6202405f82e31819054e024815302ee21c40748d9d13820c0c0a182e1109e1d0443d88990956341c58485cd0bf217ec06a8cb7162610844318c0682ef30ec6e9800102ee0b74074814305be1dbc3c48aaf09ca375a0bbc0491bb1050e18185010285054e61d82df0f0e01246ec841b01d20b7c0bb878c8003054c000883f03a21f742c9877683a3054c0008175957e20fa000c153000202940e8815300921fec3cd871b02ea170a0e8c5ff03a1170e50f883883a320ec69085eb0a7e20da0a9c1d102a6170a31dcc090f2918066618c930c2d170e0e8876c875b186c30c85fb198509f630d86190b1a2f4c649425d87ee0fec06c421f814e2d420e8c001014a07442e1821f05ce097427983ad094a12ac13e8898875b0c0c667421f843e0b7c1d686010956129418184c70fe2225431d842f005a24ba31dc029125d087e16f83ad043e18063008df911651806181815f1655087e10f87f105c6307a2e1c5c303a104fe09f81128b87012444d4535820e0b0c6b88296875b18f42f741d1800202943c883ad03a21e2c2f8853f0f0d0eb618185ef0c7a1e2c1d684c796d6173c51744358c7a24821dfc2e518250eb63c48cd90f0d0e8e31e89d884fb29dc13e41d18b4a074212ec63b116d087e181858b0c3507263498c01158e186a082cd5d10190006052804900021fec3cd883d020a072410f8613154e08c60de851f1201044624180b7098e101c346865f07f6057408884d100ee048210fc0490ff60724184881506160c3417c80e9106e20c438c8829090620b4266815d0996087c41f85f70c020bbc6a08bcf0b520ecc2ab83f90745087e41687190ce21b2c29a82c5190a11bc25083ad078e0fb42d28652839320c441e80490ff61c64414882d04621294255883304ba20e410f81c884bb06f428f8daf018e2cd427f42318906186450384cd099617342fc85fb054e05740a6840503723382082c77700030124082815f00021e843ce87070f2e1e9418184830676244c67f84d105c612bc0d28223044e078651182a6834b020c0308ca50d42097209cc57f034a1be2000c001027222b20d2c1a5138d04e60008b9c816b0b7c3f94001820a10d4074800113860b9c48984ab028608c2000c105086a03a400081e110ca2114392815f10fe12ac2e18138800302940828435060603a448984a5095e12ac0a187bf1152000410f88908003120c0af8411122615045ec833b048a19cc60788591172000405a83be8f7f17fc08284350606057c59582e31bc203a448984ab02860cec11f87bf105e06bc10d884309c63052421c4df04062aea417c0e9020a10d448984ab02860b8c56a47bf820a10d407487bf10570b7c3f347bf85be244c25581431a9a37a221ac04905be1f6421a84c585f2041c17180f6886b057c1738811059e0b8c595833b0ff21ee4406823f0af6) (q (ReplayFast.packedGroup 6 0x7ec1618c22851f303c4c0805703fa08442b483ed007a0e0c1c08385080a099e27d85d1038e05fa121c24308ea321442d4243843605945f381450bfe019c183830302ca028c5ec84cd09a212ac12180ad01de03d406d807d1915090e0b284cd09561344051830705fa0c0c121807d01e6036c17b867d0d05090e0b28bd9060a0c1c17e8c90836f199436788e1007a0fb20a2c1450f1a0b8c0a282d7028a086c13680010f1a059424180ad09a22f7c0b2848309a20f746db889707a20adc489806f06761f4c2bd85a50e7a213443b835106f611940db820b91ba1ec20dbc37b047e1cf44268877048a00f464982ad1159051610d81650bfe019c5f3833b041605140db82e304a21e2a0a2c06f0172120c23f8779028a1e2a0dbc16500de02e460784d1036e0f840a2420b8436059419d8be7051e0b8c121824f0496082c23a82670f0d082e3bc85a50172059415b84cd09a2082c1ef87871926137c7088788851f169410d816517ce17fc03381b708ea120c557876e836f059403780b9181e06dc15b84d107a202b44a98bdf01ea0e0c1a8427d84a22cca0dbc165099a12ac26882b7181e0f44037833b01720ddc30b85af04fa089c56686730d721a1433e81b7007a14a414782f6836f02e43398c0f06a20e7c1d783f306da06da1bbcc0f0b9a156c1bb420b87a2059419d84cd0956134415b806f0172028c6078351073e0ebc5ef8405016217442e68617044e09f432f83f31206082c342865b01e605fc0e080da86ef17f42fc85fb05ee1aac364435187da1b3436586c70ce217e42c841b78a3e10340db8ce2851f0a3c07a80f303d2036c0588b1e855b12940b286170b0a17142968377085e031c079426f84de103214dc5450afe2b7a137c01503a9051619d8259028909b6033897884cf15d4305421f882a1d8a10dc0010ec20004033874d052e00040d7874b05c61d1a033c0671331075620684d101ea01f45ef838307da010c33686ce83a301e40794005977e001406d84ab12da0ec41ac406780ce382a0e4c4751359019e03388c4837f181c052c3c70149067e2b982050435019e0338de4828711d42418ddb0c0d05065108d78814b2b24250406780ce0b7416f82f90ede0b2c61189eb0e09019e033814105be0b740b2876f1aba1e2c3bc870302861dcc64f8b09019a2cb405241438f16059464f80b3174a1e2c3bc877d0e060594596876d0b821e242c58b6b0c3617342fc84af17a2325c49340a581662e9405c81651932050c05c80a482eb11fc1f084d0828b326419d8601095e2e9a0a1c47f0c010506000859c80cf019c70540dd802202cc01b803d03222efa052c0b3174a059456b82b70b9a029206bc6590cd2010a052c27d0c2d019e6f2800105220b7c16e80670e8e1dbc0528475129e1942052c2910f02380406380b302ca29cc3be82b715e22b5c26884cd14aa103400885cd00fa0e0c2528d110ef6240c4f98d351bd1019e16e82df0002024c03387470f021df43b7816514e600dc55b8165056e028c5788d631599024e1a8834d108a28d43aa406780421c9470086fe80bf0644492400180023682024c9eb0df500ee01d8c8c80030124000805f1a661faa02fc29b00930004049891101261f740ba809300be000402480d71066029422a8dd1129a2cdc0338d8c81af017c000843f014e029604980a500bd024e02f891701262d54705809380be0004024809301ae11546e8894d166e029c03380dd059903860ea878281af000402f8093122e1c443b88c7f05c61edc4238497093e1f942b982050c0a194c13789548127017c0008049012611546e8894d166e029c033829105be075468840bb9016203440285190ff9019e22a804b0a9e29bc1ce835d00cd029e59b8cbd18be10cc66e814507b20e9424b8c4e8127017c00082df05ba1dbc0718aaf1c06375c2b986050ca609bc10d819f0e09017e0008093079e017c62987770127017c00080a701260b9c053800102821dc2053c2df05c2017c3c740939a7a1fd2047c2e705c61f52045c78f05ca1dba02fc05f0126000202fc0bb00bd019e1fa8067011e345c045405f814e000402f8cdd106d02ee053800100be112422d8833149e2acc6c640a780be000405389770d5e1c1448984a50956373c4f740a780be000405382df01c2112422d8de317fd029e02f80a70002017c66e8786814f1dc422d8449014e0b7405d8d5d04da1e2426f88be81771f3435684df01ad029e224878280bf000402f80939062275c692405f8002024c1e78093082e017c184881505f214040a1405f80021a4c02f84ab1802186c0e484f9107214c441b405f96121a4c38c8829105a03a40538777090602dc10f899512a6006402f40a7850205f40df4093882e029c000804905220774074898b0176024c241814192ee1c12049c303017215040a08c0f056e0f4404982e304cd05060e8834d1589029e20b8001014e318c0a084830ee105060a087ec84cf0c0c1e882b7054e024c0af8cff0676099c2684141856e08243f187df0e1e0c0c0ee81410ee212a40af833b04fa134430b82670559074618184ab03a2326a049c2a701260aa2053c0a708510ade2578a3684fb0cec26882270349099e11181a4814f105c18180491626029c5d58d1103a30c0c05c85410956074413388d31802186c0b3836b045609f415b40a78836) (ReplayFast.packedGroup 6 0x59c64f43f3866631fa14ac5d50529037605c8600803f007c06e406f8bee01ba1e9c3d307e5192632186488dff177456d460f8bba329a053c43d014d171e2e3860e804b00945b34693808e2c2226dc0470d2511ae1bd8d8886eb0dd462c432582da0ed4002832505ba1e443c3849d092a13843bf432588d60c945928770864b0c943db446b841225e4192c143052e0c94382818318e20b1c07e8a27074a0ea46e0416d8d0605b416f82e309b6077423584fb89f6145c5ff44db88d6149427d8794882314944dd416d876a1314002841102da0b7c17181dd09f6136c3db41ab8fda253c0d5849d092a067c3f244db9786127424a87550fc905b61da800505be1bfc4cb874b1b2e1c4419d816d0236046452a87e90886136c24e84950fca081456182c7064a289a26dc60b0ace16042b985bb0fca0f7425a84da8e9726c46a546ff85c60b7c61087b688d72c8c3e9441188221d2416f82e30e9a23743a54411800a095420882e306761d2c08c814b0dfe12542358755840a03f237fc7590eaa1bfc30585670b0215cc2da85bb075616342338bdf0c01131618184c50ee6131417e8775098a0ed43be800505f20b743ce87bb893a12543b78ac30efd1e7616e87918f0e253c3b7477d85f2050c3b844c58efa0c0c262477d85be1df2011c01f00461c1c12a852503d50ade0ee82b7051d1df617e877d0fb60b8c621477d85f2050c133c2e304cd1d0646c829688d7127430e43bd8cee1b7c3918bcd0c2a11ac661848b17be04841de85ba88d70fe423e846a8e471734391473980de18645dc82948e4b1c9406382b48e4b02cc19b80ee875b1b8400284c102ae02b438c8c9901a2033433b86df179a18641d6848b14d11c8e5e88c928e33055c05680ee883f055c056841f01dd1c0e70587f48dc3058464f46d191ba1eea367caf5152d01be2fc85fb00dd0a5630b86190b1a11a2037c5cd00dd0a0e5f2833717222cec539828301ba0a52366c683170d00de2c5851b04aa16d42dc83b316d634d418380370ab6063419b81fa8d8338d462843bf85ce0efa35dc63f19951abe0ab833a8abf157c27446a58a9e252a350c45712e11a5e17281048d0700141da868d000a0ed431f86490d051a56302866d0ae6181c24a87a28d070ed40028695184618fc34146958c7e181c30283c70b0712544df85830ac203f2346c63f0b5f25642d746858c7e1922341c2cf0cdd19e63038605078e1e1c24a82e3075615cc3e6466f963619b430385c30c0919b624e85810c1119a6074863f101222a452f81d30df912363038605078e1dcc24a880105c61232324c6050c0e0f1c2b7861d892a0eaa301c63f05be0b7470345c38ae616c624a877e8b5f181430383c70ae212543bf82e30f89087e3b2821f0e9d164e62e858f8f6e18142c085730c0e12543f2457b884a22da2b4c5e9098237ac324456385ca1f322adc51b04aa357c0f681bb006f00dc01e8a588a031ecc45e88b7082a204227dc057052d105e6cc8b3d05ca1f421f0cc7112c90ed61da8b6307090f161998e0a876b0b9c1728c1306ed0e165a087f486ef0b84586436d915e0b9c3c3435198e230b21a7c40101d2030a16bc49d0c0509f613e88ac856f01c414b42ad8c86181c3028495142d0a3e4bb86fc84fb22ec2ba8643078909e61a784fa80e306b4038405780ae06a4697426d88ea2f0a002c0050c1a0ccc200826c84cf1edc4f5895a849f1ad45ea41fd8802030a002cb2f0c1a0ccc200800503f900860108d68848b0b94173807a84870a5c0d78278800b0b9c30683330802019c00283bf16a907f60028bb283f7239407a41c78ed206de1738746834f308c0a1c143058506960dc89aa828b2c442584005800a09b414b8b05034e2272037c6d114d10016002821b04da01bc0a2817b85f20c0c17e8c230586050c6b9414585c609f40a28977149e25920a2c1650eda092c19d406f84da01bc17c830305fa308c16180f702870a5c30f88d880df086c136800500de050c0b2833b0906095403dc1050ed901be0b28b3311f20adc0a2806f00f603d20a2c70b11ba357438382550e7101be59988f900de04164bb88dd12ad01be0b28bd900de134408287930f3a35743d78249034904160b2824504aa2f7c0db80f480af28043c94031820a1ee2006c98b0f6100160a2821b02ca09b45f3824302f60cd42418475000a0bf418182f902ca308c10481c70586182c0398d6d01e6316c06382bb0ee500160b28bd908fe120c23a8305060e0bf418182f917221ad4342805701ea00340e3800518ca1e62002c0ef01ea2f6451e8031000900360068ca080af0c1c18286710cde11d417e82f90162015c61181c78586182c0fd8dbe82f7090c10d8145041205945f38305060e0bf418182f9181e028c5ec806f099a1344255861307ba099c6a483e3049e01f403b80f501e602c406d86830d0e1a943638ce30d2e1aec2aa81fd02f60db4108856706b210142e8817f051e07b427d81c6851f145461186050586194c2b18207045e1712133c165099a184c25584d117b2028c6078305060e0c0c5c886730d0a1a5406d8a4501e602c4671828f0496240c1c18b7507020e1420281fd04cd0a3e0b28bd9060e0c143398c0f01461334255830317221a1406d8a4519c602c405680f30ce219bc33286cf0d2a184c26882fd05f20a3c1da83b30422))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac4078a7d14f62034011c4491971003600680231bf90036006802300de1f6c2fe8b6b17fd01be01182fd1845008e00681190046026c037815501661dc2037c09b0baa04640028023076a03a420082f906060c1c18280b50166024c5c980b905ba0cd419b80ef14e6031c07b84c10bfe16943dd80dd020627ac4a788c917c201bc0678aba82071f0c3e7806f0a2e033a06ec1cf0575033e2c58ba90b7201f423440b9823202d40598b9301d210040498305060e0c0c05c87ff05061e5a05cc2f90e4902d600680230ee1026e04d8047001a17745ff409b8ab6008e1da800d0232055c05680230baa32645f380ef1796026c370833b05be02e412883ad0f6e02d45dc861904da29a205ac0ad1796033c05c80dd0146008204dc2df05f200341334023801a0ed405a8683008e040c17187eb0c7e163a006c00d0136008c0a2816105fa3192011c14500461db20a2c09b00460b3c3cc88dd1631026e00681450136058647c815582322e4c5e581190baa1b8405c800509820ed42ff87388137051404d802305f20c0c3b68a570ee5051604d83b5001a175408c8005004603a42008157015a1c6464c8be71796031c0aa80b90dc20cec1d68251019e051454789f10f7105163c986950f4e05141ca40cf815a033c06e8a5482ab0c0c17c815502722a6c04d4155876a0be41818119001a175438c80c7013600140118797195a0b8c3c98ac3157a0e5204dc00d0baa001426080230136055405c876d053225dc04f8abb0b4201bc5b5415585f20c0c3b681390ee5053e2b2818b09d104e64bb8a9e813700342ea811902ae02b45f38bcb01360c0c05c83ac813704640ab83330272026c0a7833a8137026c20d8119001a175438c80c7015a2f2c0ab80f517ce326400284c10b4a0be418382c5021a0ad43ff88cd1016162c19a85b900fa0ef209cc1190e32031c0568bcb02ae2f9c64c80230f2e1e843d6858b1af20be43708b6b0c362ee4391409b8232055c19981390676026c0a7c8dd052e06b4691409b82321c6401187a7019e026a09cc335060e026c1da82f90586046400685d50e32031c056800505c604e43058475093a125452a83ab040a1f2209cc2c30b4a159c6b68139119a2424405413991ba316c158409b801a175408c80ad1796055c5f38c99076a008c2d2860d0f421e9c3d68a550b16145c23a860b083e159c5d487b504b21c8a006c139001a026c5ae414589a6135c2184139801a026c3c6800d013604e420d880f116a21dc39e814f04b209242c585e1000a1304181811916d6186c2fd8719019a05120a7c11906061aba09cc00d01362d74006809b112e003404d880f02320c0c45a858b0bc2288c52e409b80461a0c2f08d2d0f2d003604d80230019026e01185a50c1a1a0c2ee85df01360a5c03881390f5614ec0e78cdb0856241209cc7ad12ee2aea04dcb570f4d00de17c82fd034d008e1da85ff0232077412a80370136175429280050982008c5f0813906761b840ab814f0532027c5e5806f052904e617c83030a69026e01b860d013600142f08a9b14f9040e08c85c91701026e01b8119076a183404d85dd0bc229f453d880f18da14bc334409b806e1a0c09c880e806f00dc2ea81031be900de04d8155006e04645958157144100de08c81dd004602e45958161029e055c2928005098209541da81d3093a12543c4877f0b1600dc2aa85b50b72186c2fd85c7076606ec61241d384aa046459581570a4a0ed430585670b6a162c3c441558206026c3c6811902870954357409b85fa308c0a1810303fa106c5ae8a210a4a095408c8be103ba008c1828307053e02b461e871902aa074c04d802083fb0be41628143023203a40dcc13d195a262415d414385fa308c17c8005020604640ee8d79018e07f40a18719004606e43c441fd83ba040c4568023037222a20e9cbe508122f441278b908373149412a811917c20c1418380050982162c13c85b50b7200dc1d983cd192606344728be482870ed43c681430c16127424a82e310f22b0c3e941438afe2682081c3b50372373430681190d0617740a18c2305fa2cb408141b98c1a04641da86830bba050c61182fd037220946e68b2d113d050e12a81dd03a606e46e6814305f2137c0f0cb2d1139074e41282351b9a0be4599889e837303a40e985be8233183408c80470bba17842ea81b903c21fcc3ec87ef0a1602320f0c1b9023217542f0860d031229f453d880f0892336440441b98232011c0b6874c835722d44e6880e82db07f414c414b85c62eba08cca190232052c16782e307e6056e36887988297052c08c8415059e2b3a0a5c11902da131a09cc41516bd04ae2c681b903c104a60958129140e0aa206ec47d0916037208cc2df098a04e419d815b023104e617183b5000a08fc12a8139020a06ac3db4119864a0b8c00284c1098a0cec08c811b029612c427d8a550816162c5ff8105137112c60a584c5000a13042928a55081616343a5440b8172186c30b85b50b7217342fc85fb0766102c258834d0db91d2e0ee802314aa052c26280b9000a130433286e3179a29a430c432585c600141da86830fa622b44a78963092a080c07e41398f2a1e4c09c87aa82db0c9419980e3064a05b43a5816d0ee11d2e5928b1a8ab71a0c3c643258b4a0c920b6c5a502da0b3c58d8b2707e50f361e6855a8c03) (q (ReplayFast.packedGroup 6 0x3840748297006e2e2c036818103b22cc459680b481f30314073c03108ae3722062c333018a1c0c0a580c58c1a00c40738445018a0ccc53b40c58062039c01180e901f203146ca844510cd031607c82e1018903e601880e705ce046407c8786823300c435f8417001a0b942b540f9962a138447b40e78666039c381837701cf00c4306833301ce114407c8a7681ef0aa42e780f681f303e426f836c81f3008c074803101f21afc08c404d8a860d8402641198a0217dc17387730f120c0c5b5841681f30a5c5d88b8b00da2e12073c0cf01ce183453d86831c11039e01180e9052e2e2c0c087270c1a16fc341406d971601b411c80e70569023631e8cd080cf1834199808d00ce18340aa40b98c1a02e2070c0e10f49033e306888b05b61a0a062c0310fce003435f87f0814b37d40024031814a00c45ce40a786062d6a052c8ad00630ed401880cf014a373430680a6814b03140678031076a02942a284df0be2293c16686a30536103c4a740a5818a00c405283b50046046452780f90b82057c0c48d911129057e0af87fc8313139c44881d31609057e3f08d8f10a9046606781b70769031601888dd12ee0312067c031076a033c12780cf076a0ccc30681ba819f00c41da8a4f11ba033c3e382e30f01033e006868302be17742e088b28177158416340318062033c1da80bb01c2069c3d240bb8062033c0d380cf076a06c406783b50d5a008c1da80cf0d1a02ec01e8119110e220412a85270311046600686830bba2a32067c0cf1aaa033c60440e1801a1a0c3d785dd16621eb2067c3b5019e18f4018893101c2033c05283b50232008a0f0cd5d0f8d046631e86050ade181c6ae81e102321a0a0f0c7c705c60aba08ccd5d0bba04640b28b31046a0cea08ccb31113d03861da8685019f008c01880a5076a046412880cf126203840f04251819e10f40c3cd51125d04660188dcd076902ee429800d10b900c605283b5004600c405d87a70bbe1a0c3d281190c7a26b424f84970f81046630684df1b0102ee05d86ad02321fc416e82df1bb9046634680e197122caa05dc6ad0d1a0464356868d01d2038426f80bb030e225421288b2806302941da8031004508ee16587f0846b092c3e7417b8f061dcc212878881730bac3418880816b02e43418886806305ec01880b50c7a08d431e86050c0e15bc16f8dd6846b0f1c30286070ade125c3f240b582f600c40db80b5040b0c3c3f841e184761fc205ac1e10f5500c60bd80b502f631a4018879f023321745968856806305ec63480e901c200c408c87a9111e00f40688b8901e5046610281191129081623582050f4e087e2558b5a840b00f412a818998de2ca40f641878c1a36040c4841502ca061c65540318ffa20144038165095632ac3b982e3006105ee306833302f606ee0468683040905ee074860d01c229ec34187a510fe200c42980d1007a1e040ab80f281c30a5c30f892b171502961da802305f20bf41818c23014a03840bd81bb034e093a0ddc60d0666023410f81bb046a094431e83631359094626f80ba846b03a469c41c789c2081a0ddc60d0d76019a070c023076a0bf461180a501c205ec0d381b1838e011c2ee896681c3008c1da82fd184602940bd860d011a071c128823501c214fc31e84350aea26b44ac840f0361038626f860d1b0206ec6f280e1015631ba128c2510c7a26b424f84970525094626f82cc846b18fc226849b09da17aa0e3c6830c1a0ccc3f380670c7e256465a40a58c1a02940bd81c7049e10f411a80a6849f1834199824f008e3734033424f8fce003452787f0843f1f645278a570599081610f87e6814b05ec10281c702f60be4052843d046a24c431e8de70f2a1fac3f8877107ca33e4637423b8c7a0c3a11ac63f078502963068333014a011c10fc60300cd02963f3800d0fe218f430385930149071e0bd81c7040b06ec3f041c783fa1fb43068333011a180c03382df1a22071c3b784ab1aba36e43c541fd85ba31720e9c4ab1b71071e0db878483770b7c3bd41b78c7e11341e141ab886e242c23941a7887a18e20c4c857111e201c212889e82c3011c033415f801a1a0c2f0880c82ab1f9c04686828297052c3c741459a7a1eca08cccef01ed040e1fe842281ef0c0c5b840cf9106003445540b98c1a175c006833e80df124c2844023804601bc214403b806a00ea011c0f700de02e401180cf0666011c306800105be180c3c740f780de02e401182e1019f183419980cf00022c3463487f4819f18342ee85e1011a1fbc47687d8804702e401180470d060ccc306800105c2180c445402380de008c3f340b980de16743a640b58c7a026e303849f092e33c41d5406f813601bc14880231409026e03789170522008c03781890c1a0ccc40185e100020efc6e5888a80df062414880230eb61d9c037899d0e9101be0378763013633643b0409b836e1da4037876316621d94226843d08a21d7c3ae8757095632ac0af874680df06dc3b4874f09e6087c31e85ef087a11443ae8c490ead008e306809b0bba17840118767035608ea011c09b0bc2177c2ee800d0c1a008c03780b5166228ca011c09b0bba003430680b90e9a1fc404680230fdd02e604d85e10bbe1774006860d00de02d451985330be237ec0e340b58eca225428588b281371a0c36688c10d060014006827c80df) (ReplayFast.packedGroup 6 0x18b40ea86270c4a11d425d8597142a1822052c2f900e627946f28014813b32ac01c818680e7029400a82f906660b2200ac0730ee22f1c3ed801508360be407482c5027a1c6406889c50fb101ce0aa801507ee0be406d81a30bb20afc17c8337013a0fdc5c0841b01d21dd4162813d00e604e40a0407380e61dca04ec09d057a0b3c3c2862f0cdd027620d840101d202742308785103a0b8c056871901a21f2c4b680f5018e201c46e89eb06a600bc1f587a90d82141461e850f0736215a04ec62f0c0e18141e38475092a29540568aef0efd01ce068805991f203ba00ac09d05f205543f489e50fd60cdc0738bc70ee21f6c17180ad09060b14086815f0fe21c6406080f50242254c0518175002a01cc02c415f8f6e18b407cc9590fd9039e04e82f902aa00143f489e50fd61c3c3f1833705fe0c043b880ad0906057a06dc62b0231027604e80c3859e286204ec2f902aa027400280a501ce0a7c19b80c3103a1dd405684831226036c07740c3813a0be40aa8139066e03e450c80ad122603bc25280c70c52030c15d418988ea1e4207cc2f9014a039c19b8785015a03bc0638a911af1031608c862d018a1e2c17180ad12261f442528ac3132e18a407784bf018e144421b409d813a0b3c17d8772813b308c17c8155000a02940738337058a043404e872910d2223c40281b90f05027617c8155000a0294073809d100e1dcc05684830e32244c06dcbf1174a028c06d8c2b096502760aa800505f202940738335036e0b140d88337021a10040df862d01f206b45f08be705fe0c0404e81a70ce6199433e86e305ee02b44898ba509650276162810d013a2f8420081bf0c5a0b0c07487cb037606243d441bb880227c20d6c33517c20cdc5f3810d05c61dcc3bc878505fe0c0404e81a70cbe1b143b6834f053a06b43c340f997ce001417c80f9018a1e2c43981b985fe0c045c080ad0906244c1fc80f5024212cc0398b108363100417c81bf0c5a0b14086833701d206c428b81b9082227c456941b985c628720d8c0c50f1602b424181b104de04820dbc401184606fc31581a38f1a0b8c0d141b18a3e2ae20d3c3e913ee283a0c4cb3b05320a5c04f818d03062f2c5f28965191a14940f340e793ca039c3c182cf1035057e0af80f4830f2c44259415f974a244c26884b300fa2c420aac0a51765052e1fb862d17c62e043c541198c4a181c57d83c70c0a15741d541078af20b5a062c9e517c6031445040f993ca2034403862d02ca2bcc31340f780c21a7433b86df0cbe19ac07a8ba501ee12cc0ff8cab0006010a07bc6770dbe2e9407a8bcb0966133c6558903002610242e684a281cf226431783c70c0a181c16185610c3903865ed886a819f1cb40b28be6818b189c31283c709761baa061c50d1af103060928bee814b0ddc0528b3e8173176464e40b58c4e029e2388934814b02941738b24814b0be416182e50316255a046c8fb141a24d2037ca9f14cd019e31a89e2800b019c03780230baa001400686491155019e03382e700de22ba033c0230baa0014006808d0f16190c033408d811a01bc457806f0ac50236046840101d21c1406189b4811b008c2ea8005001a023416f82e306461fc44ff87b6811b1e1c037c06f063a0d44037c00d00461754002806d061e1fc401185d5000a01b400683e080db190c2d7403791061e1c00688ab006e0b8c3e682e713fe22ba033c605078e181c2b785b0806f008c2ea860d0666086a018c2a70552070c0e08a0a804701b401b802300de18840118333006200dc036806f00ce1834642406f804622b2036c0231112003445d8037055a0292033c44b09c201bc4654037804623045c38023806e008c65e80308047008c018845112e200da011c60d00ce29ec3418023100621fc181806d01ce087c05c406d8c1a019c53d868310060c0c43f80cf0bee344c01b86a10061019e01b85c1006200dc4cd860d104a1a0c03680cf0d4a275c033406d8c1a20943418031006e266c7044037806e01b401880c508a22a740468c090f2a18e401180e9018237f2046c03700da00c42288639004603e401880c500da02d401b845101d20234053889d0182308c596823a81830384274818b0182323c07e40e18752159407e40a7806e01b40188451030d023617c82fd01c2308a036c031006e11445b68031018a00dc228802301d201b404683a301f2029c1bc804d121a041a046c06d1aaa00c40628037011a01b4102802301ee046459640f781ee03e45484119804603dc07482f905fa308c0dc82c481ef03e401880c5006e0234011806d01d20de402680f70f56041e44e8205165a008a07bc02301d20be417e8c23058a04f46bc406d806200dc22880f9018a008c074860d00da29ec0538107162e04640a5815501ee2cb444a40f781a203da0aac023165a20320a5c02301d200c401b845100da03e40538a91020d04661818a9a814f1ea43d387970956029a083c037018a00c4046802301d200c401b8379009a114403680f91712041c08c814b112a22cc0688dae82971054454411996562032026c4510099041e17c810701c3053c161406d852e17c45c5806d1b6902d631e8b48806f00c401b8445018a17bc31e8b7916de220c00686830bba22ca01bc023018a038407c860d0172019c01b8a7b0d06200c1818b3304aa092c0f080b4806f))) (q (ReplayFast.packedGroup 6 0xc5451380bb062504b624185db015a03d40778953174a29a4266812d070601f40668013075e0d6435886750ce2195c259830b0b2104e62a185ec825f0534266412d8906296a092c64718c1048e1a58345063609d2090cb1d048104661f384ca80430dc40de8020820f012c29e81f481f30d2c1a1816f131903de224843281b30aac153812d01b1038638d871105c21d0a06ec5df0bc5033e0558d568193058442040c589562842028c4f3052e01440c1800b00d61bf40d781c680a30a5c16182c701fa0cac51383a9030a23bc277800b035e182c02840c38956109a05ac3f717f61084069859e8147108c21080d50049026630a861b044a324a04bc0ef01e6003c05e8099012e174a049c0290d01023e28f807080f704bc34940678bb23312032c1251499007e002801f00ca019c03d87a50c56361430286070ae6023624b87a280f7007c032806700f618ac344408b8c0a181c24b887480f700143c088dd1055019e1c683c5003e041c00f88dd16190196214820b003d01265318caa803f007c4d9876c803f00bc00f8c770c56321c665813c805f023c045401f84ba1f4a00ac63518e9001600a80051b410056199801f18fa007c58d83b500ce00bc5c480c31636082400a88231656056a017cb1b0c5e19b433786070c0a0b3c24a8573102d007e1da801f064e0b14017807b171100be01783b5003e0c9c16282bd002a31dc4cb8ac300ca0814595807b00920b7c3c2876d1c02031c06e84bf0119012600a8b2b03fa00143b8870f0fc61fac056804880f718bc05a4065864e0b1431680b4805f0ed400f8327023218bc01781651b4e2c12017c3b5000a007c1938139023218bc15e8015005e2cac090807b015a1ea43d087070093120c52a80ef06761b84091824901ed00be1da801f064e0464316814b018a225200fc01f02ae286200fc2bd076a007c00a802f03fa0194051833b012602b416f87d900921faa049c0150676092437081fd01261dca051c02f18ee0ed4033820480cb00bc1da862f18ee19b42c986070c0a0b7c2e1402f802a0cec15e80c902820a6404f8121047e092412c802f00921ffc3b9848301de295405180f88093096412480151656001406780e101de033406880f6805f03a400f85e9076a0af4064814102860a6404f8015165610043c288070f5206a40cf871901ea031c068802f111e057c1d584bb0092019421b846506e60e4c0ed81f282bf1604524860a828700540908b2b000a1c2c3e5876f0f861ee405686010676092438c8d57019a03da0a0c0c9076a00540a1829900ce027c3c5880d10e6228424181408287048400a87cb0ede1f0c3dc8483015a050607a8b81081a0f4400982c103a904861718a1881930ed431785af0cf1024e5f38015080203a407080c901661a4c53984db132a024c06680cb02fa004432e40c981c2176c00a8be70bfe1f7c3f582f70d4e1aa433b80cd01920aa45228289184d041e46e87f481f3048c01040db886e1caa039ca6319c901be48c873280cb0ca416182370c51014600482530e85007e028801f028618ac6118b1b059e03e2028c01f028618ac3038d8500de005420080db06520c9c028806500e62e2425083a908de0b1c0c582071aba041c090817b16561e5c0a087a6824301bc0c3876c820f057c3c240738c5618143038d850d7e30e42c140658c562d2c0838b49094211b46334051803e050c06d862b0c0a181c6c2806f08020ccc074805100ca128422f846d1396188c27585bd0a061542032c0e90666100400f806f0286036c02883270c5616bc039848d02822242028c3290c5618143038d850836041c03284a1075211b423782c701ce062c4f482071aba085c10983f100a1041e3158107065a04820a1c06f003e00543d8878d05c61f4c0338143117501be00f8b9f0c5601bc16f82dd0ede03e64ac878680df007c5cf862b0c0a01bc3b882e301f21eda037c977190e332c2af40678c5a25aa00fc01f070a007c1bb4049897610c200fc01f0dda019c611401f809223040c080151022007c61182871a7a01bc52e889880df22f43d9801500de2cb4452401f917a005400f88a51a7a2cb43d9404985a2308c0338181170e0124173818880931a5c1738048831309143c28187802a2cb43c5418183020e141bb8181877e23044578633123d05ee40681411129057e4038141111d055605689228283034438c413d92ee157c30241218c6a12e44f2823d07dd041e08384b918520eac086c4950c0d039e0048d02814b00b462a409d897606aa039c07300931e1c3b68c390092137c3bd8c5502f501ce35d8786807300e4019803080df315402488ae803f34f40378401003e226468688111a861eca037c7b3102215a41ba86bf03ae15ec43040678c3e0c9c3a082c2809330e4552401f80ce18d45a684410972315419583290c4600b42838232802b001400a82f9003e0be4024874505f2204c17d890f104d012614f829705660604037401f8fee0b7416587d70092209a00ac337002a02cc00f807305220b2c0778a55018e034423a809d138a274a04ec0150166295423a82dd091e01ca00fc337002a0a44688801501660b7c165801f184603bc06389c50ee5007e052801517ce0b7416f82f9000a01cc4f280b305fe0c04070899514e62e9400f801101ce1e2c04e890307d2062426840e78b4a) (q (ReplayFast.packedGroup 6 0x11941bd80390e2202cc53980ef132a032c0088073012e00c42408042806312940598187005a009c38e87210052134420683dd00fa0d4c4f983990afa14540188613054613f2021c18706f629cc059899501de032c04b8011174a001438d800908ea11fc021809112ad010e306818d00d61c74390801d041e06540c9870911c6023c02185550e76168c036409780221c7400e8ce5099a01e423a80910e1a06540c980d6812306dc3a14073800a1c6c00486fb01ce129467284cd0b321d0a01cc009160a0084393802f001e1cac0168029007201cc3a1403980122c1453581870bb6008439380050e3600bc007872b007225140488475009204f42528a8a81231334032c4a501cd012600481c6807300245828a6b030e176c0108727000a1c6c2f4809308ca00bc007872b0e3a1c8400e8049007211d423f84770c162d8430387450c8a1cec1ed806500da133c1f4815b019a0c34154406d80561c7400e84c30b6616ec4fc858701221cdc6828708807300245828a6b00421c9c002871b0bd2024c232802f001e1cac26684d1094a01b43a280970c8a1cec1f481750071025e01486070c0a0f1c4f9857d0302061c015802705f228bc384895f017501b6318897280730194252871d003a12a42578cc306f61cac0c385db0e42007401480388093061c2ed80050e360dec3958721003a00a42b3860b13ea181423a87450c8a133426884af0e76129403283e90b5200e604b870913e619ec2be4021801e1cac049843b0e3e00bc0048b05004200e4024806d0e7500e6007872b00122c1401680290072182a010c021001207643884049805a00a402440218042003c395809308761c7c017800914d602740048b0500d200b40148437094a0f64655873b09aa02863a18cc10e0902760048b05001e1cac0168029007311d453184cc8043003c395802d0052008423684368043003c395809308761c7c01781870bb600245358b050e3a1c840508947013a0a9c154833b0446032c066803901820484637803d178a3234010801707150486004805705c61c12060c52900e21cca01cc009128e061c53585db005e0cec11f800f0e56024c21d871f160a03040c3802d0056009c38e8721005200e401e87370e1207cc21b8537094a32ac39d40c1801207ec535409d830e0a7c01680090606027437d40a1801229ac1d2800f0e56024c21d871f005e028404f8a3d0e66250c38440a180c6016c00487050e3e061c5358b050e3a1c8420c835306ca27b4384897d148200f462680a101e630641c783e707ca3234090873b03d2255c2bb82730441025e013802b1271023e01580270a9a09dc0f940438056009c28a804280cb145c01b40438e6607cc26f8277035500be0048b05018229aa007c187001229ac582800f013e06ea007c009030e2c1453580d1001e0704079400f80122c140c385db14d603442f480930836118c230800f084612b40df86fb08021c7400e802f14ba363c15285cf05120a2c021870900ca076c36d800702c6282403e867f09a2025c38d8475091206b2032c187038600da021c1870e3a1c840d2402f806e1ccc0048a6b030e176c06885e90126106c2318461160a06fc00788d5005e108c25684a506f61c841b08043045206f438481db1206058c03e89fd09a1010e17c80090df6061c5748900805f061c2ed802b0012145428f85170dfa13dc384873b06c20aac57082810e2233d4047802f128d003e0c385db00122c141bd80d10ba20ffc52e82ab00ca12b4007816301e601f4268847502f61bf2007c229030e1c74390801d0ce2199c0e080ef01e6003c646804283830024060c1590e0901960c385db0ba2297406882ab04520ffc0048b0506f600dc0de81c10e12074403286db03b603c405780c083b7061c0078011132a030638889ed0e65019638e801d0182019400780d683a3058c0e841bf86f6061c06884ab043e030c211830b061a17442e682ab188213e42c28737004a2ab46ba853d0e11039627c82aa8127076c004809314d62c140df872b030e0a7c01680e4837f027c0df41db83b6079e6a8872a83c3135439d41db8012024c5358187160a0a6438880cf0e0907663a181d785da1c120eac6e70ae21cca0e9c2990e21071e30386310df506fe0c380090377355c38241b1819a05440774093801206c43938b05004e00a408480930292027c3828483005a00a452a8ae5099906e65298732836306c405f8092836335443958009160a1c440d8874509561c14034806300d6061c2ed813d0e2e0bb43a181a3013e024a0d1c18700122654174818d12ae068c24b81b7929e1cca0d1c1b70c1615cc0d141b780c6127c1e481710dcd06c638880090e0a0b7c17682e903621c6c3a18957093e125c3188d590dcd06c616f82ed0e3606b65b08742835715f428b873a811f14542ba84df09e2023c2be41a7817e27b20d1c5810dcd062e4ac895683130b9c38241878c3e1c520c1c60b00db15d439940378e6e137c399400d80121c9c002800d006e01b439d4181959235b43734177952a265c0b5414d8c5634ea04cc3e519ee05dc2558487099e30140a68cc3013216e20bdc3610831057e2298546825f120c097415b97a6330c04c85b482970d2c1a2827113190006320862b0001050e18882c282830d141a5827b131904ae185812a827b17f449440bb852e) (ReplayFast.packedGroup 6 0x18c016802700120d7c228803880db00240378b05002a1c2401880070e7e061c031802d004e01b439580730e3e153c1af845108b61c9c535808b018a1d12045c007186e1cfa039c06f074a01a403684bd0e56005438480070e7e00c41d3806b011618dc03984bf0c45022e39d80070e7e01ac016802b0e8a168c28c8cbf0e6d01f6003873f00c600b4013854f088a0d7a039c007190e1cfa036c0070e7e005438480730c6e01b2039c06f074a01a40168029153101be00a8709000e1cfc004806f00e2251c01186fb0c6a23d400f8a6a80e3001c6b2873e80df001c39f80090e4e014422c8a6b000a1c6c326806d99961cca028c0070e7e008438d8ceb00931514399402180121c9c003873f0046001437d8cd70e01005601880070e7e0024010894700461bec00a80510e02335c003873f0012251c028870108b60e9c0358063005a009c014835f0a7212fc21980070e7e14e42be83a500910146003873f00d601a4031802d004e00144a4835d08a20e5c1e08412802b001c39f80090042251c01186fb00d601a4031802d00521c7c0288005007a252403684330e56019400a872e80db018c0358069000a2524003873f0012113421e8b050e5601960c380d102ca03ca028c009000e00844a380230df600c439f806900c6009c014870100a2335c09b4051800e0e9c1d2873f00d6112422c873309be15f425f804980920024003873f128e008c37d814d01c101260c38009128e01a425e800700461bec14f806b0c520144198402180421cca021c42515c500860c380070e7e008431b8031074e01ac00484df0afa12fc0218945050e2fd45174043862e1892010c0310e760e94003873f0042010c39b852f0e65010e003873f00921c04021871f0a861cca024c0070e7e061c034802d00521ccc2a1871f084a1cac0248059830e10940f3404988822a62021c745000e1cfc034802d004e00a44c983d90a3237143954021830e01ac01883a70b4600b401585130afa06f43a2873b0b1600842f084fc804300b401585150a36144c39b401d800e002400e8021128e008c3a24031800e1cfc018874500461c6c515873280731c9c22d800514d500c6003873f0c66247c3994021800e337c39f401d800e1cfc2a5802b004e24f2009c0070e7e061c2128a3b0e01003e00380a50e7d003624a849d0dcd001e003800d0025001e0078187001a1c44003806300121c6c382801d05da0ba44ca874312ae0634323866d00b605c408686e6803b027c035806900c6009c01480b701562524380844f12dd003e00687110012251416a8704801b002400e87051816018c0358069001a2524003800f0e02113c05f80210012007438282e312ae356c018849309321b9a018c06300d601a40068949001e1c0405f8915000d00860348390801f00740c3800f0e560344010402f80120622010c0090e0a055c02c401d80c601ac034800d1292001c38d801d024a1d0a00ec0090e0a0bbc0378956801f018c0358069001a252400384391aa1003600381870bb600b40148401001e1cac00e80050e02110c21784a509721d141818a83001a1d0a00ec71b000e003c395816d004e00a4221893e801f10040038009001e251c00e8743001a00743a18009000e1bec31786050c0e0f1c24a81d4803b00240078189128d003e0048705003a1c040038173004e00a4080809f07ee101c491800e803b0fdc00380ad02aa101c007c74308ea2502003c04300720d4c004800f0e4e2c1401880070126061c2f4801d0e2202dc19782ed132a1cac1748743031a111c4ab80210e6625ec017401d801200c400e8945052e1ccc0d782d90e1900760048b05030e176c0218039001e1c9c0188483000e03a4049806b00d20a6404f8ba514aa101c534872b0ba20fec223871f06aa0d5c399829700e206bc386801d0aaa081c576874505de1d0c18982c3144e0be40c186170b0e1cea00ec1870e3a1c8400e866111c61a1c0da80d8808700240078727160a00c4241894712261294021840705be1c4404f82e30372255a021c02d00520fdc06d40398012003c3938b050062254c04f80b703a500c60048704805f15fc2a940218056009c4a8400f805e1d0c0108333001e1c440498007087e1cac229871f00122c14035806900c61c1417482d512ae1c5c0d1811d19f212ac1f28bc9011500be00787110012075a010c009128e003c009c71100120b7c382400f922e001e0498009160a061c035806900c600b40148a6b001e1cac01085d1050e1c5c00986fb000e00c44a4843b086e1c7c25280a1094a002401c894702ca1334655802e8073029c4ba4031800a101c536871b08ea01243a1400780d2018c035818700420a1c38b800900261bec007872b14d6024c582800708761c9c002871b15da1c7400e818705160a24058865b0d4e17445c0800505020a1c004806b0aca081c10482f0800f061c010800900261bec007872b05020a2c1448a6b01262c142f4802d0e3a0074014871f08ca100421b84a50062001c33f80bd02b223f42668cab0e8600be23a81e08027061c010828b051217442e7800f0e56176c0048a6b01262c1401c8d770c320c3415081d10db600bc035806900c603c401980130e3e102421d89488073003c0324031801200be05487048043003c39581870bb600245358093160a17a401780210e4e)))) (q (q (ReplayFast.packedGroup 6 0x21e255813b00ff12ac03f4085814e353a017c199015e265200fc02f04d6007c53c800d010a021c10c81ef03f2025c04840c5808e29d2011c0230189055e0ab888282b702ec303415789c61c9a04cc6b501fd01ae035809881ef01ac07b403b80d600ea0aac06b1925053e035868e822301ac088414d80d6096a0a5c06b191905060358c3e827b01ac5df413980d62fca09bc06b124d04b60358656825701ac330412980d61b1a092c06b0d91048e0358664824301ac33b410d80d619ca030c06b00c1041e035867081ff01ac36140fd80d6197a07dc06b141503e613b834281ef056409640b58bce02d2051c5e70145039e2f0812a81c7178409440c38bbe030a011c64500450386260864e81b7130422e40c98982118a062c4c10ca5030626e8c1a817b12d460d40bb892a306a047c1731835022e2218c1a80fb127460d406f8c8e306a011c62d0c86008a036c64504ee00aa035c00b10d9008e0358999004638da035c06b00da20fc064806f092e1ddc07182e90f7a2c1c07e406f80da17a4035865480db38dc2f4829102c2382c63b82dd05be038c55784971c0603f2035c5ff1c1501a601381cb01f6260a032c54d1a1d018e06c82c280b310ec05d405189c2316a026c30b0b1a2a0426d401f86220b0c51480011a3a08bc00f40498a2e2b6a021c20f041a16d201cc33d0572008201bcc1d115500060008122806300040bb402f8002052a016c001028100ae00080f8805300040604027800205aa010c00104e9007e0008a24803b00045cc40158002237a009c0011529003e0008ab0801b00044c6400b800223c2004c4af177a1332003c0ab18d5001600580018012000407380050a8a1bf2002c0370002036c00480e7005a00a4002808b0df6001c00686f30a320142006c007002a00340318001003a0fd4073802d004e116c1ce400780120014073808b0df6273c53f85f7001e001c379400f80120004073800514d6022c37d801d001a2c140c3806b00d2018c03e899b13de03144a440078012000406d80370b16061c2f2802d005214644f78a630c290016000801d0055000600480070026008c4a3800d000a039c00086f308a2018c0168027001e192c1af85430df9004e00280e700120004379802d0026013437e401380121bec002800d01ce3354037400f8012039c00280010de6114400740018012000400280e7004200240028013003e27ba010c8f514d500060c38009000a004c4f785e7001a2c14073802f004229fc3208001009229aa017c0e7000e00244b28d1f0c66008c37d4021800a002400989ef01ce00bc4a3863700861bea009c0e7005a00a421e8432800b0024073800700d601a40318949002600c43798039128e008c37d862b000a27bc1fb802105320382010c00914fe00345828481013e101a002c009128e00140108a6a8073039c016800900520ccc31b8d1f0df600e4535804300a303dc4f740438a3200da01cc00901ce18dc37d864114fe00345828481030e0ccc68f83e5005a00a406289ef14c6132a018c06300d601a44a48009001a2c1407381870072251c31b864b0df600c4222845b13de03145354031802a003403183f501ce00b4013803106bd00e6031806b00d2252400680e7002a001c01680270012008c00286fb14d618cc22d803907ea00c62a189a68043039c016802901ed004e004802114d6018c03580691292004c379804301ce00240188965123e1bf2018c009128e00340188b04808700240108a6b00261bcc07386fd006e290c4f7804312b61c1417682e9031629fa021c00901ce010c29f89650a321bec65780e70a7e01ac0318299123203fc6d940438bda039a009c0e7002a116c2fa80130a860d9a010c06300d601a44a480090df2039c0c3802113de023c5b2806d0de606f4290804312b602cc01e8009000a251c028823f03d501461a581491479010e00486f9004227bc073808f16ca1bcc01e806d0a42061c0de891f12ca246412689568043002403286f301ce04e40474013801a039c00a8063005a009c2f983970a920fd2006c0e700120034220845708b227bc3798a6b0026007e37c80430df9004e0738009001a1164535806300d601a42268949000a251c3268ccb0df900360738007001200340ee8013128e007c011802114d61bec31a88f480270144006c00901ce00a4013800d132629ac37c80130de6023c02c8c2e811f002437e401380121bf4073800d0c9a2eb2006c00901ce001c4a380230df618d437c800d0de6003e51f86fc801b00244a380bd06f6005403183d5000e008c37d800f13de039c31a8013011e1b9c25b84d9001a30b205ec009000e251c01186fb001e27bc0738635002602f2073c0070e7d036e00e873a81b313cc0a740d7820e15f2060ca1f0af902f64d7857c8177268c2be40b1839a15f2056c59b0af9029e0e7857c814b14dc2be40a18a6215f204ec53d0af9025e27983d68127144c2be40918a0a15f2047c4e50af901ce279837880e314b42be406d923a15f2032c70900861cca028c07100a101260048947003e00f403240438086061a018cc730e090056003873f00620054384806d009200aa037c0070e7e01a403180270052115409b402b800e1cfc004894700461bec03580630056009c0fb81f51a3609fc0d480e0803f00240038023003e1bea01cc0070e7e) (q (ReplayFast.packedGroup 6 0x17e4210803500a600fc1b786b702520ec41dd84870b6e01aa01fc05308ea3014291803e80d711d401fcbf70c1500d6012815506fe00d201dc5db0956000c0578d290836051c28a801900ee018c185830d0606161430880a9055600fc01d852300d60094253804080d7000c1848c230bb612ac001830d0616018c00c80af0c2214542c280a9055600fc01d85ab099e057403a84cb08ea169c2d682f913f608443c8403b895634a420d81470bfe165437886ef0dee1b4c359812300d614ac01d8079883a174a01dc05300f232742538389076e00ea035c6f702461bc435c83d307ce32c2029c0a7099900fe00186110bb612ac0578d29003201dc031830b061a0c2418185870ba60fdc02984cd099602040a78061027600fc02e405380060c0c186830b0032176c2558d290b0e01ac30880af0ba60fdc2ac80630a2a1614054817f0aae0e7c15580d30836051c2ff84751baa084408f83a10246014c331406b80fe041c34f826080c304744ca401980ee018c2ff800306160c3418184ab0bb634a400c85250a5201ac09c810700c2009405186b30d961bd4048406b803214a42ed841b028e018c0018303095601fc03c806b188217342fd85f908461084151836f03ca1adc043812880d7176c2558019000602bc30885d307fa12ac03c807f0bb6000c03185150b0a02a40f2830300d6021e1f18087099501ae255807900fe176c00180630a2a161405481e5060601ac04084cd010f11d404340a983660a8c6448092810f14940c68087032a182c14b8bfc810f30bc581883713521f32035c3ff07ee12ac03c807f0a52176c694841b028e018c2ff800306120c0c267803b02ba1b5436c86b90d560dbc06182a303ca358c17a40198bb6106c0a3807700c617fc001830b061a0c0c25580190036021c12b83e9054616e426585bb17f6108c2ab83bb07fa04ac36b803a803712ac694841b028e006c01280a3094e31ec020c58719862ce401ac3b10996121c0a7401b895634a420d814700d6053c6554019803612ac2ed8d290836051c03b80630bfe000c1858309060600d40438079054606d45fd8423084e17341ff8c4100821adc377836f0b2a301408c8d45073e0e8400c8662808319f432c819703320bca01dc4cb099e05742484035895602bc694841b028e0c2c1868309060604e4083869f00760104211842101a60a8c01a80dd03d50106083869f0cfa03f41ff8d63006a01040f5814b032e0bca020c3ff1ac619f40088659031e0bca01dc30d0616041c34f866702720c0c25580250146030c1ff82a3008200d60f1825f032e2c7432c401b8bb612ac00180af1a5201dc03185ff06160c34181803b0272041c03086b30d961bd400d82ab03d2034c01a80250146024664e84a70b9a31042ca839f01220fb40544035895634a403086f50836051c01a865901da10842e68c4102fe15642ca40ed895634a420d8147083a03761c084cb099e053c243805582aa174a00dc00306160c3425585db1a5200ec03086f50836051c03b80630bfe0a8c5fd8423084e17341ff83fd188200942ca839f003500ee255807f0671006e001830b061a0c0c255803b03da01fc09c810702961acc34f825f0122015408e801b06fa02a6265811b099d02460a78491099901de03185ff00060c2c1868309060612ac20d85db01a2051c69480af0846109c0e882ab07fe04e4012867d00ee052c49b802f01520bd203bc4ab01a2176c2138369000602bc15581b300c6108c2e68c410b0a024c28a830b061a34a40e880610d3204e433e802507fa106c0a385ff06120c0c0e2817d014201ac655809101da01da050c0a10f56029445540a1814201c43d74063800612ac2ed806301a202bc21184270556173427c8c4080c7000c25585db00c603560de851f011a02be2e882a1084502361558dad0341018e046809b0c1a17a4001830906060be4057806319e62052031c05d01aa250c03140af865e1dd401180af0f16191403688e90ec1008e01189e68137000c255809a811b000c184830305f212ac092808d0137037428b82a30dfd0236255808d0f32205441182770c8a0d240a484cd0392207a046c09b0f4a1e6c3d786450c0a181c1e3856f0119026e30685e900c6057c04d803780da00da0afc023106220ec39a89ac81371d6c3b286450135049600183030612049202ec74d0f2a01743ee413b8fb6206448b8750824b04943ed879910321d440d3881e824b18ec20d8073056e1d343ee808900da14643f840ff8a3a145c04480ff01aa1eca07fc943118e20dc457876100da207a06ac79b015f1ebc4bd87aa81131f9c3a687950fc2057c3f6405d80da1fc201fc03f0e9202243d2403f985e0a3a001c21f0956106c2ed8541028e23445b8861b140e035406985cd0bf617e42c282a7084206cc115836909f2024c1e98515099601740838061014605543338699076e0e3c01d803f0006071202ec4ab0bb62dc42fd85410836051c30d85f911a2035450382a70456173421084f907a6132c26781b30b0a0da4049851501a6364c698805d00f205740b3838f076e049409580ff0d561b5c248840306ae196c0be8077932a0bd203ac07500ee133a053c0810995017602e84ab0836051c5b8861b00fe17342fd85f908420f4c1b784cb0d6e1ae409486f1077616ec2ca409187ca33f466183b7071d) (ReplayFast.packedGroup 6 0x5403185bb0b72013c2ab8141013e042c0398100801f039c123800f1b41005e2418786801b0f941bd82d3001a120c50c400d800220242ed8069005607742d285e90e62212419984cb09a2049c0a4834105f20c5c0068da101c2011400b80510bfe04143f6804d0036015404f83b8806728642418bec80470f942d9803d0e6207741998023010e161c026806b199a058c6a28a4b1a160edc019406b810201aa044c0371431021e14787ec810b05e4014401788ee005a02ec0bd00b9020e28f87aa80e7037c06d403f80f201cc01f408182c63334539407f832206d44ca80eb018901f61748a1880e701f403d4039807216d4111822509b50136026806b829a16ea00ec01d004e0c64039834280771e1c17782ed007625e2002c06b0009014e029897e80f732a44bf401f803e25fa03ccd5912fd00c6018897e80ef067c4bf4075850a25fa00ac01512fd004e009897e80e7098c4bf40718ae625fa036c21512fd01ae101897e80d309ac4bf4067843a25fa032c58112fd018e138897e80c3000c07b405d8116030202bc20112fd0086318802080a7136c17c828502de0f2a01cc22b045a136a016c13100f5005e1fc84a90bf6175430a858d1782002401c8ba5005a014c26680fd0d16005c08a80950cb60a340874055825a1ba42b640518bf2305a020c3e50242260409b8691195633dc0b4403f82b60eaa01ec5bb044e16ca01dc24312fd00e66bb80530219007600e897e80430084013831f04ca0d0a010c34506960c84010403785aa207a01ac31102860acc01b803500a100de0a180d9010900d64a7826b062228a45648341026a044a019c34d01320d6a016c4770809009628b858b0bb62dac2e7860f0552172c30d402382a20c3406680e3095e04ca00dc101018e1a4a00cc5b50b66020c0a6400f87ca320c57584ca800300140c2800f000200d4034400f931e00e40f78045001e1b3a001c02315fa00b400c8003060620fc01280e900460a7c14085db0e2604fc185830d0956052401384cd0762133c3c7847b07ba01840c68033117a09a401b801b0f660194430836b00ce0a8c0614037917a09a40c680ad006e1ecc0ca88af1bc200fa01bc269014a02c40f8403389560fa40208155188100b600c8b470032000c181883f05f2026c00d88bd00ba1eca012c023053e0a042ed8713003204fc001830d095600946a082ed0b0a00cc016875b01a2074402b80c50846109c01e803b03660ff41b484f903ba12140498cc3014100b601680248067008c019802505da1d1a019c0330bb6008c25580251a820bb414f82810e26006409f8003083617a402b837b007603244b040338046009417685db0956350414f82810e26006409f8003013e26543a380d1006605f406240338956108c1ff81d100ae03c409c80330cb1009601180190ed2033c3c740238956008c02a8019017200943c7402380aa008c00c878f006e1d1c0688025018500de48b8780804b176c2558d41000602bc20d81470bee0154011803706160c24181802500a601d403f848508f201e4694842305560ffc27c836f0d6e1af433e81290d3615642ab82f1042205f40e281970cb1015e25580d103a2009421340558046006402a80570912222c14c809f017e355c3b44057804601542ed8019095613340ac80571a821da448b888a80af000c18684ab0bb6008c694830b00a6041c36584cd02b2132c02a841b028e00dc1848303004a030c25382a300820fb41cf83b307a62be4039801b01fe13fa012c4ab015e0c2c186802509ea13e404640558bb612ac00180af1a52106c0a3830b061a0fdc241840500a6132c1d78054806f28642558037090602e4562837d099500de0ab8a190032015c01b87b30532027c05f8a410ed100de50c800306160c34255841b0bb6051c69480371a81015e0ee8145052e0bbc02b403d8bb612ac00180af1a52106c0a38019061a222c3d2875b007614a401e80d101e203cc0e88423055613241ff838f002e052a02ec2770681008e00c87f50fbe1c3c01187e10bee3104001830d061600dc3b8403f80e2171201dc00306160c3418184ab0bb62be426680530996155c0a783df01a2040c09b40378bee12ac24488fd180a2be426581170aae0f7c0a98136806b0994013402380321fd401687e700461fb2016c5f7000612ac2ed83f7015e174a011c37b080230bc00c87f50bee000c255841b0bb601cc00d808901a202bc21380e51881006e00184ab0bb6035200cc00306120c0c17c80190036008c3cc87af0f3619145fc82c5144e04d4016402380060c0c00d860d006a0f3c2f48022806b12ac00182f906060c2403b8019003600d401b803a806b1d4c3a487650c8a09dc1a3814915b9006e2ed803500ee018c001830b061a0c0c255801b00fe014c1f48c94806b000c1848c2300060c0c0318aa70956000c1818063006a176c20d814700ee00640c6829712d226e4694806d007e0174035837b185e10b2035c18d0a2a217406b8d0f0366257429580c50336064c6e186e4807f12ac03180350bb6106c0a380770032063414b8969137234a428a8523007e1fb40c688590096035c68781b3016209ac06280270f9a031c084819b0326114c05a8882807f018c617403b8f322054411864501f100d603b806300060c2c18683030956106c2ed81471a5200ec62085cd0bf6))) (q (q (ReplayFast.packedGroup 4 0x5601587ed00fa0054404860500e201941d5802b0fda181c50c846f145200da00ac02b0fda011c3d58043003618140388065075632044418045003a02cc5ee856710921cc4140802f132a06440ef80cd002a2d6401c803e803b1814038806507562f7401587ed0ace1d8400e8809009600e4044801d10121814038806507563204441846700561fb44248731057a2864088802d025d012e05d808f00b9011601587ed0c0a01c403283ab1902220c4488015065e2862021c02b0fda01f4456804314861d84302802b0fda01e403283ab1902181c00a8a191106368c23a81590f56294442c8445150d010e01587ed112201f4302802b0fda01e403283ab1902005450c832f1105010601582d50fd900fe09e80fb126d00f60ac8c4d10921cc451e8b5901de355c0d88859018e032c448858904620162015c297030a1bf2010c05b00cd006e0418028802f18c46d0401580de00fa009c49f00f5003e3f68001101226540078da100422bf4457400f8002202404e818d0a2a012c2c5804300d207bc0d9809700a5003640f876107ca0dec16985e90e622124199800d0f56005c26584d1024e052400988090bb6003c17c83171b42000c02880e702f201041b88355070d003e3b083e509a2052400988090996049c3d5840106f61cc40078341047e) (ReplayFast.packedGroup 3 0x56432088ad00561fb400b8cff0c8a22ac46788490e620b5440f87ab160631340048883001a20240028142801b00ac3f680ab00fe00f2004c0070156011c030848317022994534800900bd00063c380010082207a000c015002e1904456806f0ec2006c3d580011012000c44887870c8a22ac398800d110610fc009802900d20ccc28b858b004a0be4186830b00ea00640b780270ace015c010400d857a01a43b0802b0fda02dc2418a65031a00cc0068859001e343a00dc78700561fb401b80150c8a22ac00b8031010a202200ac015005601f43f64015802a181401587ed00e201941d58a190c0e00dc00f806d1615)) (q (ReplayFast.packedGroup 2 0x56405582d5103e001c07a80c7000a077401a8809000601844ca80cb1122220c008819d02fa002402480588013005400b873100de212401587ed00021e1c32088ad05aa207c002803510120184441801300d202ac4ca818d00ee0eac24b860b0ace056467f8645115621642168022800b005403787870002) (ReplayFast.packedGroup 1 0x2c000803b115d0006000883700561942000c02b0fda1e1c17487870056005432088ad0c8a22ac03780170fda011c42487310002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h64 h66 h73 h78 h92 h113 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1051,Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z343 7),Z4133,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1239 57),Z2341,Z3422⟩,⟨(R Z593 u92 92),Z1559,(R Z2619 u179 179),Z3896⟩,⟨(R u65 Z840 65),Z1825,Z2799,(R Z3971 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1128 u94 94),(R (R Z2191 u44 44) u171 171),Z3247⟩,⟨⟨Z441,Z4149,Z441,Z441⟩,Z1353,(R Z2377 u78 78),Z3550⟩,⟨(R Z674 u142 142),Z1589,Z2657,Z3919⟩,⟨Z892,(R u37 Z1885 37),Z2855,Z3988⟩⟩,⟨⟨⟨Z163,Z4078,Z163,Z163⟩,Z1183,Z2255,Z3303⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4165,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R u30 Z1451 30),Z2435,Z3663⟩,⟨(R u71 Z746 71),(R (R Z1653 u92 92) u94 94),Z2686,Z3935⟩,⟨Z932,(R u101 Z1933 101),Z2894,Z4005⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4112,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1207,Z2272,Z3324⟩,⟨Z529,(R u30 Z1513 30),(R u121 (R u113 Z2519 113) 121),Z3756⟩,⟨Z775,Z1752,(R u101 Z2736 101),(R Z3954 u50 50)⟩,⟨Z976,Z2025,(R u57 Z3012 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4137,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1250 57),Z2345,Z3430⟩,⟨(R Z597 u92 92),Z1566,Z2627,Z3900⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z1840 u44 44) u164 164),Z2810,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),Z2203,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z451,(R Z4153 u50 50),Z451,Z451⟩,(R (R Z1364 u28 28) u155 155),Z2385,Z3602⟩,⟨(R u7 Z716 7),Z1594,Z2667,Z3923⟩,⟨Z901,(R u101 Z1901 101),Z2862,Z3992⟩⟩,⟨⟨⟨Z186,(R Z4091 u50 50),Z186,Z186⟩,Z1191,Z2259,Z3307⟩,⟨Z494,(R (R Z1499 u89 89) u125 125),Z2450,Z3670⟩,⟨Z758,(R Z1657 u92 92),Z2690,Z3940⟩,⟨Z945,(R u101 Z1940 101),(R u57 Z2921 57),Z4009⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1217,(R u37 Z2278 37),Z3352⟩,⟨Z546,(R u30 Z1517 30),(R u113 (R Z2537 u97 97) 113),Z3810⟩,⟨Z779,Z1765,Z2757,Z3958⟩,⟨(R (R Z994 u28 28) u148 148),Z2031,Z3052,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1099 u150 150),Z2156,Z3226⟩,⟨⟨Z386,(R Z4141 u50 50),Z386,Z386⟩,Z1288,Z2354,Z3472⟩,⟨(R Z625 u5 5),Z1580,Z2639,Z3904⟩,⟨Z866,Z1848,Z2821,(R Z3979 u78 78)⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),Z3294⟩,⟨⟨Z455,(R Z4157 u50 50),Z455,Z455⟩,(R (R Z1388 u89 89) u92 92),Z2404,Z3632⟩,⟨(R u7 Z725 7),Z1600,Z2677,(R Z3927 u50 50)⟩,⟨(R Z911 u66 66),(R u37 Z1907 37),Z2875,Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4103,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1197,Z2263,Z3314⟩,⟨Z503,(R u30 Z1504 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),Z2696,Z3944⟩,⟨Z954,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z4013⟩⟩,⟨⟨⟨Z334,Z4122,Z334,Z334⟩,Z1222,(R u101 Z2317 101),Z3382⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 Z1521 30),(R Z2593 u122 122),Z3821⟩,⟨Z802,Z1791,Z2784,(R Z3962 u78 78)⟩,⟨(R Z1018 u92 92),Z2058,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1123 u94 94),(R (R Z2168 u105 105) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u1 Z396 1),Z4145,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2366,Z3505⟩,⟨(R u30 Z664 30),Z1584,Z2653,Z3909⟩,⟨Z878,Z1867,Z2837,Z3983⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,(R u71 Z1172 71),Z2250,Z3298⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,(R (R Z1392 u92 92) u123 123),Z2414,Z3645⟩,⟨(R u71 Z739 71),(R u30 Z1620 30),Z2681,Z3931⟩,⟨Z922,(R u37 Z1911 37),(R (R Z2884 u64 64) u184 184),Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4108 u50 50),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1202,Z2268,Z3319⟩,⟨Z515,(R u30 Z1508 30),Z2482,Z3749⟩,⟨Z771,(R Z1735 u50 50),(R u37 Z2716 37),Z3949⟩,⟨Z966,(R u101 (R u71 Z1999 71) 101),(R u57 Z3002 57),Z4017⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4127,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1227,Z2332,Z3388⟩,⟨Z576,Z1553,Z2613,Z3854⟩,⟨(R Z810 u78 78),(R Z1817 u97 97),Z2793,(R Z3966 u78 78)⟩,⟨(R Z1022 u92 92),(R u57 Z2070 57),(R u57 Z3116 57),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4041,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1054,Z2135,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4134 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),Z2342,Z3424⟩,⟨Z594,Z1560,(R u113 Z2621 113),(R Z3897 u78 78)⟩,⟨(R u65 Z843 65),Z1831,Z2802,(R Z3972 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R (R Z2193 u44 44) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z444,Z4150,Z444,Z444⟩,Z1358,(R Z2380 u78 78),Z3551⟩,⟨(R u7 Z710 7),Z1590,Z2664,Z3920⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2856,Z3989⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,Z1184,Z2256,Z3304⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4166,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2437,Z3665⟩,⟨(R u71 Z748 71),(R (R Z1654 u92 92) u94 94),Z2687,Z3936⟩,⟨Z935,(R u101 Z1936 101),Z2903,Z4006⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4113,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1210,Z2274,Z3327⟩,⟨Z538,(R u30 Z1514 30),(R u121 (R u113 Z2523 113) 121),Z3757⟩,⟨Z776,Z1755,(R u101 Z2742 101),Z3955⟩,⟨Z982,Z2026,(R u57 Z3013 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4045,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u30 Z1078 30),(R (R Z2142 u58 58) u170 170),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4138,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1251 57),Z2347,Z3443⟩,⟨(R Z598 u92 92),Z1571,Z2630,Z3901⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z1842 u44 44) u164 164),Z2811,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2205,Z3291⟩,⟨⟨Z452,(R Z4154 u50 50),Z452,Z452⟩,(R (R Z1365 u28 28) u155 155),Z2388,Z3604⟩,⟨(R u7 Z720 7),Z1595,(R Z2670 u50 50),Z3924⟩,⟨Z903,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2865,(R Z3993 u50 50)⟩⟩,⟨⟨⟨Z187,Z4093,Z187,Z187⟩,Z1193,Z2260,Z3308⟩,⟨Z496,(R u30 Z1501 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨Z761,(R (R Z1658 u92 92) u94 94),Z2691,Z3941⟩,⟨Z948,(R u101 Z1941 101),(R u57 Z2922 57),Z4010⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4118,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1219,(R Z2299 u173 173),Z3353⟩,⟨Z548,(R u30 Z1518 30),(R u113 Z2568 113),Z3813⟩,⟨Z790,Z1773,(R Z2776 u50 50),Z3959⟩,⟨(R (R Z995 u28 28) u148 148),Z2033,(R (R Z3099 u122 122) u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1106,(R (R Z2164 u105 105) u122 122),Z3231⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u30 Z1305 30),Z2356,Z3488⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1581,(R Z2645 u123 123),Z3905⟩,⟨Z869,Z1852,Z2824,Z3980⟩⟩,⟨⟨⟨Z156,Z4071,Z156,Z156⟩,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),Z3295⟩,⟨⟨Z456,Z4158,Z456,Z456⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2408,Z3633⟩,⟨(R Z728 u143 143),Z1606,Z2678,(R Z3928 u50 50)⟩,⟨Z917,(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184),Z3997⟩⟩,⟨⟨⟨Z259,Z4105,Z259,Z259⟩,Z1199,Z2264,Z3315⟩,⟨Z509,(R u30 Z1505 30),Z2464,Z3743⟩,⟨Z768,Z1712,Z2698,Z3945⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4014⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4124,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 Z1522 30),Z2594,Z3823⟩,⟨Z803,Z1799,Z2788,(R Z3963 u78 78)⟩,⟨Z1019,Z2060,(R (R Z3103 u92 92) u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4057,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1124 u94 94),Z2170,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u1 Z402 1),Z4146,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2367,Z3506⟩,⟨(R u30 Z668 30),Z1585,Z2654,Z3910⟩,⟨Z881,Z1868,Z2839,Z3984⟩⟩,⟨⟨⟨Z160,Z4075,Z160,Z160⟩,(R u71 Z1174 71),Z2251,Z3300⟩,⟨⟨Z461,Z4162,Z461,Z461⟩,(R (R Z1393 u89 89) u123 123),Z2420,Z3647⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2682,Z3932⟩,⟨Z924,(R u37 Z1913 37),(R (R Z2885 u64 64) u184 184),Z4001⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4109,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1203,Z2269,Z3321⟩,⟨Z519,(R u30 Z1509 30),Z2483,Z3750⟩,⟨Z772,(R Z1737 u50 50),(R (R Z2722 u49 49) u181 181),Z3951⟩,⟨Z969,(R u101 (R u71 Z2000 71) 101),(R u57 Z3003 57),Z4018⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2333,Z3390⟩,⟨Z577,Z1554,(R (R Z2615 u49 49) u179 179),Z3866⟩,⟨Z811,Z1818,Z2794,(R Z3968 u78 78)⟩,⟨Z1023,(R u57 Z2074 57),(R u57 Z3117 57),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1058,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4135,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),Z2343,Z3425⟩,⟨(R Z595 u92 92),Z1562,(R u113 Z2624 113),(R Z3898 u78 78)⟩,⟨(R u113 (R u65 Z847 65) 113),Z1837,Z2806,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),(R (R Z2194 u44 44) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z447,Z4151,Z447,Z447⟩,(R (R Z1362 u28 28) u155 155),Z2382,Z3599⟩,⟨(R u7 Z713 7),Z1591,Z2665,Z3921⟩,⟨Z895,(R u101 Z1891 101),Z2859,Z3990⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1187,Z2257,Z3305⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4167,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2439,Z3666⟩,⟨(R u71 Z749 71),(R (R Z1655 u92 92) u94 94),Z2688,Z3938⟩,⟨Z940,(R u101 Z1937 101),Z2908,Z4007⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1213,Z2275,Z3328⟩,⟨(R Z540 u73 73),(R u30 Z1515 30),(R u121 (R u113 Z2525 113) 121),Z3794⟩,⟨Z777,(R (R Z1761 u66 66) u97 97),(R u113 (R u101 Z2745 101) 113),Z3956⟩,⟨(R (R Z991 u28 28) u148 148),Z2028,(R u57 Z3014 57),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4046,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u30 Z1087 30),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨⟨(R u71 Z368 71),Z4139,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),Z2348,Z3445⟩,⟨Z599,Z1572,(R u113 Z2633 113),Z3902⟩,⟨Z864,(R (R Z1843 u44 44) u164 164),Z2815,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),Z3292⟩,⟨⟨Z453,(R Z4155 u50 50),Z453,Z453⟩,(R (R Z1366 u28 28) u155 155),Z2389,Z3608⟩,⟨(R u7 Z722 7),Z1597,Z2674,Z3925⟩,⟨Z905,Z1905,Z2866,Z3994⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4097,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1195,Z2261,Z3309⟩,⟨Z499,(R u30 Z1502 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨Z762,(R u37 (R u1 Z1666 1) 37),Z2692,Z3942⟩,⟨Z950,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4120 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,(R u101 Z2304 101),Z3359⟩,⟨Z557,(R u30 Z1519 30),(R u113 Z2570 113),Z3816⟩,⟨Z791,Z1787,(R Z2778 u50 50),(R Z3960 u78 78)⟩,⟨(R (R Z996 u28 28) u148 148),Z2034,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4028 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4050,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1109,(R (R Z2166 u105 105) u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u1 Z392 1),Z4143,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3501⟩,⟨Z653,Z1582,Z2647,Z3906⟩,⟨Z875,Z1865,Z2829,Z3981⟩⟩,⟨⟨⟨Z157,Z4072,Z157,Z157⟩,(R u71 Z1167 71),(R Z2221 u123 123),Z3296⟩,⟨⟨Z458,Z4159,Z458,Z458⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,Z3635⟩,⟨(R u71 Z733 71),(R u30 Z1608 30),Z2679,Z3929⟩,⟨Z919,(R u37 Z1909 37),(R (R Z2881 u64 64) u184 184),Z3998⟩⟩,⟨⟨⟨Z264,Z4106,Z264,Z264⟩,Z1200,Z2265,Z3317⟩,⟨Z512,(R u30 Z1506 30),Z2468,Z3745⟩,⟨Z769,Z1723,Z2700,Z3946⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),(R u57 Z3000 57),Z4015⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4125,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1225,Z2329,Z3385⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 Z1523 30),Z2600,Z3824⟩,⟨(R Z807 u78 78),(R Z1813 u97 97),Z2790,(R Z3964 u78 78)⟩,⟨(R Z1020 u92 92),Z2061,(R (R Z3104 u92 92) u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R Z1126 u94 94),Z2185,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R Z410 u137 137),(R Z4147 u50 50),(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2369,Z3524⟩,⟨(R u30 Z671 30),Z1586,Z2655,Z3913⟩,⟨(R Z887 u50 50),Z1869,Z2843,Z3985⟩⟩,⟨⟨⟨Z161,Z4076,Z161,Z161⟩,(R u71 Z1175 71),Z2252,Z3301⟩,⟨⟨Z465,Z4163,Z465,Z465⟩,Z1447,Z2430,Z3651⟩,⟨(R u71 Z742 71),Z1641,Z2683,Z3933⟩,⟨Z926,(R u37 Z1915 37),Z2886,Z4002⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4110,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2270,Z3322⟩,⟨Z525,(R u30 Z1511 30),Z2484,Z3752⟩,⟨Z773,Z1749,(R u101 Z2729 101),Z3952⟩,⟨Z970,Z2011,(R u57 Z3010 57),Z4019⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1231,Z2336,Z3413⟩,⟨Z581,Z1557,(R (R Z2616 u49 49) u179 179),Z3868⟩,⟨(R u1 Z814 1),Z1819,Z2796,(R Z3969 u78 78)⟩,⟨Z1030,(R u57 Z2076 57),(R u57 Z3118 57),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4136,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),Z2344,Z3427⟩,⟨(R Z596 u92 92),Z1563,Z2626,Z3899⟩,⟨(R u65 Z849 65),(R (R Z1839 u44 44) u164 164),Z2808,(R (R Z3974 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),(R (R Z2195 u44 44) u171 171),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z450,Z4152,Z450,Z450⟩,(R (R Z1363 u28 28) u155 155),Z2383,Z3601⟩,⟨(R u7 Z714 7),Z1592,Z2666,Z3922⟩,⟨Z899,(R u101 Z1892 101),Z2860,Z3991⟩⟩,⟨⟨⟨Z185,Z4087,Z185,Z185⟩,Z1189,Z2258,Z3306⟩,⟨Z493,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2444,Z3668⟩,⟨(R u71 Z751 71),(R Z1656 u94 94),Z2689,(R Z3939 u78 78)⟩,⟨Z942,(R u101 Z1939 101),(R u57 Z2919 57),Z4008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,Z2276,Z3351⟩,⟨(R Z541 u73 73),(R u30 Z1516 30),(R u121 (R u113 Z2529 113) 121),Z3795⟩,⟨Z778,(R (R Z1763 u66 66) u97 97),Z2753,Z3957⟩,⟨(R (R Z992 u28 28) u148 148),Z2029,(R u57 Z3015 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1094 30),Z2154,Z3225⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1254 57),Z2353,Z3469⟩,⟨(R Z620 u5 5),Z1574,(R u113 Z2636 113),Z3903⟩,⟨Z865,(R (R Z1844 u44 44) u164 164),Z2817,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R u71 Z1158 71),(R Z2218 u105 105),Z3293⟩,⟨⟨Z454,(R Z4156 u50 50),Z454,Z454⟩,Z1384,Z2392,Z3613⟩,⟨(R u7 Z723 7),Z1598,Z2675,Z3926⟩,⟨Z908,(R u37 Z1906 37),Z2869,Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1196,Z2262,Z3311⟩,⟨Z500,(R u30 Z1503 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2693,Z3943⟩,⟨Z952,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),Z4012⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4121 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,(R u101 Z2311 101),Z3372⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1520 30),(R u113 Z2574 113),Z3820⟩,⟨Z801,Z1788,Z2781,(R Z3961 u78 78)⟩,⟨(R Z1017 u92 92),Z2055,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1112,(R (R Z2167 u105 105) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u1 Z395 1),Z4144,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2361,Z3503⟩,⟨(R u30 Z655 30),Z1583,Z2652,Z3908⟩,⟨Z876,Z1866,Z2834,Z3982⟩⟩,⟨⟨⟨Z158,(R Z4073 u50 50),Z158,Z158⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),Z3297⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2411,Z3644⟩,⟨(R u71 Z736 71),(R u30 Z1609 30),Z2680,Z3930⟩,⟨Z921,(R u37 Z1910 37),(R (R Z2883 u64 64) u184 184),Z3999⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4107,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1201,Z2266,Z3318⟩,⟨Z514,(R u30 Z1507 30),Z2473,Z3746⟩,⟨Z770,Z1727,(R u37 Z2703 37),Z3948⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),(R u57 Z3001 57),Z4016⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4126,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1226,Z2330,Z3386⟩,⟨Z574,(R u30 Z1525 30),Z2604,Z3825⟩,⟨(R Z808 u78 78),(R Z1814 u97 97),Z2792,(R Z3965 u78 78)⟩,⟨(R Z1021 u92 92),(R u57 Z2067 57),(R u57 Z3106 57),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1127 u94 94),Z2188,Z3246⟩,⟨⟨Z440,Z4148,Z440,Z440⟩,Z1341,Z2372,Z3545⟩,⟨(R u30 Z672 30),Z1588,Z2656,Z3916⟩,⟨Z891,(R u37 Z1876 37),Z2850,Z3987⟩⟩,⟨⟨⟨Z162,Z4077,Z162,Z162⟩,Z1182,Z2253,Z3302⟩,⟨⟨Z482,Z4164,Z482,Z482⟩,(R u30 Z1448 30),Z2432,Z3661⟩,⟨(R u71 Z745 71),Z1642,Z2684,Z3934⟩,⟨Z928,(R u101 Z1932 101),Z2892,Z4003⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4111,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1206,Z2271,Z3323⟩,⟨Z526,(R u30 Z1512 30),(R u121 (R u113 Z2516 113) 121),Z3754⟩,⟨Z774,Z1750,(R u113 (R u101 Z2732 101) 113),Z3953⟩,⟨Z973,Z2022,(R u57 Z3011 57),Z4020⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4132,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1232,Z2340,Z3417⟩,⟨Z585,Z1558,(R (R Z2618 u49 49) u179 179),Z3895⟩,⟨(R (R Z833 u49 49) u145 145),Z1824,Z2797,(R Z3970 u78 78)⟩,⟨(R Z1044 u5 5),(R u57 Z2080 57),Z3158,Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
