import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2462697 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 4362477615) (lf 119311441649815) (lf 1007715)) (node (node (lf 1812127763) (lf 16107405424) (lf 1812127763) (lf 1812127763)) (lf 139100906021021) (lf 139103053652125) (lf 1153060609606779068)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 1062977070778040484) (lf 3326221)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 7315742821) (lf 3490121))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 123709622493337) (lf 8121147479)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 12953575611) (lf 140202833862815) (lf 9445881521099733975230)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 40136939708425) (lf 9076870068535266394310) (lf 3473689)) (node (lf 10920688686960707141640) (lf 62128917192721) (lf 1135039063399366860) (lf 3473749))) (node (node (node (lf 1155085) (lf 16643981319) (lf 1155085) (lf 1155085)) (lf 12819161239) (lf 8255152219) (lf 206716307161144)) (node (node (lf 31338296188951) (lf 139650460008506) (lf 31338296188951) (lf 31338296188951)) (lf 35738356260897) (lf 123710025179297) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 630851) (lf 136905372803301) (lf 3457321)) (node (lf 3959775267) (lf 6107619411) (lf 140203907735783) (lf 3342687))) (node (node (node (lf 2214731789) (lf 131951596797976) (lf 2214731789) (lf 2214731789)) (lf 34638576050203) (lf 1567303803656110156) (lf 8255135803)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 1153027620231151792) (lf 106993846205060452603936802) (lf 3252619)) (node (node (lf 6644080675) (lf 139654620758136) (lf 6644080675) (lf 6644080675)) (lf 5436448837) (lf 7315742763) (lf 3473729)) (node (lf 11068532865974057336844) (lf 121510599237829) (lf 141303419363561) (lf 3408231)))) (node (node (node (node (lf 1613961) (lf 3391859) (lf 1613961) (lf 1613961)) (lf 4362477609) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 1135012671898730652) (lf 69825498701915) (lf 69827243663455)) (node (node (lf 2080595991) (lf 15302516836) (lf 2080595991) (lf 2080595991)) (lf 15369674949) (lf 1892455) (lf 3260687)) (node (lf 10847144907794593103878) (lf 909391) (lf 7315693645) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607889) (lf 136904298930377) (lf 17114800375)) (node (node (lf 10256524826167014998022) (lf 12482797626) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140200686117039) (lf 9371950412022486253726) (lf 141304359002361)) (node (node (lf 35736342749209) (lf 16913170516) (lf 35736342749209) (lf 35736342749209)) (lf 1477220814650114056) (lf 9076870068535266164902) (lf 3244315)) (node (lf 92919941079177) (lf 123709085556937) (lf 62129856929839) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 92369177608216) (lf 112710479126669) (lf 112710479126669)) (lf 16510337174) (lf 6376087579) (lf 141303956299993)) (node (node (lf 10330428896601853558792) (lf 13893107776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11806208975238779568176) (lf 8302034753247350751392) (lf 141303956250849)) (node (node (lf 123705863938193) (lf 131956697071716) (lf 123705863938193) (lf 123705863938193)) (lf 876623) (lf 136904835899561) (lf 3244331)) (node (lf 12483674283) (lf 14430150867) (lf 140203773485231) (lf 3490145))) (node (node (node (lf 5435957257) (lf 11275567144) (lf 5435957257) (lf 5435957257)) (lf 94905178124558541550600218) (lf 139103053766869) (lf 16980598971)) (node (node (lf 120409073885339) (lf 2064451) (lf 120409073885339) (lf 120409073885339)) (lf 565315) (lf 128658297356515) (lf 3416479)) (node (lf 6644129827) (lf 6241755205) (lf 109412288176133265261609002) (lf 3178821)) (node (lf 7449468971) (lf 990910679573217428) (lf 132507057856689) (lf 3539303)))) (node (node (node (node (lf 1351829) (lf 3424633) (lf 1351829) (lf 1351829)) (lf 7583834161) (lf 119311441764505) (lf 2023635)) (node (node (lf 10537345173) (lf 11274936360) (lf 10537345173) (lf 10537345173)) (lf 69823350956091) (lf 69825498701855) (lf 14093884496544902529086)) (node (node (lf 6375858207) (lf 16643981391) (lf 6375858207) (lf 6375858207)) (lf 98531217785703672605851654) (lf 13208400242012121219142) (lf 3391763)) (node (lf 126455515512999) (lf 1958095) (lf 139104127639781) (lf 3211601))) (node (node (node (lf 11342585993) (lf 1277959) (lf 11342585993) (lf 11342585993)) (lf 3959840787) (lf 9150593986187843240136) (lf 17114783975)) (node (node (lf 14429659287) (lf 116560715481146) (lf 14429659287) (lf 14429659287)) (lf 17114325179) (lf 53332555735073) (lf 141304358969585)) (node (node (lf 53328528744465) (lf 126458199326806) (lf 53328528744465) (lf 53328528744465)) (lf 128106595147913) (lf 128108608659657) (lf 3522851)) (node (lf 128104447402121) (lf 123709085524113) (lf 69826438324327) (lf 3539287))) (node (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 35737953443865) (lf 14832853147) (lf 140754200477912)) (node (node (lf 88520954929289) (lf 125357211287616) (lf 88520954929289) (lf 88520954929289)) (lf 11806208974138999439392) (lf 9445746396616225063072) (lf 9482770506747171700960)) (node (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (lf 1695949) (lf 136904835670185) (lf 3359035)) (node (lf 7315267621) (lf 1744981) (lf 62129856946257) (lf 3228003))) (node (node (node (lf 82209907429036952849055752) (lf 13423050824) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1126004373065261210) (lf 139103322218709) (lf 16846250171)) (node (node (lf 121506572230805) (lf 117661166649416) (lf 121506572230805) (lf 121506572230805)) (lf 1613893) (lf 59930162274341) (lf 3547567)) (node (lf 55528088969251) (lf 7315496973) (lf 15906726059) (lf 3211591)) (node (lf 11879702695) (lf 1761367) (lf 9445818464107210014896) (lf 3244399)))) (node (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (lf 62125695639569) (lf 136903762043081) (lf 137455464104146)) (node (node (lf 14295441557) (lf 123156577386536) (lf 14295441557) (lf 14295441557)) (lf 69823216705567) (lf 105785658228184424664121374) (lf 141304358887615)) (node (node (lf 14966595743) (lf 17046683727) (lf 14966595743) (lf 14966595743)) (lf 126457663258823) (lf 128108608643271) (lf 3277079)) (node (lf 26940786663433) (lf 62128917192781) (lf 139104127590605) (lf 3293523))) (node (node (node (lf 92919001391241) (lf 14227767303) (lf 92919001391241) (lf 92919001391241)) (lf 1540260) (lf 9150593986187843141784) (lf 2023655)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 17114325151) (lf 1585320401323032608) (lf 141304358904001)) (node (node (lf 10625756967207516225552) (lf 139652339056726) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 8560226109437932765320) (lf 132506789404841) (lf 3326247)) (node (lf 1044931881915957384) (lf 1728595) (lf 110621361578709332567638062) (lf 3277149))) (node (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 1810525) (lf 8523833451)) (node (node (lf 972865490711134356) (lf 16913006656) (lf 972865490711134356) (lf 972865490711134356)) (lf 141300197744817) (lf 6778806307) (lf 3162371)) (node (node (lf 8265006124671490523280) (lf 136355548954736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1925327) (lf 9150666052579047833768) (lf 3350935)) (node (lf 11068316686594471133196) (lf 1531274456545771540) (lf 1657386792661942320) (lf 3457381))) (node (node (node (lf 14027071633) (lf 14362574934) (lf 14027071633) (lf 14027071633)) (lf 4362575931) (lf 139103322218653) (lf 141304224653501)) (node (node (lf 8117288054694580748428) (lf 131954818023496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55531042086981) (lf 1603340847750348836) (lf 3293449)) (node (lf 15369314469) (lf 15906480325) (lf 9224444023324234498218) (lf 3375433)) (node (lf 16040452263) (lf 12618104422856248573974) (lf 1007735) (lf 3375473))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3506545) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 35737416622121) (lf 9076798002144061571270) (lf 1007699)) (node (node (lf 3422740499) (lf 16644276344) (lf 3422740499) (lf 3422740499)) (lf 12953559197) (lf 8265136760400524181660) (lf 1139548160517701820)) (node (node (lf 2214846487) (lf 14228774996) (lf 2214846487) (lf 2214846487)) (lf 14295834821) (lf 1044961022799544484) (lf 3162383)) (node (lf 56627600613411) (lf 663631) (lf 62129722662989) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 106114751733905) (lf 136903762026697) (lf 8523800679)) (node (node (lf 17044108140563) (lf 16912810024) (lf 17044108140563) (lf 17044108140563)) (lf 12953575599) (lf 140202699612375) (lf 9445881521099197104318)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 44535120453641) (lf 9076870068535266394278) (lf 3490073)) (node (lf 10920724715757726105608) (lf 101553310987325458780586000) (lf 1957999) (lf 3490133))) (node (node (node (lf 147339658526733) (lf 2064391) (lf 147339658526733) (lf 147339658526733)) (lf 16577257623) (lf 6241869851) (lf 206716307161144)) (node (node (lf 18143619751945) (lf 12885450816) (lf 18143619751945) (lf 18143619751945)) (lf 35738356162593) (lf 141302345490641) (lf 141304224686305)) (node (node (lf 123708011454623) (lf 16913268832) (lf 123708011454623) (lf 123708011454623)) (lf 745549) (lf 132506789388489) (lf 3506473)) (node (lf 7181131819) (lf 5839151123) (lf 132507192058031) (lf 3375457))) (node (node (node (lf 5435957261) (lf 136349643374616) (lf 5435957261) (lf 5435957261)) (lf 94902964506261946789871642) (lf 123709890978005) (lf 17114833147)) (node (node (lf 50031738707987) (lf 15435874371) (lf 50031738707987) (lf 50031738707987)) (lf 1153027620231151776) (lf 15504023779) (lf 3285391)) (node (node (lf 2886000675) (lf 17047715966) (lf 2886000675) (lf 2886000675)) (lf 6241787981) (lf 7449960547) (lf 3506497)) (node (lf 1433647) (lf 119311307415701) (lf 132507192074417) (lf 3424615)))) (node (node (node (node (lf 1220749) (lf 3252619) (lf 1220749) (lf 1220749)) (lf 3288670225) (lf 123709622509781) (lf 13651140118577370775602)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 1564735) (lf 53332690034719) (lf 69827243663423)) (node (node (lf 6375596059) (lf 15435874383) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 61029808365639) (lf 3293455)) (node (lf 11745435815) (lf 1712335) (lf 13429734148749317144652) (lf 3260747))) (node (node (node (lf 9740061028098951421958) (lf 3506559) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1080969475564880040) (lf 123709622395033) (lf 16712130791)) (node (node (lf 10256777031044749778950) (lf 109963645616186) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 140200686117023) (lf 1843297) (lf 141304359002353)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 1477224663142154248) (lf 9076870067985174806694) (lf 3277083)) (node (lf 128104447402149) (lf 132506252353741) (lf 69826572574823) (lf 3424599))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 16510140566) (lf 104576584825608357357961242) (lf 141303956185305)) (node (node (lf 10330428900450345598984) (lf 116561118134336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11806208975238779568160) (lf 9445746397716005191840) (lf 141303956250817)) (node (node (lf 106113677861009) (lf 136354743648356) (lf 106113677861009) (lf 106113677861009)) (lf 745539) (lf 136905372803273) (lf 3391789)) (node (lf 15704899755) (lf 14698586323) (lf 8855513644349823500462) (lf 3514795))) (node (node (node (lf 3288604689) (lf 12483526714) (lf 3288604689) (lf 3288604689)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 17114816747)) (node (node (lf 102265185861787) (lf 13422420040) (lf 102265185861787) (lf 102265185861787)) (lf 581699) (lf 1876069) (lf 3449251)) (node (lf 87650737709102135901454371) (lf 7315497029) (lf 16040960235) (lf 3195205)) (node (lf 4228243495) (lf 972894631594852500) (lf 141303419314385) (lf 3441003)))) (node (node (node (node (lf 1613973) (lf 3449251) (lf 1613973) (lf 1613973)) (lf 7583703057) (lf 123709622509769) (lf 2056419)) (node (node (lf 117108525703317) (lf 13892911144) (lf 117108525703317) (lf 117108525703317)) (lf 69823350956079) (lf 69825364451415) (lf 14093884496544902398014)) (node (node (lf 10805829787) (lf 16644694136) (lf 10805829787) (lf 10805829787)) (lf 98531217821735768159698950) (lf 13208400242012121219110) (lf 3277077)) (node (lf 1384489) (lf 1712209) (lf 139104396091621) (lf 3244369))) (node (node (node (lf 11342651529) (lf 11274616839) (lf 11342651529) (lf 11342651529)) (lf 1378133375235407890) (lf 8265118743802991411352) (lf 17114783959)) (node (node (lf 14429708439) (lf 117660227125306) (lf 14429708439) (lf 14429708439)) (lf 140200551866543) (lf 1585320401457348688) (lf 141304358969569)) (node (node (lf 53330676293657) (lf 131955757547606) (lf 53330676293657) (lf 53330676293657)) (lf 128107668906181) (lf 128108608659625) (lf 3211559)) (node (lf 792726454291169416) (lf 132505178546321) (lf 69826438324271) (lf 3539291))) (node (node (node (lf 647215) (lf 10201194520) (lf 647215) (lf 647215)) (lf 66524816023593) (lf 14967070931) (lf 136905708339416)) (node (node (lf 119307817394327) (lf 126456722931776) (lf 119307817394327) (lf 119307817394327)) (lf 106115691421873) (lf 1859683) (lf 9482770506747171700928)) (node (node (lf 8265006124671624773784) (lf 136354877866086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1794253) (lf 9150666052579048063176) (lf 3522875)) (node (lf 7315365937) (lf 46734814781461) (lf 62129856716849) (lf 3375461))) (node (node (node (lf 10805715081) (lf 1278031) (lf 10805715081) (lf 10805715081)) (lf 1126003273486385306) (lf 123709890928797) (lf 16846119099)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (lf 46734412161093) (lf 1603340847750594628) (lf 3383707)) (node (lf 6778298403) (lf 14832771277) (lf 16040943843) (lf 3227975)) (node (lf 11745452199) (lf 12618104422856248672326) (lf 9445818464107209818288) (lf 3285391)))) (node (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 62126769446929) (lf 136903762043033) (lf 2023543)) (node (node (lf 1286293) (lf 125355600674856) (lf 1286293) (lf 1286293)) (lf 11732417495893935505438) (lf 105785658223678075989245982) (lf 140204578824415)) (node (node (lf 10671579287) (lf 17047347326) (lf 10671579287) (lf 10671579287)) (lf 126458200178887) (lf 128108608643239) (lf 3375385)) (node (lf 26940786647049) (lf 62128917192777) (lf 1135039063399416036) (lf 3375445))) (node (node (node (lf 110511187435657) (lf 14362001415) (lf 110511187435657) (lf 110511187435657)) (lf 1540244) (lf 1794139) (lf 2023639)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 9371810785588751483038) (lf 123710025212121) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 8560262142083443769480) (lf 136904835915977) (lf 3375401)) (node (lf 1044931881915941000) (lf 5839167571) (lf 110621361574202983892762670) (lf 3211615))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 34638710399027) (lf 53332555817045) (lf 8523833435)) (node (node (lf 972861642219094152) (lf 139650862661696) (lf 972861642219094152) (lf 972861642219094152)) (lf 141300197728433) (lf 7181492323) (lf 3187075)) (node (node (lf 2617548835) (lf 16913399920) (lf 2617548835) (lf 2617548835)) (lf 1925339) (lf 1925227) (lf 3375425)) (node (lf 11068532865974057386020) (lf 1531270608053633044) (lf 1657386792527724592) (lf 3506533))) (node (node (node (lf 14027202705) (lf 15033663584) (lf 14027202705) (lf 14027202705)) (lf 12953559227) (lf 139103053717709) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11953868503918762827842) (lf 130307766132963) (lf 3178765)) (node (lf 15369314469) (lf 13758931085) (lf 1941613) (lf 3408201)) (node (lf 16040583343) (lf 122610110882003) (lf 974947) (lf 3408241))))) (node (node (node (node (node (lf 1220745) (lf 3539313) (lf 1220745) (lf 1220745)) (lf 62125695688745) (lf 8191327264458147414166) (lf 1007667)) (node (node (lf 5570224147) (lf 2064540) (lf 5570224147) (lf 5570224147)) (lf 16980123837) (lf 1826911) (lf 1153060608667254972)) (node (node (lf 4228128799) (lf 14362001487) (lf 4228128799) (lf 4228128799)) (lf 15369576645) (lf 1062975421309026468) (lf 3211535)) (node (lf 56628003282983) (lf 647239) (lf 7584194661) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607913) (lf 119311307448473) (lf 8523800663)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 12953575583) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 44535120437257) (lf 8781695141208057757862) (lf 3522841)) (node (lf 10920724719606218145800) (lf 101553901283135817486237712) (lf 62129856929895) (lf 3539285))) (node (node (node (lf 10537279629) (lf 17046683655) (lf 10537279629) (lf 10537279629)) (lf 12752044182) (lf 6376087635) (lf 206716307161144)) (node (node (lf 10330320810210796666888) (lf 109964048269376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953509409) (lf 141302345375905) (lf 141304224686273)) (node (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 876621) (lf 132506789388457) (lf 3522857)) (node (lf 58827831861283) (lf 6107586579) (lf 140203907735727) (lf 3408225))) (node (node (node (lf 2214731785) (lf 16912678936) (lf 2214731785) (lf 2214731785)) (lf 94905178124558541550665770) (lf 139103322218715) (lf 16980599019)) (node (node (lf 1270064574955216914) (lf 16107044931) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1153027620231053472) (lf 15772459235) (lf 3326211)) (node (lf 3422871587) (lf 7315529805) (lf 7449960491) (lf 3522881)) (node (lf 4228259887) (lf 121510330671253) (lf 141303419363537) (lf 3457383)))) (node (node (node (node (lf 1351821) (lf 3375481) (lf 1351821) (lf 1351821)) (lf 7583703081) (lf 119311441764553) (lf 2056439)) (node (node (lf 151734215417874) (lf 11274838056) (lf 151734215417874) (lf 151734215417874)) (lf 35738356244527) (lf 69825498701911) (lf 69826438225983)) (node (node (lf 4228112407) (lf 16107044943) (lf 4228112407) (lf 4228112407)) (lf 56630687899719) (lf 61029808365607) (lf 3326223)) (node (lf 15503532199) (lf 1695943) (lf 132507057873125) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 3539327) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1080969475564880016) (lf 136904298930329) (lf 16712130775)) (node (node (lf 10256777031044682629126) (lf 12482895930) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325103) (lf 53332690051153) (lf 141304359002337)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 1477224663142137864) (lf 132506789404901) (lf 3326235)) (node (lf 97318121824393) (lf 132505178579089) (lf 62129856897071) (lf 3473751))) (node (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (lf 135252682260630) (lf 14967087323) (lf 1153058410315186392)) (node (node (lf 10330428900450345582600) (lf 117660629778496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11806208975238779502624) (lf 9445746397716005126304) (lf 141303956119745)) (node (node (lf 123705863905425) (lf 16913301604) (lf 123705863905425) (lf 123705863905425)) (lf 876635) (lf 136905372803241) (lf 3522861)) (node (lf 7315218469) (lf 14698602707) (lf 9372026984762365821102) (lf 3539297))) (node (node (node (lf 5436088337) (lf 12886179904) (lf 5436088337) (lf 5436088337)) (lf 94905178124557991190806554) (lf 139103053766813) (lf 17114816731)) (node (node (lf 119857371906203) (lf 13893173320) (lf 119857371906203) (lf 119857371906203)) (lf 680003) (lf 59930162520133) (lf 3482023)) (node (lf 1351717) (lf 5167947789) (lf 15906726115) (lf 3227973)) (node (lf 7449468967) (lf 990909030104334484) (lf 141303419314353) (lf 3195245)))) (node (node (node (node (lf 1613989) (lf 3473785) (lf 1613989) (lf 1613989)) (lf 35737416572945) (lf 136904298930391) (lf 2056403)) (node (node (lf 1253525) (lf 116559507521576) (lf 1253525) (lf 1253525)) (lf 69823350956063) (lf 69825364418591) (lf 14093884496544365527102)) (node (node (lf 10805829783) (lf 2064463) (lf 10805829783) (lf 10805829783)) (lf 127008023060679) (lf 13208400238163494748198) (lf 3211543)) (node (lf 26940786663461) (lf 53331750395977) (lf 132507057823949) (lf 3342673))) (node (node (node (lf 13490135177) (lf 12482723847) (lf 13490135177) (lf 13490135177)) (lf 12684927125) (lf 9150593986187843240088) (lf 2089207)) (node (node (lf 117658348617879) (lf 123157785346106) (lf 117658348617879) (lf 117658348617879)) (lf 140200551866527) (lf 1585320401457348640) (lf 141304358969537)) (node (node (lf 53330676293649) (lf 136353804124246) (lf 53330676293649) (lf 53330676293649)) (lf 8560262142083443769540) (lf 136905372803303) (lf 3227943)) (node (lf 1044931881915957412) (lf 132506252353681) (lf 69826438291503) (lf 3178845))) (node (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524816023577) (lf 14967070875) (lf 140754200363224)) (node (node (lf 119307280507017) (lf 131954281152576) (lf 119307280507017) (lf 119307280507017)) (lf 106115691421857) (lf 6913040483) (lf 9482770506746634698944)) (node (node (lf 8265006124671624773776) (lf 16913317990) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1925325) (lf 9150666052579048063144) (lf 3277119)) (node (lf 4093943821) (lf 51132995510293) (lf 1657386792662171728) (lf 3391845))) (node (node (node (lf 11879456905) (lf 1695900) (lf 11879456905) (lf 11879456905)) (lf 1126004372998013082) (lf 139103322218701) (lf 141304224768221)) (node (node (lf 103914654638221) (lf 125357748158536) (lf 103914654638221) (lf 103914654638221)) (lf 55530505183301) (lf 1603340847750594596) (lf 3178761)) (node (lf 6778331173) (lf 15906513101) (lf 16846282987) (lf 3260743)) (node (lf 16040452267) (lf 12618104422856248672278) (lf 9445818464106941382832) (lf 3309935)))) (node (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 123709622493385) (lf 8523817079)) (node (node (lf 14295474325) (lf 126455112319016) (lf 14295474325) (lf 14295474325)) (lf 11732696719620923834398) (lf 140202833862875) (lf 9445881521099734106334)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 1646665) (lf 131407277777063) (lf 3408153)) (node (lf 89462576903014139050622984) (lf 53331750363153) (lf 1080994218402152652) (lf 3391829))) (node (node (node (lf 110512261177481) (lf 15033171975) (lf 110512261177481) (lf 110512261177481)) (lf 1343636) (lf 6376104027) (lf 2039929)) (node (node (lf 31337759301653) (lf 136351925076026) (lf 31337759301653) (lf 31337759301653)) (lf 1581121) (lf 123710025212113) (lf 141304224751857)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 8560262142083443753096) (lf 136904835915945) (lf 3408169)) (node (lf 1400875) (lf 6107603027) (lf 132507192090855) (lf 3277151))) (node (node (node (lf 113261375897744) (lf 125354526933016) (lf 113261375897744) (lf 113261375897744)) (lf 34638710399003) (lf 53332555767885) (lf 8523833403)) (node (node (lf 972865490711134344) (lf 13422362691) (lf 972865490711134344) (lf 972865490711134344)) (lf 141300197728417) (lf 6913024035) (lf 3195139)) (node (node (lf 2885984291) (lf 139654083887216) (lf 2885984291) (lf 2885984291)) (lf 128657491869900) (lf 7449976939) (lf 3408193)) (node (lf 11068532859376584917004) (lf 1531274456545656852) (lf 132507192107241) (lf 3539301))) (node (node (node (lf 7674638256168252833928) (lf 15302099044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107357) (lf 121510330736797) (lf 1153060609606910172)) (node (node (lf 8117414155484147122316) (lf 16913072200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11953940561512800755778) (lf 130307766132901) (lf 3195149)) (node (lf 1876133) (lf 15906611405) (lf 62129722712165) (lf 3424585)) (node (lf 1450033) (lf 119311441748167) (lf 974931) (lf 3441009))))) (node (node (node (node (node (lf 1351817) (lf 3359091) (lf 1351817) (lf 1351817)) (lf 62126769446959) (lf 9076770979996205891734) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 17046929534) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16980091037) (lf 53332690034775) (lf 2089087)) (node (node (lf 6375612447) (lf 15033172047) (lf 6375612447) (lf 6375612447)) (lf 15369609413) (lf 1062977070777794724) (lf 3244303)) (node (lf 10846892702916925472774) (lf 778319) (lf 7584194637) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 132503030800529) (lf 136903762026649) (lf 7986798679)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 17114341567) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 1477224663142154308) (lf 9076843046387410583718) (lf 3195163)) (node (lf 10920724719606218129416) (lf 101553901350691461298487312) (lf 69826572574827) (lf 3359063))) (node (node (node (lf 13758505101) (lf 10470227992) (lf 13758505101) (lf 13758505101)) (lf 16510337190) (lf 8255168603) (lf 25233924152)) (node (node (lf 10330428900450345598996) (lf 12885549120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 96716463925156082222497824) (lf 9445746397716005191888) (lf 141304224555201)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 745551) (lf 136904835899593) (lf 3195179)) (node (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 140203773485287) (lf 3440993))) (node (node (node (lf 3288473609) (lf 139648178307096) (lf 3288473609) (lf 3288473609)) (lf 94905178124558541550665754) (lf 123709890977949) (lf 16980599003)) (node (node (lf 102815008792731) (lf 16643981379) (lf 102815008792731) (lf 102815008792731)) (lf 1153027620096835744) (lf 15772475619) (lf 3350935)) (node (lf 3422904355) (lf 5436448781) (lf 7181459499) (lf 3547567)) (node (lf 7449485359) (lf 990910679573217476) (lf 141303419363505) (lf 3506535)))) (node (node (node (node (lf 1613965) (lf 3408249) (lf 1613965) (lf 1613965)) (lf 4362477585) (lf 136903762043093) (lf 2023651)) (node (node (lf 10537345173) (lf 109962437656616) (lf 10537345173) (lf 10537345173)) (lf 35738356244511) (lf 53332690001951) (lf 14093884496544902529118)) (node (node (lf 6375596055) (lf 16107823216) (lf 6375596055) (lf 6375596055)) (lf 98530627489893313900199942) (lf 61029808136231) (lf 3490065)) (node (lf 15503581351) (lf 1827023) (lf 139104396091627) (lf 3178833))) (node (node (node (lf 10268844169) (lf 10200743943) (lf 10268844169) (lf 10268844169)) (lf 3959840803) (lf 136903761928345) (lf 2040055)) (node (node (lf 10671562903) (lf 13893058618) (lf 10671562903) (lf 10671562903)) (lf 12819325087) (lf 53332690051105) (lf 141304359002305)) (node (node (lf 35736342700049) (lf 125358687682646) (lf 35736342700049) (lf 35736342700049)) (lf 128107668906183) (lf 136904835916005) (lf 3178785)) (node (lf 128104984289447) (lf 132506252353737) (lf 69826572574767) (lf 3490135))) (node (node (node (lf 253959) (lf 10201096216) (lf 253959) (lf 253959)) (lf 135252682260630) (lf 16846135515) (lf 140754200477928)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 11806208975238511067168) (lf 9445746397715736690848) (lf 141303419248833)) (node (node (lf 123708011454617) (lf 139653278580836) (lf 123708011454617) (lf 123708011454617)) (lf 12175328519692063703106) (lf 132506789159081) (lf 3227955)) (node (lf 4094042149) (lf 119861130461395) (lf 1974385) (lf 3195235))) (node (node (node (lf 5436219409) (lf 1278019) (lf 5436219409) (lf 5436219409)) (lf 1126004373065261226) (lf 123709890928845) (lf 17114816699)) (node (node (lf 119859250970779) (lf 116561655005256) (lf 119859250970779) (lf 119859250970779)) (lf 811075) (lf 55531981545509) (lf 3514795)) (node (lf 2751766563) (lf 7315628109) (lf 16846266603) (lf 3342661)) (node (lf 7449600047) (lf 990910679573102740) (lf 9445818464107210014928) (lf 3211631)))) (node (node (node (node (lf 882795696851353736) (lf 3506553) (lf 882795696851353736) (lf 882795696851353736)) (lf 62126769446953) (lf 123709622509721) (lf 1859795)) (node (node (lf 14295441557) (lf 117659019165736) (lf 14295441557) (lf 14295441557)) (lf 69823216705583) (lf 105784551419033653416149022) (lf 14093884494345342271550)) (node (node (lf 12819112095) (lf 2064591) (lf 12819112095) (lf 12819112095)) (lf 117661570236615) (lf 13208400242012120989734) (lf 3227927)) (node (lf 22542605918217) (lf 62127843418185) (lf 139104396091597) (lf 3195219))) (node (node (node (lf 13490266249) (lf 13422362631) (lf 13490266249) (lf 13490266249)) (lf 12617810068) (lf 9150562459341049888920) (lf 16577781975)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 1585320401457250336) (lf 141304358904033)) (node (node (lf 10625756950164884619280) (lf 16913186902) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 7969930299079227113608) (lf 132506789404873) (lf 3309863)) (node (lf 1044928033423917192) (lf 8855446076609906966672) (lf 110620845065368920025317422) (lf 3195229))) (node (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (lf 66524279021593) (lf 9224371956933029675162) (lf 2056315)) (node (node (lf 720660063086346376) (lf 136352327729216) (lf 720660063086346376) (lf 720660063086346376)) (lf 141300197744829) (lf 7181475939) (lf 9482770504547611443392)) (node (node (lf 8265006124671624741008) (lf 139653412798566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1794255) (lf 8855486620552901755048) (lf 3309887)) (node (lf 7315365925) (lf 1531274456545771588) (lf 1657386792662171696) (lf 3424613))) (node (node (node (lf 11879587985) (lf 14228357204) (lf 11879587985) (lf 11879587985)) (lf 1548349) (lf 123709890863261) (lf 141304224768189)) (node (node (lf 121508719763613) (lf 126457259802696) (lf 121508719763613) (lf 121508719763613)) (lf 55531042054213) (lf 1603336999258325028) (lf 3211529)) (node (lf 1384613) (lf 14832738501) (lf 16040943787) (lf 3342663)) (node (lf 12819226791) (lf 12618104419007622332438) (lf 9445818463007429755056) (lf 3342703)))) (node (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 136904298930389) (lf 8121147495)) (node (node (lf 1745045) (lf 131952670539816) (lf 1745045) (lf 1745045)) (lf 11732696719070832476190) (lf 140202833862871) (lf 9445881521099734106302)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 44535120453701) (lf 131407143526599) (lf 3424537)) (node (lf 10920724719606218145828) (lf 62127843385361) (lf 1135037413930598604) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 16107044871) (lf 110512261243017) (lf 110512261243017)) (lf 12617810068) (lf 6241869907) (lf 25233924214)) (node (node (lf 18143619768329) (lf 16912957498) (lf 18143619768329) (lf 18143619768329)) (lf 35738356260913) (lf 123710025179345) (lf 141304224751841)) (node (node (lf 106113677910169) (lf 131956428636256) (lf 106113677910169) (lf 106113677910169)) (lf 647245) (lf 128108608430249) (lf 3424553)) (node (lf 3959808043) (lf 5704933395) (lf 140203907735787) (lf 3318163))) (node (node (node (lf 1140957193) (lf 126454038577176) (lf 1140957193) (lf 1140957193)) (lf 67624193466427) (lf 1567305453124927564) (lf 8255266875)) (node (node (lf 972865490711117960) (lf 14227767363) (lf 972865490711117960) (lf 972865490711117960)) (lf 869299194305052832) (lf 7181459491) (lf 3227907)) (node (node (lf 3422855203) (lf 16913465464) (lf 3422855203) (lf 3422855203)) (lf 1679437) (lf 7315742819) (lf 3440961)) (node (lf 11068532865974057385996) (lf 121510599237843) (lf 132507192107185) (lf 3359079))) (node (node (node (lf 1543675923) (lf 15436316774) (lf 1543675923) (lf 1543675923)) (lf 16980091067) (lf 139103053717661) (lf 1153060609606910140)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125907840344261) (lf 1062977070778040516) (lf 3244301)) (node (lf 1368103) (lf 15906480269) (lf 7584194667) (lf 3457353)) (node (lf 3288719401) (lf 122610110881943) (lf 974899) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2462697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e409871e8e4b206406686f18de21c9257fc21104aa288257ec41f0ca11c16382805495f70c3457cc4d50a212bde04c8af582ee08f2579c28715e3027411d4a27823e03ba3a0ca270e812bae5758aef850e2bb604d823a95d7198c44346ed8dda1d02574c2c915cf067c1458ae582fe091a571c0550f1e206c3814ae182da264a56fc18d048d2b76360864e86e70dd41b9868495b718841dd864513fe0f6256cc983034d1cfe409873e95af05e411c4a219442191a56ac6bd13152b4e35f894495a3069c167898393061cfa567c60d0c9e19dc11d4acd873604cc19682cf1597260c3be4ac98052069a563c39b09712b160b68238958728541ed4ac194a6221a55fc17713251e263c4834e957b13e455dca0b0e792ae6044823b050e221a55bc4d509e52ad614289b49567004411c4ab1885e194a554c53b155213d2557c2f709f12ab601081a6955704cc0634aa989aa255a553c4d5154b161427a4aa389ee181c1ed4aa185ee281254fc2f707b92a7614582469537106c3284a998052033254bc42d0ca12a5630f8956952702c412440d181a206ca548c2110f1709e416446e3869e1b8c3c54a8f823603ba545c0290c8e2a2c0644a8d8c8e031c545c81715131f2c391497b8c2613944bd867c950f092c12380a10516031c1638a8593061c7a403c141100d2a0e1cd832a947b02c4125437789c618dc18a85310a4d05660ac867f06ee28f2540c5410d96193a53dc46914f51e9e41187a694ff11440764a7d8296088c17246db80da067c0d381eb00aa1c0c36d872f0f1e04dc01483a2853f015414f87558e121fcc3aa4119823201dc02e4a7b87960fb24eac28513a929de2df8a76866b0cd4004833a94f3187c3214a778b1e17ba53ac0af00b929ce09382ca843f087c02e4229850a1a02110c22904420172538c58f14df165c1ae4a6d8c3a19023c2c6db0f0a0d3a535c5ab091a1a52534c4d509e928ee10d83a10bb5056634286810b1e165c51d415382a6015c0ac4a6780ce01941674a658aba158c2794a6387760fd234bc32900d20c9a34ac6970bf21a52132c65d04c929862e2821f0be91e7e409879e943b045450e40e781ce0abc1384a5f8b56175252ec6130d05296e31d824893ab1abc4ea4a59941a176a52bc787069d29560bc823e94a70a1c4b44a518d521a02527c279117d29360bc823c8acf159c1364a4b8d5a292624f86330d41291e0498a4588fe0f241f44a43891a1a4a520c4d309ed28fe14086808ac307640f08561038d28f63328a3b8cce0d7251cc6210c8527963ec8a1885570aa4155805c8fbf27943ef4a378316017251ac62f0ca528ce2c98500946315ec22c867c945f18d415c8248945b06340db4a2b8cc619f2514c6310b821a7a3bac7f30ee91f663ec8641144f1bb440a4a25901e18fa511c3150c6e101a510c98505a1287e3b282d0943b13140aa4a1b8602140a50cc4d509ed285e15386350d3d1bbe3778816942b1f6440087a092df062c4b74a13822e01724b7c2a304891f564b787d49423087402e4a0f8bb613e4506c7fb1417207c3ea4a09850a08e2503c3cb07d11bae25c86eb0f8d28161dd83da92cf261416747658eca259c3204727903a1c9a501c75d0e97207c3a546e98dd21f52500c5470ca51d1e40e874693ff1e7440749fd8d7a19524fdc17911e927e635f86548faf204c3eb49f78d5a233a4ccc591133127d6317865093e718ac297864c93e3208416649ef816a09224f6c9bd0f8527ae27e823893d3026411d49e78c5a103c32849e590461fe24f1c5ad0b4a278602a834f0e0a277e40e878693bb091c12581210169276e23983e893b3150432649d1883e27424ebc47f0d012756331867e93a718a432749d188e20fa24e7c62b0a5e193a4e6c7630f931f2c3e449cb884e194a4e4c09f0479271e4de87f8932f09dc11c4821932e20823f1c8130fc52716142823a938702644e0c17d047926fe0be8238937b208c41049bb84a20b3a4dcc7e31026209a4dbc277136b08e44d9c011047526c614589af814209224d6c6690c3126ae409881093530c2428249a789c614cc29149a5931a20324d1c5ab0bad268604f823e933f11fc341499d831a091c293852909ce07ec2e6499b87ea1eae41388130f5526662cc835c932f208c3ad49958792100a4c9c0950479201e0a6805c8deb201c305402d80aa00b4381881b0de9264604e823e92e309f411f470d8eee1b9e02a86e70e19259e378881891db0bc41ed47a3811208ea075c0eb11f91bce37787a28dd3207c3ae45df884e194222bc3b5099903ae31a89710b8223dc47685bf0b8a168c35089670cfa1a042bd85dd0bbe164c2cb8285050e09fc1ae88c50572017407588f10c4e115c32788fa88af23d447b84570c82094c12a888f10a200e40bb81ba88af1354406880f0de61ba43ef87d50a2613d40bf816d02ea06d444740eb879a03ac22b49678b7e23b44b38870931f1f4c4c6c8230fbd262e2a6864e931319144c3c2cb130b20444c1c8130ebd1b8600180550dba207438246df80061b8436f498190021f624bfc6f10ec925f615c805c8f3b207c3ce497b88ca11d41ae497982f614024bbc3d912eb022411f497380060d3c36f880b0f1125c631a869c92df207c407496d829204f402e496b8a7206340dc496982ee08e24b3c46d09020d724b2c2110591) (q (ReplayFast.packedGroup 6 0x176c5068aae820318bc42586c10d7e1aa435e884d10b6219c430865d052219dc42c83bb0c4a1234349882d105620a43a9877f0f921cc453183f30142092412581f7057604043ba8b938a1206423bac21705221974429882f172602a438c87170eea0c441cd84b70bb204d42d786e4972708c4040827904cd19de36086bd0d521afc5cd885f172605d433b885c97372134430821710ce216c31785ab171a20a439885d90bae0e6c42884190ca6151c2c2885c97272e4c5ccc089172f08ec5cac287108d2e4e35f885b0c5e1b0435486bd10be2e44428886107360fc4426821710ce214c417884f0cee217417b8b9310061f6c41585db0bb22a8c27b855d0b0616bc3d085fb0e1e1a4c196802717052e4e17b839b0e9e1bcc1938a9f15460f6c189845b08ba1f4c2fe8771137a1a44567c5a70f2d19de31783fd89c614bc3298b9307fa186433b8ab3159d2e4e29784e30d7a1aa431785270a42063c2e6856b02fa1402521c62514852e4620c8b8f8a76194a5c6c6230b561a425c5c6e50ee60c425c4c77d0ff92e1e26a8514970b0bdc5514b138112221414180ff001a2c4a5c1c489092227825c0c023026203325bfc09b047d2df61df83d896a31b0435488da968b11240724b0d8b0a2aba566c029042e2b32553c65d0d2209b40f4856500aa1fd42db4a838efa1f241ea4a578d7a267629a864e903f04cc1ea481d8c2e100a1eac02907362a6419683d50971206e0b689748f1708243c54813883221c2405c0291505202610685da9003176c39f87fc8fff0e1438683128fdb05d455347eb8422176a3f2c27910d51f4631586bd0c9b14d432647cf82ea069a3e5c891111a1b823dfc61507d11ede1da86b709a115e62e384e70af11ece12282490c7206423d7c37d06f20fb23ccc03100f91d6626c86f48a4b149430785288db7041436d438d8c72267218dc38d06350c5e1c6831686330e3418c4313870a0c4a188c38506210c3e1c2830e86270bac189431185d60c42187c2eb061d000e3ac80028e731d6439c472d8eb21cb2380c7590e010f1e3df83c680ab1efc02a46f98f7e1be2119c80b0465138640584e08e6b202c39a471790161c5a3b9c80b0ee51c2e40e870a8e0f20743834797903a295a36ec81d0db91e0640e87ec8ed720743db4767903a1daa37ec81d0df91c0e40d870282d71d9c0b547458ece1d123a6c7670e991df6409877c8c17207c3054087903e021a038c7cb00e11dfe3e587ae8e9f1f2c3c0473190021ffa388c8010fc91c3e400877e8c17202430545698fd615a2270c7d109c11c2e3e784e088971ecc22543c78f320f1a383c797078d08ce3a7823282d71cc40b540878e22021a038c70f00e1015638580548e071c0c02a46e58e0e0152001c6e500051b6e1c186da8bef2d442fb478787121e1a545c2ef161929de12b8a8a805b00640164a1d8d5629da32ac0791439062600e8188830f00740c340a9803602a21e3c2ed078d138617784e08b730e242dc43a587060e9217ec2e905f916de1c485b68b770e242dd449b870e126a24bc387092d12661c3849885f70ba417d402b803200aa189c01f06250c4600f8310861f007c18743a387060e8a1d3c383074d02b600d80ac8157006c05543b78d92195208cc38f02310e2e1c583b68b970e442e544a7871e129a2e6c3910b9912a61c784a8894b0e3c2524a7f83ea2d12078c0f114fd2dee15386b905c92de62d58b7789aa144a5bac637062a14825b9c55d0d1d1d5638c87098e12015214dc7550535277e3078504869f125c1a789df0f751b7636e800296e30bdc1944b6f8baa176c2d3821913c1208e40a898109f11d4e3b387528ea3208c3a844c7893e0ebc20984c68deb208c37a4b6d81ca09aa5b5c2f107ad1e1e1a785b70f0e20743f74b69937a20325b3c63b016609225b2c44f089a1a825b1c0b108092ab655680de96c319c42b8826e8fe7125424989e08e5f0f4c1eb440980aa1c0c40d872e880b101430884088eab1d5402a47098fe61c225afc44f08a209c25aec8b5118212344594b5b8a6e17042fa49ff877627fc32143d38c0e0f4c27b4b5987760f625abc391071a14a251bc249048e02bc51b4b558316091a2fbc5f50bee0df42b5835c952b187454a42a3854a0a8c02e4a11844628422bac6350d461a841c88575048e06342e5497d856e25f25a9c7a710191a9601c807c8d471a9430686a296a30e441c585f4969f0eec1fb4b4d8c3e18fa5a5c00701ad2d261cd85da968f138c59f4b458aee072a5a1c3c1090e0fca36cc81b0db2000a3b6c80b0ed9204640888130ff92d0605083f693ff27fc1eb4b3f8c6217042904b3d8f4e1de259dc40708120f342534b39931a1cea4fec54d13f91e363c6834e8e471c8c3e58b37902e191a377c7230dde190a59ac62f04912cce32986510a961b52598c11504912cbe0bf824e965b032c54282d0965710a4594c6bf13e92c9e13b8b258af61a0a591c191049d2c861e4840d07d12c7e239841d07dd284e125824903ee284a58ec00704792c6e003823e963309140d4823c962f05d45344b1584122882375c39b0c8e1bac4084b13850608da588c3bb05ee0f6c50a84f2961f09f411c4b0d89b613744b946558a9610a432a4b0b8c060f62584c17f04952ade17b8ab6960f00a41cd832c960b10543284b0383061452580c30d0a29) (ReplayFast.packedGroup 6 0x2fce2d586230d1d174e25b85d30d292fc62be8bef89ae13d25f6c3bd08b60f625f5c5a70afa175a5f4c2990d252f9e5ec89b497cb08fc5f1c00d01fd2f86312893497bf13d40cf84d302fe148a4e3c9c70bad2f7633285910d052f6e009850297b30a1c4414bd78136220a5eac78d014e1b9a5e7c0130a0902360468bce97a72bac5e8c2870d012f3e4da8bcd850e21da5e5c02917692f260f081db0086070c3c286fa978f100412549a38d0a1a042bd89a315d52f160bf80a1049d1bfe3b686fe978718bc32748c991920d7255cc01b00320322201c403080d0c1614982950dc902361828ab901192f061d287850f1d2efe0018794811b2b0c046862f0ca2193c5df89b5050e2f042148209110214d42a0862f04a221c443e887f00520bdc26a817517721f7427b4bc18866152c4404bbf8c5e194420a8419136a09dc1438a83041218bc12882d10ebe1c7c39f8bb5005221c255cc30515722b0e4da8507850a141a545cac3155d1c4e1f9871306551fa62d5830d0c4e0eec3c187b10fd20cac1f983f70a220e5c24980a515152ee63a286f117692ae655c8bb1900626d255ccab901192e9632e829114852ae655c89b504ee18bc12882170b9e0a1c328864f174a1d6c3ae875f137a282c38f873f176a00a45d88aeb0cfa15ec5dc84330a76151c5dec87f162e21f25ddc17509e92ec6317864f0ca2094410b865d052217a45d88bb9885221c25dac1a7034a05b40bf823d0496022405080c8976310cc29d8931148624f25d2c2c905160a441238aeb110e19f434f851d03f22e8e2b585ca957326d413b862f04a2085c1438651082a106454182d110f61df44384a83826621ea402c251042e04cc3be82ce860b1af4182871b936a0ff61438880860b1aa435f86c1011a0c1445388b51182085c1fe88b316ba189438d8803850e21aa38dc13304a218bc11c823b02da022438d80a10492092c145817f059e260c0cf471b87762aac1fa87a70e350ff636088a70d7e22d40998251042e18bc35488c107fa22e42d5880311562e7c45b84d5136a09dc168875d02ea161450584f490070e6c2ec88050ffa200c3788a8287fb229c45a813304a2085c3178b9111561df44db82d0860b0c141fe4997849224ee5d6824a903f28342eb44038166129c2014507850e21b21fec6c115de21b2182c62f011a094410b86a90d7e0ff449d8ba5132e2ae40b68239047a19e4044881f0a8e0c142834ab9842e094435486bf17622ae249dc21707fa094435486bf174605b411c823d0cf202245d9881f903e04cc49d875b0ebe26f438f8aab014209241458bb5176e05d44a74bb78cba290a5dac175125d2ece271852f0a012e8e10b83fd04a21aa435f8ba317630a2c1488b35048e2514050817f0266067c3a186ed15121d8455582d101122ebe13b823a9747085c1288ba30ebe1cfc0cf8aa982fe27721fec251042e1afc1fe8ba5132e10645cf8653155205b440f8239047a04cc13b808912762a1c3af871f155602841248bad83ee0642554cba5132e094410b86a90d7e2ae41458291048e2bac4a2894f02fe04cc0cf873d0dda282c3b08aa9164e0b425d5c2770d052ae612882170d521afc5d1875b0ebe26f438f873f033e05fc12580a117562e9c4a28ab915552eae49e8aab011208ec5d4c28710fd2e963548ba502da08e41438ba90522221a5d4c2170d521afc5d1875b0efa26f44a2893d174f19745c64b9f8a8e10643294997842e1aa447b88ff0c4616ac32e82910d2220845d143fd842e1afc1fe8b9f02da207c099893b0efa2e445d3493b84a2265c168481f82ea24ea3bec7630f921d7c3be871f04a2207a5d3c17511e92e7e12882170d521afc3608ba5173e14ec47988ff02660a44167875f0e3e1cfc0cf817f10e2092c14380a1047602245554b9f97222e7a5d2c251042e1aa435f8029034e1d0c3768a890e9e1f243b08ba30522207c4a24ba384a21afc16482cf04ee04cc5d0caed10f52e7e128821711e623fc09982910ca60b3c3af873f033e05fc12582470166100415d81fb0a492e76290852703f217325cdc68f0f560fca507c20d0b0a0e6c5074b9988b627ae22e878c8ea715ec2d185d68bd3197414882c9020320845c6408d9096040404685e90cef2ad442645e990b20eec317864f0ca217a442d842910a219dc43085350a82217c42e8627061a0bdc26a817509ee1f4c3ed87a70e9e0fcc38983268cef18bc32885e910b610a442888590776193c106867710ba273c42f830d0ea6219c575867d09f618644ee83cf093a064434e81fb0d411d4e313865d052216ac5c6882b10521dfc39883f30bb21c4e2428393099919de17b858502ea2abc3ed86f317320f6a2f4c64f0ca212ac219854b0a76151c430885f10ba083426a858502ea13d450587fb0bae16ac3ba408d8c5e193c32884150832216c428867710c214d42a0885f10ba0bdc26a817509ee1f4c3ed89bd0e9e1bcc046884d050a1a142f482e6811b214c417884f0eea197414886230d261a442da85b1011a0e741ca8b82811b124417b832d004e1c245c1871308ba2a7c1eb83bf011919de31786510832214420a885b0c9e0e6c106867710ba1d4c426828513d61a123a9c62f0ca21064428841510b60e6c33b885d139e217c2e787530eeb2bac5ca86808ea70af4343865d05222e6a33bc58502ea))) (q (q (ReplayFast.packedGroup 6 0x1c146058aa7937a305437287730e121c645f687a70e5602b41dd848d07e61bd4347850b06211cae3828bcb00020efc60e83db0dea0be4394c4d70f2d05ae12b861d0c86203c3ce8bed179620344de88190de230ac55c865d182a1d343a8816b052e1a4c34884af0b6a07a42d981e707ba0f6430483bf154e0394394872b0dc60db41b586df02de07720b5c2570c3a190c407879d179620344de88190de230ac55c865d182a1c1460582570c3a190c40689bd10321bc4615865d182a2ae438487190e0a203c3ce8bed1796282c56d860707760efc0568a770dba2ad446288cd02de2f2c0e0816b02fe060c469837711a22a8c17c84f50b021e5a56dcbed179626f460a83d90dea117425787970ac61a3a261c2570c3a190c407879d179620344de88190de230ac55c865d182a282c3438c0d0e0a2dcc61a8a8d153203340108c0b0e121c6438187690e0a173c5e582570c7a2ad436b84c3015a1b7456d8a051866306a261c8c501422f2c00083bf014a30741ed86f5119a0bc426a841311a60c5419b84c3080930d612b861d0c8620344de88190de230ac32e8c151572303409c4c3397962fdc26c83bd0de92dce30e82570c8620344de8c0d101e1e745e588190de230ac32e8c1514162dbe5b78b7297970bb417483da96e7095c54c8ab90e061da4382865d0c3a307c3b38adb179628125b7c2570c3a190c40c86f1157220344de8c2b0cba305460688150e62203c3ce8bed0e0a2dbc1768c0e96df2fb460a83d907b6117425884af05d22dbc5b98796986304a414782ca985f080c14682c8982f305c46d86ab11a9305e35786c512b92fd612b8643101e1e745f6880d17ea20643788ab9102e1d3c38286e5183a1b743b9802914ee0e6c196832b077e02941798313182e1bd2616c0e5154d30ae32e8c1917d2031a614c215025e0b3a613c129021e031a612c7970f7a125c56d83691409308e1de843d07b1308614882bd0cba26f460a87510d0e12ac0998ba515561b5c54c82cf0b9e080c3848719015a000411883bf0102307437a84d5154d307e5f68bf697d319740878be8983b1c0c38287690dba0efc1ec83db18370da417e4c19820a041c3494139881204e260bc4db0f2d30561c483870d1d2fd617682ef0de91d9e0638bed17021c14384876717ee1c645fa80ac982719742488be8982305bc0d34c0f841a2b3c2bf85870f2d2b3e2ed85d707322b3a606c65d052e16bc3484bf797ee302e11782310db92fde5ff8bf117ee2a8a5ffc1710dba0efc37a84ef07b52fde17c879697eb0efc1ec83db1797117417e4a5d94ba1412046c08d045708ac451489391260d72582c62d16092c4e55a888a9503022411d871d850e21a2115caef10d106561488692818b0a445d3408d811a24a443288bf12be18bc115895b018a23641288279150223f40148a870c9e19442a08535129a255417b84d50e3a250c20a89370c4e0c3419487790f061dec4c68bb9141614540ca84f68e3b0bdc0148251122a23a4421871d011208f40b684f70fba08245dc471d82660bdc0148251019a1c743908a890f3a282c387876307b62e1419682d105960efc0b8839d04060a3c3704a878c5e094413c8a8111fa00a435886c912c6250c148813305961d7c38f873f1532032c04480a1047a092c0b6817f04120672540c54b076e193c32989430d6210640998963126e0a445d2882105950316317891716261b2c5e18a810ca2152c29a894d11fa25540ba82f70052135427b87dd0fb61bc43a786f3065a0ca41ee830d126e10544a184b1018a22140508283166a0b9c389c2a5044108ae31788bf10ca24a4543864f0ca22fd446c8251042e09e45e5896317ee23f40148bb90f061e943d887dd045625344e789550efa250c20a893707760c3431387128efb085c12881330efa0b42115c22b05ee250c20a893707760f6c0448bfd847a05b45864bf791b22f2c4b184290a8e250c115894c979709e410b82510c5e0a442f482c912aa1d7c29d871f0e7e2f2a5fac62f12522a1c3278865041a2fd44b182a705ca091c0f8817f17ee23f40148bfd129a273c0c84bfd82ea16145578abb03412fde29d819097eb2c4c31786510c9e2fdc32e862f02ea2fd44a18429082a23f449b802905ee0eec31283db0f361e943d089bd0e8a1c3c4c081a1065a2abc0bf85d1048e0a2c3484bf597fa197448a88e9108614ec20c8955126e16ac31184d5077612345fa868f0f361f4c41283db17da2fc430582f9045e08c44b94a8790ca2ffc4b186b50d6623644a18251042e09e409982d10ebe1cfc115894d150e301604489c0950f18bc35989430d6a23640998279042e0944543817f180a05b4604c23d180f026c4424c0591b2300e10b819e8457236410b827904a204cc16887610e621d7c39f871f0eba1d2c2e7862f122e2ed40108c03011208f40b6819f02fe161412385db03c20adc4be8393008208ac03e4c03842e18bc13c825102660b443af873f150e05fc600c175033d2ffe10686870b9e18bc4328bfb11b21b54128829104f20b242f4875f12aa1c7c39f8b8f17972f2c47e4b8f88522e3a5fbc94d17ee22125fec8fd00520bdc1cd832d0ef61e745058b8497f722145fcc28313692fde14189be97eb1234312862f0f4e26f45318bf501420a2c59a4bf58cba2e9c5218955172224da046c08d17cd) (ReplayFast.packedGroup 6 0x182430183bd077e08141ee850d051a30bc13b86830af6175c2d481e90f1a09b439680e48a1b095c10b864710321bc455c88150e621c0c38485670e32157c53b444397962bac1ec83db040a1984221878b042e1d4414682c10e06015438287370ace00a456481a502b61b740c482310dea09ac28681cd0bad159e3c7876905fa0e8c2c285da840b085c22f82050f72175c384857b175630ba0cdc2570c8e20643788ab9102a1cc43a2897f101a1d4410b8bcb15d617fc2fc85fd0c3e0f641b4816103360b2413b86830af6175c102834d088609b40f480550fea16ea102c45f0f721c242d486e28337085c14682c10e0601543da87f508be0d3422185bb04d6175c2ec81cd0db5058612b864710321bc455c88150e62085c54c875714420a3413b87030d061e3c2bd83a30bb5013e12b804f0de62cda027c70b15d6095c5e58bed02c217fc2fc85fb0bfa0f6c1b48205009e04ac4b38c170c8e2a344068819101e205408680a302121d443788a0b0e62099c1368a99019a09dc34185670af61dbc3c682fd0aca2fc40cd85d692cf095c095828f0eae2bac323812b1032203c40b897f0de2282c3e482cf05962a640668c27033609dc25b8683074a15ec3c984f512331db417e4757842e259c323470b84ae1c2c09987570f8f1f1c422c9ab0c8d08160b085fd06d218845f682050266138448c88450d5620fa48cc2570e4604cc12b8a990c8e1d6640c881712fe1f2448c87030e121e3c3de83a509df126c25b44e184ae085c14ec279144108160b085fd06d20f6c1ec861f0c4217e42ff8c1704ae191c40a8731102e1d3c4078a0b10321bc414e84ef040a1382277cab90e061ffc3b4875910160bf214ec2570c8e20643788ab9102a1cc43a2880d0ea22fb45e587970f0a1c143b484ef05fa0a7425880c716e62a940df826c954b08140f581ef033e13c42eb429d840a17642ed81ed09e2067a0b0cbed1796095c321880d1032205c3a8897f0de21f2455c816100a204ac54c80c7021a043c0518109096e12d422e829d059e085c1d287930f221b7c3cb822f0cbe0714136429d8c86203c505880d1796305c14e86010c06197c1ed878d0f0a000c3b482fd02e22a9214ec75117960a74304826d0ace070c3c645678382000a14ecbcb07b60a742b3822f0db21da417e875982ea2fc22b3c7510ace1bd214ec78d0f0a000c3b4822f0eb20bf20b0c2570c8620644bf816102660a7448cc2030ecf0a34167429d84ae190c40b87c902661d5c40c86f115322aac55c880d15d60a741b5475787060e1c25b436b82662fb45e587030e0a1c2437287690f1e1ef438c855f06d20dac32f87968abf0eec1df80ac86d72fb45e583db06d21e5c1d282fd096e135c24d86f5014a08bc36f429d84ae190c40c86f102662a6455c88150e62203c505897f101a2f2c10b8a1f059e09dc12f86830af6175c2ed838907321c0c38287670ed2307c17e8a0482c3095c32188150e622fb45e5870b182e0a7410284e102c21e5c0c0c39908ba176c1b583dc82c3095c32184ef02c2180c0c044ef840a205439888190e8a00a41cd81a503da17620c0cbed17960da43c2876904ae190c10283db102a1cc417e818109db16142eb418197da2f2c1b487850ed20f6c12b864310321d1410282fd03da30020b0c7bb040a095c32188190de22ae440b87c90e8a2fb40b083bb077e126c605818089c316a42bf85d683032fb45e5878d1796095c001818102de067a0b0c20510321bc455c88150e6220345f68bcb07b60da427681610dea08bc36f86d90f121da42d485d90bae0e6c2be82fc82c3081440a873110321d14270818102c2067a276c205102a1cc4406800104621bd4270c4e10ac6157c2eb44e1840a205439888190e8a1e143c4876909c217642eb839b09da0bf2270c2050b5a07b427084ef033d1c2e48c86af118d0a7612b864310321bc455c8bed17961c1414e86030cbe130e1b48796853b095c32188190de22ae438487bd0e0a01543ab880f141620345e58c1f09860a7411786dc853b095c321880d1796205439888170f922fb438583bb0936302c3cb872704ae20643788ab917da2f2c36e81c5101a1d44072829d04d9302e1cc845d09651c2e5f68bcb0dea0da43cb85630abe08342eb44c3800208c45fa416b84ae18f430e865d0c86203440c880f0ea226f44bf86f10f3a305455c8c2b179605ac15e82910d261a446148c2309861c2c4f585b50b66302c24b87bb0e4e1e5c1b48609077e30b21b4c3d906d20f6a605cbcb077628141ec836915b71b8c3dc845e93d7308c38187090f6a1ef424b83bb140a0f641b4845e8e170a446148bcb137a30ac55c8c208987187432e8c150d0e18f42e78c0d0b4e1b5c3828709095630920b5c2570c3a190c40c86f102d62e044f5804b84ae187432188190de2008c066806d00d6012c407879d1796203455c88150e621d142ed81a50bb2069c2ae85ab02b6130c118870a8987056c5e5865d09861c2e36e87330311130e0ad83bf07b61bd40c484f10e161cca0b5c4c302d627ae4f588cf0d8623524f5c6c70d8a24fa0b5c2570c3a190c407879d179620344de88190de230ac55c865d182a1d445f6816b1532031c56d82970d222edc0f485b316e609b4304822f04620f6400189ea96e72fb4040c081015a1c5439380e495b72f2c32e89bd182a)) (q (ReplayFast.packedGroup 6 0x13c457829d0c26183433186650cce2bac1ae861d1006095c32188150e62203c50588190e8a20343d3868506e615ec2cb8599117622dc10681751346175c564819f09ea22e42d188ab02fe181c5ef852b06160c5419788b309a22d741f9429d90061a02095c5930cf9013e027829d02550f5624b83d4853b095c30e8643103225fc392829c8417082c0d3429d84ae1874321881912fe1c8c14e44c38756133214bc0a1161107fe32e829703fe1a440f6819e853b1a1434086650cce125c1ea857b0539125e2c98599121e0d721eac949121229ba14ec2570c3a190c407879d179620643788ab9101a26f4615865d182a282c3a2874d02ea2a8c53484f505f2181c26c84d707b20a7412e868f0d260a5c2db87f10fee1cd437381890416067a14ecab908b62e043cb878d0e0a1c040ff81bf00860772095c04f02550a6e3108a6282bf22042c9887c82572bac33e868104ae191c40c880f12fe282c283857b050e2bac44388810f16164c1458a291779013e027812b04ae1cb209cc023034d04ae30e82570c8e20344de865d182a20643788c2b1572303402586e70f821c14407879d102a1cc44bf812b02ba0a4439186850af6083409c415d9796305434986911846125c2d383bb098504e655c86e70f2a176c0f483a302722a62095c2570c8e20344de861d181a20643788ab91856197460a804b0e0a203c3ce8bcb102a1cc45f68c0e809f2bac027808b04ae191c40c874512fe1a0413b82870a0e0834418886f10e605846178a21025e030c38281a702de1b72051c9af07e9021e12b821702662882027c25715d61a04106804f0a0e095c323880f0f3a2064378872b02b9013e14382770956141c5418a208007023402780870a1a212c04388a70d8e22d435788c10d8a22ec142815f041a095c30e8643101e1e745f688190de22e0440a8731102e1f243a78a0b101a26f445688a9106a0a742d385af053612440958693096e302c1ea8a8d0c02180c2e8878d0f12028c1ed80030eda0bf4394c17109e90a7634885d70cae2c9214dc8ad115220d445785630af61a0c32b86650cce1a44349835d0b4e0d7c5c1415f914e0a1436388b504ae1abc460861d0c8620643788b810e8a0a2c0af829b03fa0b7a14dc8a7050a0a6c0f58ac5033d0a6e45688350535057e095810d1519021e401884b010e057c044823f17c621aa119c28b165d057e12b8a6d10321bc43a2897f101e203430e829d11761b0c45a813315322aac45d872b041202843ce8bed115a20d4167828b05260a5418287050e521a0c3068657049e2a9c0bf80830466057c0cf472994161e7445688a90af6164c45b817515460be439484f4853b095c53688190de21cac40a8731101e1e7440689bd0c3a1a1c15e88ad115220d431e85cf042e1b5c255829d0eae04a43a4857b0d06195c34986910b5e27aa3a4c61d0bb6175c0f485a70b5e1c144f587970cb61a4a14ec21704ae29b440c86f10e562054398880f0f3a1d1440689bd115a20d41498295060a1db414e88af0af61a0c333866506ba0d7c32b8835115a1c1430e8257115227ac34785a70f2e0ef41ed82f10b0a22dc17e8a5d02da2b2214ec293042e176c2eb81e90b560a72395c0230db704bc066429d852a085c18286e70e6a1e541d1802915920a740d2408791821ab435588b51176212c12b8647102a1cc440c87450e9a085c0998a2104ee1d5c57588ad115220d4341857b1476175c0f780870112022c11f886b02da03fc0cf804103ba058c2b286df0e92071a043c257151a043414f404f811a013c04386768ac7176c56783a10e09021e043861d04a6190c40c897f0e1512be3ce8231077e182c1ec83690ac612bc3cb82cf042a080c38245a9834e069439a829d82b6062212ecc2307b202ae1b48ada810f219c57586af0d5a1aac426885b10c2094c10b864710321d344238087011221341438683047e03fc2bd816d008209e40f04087909a094c10b88470156191c40a8731101e1e7440c87450e9a214c417884f17da021c14386830af60a7451d85db0bae0e6412e429d8af6026c11f80ff02da01040cf816303b9097636e86df0e0a16a43c4408790a620bc043857b172a1a0a055c253051e04b43ab408784a6191c40a8731042e176c1cd8a3b101e1e745f6880d04620efc1ec84b10eae2884146825f051e09743958709010e188438c80aa809f023412b804f01120a7436d872d8c3a190c40c897f0e4b1e8c391c5070e170a443c546db8db60a1c5f246db90f61ab4443456788b612d22afc01b0032032a14ec29d0a1b141c3d144e182da08fa221c8450ebd0a76099820904ae0a720b5c13309c1013e046825702d6013c01184430abe1434323812f0e49110e12b87231701013e12b804f0886191c407855f0f3a0574286455f8d5e1b1c4a2450d93ee236a221c34312ba1b0c4a243438d5a1aac49f415d84ae085c32388150e6205840ae826d87060e242ec416184ae0a3c094875682bb095c32388150e622064378874512fe20343a8821717962bac0b0834306d2182430183bf0336057416482770d0615ec102c5db03d30d8c1b083dc82bb2ae414682c10e0a1c9c072826b0dba05740b1819e8337095c32388190de22ae40638757051a1d542af41618336095c32388190de22ae440a87310e8a25fc4068751042e2f2c57581610886) (ReplayFast.packedGroup 6 0x22442fe862107b621a414386830af628ec0b08205842221120b0c02d0e120c943de84ee82bb081c3b34087854e1a8a025c7a707ed000e369808d000622fc043804b11b2245c45b815b85ce1c4c171404b90ca095c494864710321bc440689bd12b6056c30e865d00960a645f48c1318321a4c4a180cb090a125401484cb126e104c47e404b8096236444282830f45012e46c88b7122a210c12b8647101a26f430e8c0d00961c243de87050cba2364407879d02c205740cdc28b05c5058612b8647101a26f430e8c0d122a012c4078a0b0f3a206437888e916dd056e4b188d9116e236415382e2810f0234001886504ae24a4323881912fe1b4c45f808702c2056c147878a82b7219412b8647103225fc0ad870b12c5056e43282570c8e20643a2897f101a066c1048865011602243d3891511d2210c3da8943040a13341d788fd0052069c0d2816d02b608fc36f8277185e0b44119c12f0dc90816242849f126e298c05080bb0172069416786350465080e2c380ca8337219412b8647103225fc48b86210c3e24dc4aa85c10336250c09982090edd0586046800310ca095c3238819117e25fc0b0820910890586046800312521b4c043886504ae191c40c874512fe20344de88bf122a23a44218161040a197414886930d22121412d820303da1d9c0d28943005213341d788fc84b7203c3ce880d137a1974148869318461a4412b881912fe1bc4395870913d61c645558ba5095e02b2102c08d000624a443288bf0da6095c3238087103225fc4b1820504be24a4104886504ae191c40c86f10e56245442187030df6203c3ce87450e9a25fc47482790f160a2c31a825b0eea307212dc16f0382076c0ec8371008508164218915117e095c32385cf02c208144a1896310321bc4395897f04b6097e146878a84b7203c505879d101a1e9c48a88e910861b9c37287050eee06043808b8511fa0ebc2668485093e24dc1dd83f314c6029418886df09aa08bc37a420590321bc439588170f92203c3ce897f101a04cc5558a9906d6080c3b34161901e1e7440c86f104ae245c30d85fd0c3a188430f836912c624dc4aa85c102c22a6409989430337127c22b897d0d4505864b185c1126e2064378872b0b9e203c3ce8915108623f429b83150a42184c34e849f128604cc5f68758810f219412b8647103222fc3a2897f122a23a4421895b02c2085c0438277185e0b241688291025e258c37288ad0335021e43288bf04ae256c32388190e8a021c044821710ca095c11f816d034e030c13c8afe810f219445f825712b60584323880f0f3a2064378880d137a245447488430e56081430e865d181a0a440438834840b219445f895b12c6066e48a88e9108618d410241818c06197c33083690f19021e12b864710321bc4395821702c22054398880f14161e744bf880d030204cc043876717da1d5c0cd825b0dce1c1412f86f50f1a2fdc26f8bf49203168c5ba89368da70234001886504ae24a445f8647103225fc4da82770da622dc61888d88da72404369895b04ae09dc1048647103225fc51082c902660a444a186b712c51b4e369890191b222de14188848da7173c12b8647103209dc3a2897f122a23a4421863d057a085c61786d3144204bc3728635040a22b604580c318221b7a455c8190de220344de861d185521161478129059d20d64f586928f6b2194099876f84f20b423b3c1330ecd1d560c481a48e03203c3ce880d02e21c045ff420584ae191c40c874d04f20834510812f12fe30bc0b087030df61dbc4078a0b102a1cc438580550fea1d543b486e70f160a2c3ce8745040a1e341de83db05fa1dd60148a770b0f2f140d242058b0e08123b7c20d068a15fc0e1804303bd1d56106858502ea175c5348bf10b751d260c4819e8e5b18d415382468e4b18d415382488e4705b45bf470184621b7a197c5d70bb607b417fcae30745013e48b835c8007023400188b110ae013c5e6868505fe24942cb858f02d6199c34042ff90ae0a7439288cb0cba1874342857b04ae240441c86810c1a1994333816b041a0d7c1b98599124205d43918a6d123e203440c880f099a26f43a28a0b090a30340d38ac909f21a4c01182fb05320cba027c8b1009e09dc17f892b04ae0a1438042ff8d5e1ab435588cb123e021c49241ff82660b2a027c8b1009e24ac12b81ff05fe249436287018e02232a17fc6830cca199c0b5835f0c1a24ac12b88b10e5a232c363891f0e46191c49088170e9e0bfc0be8a5c85ff0bc417f8b0711dd1cb6495872584ae1c02391c61d04ae191c40689bd181a2054398880f141620643a2865d1202237c41c8ac50e462fc40fe821917061a4c14582de8e47303432e890111be20e45f5819f034e05fc0118b83153a1a4a0ffc04f1256187412b890111be20e42bd81ff12422f742c98599124a05ac106843b0e02232c363891f0c8e203440a89bd0e62303460985628e03110c38541ff8af6013c495861d04ae240441c8641101a20644078815137a25fc3a28a0b0e621c2c0ba88cb03fe13e436386c5123e2494609820d0bb62b241cc83a105f60cbe3b686e482d7240c1ae404f8d5e1ab435588cb123e05ac4924003811a000c027884b0eea26d4197861d0c8220644bf82850e162132286c6670cca21541ae432f84a60a14426429d95d61a02027c003011a)))) (q (q (ReplayFast.packedGroup 6 0x1b643b482fa992f037c08a80da992b06340dc80df01b6045410f4c938902165c3414c9184ee25a20d4c1a90671323e1d785f4991b09dc56b4c8b80ce01a42ed42a9889a2d94154869c968f14b45a34c89893e1adc34e4c8780d2019425b4c858c120fca641c6dd19031ccc0c347d98fb229a24d2c9a50a2d31fe207865285571acc58241198446087411286290d6a0aac17181190d421a8c3358b6f0b9531f641081fe972318ac5c84c7b8266290c06586f1105931e634989ed096931de1868b4e93b702744ed49c7938e1a4263ac0c918e7022c36e4c71971a16ac4e34c378c5a30da637c6290d62193a636c6290d62262a635c5490ca531a630883ea8c9b18ac3264c678c5614bc3294c338b5630ca632c48f090e2782422c4851089318e04f823a8bc70a9c11085e30d46048c51749ef8c5e27ba630c62f18bf15243274c5d8a82193a62dc3ff04910f061e084930c4a16ac1868b9a98b30a4c14a89e098af308427a4c5582fe30840cf4c538aa2313a628c30307dd313e2118652989b16bc2d389e09897108c51a4c4987e227720dbc005002206da623c39b14bd311631789dc988714f42944c418d3207ec15d4c3f909609444448177047a026c4354c3d813e2bd261dc17f0a2d30e606680cb011602b261bc41914b930d620a8a349713009c1cf8c3117121762619cb8d1372145a618c30d06552be631185ab15f12bee31285ab15f530b65d888be80130f240588008985704cc10b825105a13096317824a984305b44e44c1f873612da60dcb8d0c02144259dc405167604945b34c1582ee06d24cdc24704960a2c050899b0d29303e0c6824a89ff13fc5d946fb8e061bec0214c0b8802149a5f6c65917d91dde3bb87730dce0c142d7869497ff0eec1f94bf7931a1de25fac3c907cd2fc62d58b8d0d2a19645c14bed8cb62782484c4f7004224225f4c09104752f96303851097c7139c30c4009812e0fac00480da978b196c3474bbd8c5e262a5d5c98d0a212e7e0ff875b0f4e26f41fa860314852e1641089ba933b18ac4ce4b738c5e177a0cbc4d5032d2c462b58b1096df18ac29e864e96db1f7c2ec49cd939a0b3a5aec4850d392cf61cd85d8937704cc4dd4b37884627d23efc7df0a210aa615485ca8f53025411b41978f521eb4505870f0e2213dc19481970a292cbe36089f4964f14443f387e30efe209c1f98b138c0620d2588c1fb0b95285627989d1942a0f5a009c6bf083e11c4328861107ce004c4e844ff802a13fa583c6bd15db15045e14ae58d7a2f0a0acc5930cfe056430984fe95c71dfc3f34adb8d521a7a56ccbad16692b3e3178a96958b1d7c1634aa788e21afc3404aa5938e20d254ec62f047619ec3284a918d52194253ac251042e2b22422c8450d3929be56c82d0946715145194a67825a0b2a52ec5510ca528a616685db13ef1cc43b049958c5a103c4ca49e383ee07e434f47718ee20c3a4d1c1f30395087e113821e92cf0bdc26a8627061a2c44502879b0f42263438785110ba20c9a487c3230bb1242617883369207048c05a4789861e1dcc3c4470d8a2614440c2870d061d22de050893b166922b61f386e180260fa226bc2a3048e09240c78a74814f160426b40a5814e029437045c98b921a7a455cb3d065521162d18510906b1894246868e833b032c06680a10112092c11e817f02da06723e5c28304751ef6279860707ad1ed62148a348f3f18b45cf4775813621fa3b7c09b10e11d9e1c1838504da2e2419547598bb6175c1d0839913c51ca635a89d28e471e7c3eb84f909e605b430382370e2702241ed47018af605f40cd44d789ae2eea375c16f03b11b6e11784d90c151b4e11883bf0c15197e0f681e7033d182630385148b6716fc335869c8b0f2b940cf44ef82fa08fa26fc83110de2782257c22f04d50dce30483bf16d90dc609982d086d71c8c0d343118b661a4214cc215025e0b4212fc09b10f5096e17682e907ad084e26c8728840b026c436419b89c614c4280408d95722f2c4f04041811a000c020888882c32f7433385991125010642488a30082058412a888b0452084c575889f0c3a066c31f41618082228c0b08205113d084e142822903030604342420590d20a1c34286810303165c2c786671125058632380411146058444581810c3a066e40689bd181a197440a8731111a20cc448828504521a1433286670af6224c1af837303361a4c34884850b4e133444c84891706304c109856283032bac11441618c8e20644bf871d0d022bac1488a908083225442488a30082095458940419092228c02086c50d861aac4458899114a04cc30e829104f22622020c0411116228c142815d95da21a2020c89f1092191c40c874d12fe228c419815d0112022c434828701fe08fc020816d042209e44228a2103b204bc0df81c10f95057615e889f0c8e203c3ce88190de225fc40689bd114620cc448863d02ba1a1c30e865d181a0a4445586d70d2612ac4f58a670db50576323881912fe229457586ad113204cc0b0825b040a191c40c897f02ba1bc409980cd1556203c3ce8bed102e1f24406888d1066224438287090dce1ef40c0802d07361bac25b845d09361e5c1dd80a50f9608bc26f86f484b7191c40a8731043628ec5938a1e82c3191c40c897f02ba1bc409980cd101e1e745f68aeb102a1cc440b87c91066) (q (ReplayFast.packedGroup 6 0x164424b45798cd615e2457c8af06b9244e489835c8ce319c464f491b92360d72116c28304591bce18683bb09aa0bdc27b87d30fb61e9c3a786f307ee0ca41ed80a10042022406d4a1b8c1e151c50d4ca5950a031a64ec75f059d2f9618687a7131a2f941fb48ed8c76046a3c4c48d09121e220b0c68502c21a02281c4d30c0e23b42814c7f85462d9c02e4c5b83160ab41234a29844600c40dd42c58b5629c2157c62d18fd00160028bbd0d92153401b8a29146900165de86bd058a245c2a68177000a08e411e821f01362d9c157828884bf05dc12f4c438eea08f2002c177047a00140dd4b5d8c5e310c3294b31873a04d425c4b1189aa2c02514cc3d08651f9e2468a430c060fca05ec30d05ee135405e85148fc3092c0908246817b1f843f3879d0efe281405e8b4e858b1b2c5de411998da329408c895b16de18a4162865092cf06ac4ee4391813621f208cc629194a317c08c894d16de19442e782c5806e0b1420a840f0722130208cc9670231130633186a10d3a07ec26049678cc632945b786290ca2173c01b82c51922105420783910d3a13062e5835506b615ac33e867f050e120a1c8c6290ca2103c20a866316de193c62f83ff09460fec1258619035613a411c83550ada0a1c241867c858b2bd43148c910cc60e445b786510c9e0b1415c80b5049606c40d7897d013e002c21984c10d3a172c1ad85730fbf0f3c30c44c1898212fc03e42c58c52324459a89030ae904661628ca50c52193c5b786510b9e046401b88fd12aa236464887df166a091c2ba81ab07fe08f44b389368fbf18a414582b1185a09e45148937082a250c10885850fbd28a64b3823d0356092c0508a2892cf02244b3809f125128a61868627042216143ef8943083e24a455b8b4f10ab1dfc3ed47df82660e6c51442c5994a173c162438f8b462d72162c2a70c5232442ba838f0c9e0b1411181af00ba048c12242c5854e15d4314865105ca2cc462d89ee823332945b7885f0c5219444c5886118be217401b885110ca198c08c884d172a1a0433f857b058a216c25d86a116221a72162c66309aa18a4255839b058a2adc42b89e708d22164313830d0fbe168c65347df8fbe1752162c39b0fb61f5c3e487fd0bb6175416285a316ba307a08cc855050a046464e4ca78d3e1a7409284a4994b05dc11e86a9180d328604d823c8edf1dbc11e4c9183160adc1234c538c4e1804301851515c60fda620c61707d9182630483f696a30634291824704962b760908c40954b16ac5524ac18c460a4c2da869093f305ec0dd4037806e1ca64328b9512d106a621489f8806f154401b81a90e522b020d4c5510c5e00dc0d485cf0d0e2b74652850712d12b762a88a3508522f0c3178c53035230dc56e896905060b5c2008249014221ec43b827b185a197449b89550c4a12342d58a630f561a3a560c8db11b21f363148cac8e5315443948177194e08e2116c09b07f900de0d48ca9006e18bc61b8a5d085224b42a8864f026626d449b86a9127209dc13f8c2d080219741488101126100de0d487cd057a173c0bb85510c52193c61b8239047a026c6508249048e062c05a803700ae08b40dd433986360ce24f8c27d0475097e12f823c8f9b0af40d485cf195215443e689f112d209dc3178a5d194a10a413f8287185a1004541865d052224f4080c101059927c63178945085229723e6c2bd0352173c2a887cd0c5e2b0465247cd835204cc15e85cf195215443178ca512d21ec613b827f185a2e9414889f08c9319a413f827087fb05dc11b41a98aa22f0c6578cb10352218435e88648353154451a85510f6a32ec65984230c922d440d486bd07fa25a20d4cca90266221465f81a912fe324416641a9877604cc24686250aa21e943d887cd105a298c1f984b7174a028405e830b072630b41258a0504fa0bc40d48238997f0a446168cbd84fa25a265dc9430d7a24fa65cc23d196f02744234cb5813621da659cc3712661af449b4ca982ee32a2658ccb10d7a31b44b14cb192b61aa44ae4b778b4614925a8c9290d7a24923f1c3bb0fc52c4e1088b5111b11f8e313848d0fc616ac0bf899a94d708444694827842223423f1c5ab0c4a2ddc58987e30142209c124828b14d532be65786cb0d82256a657c8d50d7a2362656c6a90c9d32ae2e2869e995307f42a8803703752de63118b78994b194c652864e994f0a0c4434ca588521b521c8c391071e1a72589c48d0b562ddc3f387e30efe209c58983f4994700fc0dd4a2d807a06ea45ec27f050a22f414888d68d3304cc1288a988237046c05a45e7893a19b435044e789ce16f429545cd81b2001406e41b996de063429e851f0b9a28b42f381b88b9b139c12386990b99310e0c68bc718852d5e3ce8a0b154528b60c6853d16ae310c1258247024207ec018805c880314f43298b6f031a2d5c1258247024228b42008c430d3207ec1c6805d043e00c44b54a2d831a092c29e865313ba03540bb8a2c99431aa4158828890eb21d41ae44ff8c56138c2978b9d0a4215ac27f4b9b8c5614f43294b278fc6209c3f3877f0c4a0fcc301868e94e30c34312848d164e18043038b9a9333244c4cc4637922629c2294c6370a7e0c542944c9f8cd219cc0274c9d854e0b8264dc3db0c0e13ca126c223043a0a8c02e80af049932660cf87410c89135e31c84d68db3) (ReplayFast.packedGroup 6 0x1e2c4604d6d918a18fc31c824b016233b440689bd13e2357a6b5c80d0c7d35a625a8cff08b61e5a6b3c29514cd35962468bfe97170e145c5483b8036007c5a7883a9ac721e45d2886a9ac3082464c4d5f926e2e9445f4a9f82fe3262397c2f714161e743978a9e969704b425a48c58c7223140c6824b019e2bd2462c8c511062314676895e963b02c406b8091163923164628b4b15ca22125a5c8c510da231443d8887085e21c42138877197e13fc20d8095110a1eae11d827f185a0a445a580a10f56225c4998a0f125d1eae2468bb70f56298a5a5c23b04fe08f431c824b166a063c15d8a57822e2d2a462c427197e10bc20d863917d20244143827d1ab2231411e8c2d000e035c050894312c624dc2468ba510561dfc531892892d7063431c824b0fc203544b54527831a18e465f853d0a4d231644588cf1196231446c8a5711aa13fc50788d09ab3034c6ac4d5d8d7a193a6adc639031e0ab41274d59828a284a6abca350ca214d436a4d558cca2f8a522c09d1489354e49586251239354647f862511e1353e443862510f12b9629a8ae49a9b2334128889697c32f844b04b6b86521a5c0154b5b88b22daa1d9c3b316b509360c6824c9a97052c09f805c9a93257431289329a8f258c6a2c62312a9350e4a28625125935064b18d3f8c4a24da523c411148d066e4cc819a95b7198c56d496b843e25aa69ec30307d501ee2f7807b0be12d9e02e897d16cd34ee4be8a369a7301640aa4d378ab63192017c02f01bd34d6057805c807700ec02e4b3d842e2cf21c5c0590715149e2938525048e07ec0dc4d33852230b268acd150c4618944984c8f90ce188c42f46ff8dfe0bea40ec54f191d14fe33186ad0d390426209853f062a2074293408182120202698c46d0902244a697cd2f0c3e18844984d2f926a189c4a94d2d8d561a0267ec3d119f633f2695c5911a5316641ae4d2788ea16645154c898b823222692c3af1a492d1e35686b712b514b62e0852d168e17bc1858393065534962e085370bdd348e10b8a209a43171402e4d1f93c606424ebcaeb13ad347648f847910ed2f2622c8bc89a3704340654d159a2a255a68cc17f1a2f0a2c1224d158c4e24e2569cd1315a6258a689c6a90d66250a5e4c57b145510ee21d8bc89a2308441b84d0f8cd6013a23dc47b1191343643c862710fd342e09980ca9a1324dc3138954999b1f0424d435186a23332508c351142109361a8824c98ff0d4463f4b3b86a22cea2f1c3510bc532561a88c9482b30d440ac44d786a2135a10fc351043d056e1a8815a86bb0d441ae42a386a20a8a4bec35112f928de1a88a3694270d44509422186a208824bdc35112f5201e1a88806871b0d441c6405d86a201724b6c35112d9341e1a88b5f06b933161408cc498b706342cd853d18b606e46054b9d89c62f745ce4d058a7a14bc44d46ed8dda068a605cc0b0495340e2fd8585177534064af8943082a24da64fc6c9193d0dde4a9893511f60ddc4a54cff896a0d8c25b4cfd9252221423e846b009d33ee23f846908f621d267cc9530a9a25422eacab7141a175267bc6bf160927de4fb82ce99eb1afc3284cf38436081c2be8583170533c604e83fc99df05e44e4498f95f6263c55b4cd3861a0fca476c24711da091248bc57b03b90d6622182c8869f196432d8365069d0d5e109818886a30d5c1ac8351136a334c48b4ced850e2fa2675c127008127de4fb85d899d302841fc4ce798e61c12672c095047526164c289ba99c71d941644a938c762a4a670c27f0475337e40e852a99bb190440c897f0f1525c604e897099b704d43734cd9802a0fb23e5c09d0f95335e04887ca904705d43ec46b985ee208c32240878d72021a66aca0b156d334e1438874944b282c5124cd184fe25a254dc62d1535333e35f84790d0129661cd8a58999b1f8462d805c999710a420a8316999304340634cc7914a227444f88a10b5629b440885d6903f207c53447d58faa2862662c66913ad330e19e83370a760c6a660c2c512a932c644c888f112e32c444e4cbf883610bc18b4cbb8d52198c659c67f06fa1a02658c89f058a22925bec08b16f932b632387411591207e2d5881e853b11e414e4ca987720f62507c2f7141d326e17b8c9a826304c401180ca994f01543fa46738ce603a4138407f80fe032a627c3bb16b2298c1eb80bb09e2069a384c7090e3202b2562c029019527c604889f08b2b09e42f4458d8a96313a204c5950b1a013a09bc409026d2aee39f8ac4955f2aec5574c9f8c5a194260ec7a50fba0f6c40d84f6973f03a407e4b898072035a197c01d065d09765e5825c96bb08645c44acd8c4a2e7a1b9c3bd06e5283e0ba8a0e817b189c05e42a98cda0aa24ffc25115991e2617587888b4318844ff459b8a7a2d72200c63908010d562cd83550b4127ae5e58c1c865f09b4197499b870e27aa3acc625133517b61368758833b18bc0ce425d870e09722f1c5ed0bc5325629c8c94973f12345cf43738c060dca379c6270de51f9e31287e685530d6c1544c4d87123132632c38718c9029600d80a48fe70e1c3f94b83870e2e0a3c4c3870f111b6617486d88783196c1e0475784a61d5a26fc87309bd000e0c98002880718ec2014c2984a230a214cc25105311cae128872a992318d46484c898c6632225c7c62b171d1ffe00f87fe892f))) (q (q (ReplayFast.packedGroup 6 0x1bbe42086ef0abd36fe38b80ad005a032a6adc98703a61f620e5c3cf023635546ad81ca8e531ca44244dbd8b2e1a126ddc291185a2ace13f8ab319c136de6db80a31b73026c4234db781462e5a228c28b0522212c334827f0c9219fc3408cb308a22d841ae4db583d6144a6d9c4e316a136c62cc86829193120423688c8947f19a451f4da18d22368434942fd93d60004056848d140a33fc17e4bb78cd20a045db4dad8d0232cc6d64ca98c3211646544daf8aa228d26d6cb5f090536ae22e8399097136862488c4c9b37180c32c825c9b13196c24486928b0f0a2c15f8586983716ac4c689bd1835361636b8d798b2e34e22f4c2110bd135be13b83fc9ad30abc6b489e6919b233443c46e18dc22fd26b4c54d0da930de1088585138d1fae2c2839b0fd52d2e4388c3710f11e1e2488b4a8ba7117434a8d6517321e1c1b785d280df04d4167806f097135961c483870d2903a614080e894b316141088a591619261e4c38a6c9a73163c1ae4ce9941613da139c82b10521dfc3888272990b209411e4273861a3212076c26f01da09ca66dc70b117d0fd62d583f4995f1a54349865b1899174e2e982ce823b1e6c1eb40ed823a03b25dbc681196619fc236858f02d52cee29d8ab082b31af40ac4b39826a083c167405f80be1bea4e6c217139a307a0acc54102b12a760448ce086df04b466d42f985f216841b784f881d303a46c2406d80da04da465c16d09ed13f627e867e8fab29e417b87d4918b0bdc50c404b8142012a412c01507d51eae1088a1e8147028c6d047138e1e20521fac98d137a144c3008bf281472afc051413b861a04ea14bc2810d0219fc5b08d30827718fc09d880c8147028c4a180a31b35037659c85168147028c31788c5146a194406e8d570daa173c2a0854b06320fd465788850c5e27c46168937091a2e9441588290efe1c444aa894d11fa0c34588829707f1037605188c519da0cc406e886c8663026454e871481bb028c31788c50ca21af46768a351ada1c4c29d854701ba21e443b887f1196220206eca3501620fd459a83311a720372389c0a3118a35b461682910cba18bc32886bd19da2cec63388c7176e290c412879d19da21dc43e887107761eac17b8712976f247447880950f552cee148865d06320fd443c8a4310561dfc6c48876937f09dc4df413b8f4e33a409d48cd90fe2204162887091971f8c43e447b842e17a21fac62f01b702c459d40a3814622646b788ce8147028c46280db11a6235c46388cd11b22edc46580990c7211ec1dc83f488f735541f4846908f52ede46c83bb07eb35ac24687a7137a0fd40508d7891a304341fa48c7812a01ca461c5a30d29229e4cb88a2906b00541f7471587de1b4e00a823c8a17094c10a8135143d028e05180a990f633b44a140a381b6028c048886c8147036c46b88c3118e23146d588a700e6233424680a9119608f40b6817d11a218fc406880f0f4e26f45058bb714320a2c17883eb0772184405140a9891a197405b863f101a203c40b87a7137a1f246098d65053620d428580a10b621b4c06c80a9024e35a438a4dab81b627c44364da99af6257a06dc09501b535ce13f823881b7036c6ca895f118a01cc6b9864304a6228a06dcce101b635ee676888281b72314676807310d2094c6bd40738c7602c406d80d900e6284a67dccfb10ed369e1c984b89b4b12242b34bf797ee0ca269cc1171a720aea68cc2cb059201ac1008136827726f409d48c5957e2312458cd6d116104ee3d3898d07e6180c30386931a321452047c033011e369406b813b00b9369601c814501ad2d4e14d8b530c85368e3488ac10b622e0a344c6010d12144a462c8c51b43258c6768886918b23146cec8d919da21b2462c8c51b3a250a6cfc095138136764628d9b99da21ea4e8c4d505ee274427b4d6f9282094c323881912fe35bc43d4d97911209f443448c5918a228c462899799da21a2462c8c5132e109c6cb892919da21da6cbc42f1b2e366c44289f1185a2e94415895511fa1dfc1868d649b37365c6ccc41b126d365e2178ced1ada30b46cb8ba510561dfc6c4cd891ac9365e676841b10f135f64428ba504fa22fa6bdc64716d2358a4cbcd7b132e257c1f88d7d101a26f46af8d9593e222125f4c27717d222124cbcd7b132e18ec49b4997918a265c49b4d7b918a33b44418ced04a6190c40689bd1b2a0fc46bd4d9599da365431d88789b2b33b443c89978162265a0cbc2f7032d364e441842710ed364649a84271239363e13781f3048d363603281369b17120448d4d8990fe361e18688709b0b11b407d4d83849e09bc0f9c1f30321231646281770c7206341258b1d819e08f2462c8c5163a21b26c0c27719c935e631c8249051635b45db88a6918b2c7443d8b1d110e23146bc863e9afb094c5364d799af22c746be88849aff094c10482d09afb20344de8d7b9ada358a6bcc639163a231431f881912fe02c4124828b012a08ec43482531aef09dc6bac209059135c652b823c9adb09fc6724b1d99da23644628b1d128a22641298d7114d92c766b6817f118a024458e88a504a608f40b68d60963b2c744628ced13e218fc6b9c80d137a357a58ec6391ab2024458e4d6d918a35b44a2889904a6190c6b8c81912fe35be4f8870b116935b64628639048e0a2c6b688a504a6190c40c897f13e2) (ReplayFast.packedGroup 6 0x1f7a4c3c62f085a31aa45bc0251b522166317842d19ea02544428993085a051c427c00701bd1f865c68b6916991f7e12988a68eb3105c46347299b2a30b2177c2eb05de144238bc3bb19a5146e31c818d0fc214e428d47118b2625ec519401180221c5c394451b843e3052191c18d0c5e2e6c20a89dc802300943438011000a00dc43088510342217c43286bf160a318442c885d0b0a263a0d0c53d1736332c1c640118c5e004401282bd1092219435f8b05073e217c5728861042e045e4ee884910ca18bc67a842910a21afc582885907762b9443089cf10ba1c445e1868707a205fc0c7851b1566068459a82bb022e010423a84650a1a1f7a0d0c16d0142161458687d30fba1f5c3d387450ffa2d3c0d083230bb51c4617b823d011216140ba8a8a873f009431788490a120e7c43088b7032d0e7e01286bf160a21643178cf50852214418683bb1092214c427882f042e16ac60d87f9130e092c3ac80a1092a204c5a781850f5a1c441cf49878b5614240bf898701422b621e0c6c91339065e36483b7160a3174428885910ba0c340cb8b4e873f0c342d583c10bb2175c2888365073e136c4f048138b56261a09dc13b061a1a344d2863e80230a441458025102627b452a8c2d002233844af825302ee228a52ac62f166a10b41238a97016228d436481ab012a05f400380df098a201c0c7855e93db212c432801119c1204e14889931025261e1868b4f15c6145a4c2c1750b0a207a409c84b1ae62192384c177114117560bb88688abf155c00a8cc281e718e456f4025804a03cc6db894289c304bc38240f3974200960128687057a028c38480f3166617544c2855f1026138401248138d0e0af4012870901e62ccc05185d5130e190c40c897f1025261e0798bd6902704cc40981fe930b04cc4af8643130e20644bf8813839e0b3a2eac16d0dde35cc52a455f84ee11744c240f3804a05b40798238820327b460f40f3804a05b40798101057a1a1c051872918120f442af410181e600940b682bd0d0e028c1e88b330472175414381530201175615e868700de228c4ad86d5006e31845b788fd129a25541cd85ab0b0a17522e9cdb9172d03ce2e98b3901e62cca2afc28702a6204a079c709004a05b415e868701460f4411c823d04ee02240ff8b810abe116400180f302a52cce15e868701462194012816d16652ce6012816d057a1a1c051825110ca2cce5ca82388ba7174c01247098e12009252ac23904ee26161438bee8e331bbc6b98c3e8e2f094412988628e130a4461685d382da08e422ec27f072b09f4442406f90ca094400288a2804b1a1c15e83d1193a261445180a300de1c2443281330e2e30b432e829104f207fc3ad875f0ec626f438f87c91abe2e946098da50ba623f41ca845d0d22168c3498133122a23a4421859b12aa16c46d186e3004a1c6461c4395852219740ff875b137a1a442d181330ec61f2434988e9108612e459883951b46166c4aa49b3997a22124c2c687057a028c1e88c9d00de1c244328717185a158c0998687057a1e2c104875b0ebe26f438f873f1abe06742e9802911f91cbe3af871f0e7e067238bc687057a0f4464e83668e13219415e82510c5e228c01b800511fa256c36a8c5f14b2253200dc01b0e11174e3168419166501be64e85d300dd1bbe377886489bb137428945d38ba61bbe12a895e8ba7028c43240ad81362bd2037c0a3193a02b40378563852213be45f8367910a0c4613e89b3161d0bf65bf888480df219409986ef11d2257c5368987101a2064407881704ee26f44bf86f114161f2459c82cf1b4a084410081d300de2b5c4a68d5b0ba501be0998da50f3a261c13b819300de1e1c25c83110e5e022452a894c827325d406640ad814632744c288651146082409986ef05260a54474891512be29b440c880f102e205450f86f10e9a1d143ce8a0b0f921cc413b8563159204e414888bf122a23a41498295060a1b9c3b68717015a2e64053891502662534277808905fa2aaa056c20902660a2c5be84b9096a1234056835f06ca0d9c33881dd037a09ba2b1cda50ac636ac0d3857f00462782562c24f0c7218ec49840ad85260a5418286e70e2e1e540568ac5074926160518c9d10ca257c4518a6d041226126d3cda70be536862408db0994b32941674c9d993a36846dbc28710f5368664e8ba096171a4c30186590cb6069c06180ab81562c2a6b1c1a70cbe030c4cd4c9d9b6e028c4da828702a63274080c27f185a0a4432e828704ee04cc409825110d218bc56a8401110221fc108810090270a1c13f8c2d052209dc09982cb0eb626f46b1862d04fe30b4148827705961d7c39f871f050e204c56a8401110217a443f48138c5a09fc1438869008208240ce867b0052204c3284c9d936a09fc14382771b6e2fbe099888310d6095414889868f8b25a40ae455f8ec61f2409987c50abd2e060998b81042a1c7c64e47c589221e1c63c87c50f3a2c2a2afc4b91b4a1d6c3ae875f137a1e7438f83118abe359406683dd161607a41748310922f19a41378683037a245a188c3251b420c422e9cbef08ba2e0c2e94dbf81120ff2037c06f02660b3c25a848d09721e1c6d28d650c86206440786f10f3a2df412d831106c20f5c301869103ce36fc3724791811213ba188c3a50f221e3c3cb87030cb20c426e0c2090f9d)) (q (ReplayFast.packedGroup 6 0x161440f8c7102da197410344d98b220eec17b862f09aa13bc26c80890fa6232c11e41ab8c5e0a2c1488247185a06ac6b94591926616ac58444ef87762a8426c879a89c315344fd416182c202942a68a5489b30c343d38b411515060609484e082c3256c05289b3129a0294012868702c230b42d580c510521cc456c416183422552076c5510f69029601284ef01da20dc07680a509de012c01286bf02c230b444f868709b21f142f4889c82c319a413f81610cfe32cc2328591112503b6052802509de03b443486bf08f20a1c0c08cce81db009427786bf01da30b413c802509de029445b804b16521afc0768c2d052202dc44d83d10852223c17b886908f20a1c0208685024e15ec16587230ebd23765c689b915f503b6334839f04fe19fc3408cb308ca03b245bc0a5004a13bc35f8acf1091029627780a516560092076c59d0ae203b2052c02509de012c052839189b20e4441bc6bf15d9136635f883704ee13621c8c6870d7e1f141c884d9185a045c23c8ccf17ba1a143338d288f4b1994333835c89b319a41cf8a3e87230a1c13f8c2d022f220423d887e814b045c27780a5072226d4143887087230094277804b0d7e27cc61682790d7e27cc6168291072226d4143887c872300a42e780b70d7e0bdc1c8862f047608e45728b0513ba05b40bf81a30eea1cf426a8ce887231afc255828710de20c43178b0509b221e2052c02509de1afc1c880a50f4a20de13c8c2c8f4b0e7c43840a591f2085c47a883711ba23ac08b802509de1afc31e804b0c5e2f0c2ab8b050a1222dc6dd83bb15520b24011875b0eba1e9c4de8ab3185a197460686db0d26029424a8b8b169d0e4608b84ef00960e4401247838cca199c43a439180521e0c4a4862f1b762aa413b83908f0718bc01480b70d7e12ac5828dbb0f0609dc11d8239011227740b6817f145a068c499873d0f3a2a823c1c62f00522aa441f88e51266136617b8029041205d44c08bb90ebe1e0c3d287dd058e0cb450284f709f204bc1b283a7011613645df4aa9842e065e54082c8822f045c2778a330049045e0128197022d27ce334827f0cfe1a04659893b8b1e1d56232835c8a1b11d428641978c5e0f043aa885f032e028449d47c58f8a27ca51fc67f0d0232cc2c8845188ca21d21cfc479147d045e01284ef0d7e0af43178acf10c2085c2288b05073e045c42f44ef804a13bc55488651146012c1db8ae391fa1b245e18ae30a822532571c2f700521b2431e84ab0c5e0f044aa86511a020c341948209155f2ee43c14aa9804a13bc551c6c9159d2a5e104897f0de21d1414c8c110e0a029463a4a8193021d7a52ac02513f71b245e14859820e04da3aac62f0d922a5c59a885f0142065a119c1290465158e608875489df216445184ef00960094343856313f528b617b8a7516ae1cf2500c7610e621d7c39f875d1416085c0ba8ad90b0a168c5ef49fb92b6085c3158b39171e253447e802905ee2ee43d287dd13021d7c1648277047608e4044816d1545260638f873f1769216642c88648ea72ecc3a9852290b321640124813851629544c947f3955e29d23e2cccb09fd07a600c80c303d20bfa3d0c09501bd1dbe10b8c03034e061417fc02300520bfa06ec01f0032007406e81a489df228c27789548e3b1dd411d44ef89de256a384c311110113be02582170b2a13ba281c42914010e461c8823a817b02840588c77126d012e05e804a836b153c10f8503031606d2281c54f043e28b402e40c18e1208da025c01104aa012c1288709047902f6008804b04aa2f5a025c0110c5e02dc01280c10d7e33d45828429009600145b78c61017a18bc05b895111f224cc5548948817b009406086bf009631845b7862f19ea10a405e88f711ea16ac108858515b2207c3fc816d137a35cc0628c2c817b004401280c10d7e012c6308b6f016e00145e1862f160a02f411e8ce1047606ac61682870496028443f8291174e20ac414877f0e6231dc57140bd802218bc05b802501821afc582804b18c22dbc0028bc313ba05fc0d58d73185a1dd4148865d174e30cc414830d0e622b8a025c025057a0044128862f018233d421486bf160a2a046a6888f0096140c44f404b877618bc5728c5d113a226c18680bd154205fc3cd804b0495140e0088251004a0af431780c119ea10a444786bf160a35345408bc3016e140c6828aa10f4226045fe801104a2030438e82350f891c7638e82388a07223c317889d17322eb44ee42079ae630b2060c011016e2da401b80c111f906de4fd876e8183004405b8b69000a2dfc0bc823d0182026c44040c1802202dc0128b6916fe05e42a4823d036e05fc11c8277011218bc6358687000a068412a84ab108623a44aa8d010b560eec1868b990516306c3ad879b0a0614444098c33164e030432c82cd06d2086c10387f2973318bc59a8b81848e02840bf881296ff00445b480b7000a256c0088687004a2da405b8005034225544a685ab110a32f4616865d052230da5b4c25111452ce627f8ccb18cd2aa655480bc8e2305e43884807831e201c4274b33828e024406f47118d861c42584cad90b0a33543fd4ae3926616ac56c892e95bf00e406f4ad9842213b2545c98d16122e1a3efc6530ca21b242ab40118fbe0042519c62f134b1afc54b498f82ea076a45bc935171e23c23efc8b7157e) (ReplayFast.packedGroup 6 0x1d9620d88c68343068436a8b6e80db3594418806d10d501a60348abf105d01b632e88590d2501a602588eb0eca20bc2e7806900ca012c0368d81059123ae41785cf00ca02946bd482f804a12ac2e78069014a012c43188eb0c86212c32e8853105e203440c89bd12fe3034349827910b30b2c164806b10b123ae2e78065057e211a2afc3830abd0bfe1c182fe919708344c2481f8c72207a411c61f1045006600c805e916f094c691476f8c6a34ea2afc2510edd15562af8554906f1af45434121824235c20dcc6390371209e31c8b5085ff006417f481f8a6636ca14bc669052d1ffe31d8c0a8fb31b0c4f943f58c460fd23e2c623183509ce31382728f6b048452b47a98c4e2f923d1c25719591e6e6628bb683430f040d046898bf21a22126c6390499002620d80088eef187c3ec47178c4e1c5a3a4c01f17151ca63138b108e47198c69647098d6e3492380c415193d16560a58b888b231ab469345878c522b6a204c62915210bf62c98408857f026c67041098a620c5a036c217132d01a60328069052201b2034c06905fa0192034c29100ca01a4036c84b19da21aa034c10900ca012c01286411032203c40a874514161cc403682bf051609dc14a8d6d00d114a64c28585042605d43a440698cd212ac423884908f219cc341857b16c2176c1ae835f0b3221740ba819f034e2c34034832e80db012c084864110321d141cb8109052a0a4c032804b004a35b433484ab10a6211c424827f08f2085c34186410af6206440a897f0e620b4403685da872f006400e8833042e069217ec291157e0bf21a7c5d70bb20d941d143138166017217ec9ed1ae5042603280a510c622f467240bf8d26309c05f406580ca256c27782fd016e161c4aa818d0c72084462480a512be012c321881912fe0b3c094895509c2205439888170e9e203c3ce880d137a24544748843004a24dc08486930d2a32bc3bb86030b460da41898529018623f41cb832a821324dc4aa891511d212ac242810911fa164434885d7069e17622c8c9551086168c2d789a70ffe266c4a680c316e1161e032895b05fa02944af804b0c86203c3ce881912fe20344de8025095616ac3f0869512ca09dc3d18d9a85fb02944af804b0c862054398828b052222fc07989550b56221413e8ad9129a05e417e416188560582277c065157e2192046cc2718460232270c12f04360b3a0b0c03f166502ae32c865b015502fe34886930b5e266a055c60301550196052804b004a12ac0b088a312be256c10b8641101a20644078815137a25fc3a2879d0e62019405f82c9059e13842d785d70d221a546cd80c303ae069a270c8a3108623a448a80a512be02fc0258641103225fc10b82cf025e04a4164802509560d8e11987350c822054398880f0f3a20643a2880d137a158c0f480c30bb6266c0eb8b0a8357012c320881912fe085c167812f0252203c505879d0e8a20344de8025095606ac34886930b5e266c6b1818102e305c463940bf814a257c0258641102a1cc440c87450de2085c4aa891510860094255828b05260a5431c80bf0582080c01488fd06ae253427185310e0200a447e89151086176c2eb82ff0b460d8c1b08b750b4224da1abc2930096085c32088190de21d1414582c10406008c1828735101e282c0ba858506ae326205fc295052602944af804b0c822054398880f14161e7440c874512fe20343d3821712aa2454421802509560a6416883050e6a13844a684e30ac600a40f480bf11fa2e2c2ec8531169e2402270c5850426176c0c481e903490196052895f0096228c4ad8641103225fc10b816110ca01945f482c8835716143008bba80cb02944af804b0c82205439888190e8a25fc40687a7042e2554421828b05260a5431c81ab0492091c16880a1016205fc49b81a505362d3c032868d121e2e2a103c0c3182231ca0dbc0191b1906ae13b86390f5205b42c34161814a012c01284ab02c2228c42188e9122a257c4ad821714f216ac4068819102a26344bf87450e6217642eb83650272180432c865b0a261e5c0c2818105a20b3c14a81d70edd04e62d5821714f2205439885d70bb20d94407879d10321d14378897f101a26f43f08bf315820a5417f876f182205b40d58277058204e20d5c29919ce266a0b0c0a50096257c4ad886514f220344de80c50e5103b631d8a3c814b009405284e1035603b40528161004a02dc1918179188506ae3438025014a058407689871672217a076c0a502c2009407686c918c103b60528161004a03b40d4c6bf18c103b60528161004a06a427580ed036d06a605281610a92009461a8161014a06a40bc8ca1110106a60528161126e06a41868c8d18361d6c025896483530a44103870918590586052802502c21afc0d484ef128e06ac5de894889df00940b086bf16de0292103c62f05162e0412441ab835200940b086bf014a012c5828a33057a18bc5e18591104e165461641a9804a058435f80a5040e06a45de81aa83531afc5b781a911ed06ae01280a509de0bdc05b80250d7e02940258b6f160a25445b782bd0c5e2f0c0d58a6b0b0a1644616827905921d7c5d487228b23259c6b944ef8d7e2dbc567885e840f00940b080a5040e1afc5de44d9850e333a103c0250d7e2c1410341a98aa206a2103c0250d7e029431780ed0c9e136447c81ab0422))))) (q (q (q (ReplayFast.packedGroup 6 0x3a605d8081011a187447388410c46254c31285ff00d2094410b8065016e0f440748c2d021211e4001812712da0b3c0f1818f0eb61d743af875114161c7c39f82791a0609941bb81c1005209b454c4109811a1874040888281bb05f40cd40bb811a1874040862312a61a1c5f0806500d2173c1e882bd05160a4445e8c2d0cd2072c36b82971b5902360348251042e019405b83d1004a023405d86430eae2064093897f0592037400184790fc9037601284ab01760234034875704a2190c40c8745101e1e7440a8731101a26f46b28193072e037428481090af618e410b897f059209dc03286690d06116423c847508ca096c43a81ab1aaa21f41dc817d12ed0426034812904a2085c2ed85d70b5e08cc0f485a881bb01a412881930c8620643a28397101a26f46b288150e62203c3ce898d0eae04bc09480250956085c03280dd08b211e423a846504b621fc43a85ab0272156c2eb85d90d2a196c3448365030a137a06ec0690eae049c05b83d10006085c03482510c8620644bf82c904ee064c3a28397101a26f46b288150e621d5c0978129004a12ac03286690d0615ec2eb85ab0b5e238c1b140bb811a0094040806904a2085c03280b707a2037431c81dd185a197405d8883050e11e4001812712da0b3c0c7875b0ebe26f438f873f0d261a4424285a3021223ec54c881b1591042618a841319bd02ee616865d0c72142401284ab00d2094410b8065016e0f4449a83bb110611e4001812712da0b3c0f1818f0eb61d743af87a7137a1c7c39f86930d2212542d185a7040602ec271852b0212148a05dc79d11ce21044a5825d0db602ec136cc730e66158a101cb4f019600a4011874883bb020403280e9857e220a06ec08d004a02040348251042e019405b83d112a6037461680c5105a25fc44182cf08f2049c00140dd80ca09fc334808112a616ac48888e7011a0094255821701ba0ab4441847912da1a0c2bd898518e2175c4a587fb13321e74074808901550376032827f0102254c012821703ba17e2046c291185a037431c850905260a541458025010201a412882170326019413f808d0396190c40c880f102a1bc43a2879d14161cc41cb826d040600a401182ef05fe138c4d683b905f10bfe13f86690956173c43e84790d062c945b0859d0bb60d7c17f42ef842e09b41828735052601a412885288407094410185630e6a08ca0e5c27f0c72072c271817d135a08fc1e68999179d072e13f86691296220c23c86730d0615ec5b0891306ea0de40ba87f311f60c54209833701362c6a046c28b00ca192413f80dd0c7214241498295004a12ac0348251042e02dc08d824f02fe072c3218c99101a2064407881502da1e9c37887450f3a1cc411f883b034a09b4044802900461c0c04d878f069e169c04688788397037403283d1051601a405b80811106192413f866904de18e433981ca81bb0a44616828b004a0204034825103260194334827f01ba077432188190e8a0e5c177887f08f219cc6d08bdd06b90376032827f0cd2064c14580dd0c7609bc0de808100d2094410b832f0c86206440a874d0e8a1cc41cb826d05de251c1ab81750b0a076a197c5f912a503760c9828b00ca09fc334826f03e61924012808100d2094410b80b70236156406e84eb03ba190c4068819101e20543d386f10f3a1cc441d826d05de2b141dd82f98f221cac1ed836912320c12177c21700d2094432188150e6209b440c87450de220344c68293052a009425585ab05de175c2ec813906ca157c5f6816d12ea1caa0eec065110619a423c86731b422f7448940dd8ab20a2c0c9806504fe19a413781f300d202dc324811b037a0a4c14a802509560204128821701ba254c4858ac5128e190c4068819101e20543d386f10e9a1e74505873117d60234044823f02da161464c81dd05f2176c031832e811b0eec128872b06d202343a483f281bb0a4c14a8025095602040348251042e16ac06e85f90c86203440c8815131a25fc3a2873105de09b42eb85d902720d945f6855f03ae0a622fcc98512951566145819300ca09fc334826f03e601a405b86490236093c3078081042e173c18e85590bf21fa40b687a310821d9c4a947e997b608fa3b3c5ab00d2085c014876705260a5412888e7126a1fa45ae8a970de21d1438282c1182231cc54c45f980d2019413f8081042e17e44a9894702ea1e8a2fcc069042e00a43b380250956020412885ab01ba17e432187a3101a203c0b6898d0f3a08fc1778089015604e22fcc93512962bec18682f717ed02060348251042e0194343862f014a17fc2fc86230c4a2acc6168291105e240420a8b9111d623cc09989bb0eb61d8c3a887c91b4a21c414382790476099c0448081194923ae3178065156630b4148827911d524063438065014a2bbc6a7482f842e345420a893d100a26ec47b875d0f3e282c681894680cb173c032861d12be173c34382bd120220bc0d088a29203173c032861b105e0d9c616829104f234fc5c888fd11d701a41288029155120be2e78d4500c901a6475890100d218746bd806912021a1c41788eb920201a430e86250c461a1c47549018ba62192417cced105d105620a8cf48a4f149c5cd48eb91d6186c15e890117c2254c54980b10496063c04a82bb82420aea480c82f012224dc20d807291d7257c4f8882f9a9e) (q (ReplayFast.packedGroup 6 0x2e9463d8273014205fc61241dd84da0aec0528895123a247c12881dc85f31a1c6a880a511dd0bbe1048abb0f9d0aee13680a5124905ae35f868705de0aec052887709b20a1c23c86650cce1a142cb816a85df12ac55980b704da029444a8921124a094410b8d1d0006049c06482ce83bb123409989cc839736ec00241b9977a24920d1c179161d06860a48a1282bb05d41774005800a257a037c7030f1e0e9a002c00900de23f40d0894302ba06e461680050d0e0af46308d69103e24a46a380a4800b0a4409980b7126e357c246882d105625fc3e48c1f12b600140d141b9839618b42a48a3518b606e20e5c6871a820294677892882bb0684037800911460d9c616829111fa09444a1813304f205720dcc6871a8e0294494840f0371068e13c81fe834301bc0ee8929083e068c45181dd1252107c47e806f001218bc0e5895b03420be461641a1842e0944148827908f60b244aa875f0ec21cfc39881a085f30774494832f11090776343805f014a256c3808d4083730f2418c81b88347152451a41a1842e138c297862b005229d40d2816d02fe1d4a0aec2cb0ebe1c7c602869880df01bc0ae840f07921a1c15e82f913b622120aec15d114624dc47e8009016e0af40d18943034200144428c07197a30b46af8291105a25fc6b781fe83431a1c4ad81a11981068e0ae88a3126e23f44a6806f001202dc0ee832312aa0c342d58af9131a1fe456c415d80de05744a1833111fa068c49b42ef841229ba0d1c009026600a412882ef05162b340508c2103450bbe00481330c5e00a41288b35048e0284610817f05de032a0aec06f066223f4004806f0052221420f89db0c220274004825102ba08ec554827d1a650d4610b880b159626ea198c09f175d0cbe13e8af085ff027457a41dd85fe0c8c0ee889e85ff107c3178c3d0fbd0be6207862f055a355c18c415d8c5e107c0ae8881013a11cc38a42ef8dda1c820eec41f03b9068e3178b3504960a2c0bf82cb1306068a156c40f052f0f240dcc99508061134370406f80de0afc00480b70d0e0af414b861b0c460bbc21982ad124606e40d042ad8c46017c4aa895b037315340c6859b0ffe170c0dc406f855a0a5c49486230bfa17ec30d8009016e2534451895511fa01bc29a802905ee2f0c4428837185a09f41048bb918390bbe3298b9b1246017c67c42bf855a1a1c14b82bb8d920f045828d14855b256c02f8928852f0294494426d8d0e354c02f8d4884bb025c62841e98d8604aa0f1c4710d7e072c306812a83bb1b2432641cb8d922762064c58502ea1d743af876114161cfc39884f9034e0c942ed40698c223212004c0690012072c064892715ee2282064c1cb001201a415e80c9084e2bdc19888a2819318bc34388951252149c4d289230c46028a004c0690d0e0af40e58009124e257c04c823d0192231c5f080a308e220d2064c687082210845f080a28013072c0348687057a18bc00489a501460324213833081931d946a9400980d2072c0ee862f0d0e0af449480c912aa02645b989cb084e270c4ad8009047a1b5429d894d042e350418b88251026201c30b85850a56168c56c89c70ff618045058bba83bb18bc34382bd0c46028c55189a51252256c4e188cb1299072e03481ab90ae219404f8b968337027c67040c98d0e2a8c05186250192355c20d8d9082bb1b2457e4139812a096409c8d9702b904e631c896b031a325401c8350817f2afc44e404b90ca187402580bf0c85036e20b8072817b01a430e80250096219406d88a3110a1d64048814702c224dc47e830d14f2203440b87a70e9e02f406b802106520bdc526894c82132afc43440db8c3a012c53c861d009602fe40c897f1b2a336a058c291117d007e00f801d0a2901a634382bd00d2186c31180bf10c62f844a980b10496092404a818f12be35b415d40bf80d2189402f868701b602fc57280c881b701a4312805f0d0e02fc0648535146a366443240c98c36323c68a841b0ca228d4364854b0632036a05fc8610eca24ca040c7390fed01a605288631af602944af4065926e02c4432405f80ca01a404682550c3a190c40c897f00be020406080bf01120ff413b896481830a445d8408180be023430e806904aa190c40c897f004a020403280b707a221a44448479052201040938211059d017e046806500be2a7405fc61d00d20954321880f0f3a20643788ab9179601a412a861d0c8620644bf84e1101a26f46b2880f0f3a1bc401284ab015602fa02fc0c100ca023430e806904aa190c4078a0b0f3a20643a686f1004a02041458295052603cc334827f04de0954448883310d211e433986390d0615ec5b082111126268c1af8da106fe093c44d80a10192022411f80ff02da049c48b805f0195032612a8a8d0192326c097802c81d318e460740c180ca023430e806904aa0094040868719a209fc334863d0b9e21a423c86830af6084466340bb81360302046c08d17ce0192046c08100ca173c343862f014a188c312808d017603a41438239047605f40b687751722042429e818d17362f1c1c641099132226c52c888e81d321fc20088688177225c2008d14811b1afc20a864f112e14f468a4081842e019403485cf0d0e0204046861b0c4618745f08953017603a44a08805137623ec3ae83151416220c1438d03129614c45ce846d01b9) (ReplayFast.packedGroup 6 0x13ba0d1c05f03fe066c43081a304ee21942c986c30d0a143433f41a3800a187400881a3036e2124136c643103225fc6ba42358cce11940f441b790ca07fc02f88610e22066a0d1c84703fe0a4442581b7034621220dbc2090522212c1498295108e214c002861d0022066c255827d0c8620644bf87451afe06dc1b541ff817a215c43b8ced017a24a20f1c0050c3a0844671416b88ca17da0accced10f902f60b580bd000a187400881590c86001430e801103c633b408441e3903225fc6c08d7483bb33b4440416b817a05640cd885d00be218436180050c3a00443ec884b0cba09e4320880d1032203c4de897f14161a44164870b0b4607f4424851b10be04e440e885082c3153c2fa4139956e074446240bd90ca056409c80050c3a13bc008819b0c8620344de804b017a22fc44288a312aa19743ac8161031a14e4348831716ed04e643280bd0096001430e813909dd0566148815902d622c442b416b82b20a440b58ced039735b4435416b80be0564148819b10961f6443040bf85220a2c02580bd02d602fa0dcc0bd027304e405f419b800a187434382bd0146009442b404b809600120b5c0f3111105664948005051602f4025895501e6228a08bc84b152622ca052cbab101900160028883136a0a1c0524101813e34f2074c3cb11590316334827f0d050296002895e811b0c3c581401386e2280c0ed400980120642002c0051369002631789dd00b607dc4f74005800a004c20c8daf001100de2d58ad88013029413f8c2d00120a1c0028013083209dc51a854b0a7621a412881168027001400480b7011a00dc2a880a5018a09dc3178daf1aba108c15d810100be09fc48e8013185902360ac800501d2108c05280c504ee002413f8a351b7630b42a5853b066217a404680131279056607480a5018a001400482bd04a2353444c862f026616343d88211113d03a605280e9018a04040048251014a09dc13f8287185a004c43c41018d0e09ca074c19b1129029607480a5166e0012074c0050d0e031415e86d50a96312c052c0e9014a27d2074c0c5000a1a1c15e86d50a9628d4052c00508321a1c4948d41014903160028b2b01d2001421480c50602040411a8c690a05040650d8502818b0e54616829104ee00141db8429057a0a2404e89db163e18441788a5d12b6031410882c90eba282c4a688a30b0a05d427c40e9800a10a459482be818b001400480b7006e2da2002c0051369004e148816a800b004c5ec8004811b24b449881ff10420312009c013187a004c0028101035231840bc808d0d7a35cc0748a5310ed040600981cb000a002434382bd02b202343168ad5020206e4616865d01d2248441c88df123e249409981dd12462dbc29e859b071a147c41341dd873616ac5c6882b10521f243988c1f188e33cc2ec40e9857a017c052862312a2166c0798b6f15ba03a20dccce1196a017c052862308022542046c013000a002405b82f9086627f45cd82bb011a247449182c5123d056600981cb000a1a1c35f8b0516de0be468a80a5123a24844918cd1185a197446e81b88027004c0ac800503ba066c0f1889483bb004c0ac800503ba078e3438cf7081e0a5c633831883bb05640028b0700120014009815919ee09440e5868702020774492891f042e0e6c1a8813313ee0c2c2d584ff1245077602f871a82b30564002801319ee1a1c0cd889503ba1af44f341dd8792103c31682af13ce0ab40f185568337017c052889f0c462b9444e4159800a066c35e801313ce05640cd80130c5a072c002800904da0774616826d005209441ab8921123e04cc1b1c27905dd0d5e052862306472b9443f82870e3909b647780a50c462b9447b41dd8d7a19a413f867f0b1e1a0413681dd014909b63cd8cfa83bb00a431181dd02660c8a0eecae51279066e0048013039600140ac819b081e29140ee887083c7146430c8675115907762078a45110200a42078a451506094410b8356833704040cd8881050e04040cd8949127e24940998251014a0bdc2fd85fd0476307404486f11531066e014825100be085c490883911be247c4dd8133073627fc3b08ad1139a27dc17a84f10e6212442448a3b189905660098cf700090406477805f11f1004e0e58005001204040ac8c2d0cba077444b8625014a225400986bd03362264099848d18f21164095860d18b9004e0ee80130d0e226465881330c560d92009c8970c4a0294009889483bb2c1c1b181dd0662078c13688f086632bcc44041e386c60cc40eec1dd05f1066e20f81e282b3056444b8625014a066c44a4365912e2264246888f062e1a1c44f8cb1183e14bc27185210f8626f4461415984fe056463182f882b305641b18c6303b90d8e12883908203072c002800915660404616416b98fa2e92080c16b02022bcc438426d842e004c4798b85174904060b5826d02020d8c4488833111a225c44c8625026612345d2882d105625fc3bf87c9096e33fc1ce8279059a0804572889d061a29c45a183f90b622f521b1caf300522a0c317832384120c8a080c26d06c6225c44f8899091a2e94099810086c709b40b5833195e600a41288a8306620d5e39782ce8663085c440432384a22a04167426d802605ae05b82f902d610cc13642739a86029448f426d8cba1a1c0ee87d11a2a029444a891d123e248c1288029091a))) (q (q (ReplayFast.packedGroup 6 0xf4405b893700da19b4335804f017e257c01880dd114602cc45b403184b202fc4af866d0cd6013c14583d1016e00c402380b3824e04cc020807d910a11dc4a14047914602fc58a895e8063256c52d8c9101ce02cc1898127043e011c01883ad00f902fe319828b0556250c123817f017e256c06e88a30efa085c47e83710f3e1d7c4a6873f02ea300a05fc633048e1ac44c5820680db01ac147828d04b201b405f813315fe0964146828f017e04cc49b828b05f2039e4ad8a5b01e63244059831312aa087c0bb861f006206d43218a1f037623f44078545141604e44a640bf926e18cc474891510860a2c1e880b71286292424f8b470d4e168c57f8127025e0b0c0c087030f1e0374451804108b2191c40c880f102a1d143ce873116fa0d3c05f86dc80db01ac49b863311d22454421828f051a0a2c4af806d02062cd409986b1048e02844ad817f01ba228c3be821711fa0dc4596879f0ebe008c4a6871f0e7e1c140cf817115550376056888480db24dc4a1806d12bd01ae61682970c6a0abc140828b00360d9c324827f057625a4354806b025204bc09982c31506241c41e89411132039c14f81ef03d6191c40c88150e8a1cc40cf85d702da15ec11f80f1018901ae1408367051609fc31a82bb0d5225a41808aff00270a0400d88a10efa23ec441821106e21d84398875f0e3e0a2c13f826f037a01ac044823f02da05f40098585129501ae145827f0ce6228448888410c6a01ac13980c7053e02840f78d8301ba2b644a54301928222dc44c42af85020a2c15786331492127c35686a7072a0302157c9370d5a09fc659867f0d0209bc2b88754852f0a2c14b82810c6a0abc4ad88bb04fe25a415d86a9127e04cc4ac82bf962a227a15dc26f0d3e32cc34085771a0d0abe31a828105160afc15d82af0d62040a15dc281117e1aac350869f094616fc457880319650abe140828b0c6a0abc09982bb12be221413e896905f32c5445142bb8d5609fc34f868119660aea15fc281126e22cc355827f0e4632cc33f8b5f1a710aee2df8d06855f18cc4a186ab04fe0ab6350869f1966128c14cc5bf06b90a5e1408b47149224dc49988b304fe32cc33f893b0e450a06331866f117d06de1c381b684e70414664410d821a044405542658a6a2cfa119c6b7093e07a61d5847703d1071664881de81cb31cc07281c5095d081e59a8bc313ea0ffc35181f90a3a06420e5c3ab08ee072c0f4c6a3099a17144b641e792da11dc22b41df8d6615d40e5c4a1016906e624281b8838f18f43108d2f126603cc45b8896837326bc05541b7870a2ffc482419b8d6e1a8434f84a11a4104de1238b350d421a7c5e189f513c6048c28e8433094a152c1ad85ca82072cd435083ff13e9012e10f804a81b719bc1888886818329fc13740bf80523042058c93518da225a055c62116a501b63598a4880d71cac542829880bf221c43d888110fe322443c401b936e001430e82550c8620644bf805f059604a4164806b003620344de806d122a203c3ce8751004a12ac42188bf11d21974348869303ce036c119818101161b7c393822f168a099a02fc01b00da02c200dc9b7000a187412a8643103225fc00d82c900da017c046c2091145017e03689b7000a187412a8643103225fc00d82cb110a09f44218129059201ac40689bd101e1e7401284ab040236fc06d401b80da24544d980bf058604bc149829504b2001430e806d136e095432188190e8a0094255805f108623a4451823303021dcc10380550fea1d1c3c086fd0c3a190c407879d10321d3440689bd131a02ac4cd868f01820d141b485b70c0e0efc1dd801b14ee023436e40c1808603042ae858b02ea076464c81630ac103060f081df02de15940e340bf80da26dc002861d04aa190c40c897f1afe228a036c06d000a187412a864310321bc405f8ab91062022409b40bf936e001412a861d0c8620644bf80bf00da03041648025101a26f4165806b025212ac1008d65101e1e743a881810ed6036c08183410696117c12d4103811231cc081886b026f0a1c1fe4103845e070413240db9aca2f2c30e80ab13361a4a05fccd100db26dc002861d04aa190c40c897f004a0f44036800504aa02dc05f8869111211e41488a73008102fe002870b10d611e46758d7e80db26dc002861d04aa190c40c874d12fe009402f87d904fe19a444f8881041211e416480c5051615ec5b0867304de0f540de898e809700f403e40118096068c02f81dd00da012c0d180050c3a004405f8647103225fc38581ca817f012c0cd86c303fe164c23c82870d0901b6002861d0022190c407879d103225fc40689bd0f4e012c0d1805f03fe066c25580bf05920b2c6b2820100da239441f88591a321a4c08180ab0536022406d893280db20644bf8005059208040fe880d137a359416581ff033612ac30e85930d8604dc036847903d2195c60c86911a32168c41985450be102fe145829109d602fc44088bb08f219a41408bdd0ce60f5434140bf8b261b0c4bd8137017e222209bc6c30b2625ec1cf8869017f15144bc404b817e012c45140bf817e001430e81a30022066c321881912fe0b241078201000a18740088643103225fc165880f0f3a20344de87a7108623a448a84ab026e21640818c19053602ac49b808901b502fe0d180bf0346064c002861d0372) (ReplayFast.packedGroup 6 0x3943ce806f030a069439d87430f4e1d3c059406f8c4e0c341dd806f0dce1de43e087a70e2e0fdc24c80b91845039639e877b034a061403740cb8a6a31ba037c32906560bcc03740ad8d6e131a045c4850e2d000e00980030c5e221418888bf015a0824065894302660b1c3af871f0e7e067401488fd01ba256c045853b180e08f40be8a011299022e009820902660b1c3b187c91b561d7c39f871f033a00a447e87610e621d74505875b0f4e064c4748915108618bc4aa87ed129a1e7c49b8d0901ca04cc1048013194a298c044808b090e123c11e85ed02da15fc601818312e503960508b3504960adc0c840dd8a9631ba065c2090c5e004c35989f5085223f401489810ebe1e2a061c585156e1ba416440b3824e0eec313830d0e2e0fdc195848501720e4c5ac8459099900260048c4481570ac41234003802602ac442895f04fa22fc0568003126e188466e40ad81ba228a055c88512be030c00189370026188413680c28007004c1e880b70006250c09980c08007127c31a80b312b62d1c05682b7056225f44b6800303ce119c055804e818725a445140c188860b2a05dc1f9048d02ce10b8358815719ac05540ad8c6629242f382331a1d02ae34e85bf06ba11dc26140138026006c443801b00262bbc4b14067850e19fa023c0ad110d004e00d80b7002609440368aeb04aa0a2c0338883008e030a033c28700ce02ea036c6ef0232228a033c62f00631aa40334013936e004a010c7fd15b1004e01880130041012e3e684090aa210ca009c28b0026188402580ab00da2a0c3d5406d803618d457586ad00d902ae31a801b15d60a2c081806d83721a82033c69f0d022d9402bccb3016619fa025c28b003618d4009862115d60eec1f8828701ce190c086880d1032203c3a887a712fe20ec0338057136202ac5a7848505d61a9c0368d11070e012c45a40bf850e1a7c5e88cb30cfe11b4059c56b06b9019e1f880130c42006c14380e705162bac31a80b30c8620343d3883b10321bc44c6810d11ca243449f8133143e079407280ab1556032c242808900ce1a9c1fe87050b46227c639819909ba080a036c287018100662bb81f50b95004e00d8aeb07e20a2c05b806d0186244410880bf0d5a250409983710eba1d7c3b1874b0e3e1f246d580f1018e2cb44418089050e0ff411f88a1002605b40988c2d051a0a3c00c80f30d0615ec0f040f39082239c22c8d311a6e12d2078c28b01cb18d44d740138266096400940bf816e0a2c1f8801b15d6030c31a801b15d61a7c441828717a219fc2b58d3080db006c57583f1051602dc03680c312b101b600d863515d60fc41e880b700da02cc441406b8c32114c1e74049850e0a72010c03107760a2c03586210c6a008451c880d101e04343a889af0156012409987aa8093015c24288850c6a23a448a88430516012c14080490d4d012e00d828d0095015e097821b143d012e3ce87050dce266c63987c1045e126433084490c1605a41354049917e09f40604021910a0084335866d009e0d7c140828f051a195c31a862111d22454421828b0092250c0998a39143e203440c89b10ea21bc405580c70196121c045806713c21c1439380e4809319ac336804f12b618d43108b4703d2121412480a116a50086442895b0c6a188431e83f105160f4405b8049128610d40998a39101a20643d386f1136202ac5a780cb090a0c2c01086a10d4e17842f285c10676255418688fc8093256c31a86210c7a0fc41e8819b168e016402b8149076a1a8434f85e7090a16fc2e0804f08ee01243db84370096191440687a705360284591406b80620fc4145895f00d6195c337866d0cd60a04027835f017e256c0788133051e0a341458b35014223a448a884307763444108875d0ebe25fc596874b0e3e00645558089011608f40b681d9038609840e0897308b6121c22540f185160fc400d862f017e256c123817f166a02841e880b712862b4c4fa842911fa221423b821101e2228c01481a50e862a2467580ca81e3071459a40bf816e2cd41e886b118de27d42a58885039610ca035c88512be0a2c00d862f166a028405b806b12b602fc1b388bf051e0a341e884ab026e04cc474891510860af40568b1311463444596875d0ebe1d8c011874b0e3e1f243828aab1b5631cc00c81c10dd502fe3178247166a250c569869f1786278c28e81df032101ae317828b07a202dc63686b118de228c09b854b15c500c6145803100d621e405f8933016e006c57580c3126a0a1c073892d0266071c3d540e78d5a0a72061c6350d522cd448186a0817f006c31a8aeb10f202ce14380e680db18d4355869f0d4204dc4fa8bc30976177433e406b806201ac145801b15d6292c147828d04b20f4405b806d01662bfc093813305862a0c470883d0c8e241c1438181101a206440789690ea21d143ce8899008211645be87270dba0704608837301860f62059c28b00362bac52580b302662a0c14380be81670a2c03680b300362bac525863304b20f4415e80b701e2054c020845901e619ec35084850f8e12d458a889881e7006c57583d101e6040e355888081e7292c3198cb316ca120a078c633050e0afc073c6ab19261c8c34f8b65053102fe525863306860ab449f40b394b602840bb823d01122a32036c01b15d62f9c023c6330d52040a018c06b04b2)) (q (ReplayFast.packedGroup 6 0x9bc66881f311d902f617382e3054a2842024c0490eea066c11d409f850a3392024c181127a027c34389550d5a012443f409f92ae234c04f8923000602f44df8010813f027c0c8895311a6255c54a819710be2bdc44e82530c8220644bf870b12aa338445c41978322254c4698957030224f412a895508e2065c40c880f12fe1d14505887f050e08fc1fe816d02fa2274104870b128e2b2445c88f7018a2c7c2bd82f109f1065e0c88a6d12a506064aa88d3030212ac0c889530c3a00944918af310fd060646989550302255c42f80031246001c43f4191936a065c491819103370a0c43f41978c7a21fc003828312ae0014469419192aa234c001885f030333b443f41718c5e1ad43504073882201ca0b5c455144d05a63318a5082bf19ac2e441578b1207841b684f882a716b40c285168293081411d850711b104f62dc8512827321b42c788c8826f027c4e041318a8e18bc55841298c562cea08cc76d0f25043661e80c2820b030c0bb87188207068c42b40ab8c6a02aa07ac287132103ce620850481e3305c4eb40ef86a60d6c2ce40c18cd21a0205cc7d71356340c32040b386a60d6c2cf4079841a300201ec6690cce03ba003c09d047a18d405980f507da0fbc57a83cb079208ec143827d04ee1f2c003800d018200f42118b1f12be030c46c80b901e2190a01ec09d0c6a02cc11d827d01ea0fbc1f683cb047a001c00680c107920c5c01e80788183356407980d680f30f2431a843900f2030405a81a101f101e609e8a2f023603e201ec09d047a02cc07a83ed02fa08ec00683cb07920fbc13e803d084e01e407c811b145e03ba07ac09d0da503ce54780f88173188449b40b3817202cc1ef8af101ee09dc239847f0f96027411e8af5000e037c06188d90c8e03c640c897f128603c445140e584a6337205cc47d08d602cc1ae83df07922bc407b827d08e611fc04e895f15ea18d411e89f5146a001c0be86b101be0d544ee80b90af2063c0e440b98aaa0e2c0c840b388fa11ac23f809d016618d41ae866b01ca18642b9895f15ea18d411e801507d6103c213804b13ba064402d82b7017102ce31a846b08fa02cc072835c816711fc239809d0f9618d4578827704fa23644a18955117e187c31f881912fe08f40bb88a304a635fc3c58133051602cc12440f190ca04cc6bf40e7822a02d2061c0c31116095c42640c384aa094c424407981860f2c30b82ff013a1f2c31a832f047608f44ee828701ee03d400a807902ae0454509407980b201e40c881c904ca0d541c0857906b903963358be28187027411d823d01ee3362060c3cb01dd02fe15882a112c6001446c40a3829a352c05140b98d4e1acc25240b380ca219404b862111b2091c0bf8abf047a228c0b682531ac102b63108b008117041468d406f8712329c2dc406d85d60bb41fb404188d62e7a018c041006221a2025c6351a3e2772018cc3d0082000c43b401b8d52198c317827f154e1a040188469056a006a020c003009601b433186a9008101b645182ff00af000c494404b9142000c17f892680832f4423f8a53112900f631786b315f9006e25280570d39000e4db801b0006004e4b18aef110d000e05b800304a2004c01e86a900d900f6001825504a202dc5f3806c8027000c31a825504a2006c05b806d15d62f9c08c840910d201245e880bf050e120423682b90cfe0d7402b856d0d3a18641fd84a48007000c009803d00de2a0c06088830d52006c009887b15060304441862f057a02dc0a9800315d60f440458bc311020b2c3b087630e621f24059827f009621a4020877d08b221c425a853b090a1302025c87b00960fc405640b3910221ec3408cb308b2120c563844d10e214ec26040ad9696317c3f5887c811718d4636886918ba037443e887100520bba037caef0005017e24b83d50b1e252201ec01b0006004c3568049007a220c317805f11020844594842910e201bc4348029032d01be594842910e208440d4840110fa030c43f405f803618bc35680491062004c2e78c6d076e21a4438802905562b9462e887910fe343443e89f3185a0d8c104806e807b006c00186ad0092004c323881912fe00f44b28880807b18d400d80030d5a0124323880f14161e7440c87450e9a1bc440687a715d600f4044805f10e20ebc05688790c422bd443480b310fa022c2df858f0b6617cc384867d090a07f443f8459189e208a045c0e70d5a28ac0ba808a81670ebc05c85431439022e2bd859714d221d443f849d0b8214fa02fc63500361ab40248647102e1d3c4078a0b10321d1440687a715d6017c1dd8621016621a40148dc10b9e1ab40af887d0a5a02e443f808b0b6502ce323880f0f3a1c4411e887d02da0bdc35c8a3107ad017e2e786ad09562bac43c805f093e16cc05c887d156e15ec073867c807b173c31a8a0b0f3a006c356804910e621bc57580e5016621c401e89f310d221ac39580ad10f20eec5ac836908b228ac2bd858f0b2e05d4104843b10e902b6356849f015a16cc073c47508a100f61d786350d5a153c50e80e710f22d64502845905e228ac2cb88750bce0ae44be821f076600f419c40e78a9e0ebc3568a6116ce02b4113816a81cb057c43e867d12f632a205cc591046a21d2059c2f7193628c41ee406f825e00a4186806f070622ac0db406f861a00a4255801b0252) (ReplayFast.packedGroup 6 0x19b43d7804e882b186435383cb07050c2631e872507160c6c494413b82761f82126c95b12c623f414d893682f706341268177006700cc0d9414d8366034401c82a881e705ec18480f2828305340a0805c8827000c1e88aeb060e07fa07ec34b082625f407e4413829a0d5c012441183f60a5a207c2f906aa0dda205c3550bdd0cbe42b884b065e211a201c22505bd10064448869065e225210ec21d1a95018e01f842501bd01860308063096d0ff6191814f05c90fee4238af710d10546112815106460b820a8c32302a1019e3658048801b173c03386bd008e22940068ced10cd019e57583fb0b1e019a1fdcbd308da362a0f4c63b03d10dc618684d505ee203440788170f4e2634505874f0e2e2d3c3948511156e1a5c193810f03da29942e8806e86db16242c0817307bd099e3ce8a0b0f79098618c867c814b0e5418680a483b711b45e841c18ebe26ac53c41bf8a8231ba0aeca9f04c1038640c880f0e8a282c48481a6819309440ba827904221614099837102ba1d6c3ae87610192008c3a8874b14161cc40ed815709f22b640e081c3037e1b6417d85a304621da42c383b506da0a2c33080e104cd0fb64da8bcd1251054615181510179046608c864086f729b408cc0b91032203c3fe8745141616140ba820d034e13e42ed8c8b064a04620f1c2790522078a15cc35b070d0ad61478a6682270ae41a886a081ff050c0a8805c81fb18cc1a586a081e300a46e0403d81323212006c96107f624ac12b895d050e11fc04e82b501e20c4c11f8133001a1854332866707da246c1bd80fd01fe044c01e400d9926267c2c7891b04120034510827911810fee4ae8003182e000c46d8aeb050a08a433f8cb30b1e246c236888687f30c0432843f387e60af45698887071b33b41c643f38d7a258a1f5c1e70c310f960c28c6487c30c54328404d809a2f021efc04d12e50f6e0268c5887b301345f6436f809a0dba1eac04d17e10f3e02686fa8783013438643b9809a27aa182c04d06090ede02689e0876b01343c243b3809a1b8a1d8c04d0f2d0ebe026878c874f01343734373809a1c1202ac04d00a90db6026870286930134372402d809a00b21a2c34506ed0c1e0be87a50c2616641838504866f0d5c19b41e998fe0a8c5aa4179836e05e40f48500868f079451a4101881a040219fc3cb06da22b2026c04d1229014e1a0837280a320345a6404d869201340298051067e0d1c1d389b4875b085c3d143ab8e2618fa0adc15b0286054411082a305c10ea61a58b62874f0a1c26f43a3879204021b9c37306b90e7e18c86808277188c09d429b8c460a6a00ec01d19050e5e3138cd2872b189c32240a380b2028a12ec42504b90e4618c8d1c871b12ac36a438b89561b421c4c4ab086105562558154870f12ac24143858956129a1c1c4ab09490096267802487031324012437f899a00921bcc4cb00490dde2688024829b0534012415182a200920a0c1410049050e0a1802486eb119c012437388ca00921b6c4630049053e0a7802486d7102c0124369882e00921b3c42b00490d9625f802486c70ed40124361898a00921abc3b100490d561d7802486a712f40124351894200921a7c49d00490d2e24f8024868b0eac012434388de00921a0c47500490cee1d4802486731adc012433188e600920a3c14700490cae23c8024865312ec01243238d9e009218dc42100490c662388024862b10b401243138d860092188c6ad00490c3e366802486171aec0124301883e009217fc6c700490be620e802485e700a419587130c890bbe21480248437086c12342c78d1a12d2068cd4b031603444b742bf8a9e328a08cc36105f604641d1414b82962b7a15dc09105110ab64b785951a960a8c58c80d684e70c346294235846a32fc13940a985162a4a012c2ad119e250c012800512822b4c054885b0006247c15a887a80970c8c4f3804a856b0a1c4eb4031832600c2012c025055a233a157c20904a6190412fc81912fe1d14573878a804b009443d894319da001c42d8003123d009612f889904a60af431e8943128a187432080251032247c4bf870b116a19a413f887b12e20274662899f001a3612117c40d045d0ab655a894285570b7c33d82e485530a8c17242a585b22844150c0af04890a6e4c685ab061a30ec14d429f8f4e2634304407785c607c408a807700b90a760f3824e818309fc060429b861a16ac3d480a11a2e1f1214cc61d0009060628481808033142400c4049933a0122094c129009100262848008852f14245d1404b8a12012a065c0cb00910a0628488cc84fb14246c7427389fe0122126c24d009109b62848d0c84cb142468a41f38a1207ca130c4e70091096628482a8846b319c024423389ae0122117ca230091063e0c78048844f0c54024421b8a3a0122103c5c7009108162de8048831b063402442038a12155a0fcc631009107d6315804883d714e402441e98a6601220f3c6390091079629d804883bf14dc02441cb8a12172a0e4c52b0091071e2928048838b148c02441bd8b8201220dcc50909d106de2718048836b142418d41a98a12154a0d2c5090631068e29a80488343273c024401180060042040c0810b7506761f083e501bd034e6a580d312dd066e3578a16808300cc4fc400d801a01020cbc6ab1455064631684190ca106066b686690c92)))) (q (q (q (ReplayFast.packedGroup 6 0x205c3e487330f76042c24d837300c2083c09a8071873a321c038410b8c3e18fc40b87c9101a26343a8812d02420c7c25b80cf8222042c4c480cf027b095409e40f587620ecc07a87ef0f72083c2dc84610f0e0eda0d7c61f0c7e20344c6872909aa0c3428881ed0f4e2d0c01582f505ee0ba400f88170f92203c50589bd015a06bc053861f0c7e203c50580ad101a1e9c4de88170f9213544c6801f00560ba417b82f5061a14445a1872903da06bc2c08a6902e606c43b58461166200720d8c1ed190106be1d883b3075e1fbc3dc836f0b72118416387e6835b074c0e78a68803b187c186851103da007c090801d0e6e0f0c02a83f7021e334a07ac3b107660ebc3f787b906de16e423082cd01c72cc41ed402b89aa187c31f880d131a007c4078a0b0f3a1e9c27b84f302da05d40b985810b1203d4071813300560ec436e83c5035a06741868b42835b116c1eb419d833a06a64518897109221a45238894833b2afc0d4402b826604d430f863f101a263400f88170e9e203c3ce86f700560cb4258819d034606a665c885683472afc453419d87ae0efc1de83de827b0cbc55f8400822f07bc6da40e389aa187c31f880f141613cc2c084f703ae07440b9817502da20344c688170e9e20644bf80ad0c7a288416682550516062c186819d01c61ccc3f7811705220a340c3813c81c718f430f863f101e282c26a84f702ea13cc0eb81d1144220644bf82cd051620344c688170e9e05cc12a818b061a067407a85890b0207340b6801f0ea20ec436e81170cc208c4071826a833b228c55f86ee822f09546b98116831704845b586f90e6d03d62bd861f0c7e205c3a7880f141620644bf80ad09aa0bac17488e511d213dc193817503a2075c44680f508b212c40cb80c5059a011c14888a881eb187c31f880f1416135417484f702da23a43ce825b10de03d446f417d89aa007c5c3851103da2e0c2dc806f0fde122c1d841158b7e04542d9417b8c2e05f44d4417190022b220a6c34307cd052e22a811f0705050e1e4836b07d1018e04c8062824b000c0ff40a38656028a08ac69f024a0e0a059c32305c602cc170407780ee0b8205ac11500b902ce0a1822080b302cc02c805b12de07a405a413b82360a72090c5110a2a07b40c340ff85f23142079c2f9115903b6211834681d30c1c14284fd1411037e18789f481b31a74092841681770a9c0b886a30cd602ec0e540d788d203a206ac2a7142e1a8c069c66d070502ce19180ff05c902ae53d80b281470c44340409584a60d62003c209013208f40b689e9000e094c31a809504fe21ac12f8646812b082404c823d02da27a4039800704a60af449b82890c422a7c05540458146055200acd9f129e0354495801511fe0fcc5e189f515360c5449c899302da02540508a5912ba068c1328044812b05b43178b35049607dc5c981a314b2257200ac0151526025407640158c5e005459a824b012b07dc06940158c5e10bc3288ab10a960af404a80351326005406f8cc306c20e3432a40d587e62dca069cb93025102be057805b0f66025409040d18b0a29a45068ad8819f098c3028268817b18d418a8d130ca102b65a688110fd5025e1b483a8811f1b043284045861a2d3c42a88c4802f05dc00b4041858a24da01cc281110d005e00b8041008a025a00bc08f0082005c01c81ad05510116047818b002e0112047c017008202f40a68a1105a60a82022c0af048229f402e4041843a0342019c30d0c3e0a7c6b540178066062c00b80951a96052c69a80d880670a940194017811e00fc00b82a50365005e020808f085e00fc069818b012e02bc067805d14520ccc00b80451105025e04a80d6811f023c15182d9007206cc12080950b29023e056804101a605ec549808f0316025c05780d5019e090c50881bb05be192c1c4895f0d8a19e407981a8812f2a4c05682490c5e025c1c440ad80820c5417f895e811f0a9412280d503650106069817b0c7a01040ce832306ce023c16f82a3007206ec56b81a8811f067417f836706460c2c1b480d31422088c15282d9015e28dc0bf81af035a035c184860f01122f6c0bd861f0c7e2034407898d0f3a04ec0568aa1011e253a0cec0410c7a06740d8822303d227a41c441b183620104069822508060a8c01c81b3037609042f580d700161a920cec19d044a0afa0cec63d0362088c3b7819c8363010431e80d305be0a9c0ceca09071502b649980ad1271010616d804106ce0afc0ce8b1d0e49067631e8285071502b65bc892e80830b5c54982db0c7a01041e8838906160ff417f8a9302f6187c31f824d1019023e3d3817b0c3e0c3414d8b4f110202844b7808e80830b6c0bd861f0c7a02dc020819d01aa06cc0dd817f03521b1431f880d0f4e2634056419d85ae2a4c16d863d012e0e241fe82ff0611025e04b82ac827723e447a8b7911fd010616d804105ae2a4c31e80d30a8a105409d8249048a0c244ef81b105fe035c1f18388827710542a282d715260b6c31e80d302f6028405780d5019e06cc0bf818b048603cc4778925071224741858273027624aa079c31b01e6067428284170556184c272838b03961a9a20bc44d070502b6050861f00ca23f418680ad0c0e0fda20ac54505ae2a4c16d817b0c7a19e427d8309015e035406781b30316090c14b892906360e2c20a86150cd6) (ReplayFast.packedGroup 6 0x21c1ff865081cf1c940738b7b0bc6274a06ac66b0229020e15380d501061a8a08ecaeb0245005631e8005002902b61dd84d505ee02b408e40ef82d232ec33f838701de11345b281a108221a72087c67f01de043a095c95b02560774430412b92b604ac492412d8046082a095c003156a2352091c6af04520a1412c810e8243352c1724111874e1e52087c22919660e1a086c663054e086c0cd402b856200aa082c30d0b0e1a842d1848516da181c1cb4103841a13b2055c5851011028e5ca80ab15d6028c43340ab815619da080c4d5156e02b43e940f384ee206440b897f0f920b440fe811081cb07043c540d787920402051c0a3108d008605c802081572194055866910960a6400281030522039461e88488157040c18c80ab10ba035c4308005053203cc062884b0cba0a4407287e1021d03ce08183190156217406b8861000a0a642bd82110c7e205439885d70b56040c055885d036e0fac0bd83cb1a55035e189812a8157040c18c8005053202ac0828861062609842c7859706ba0304425865d0522039442481eb01e6035c1b5863f062e20344de86910b4606340e340f382060c640828861062609842c7859706ba0f2c0794105821a212c14c800502060f44082811919a22122086c00502060af408681e28157001414c863f102a1cc4055803710c102ae14c80050c7e203c50584d509d6040c18982610af6163c2cb84f306ba0bc465b80aa822f05d44f24105800a18f415e81048223116433d8da6821f05e4424406f8a2e01bc28840cf8b560e6c1d083990f4e26344de8061021e0fd434a868f030a1804301865907b214441d880cf0ee1043e2d5839b07420e6424684910782136c5c1878902a5042e181814c81eb0dd403e40e386fa0d7206cc6a902d2161c06c839e81a73674426407d81a60d0403e40d3809e0cac43a40cf891e234205dc6630ff202ec5e48b4881770e6c3e187f909660e3c59e40ad8c4e0c343d3898d108a1c5a042c6b50c520a9c05d869b01060e0c1ad81cb13c6091a041c1230e4901c635180d30d3d01be26d83e480db04fc09185cc80ab08b400f40518326014200fc01f110901462ea89a0803f064c2ea8a08803b135430f806f061a135430f817502e6007c00e87ad0f4e1c3c406839504aa062a00fc98d00a10076186861f003a0eac34b401d8e5213540b98175061a187c28881ed003e048400e873705da01b402a810f072d01be51284f6805709fc0c0402789aa187c00f83490e6a0e9c3e083b70b0229a40b981870e52144c2d8849a8003187c31f88190e8a0004100802702ea094c0c2819e804f187c31f881912fe00ac17b81af0002080426a880d131a045c013813301c606a41648277157e215c6788846804f0b3c12980e2800300ac17a82f705d2135430f863f101a263400f88170f92203c50588190e8a009c2888513063e0c8408580010e6603d425c807108c21ee41d9858114d205cc0c340018c3e18fc40c8745005620344c684d5004e1444190810b063e144c0d782f505ee0ba400f88170f9201bc00087370e6a1ce404286f502ca1b7404180ad075e01c40968135069101c603884b8815b187c31f880f1416206437889ab09aa02b2042c61f0c7e205c3e4880f1416206437889ab09aa033c1e383b1010a02b62c0856914d2070c0b6819d027a342a000c61f0c7e205c3e484d5101a263400f802b05d20bdc17a81af004e144418f806f10321d14190810b0a2602b437a80cf0e0e00040c3406f8ed601bc1d8865908c212e4259812d06de3332085c20904a61f3a067c445087e12ca056c165030d01be2238441096501862448bc4804f00ac17a82e909aa187c31f880d131a007c40b87c9101e282c40c87450e9a25fc4de80ad00c205d4053820904a6067c3e7850f0306009c192817d096e04b407a806f076e0f3c3a3870b0cb61a4c160856080c302b430f863f00560bd40d782f709aa20344c6801f102e1f2440c874d137a01841a680e3019e04b409a813301ea01bc1e787470912196c34982c105860a44085816d0339042e4c684d50ac207640b381630dea2e1c21f831f0965033e015861f0c7e203c505881912fe02b406782cf035a0b2a071c255034606aa067c61f0c7e205c3e480cf069a1354406898d003e038c39a810b00de1a3434584b5096e10fc18f86f5170e0594090410b8c3e18fc40b87c9101a263426a848b021612d425b8441087e0c7c37a8165170d038e3f883050b71033e598839d00e310f425b4061815a187c31f880f00560ba417a82f709aa20344c6801f102e1f24505881912fe018413c81ad027a01c41d883b30fde03d43dc85b9059e1184071407180560bdc0d7861f0c7e203c17a806104f204f450581ad09aa20344c6801f102e1f2440c897f0b0216c4534817303aa033c39987bb01ea0b3c0858373093601c2085c111021612da07ac12d026a0dca067c5b1131a007c3b584611662033c096836f0361033e25a82cf02220e9c6664061815a187c31f802b05d20bd417b84d5101a263400f88170f9220644bf80f50b0202b430f863f103225fc40b87c909aa20344c6801f00560ba417b82f5101e03d42b285b1035e282c3a88a6902e601843b58461036604b406784b483672cc44c6801f0b620e9c0d8c3490f821cd424d84b302170c7c09040618c3e18fc406898d003e)) (q (ReplayFast.packedGroup 6 0x8444c4888105220c4c060886a800321b400d8883000e221c030880f141620643a286f112fe012c43e803b09aa00ac43788310002011c01f88470266011402d84f502e6018c0d68201041e359c1b9802d0dba01fc06640639062006c441802b10da00ec025887d000e221c030881912fe1d144078a0b008e00fc423804510d204cc43b8a2104ee014202dc86d007e211c099801b1106012c43e803b0002011c030880f141600ac2c4805b05f628640eb81d11441016e025887d0b021624418801b110600ac436803b000e221c030881912fe1d144078a0b008e00fc423804510d2221440689bd0c3e21bc3b483b50cb612240ca8cd110d5011600084d50c3e05d45dd8209022e26ec096858905f61db4182403f809621f401d801b110621b4015800110e2011c43b8007110e0184442881912fe187c04c803f10d21c2c670886a807f02642128063007e325c0224007809621f401d886d005621dc00d888300ce00040308871110a198c035857b0b0a016c4408cfd0d5616fc33f806d108e109404c80070a9e018c01f807b192e0552003c86d009621f400d888300ce0184442802b10ee198c035857b0b0a2204355867f00b633f42df806d108e001c434406d84aa04cc079406b809621f401d84d500c2203c50584f502da00ac4e4887680cf012c43e803b09aa00ac43b8061101e282c442839118ae016e025887d0b0a016c44040618036220c43680470c8d016e2bd81971109012e015813710ed011e01588770036220c12a825307f500ee018886910da00ec43587e500960a2c148888703f2011c123404b8412006c04a8882808f21b401888690412006c44182530c8e20643a2802b18aa21da01dc02b10ee318c13f888480730f241174031805630f443b402b910a006c44180310a0e000c423804b0062141c0018847021200c42838003108e006c441864710321d144bf802b04ee0f44008888703f20824570819f02fe091c1458d768063016c0018038805700ac018886d000609dc01ccce5108d00ce2438566805700c443683d10022221c00188470036220c30f8831005600cc43482530c8e203c3ce803b10e2069404b887906e200e2019c031006621b2015c03110da006c441802b04a621a4019c003008d00ae018886d0006211c55f803110da006c441888507a20044443802b10d6191c40c897f056a18d430f88690a1630bc00d88830c8e203c3ce803110da000c423861f10620394157828b02da05d40b78a930492091c11e8879014205fc0448033077100ee018886d110a104c1e88011110e0c440308003108e0d9c07e8879036a0eec033806b00ba00ec1ab833716b60dda035c885062218d415b815f0d420d3c03e887506760dda033c6350036220c0938141116e0adc655888080c318d4089404b84a6042201ccd9f10f900c655a8884803f26f44c682570c3e16ac5bc80cf00c206142ec8a5f043206642be858307aa022c1db401b8012220400f804b003600c4443806b007221dc317864f00ce21f410181910fc621e2033c885009618bc3278031110e18f4002806680730024018806b0036012c4f38b37007101ae31788850c7a00c4443800510da006c025801f0012193c32882ef01d2080a018c01b0096221400f80090c521f34204803107f20bbc18a88770406211c001806781d221b2018c885081218a4343801b001200c4438842f0846211c43b800300d500c644284090c520024440801f10d2006c025863d0736019c43b8d9313ce211c43c8031005221b4618821704a22aba033c009110a006c314868707a2019c035c11d10d9019e1e8800911020e6c18e88850cc618a400f88690036012c4378831042e02ec00187a7131a211c54d887904da361c38b8105090a1a742d181fb16ba01bc14b81cb06be0ae433e401b910a006c43b806715d6221c0fa804b0c9e079443881a110fa007c4348009110205d403583e101de2964283406b8096006c43b888503ea193c0338887108e000c086886c8037012c4f381f507f20f440d0887d110a007c4348009110221bc41885df108e019c4438aeb003630b4064886d0a0e275465d80d9040e1672033c8850c7a001402dcab510d9012e442863d0d821aa4443800510d901262038405079a01b41c240318d6a00240428082803f007c436863d000a221c0188047957e211a017c1f50ca208ec11982dd005d00360b689a0801300240a48bfb15860026004863d000a258c0068886802b052431e8005008e0052004c009037e01240ac894c80931ac400480710c52194420d80cb037e01241e880dd0096016c47e80d50cc603ac0dc806a80b705d4033893719da21e2025c6b10012032c3148651083631b402480dd00b618f4058888f00ce05b402586630cde08e415d823c809702b408084590af6065c451404980121ac45b983ec8013016c0a4804b00ae1ac45de804913ce0022025c05b0292174c00183ed0d622ef4331804a80af015c4324071810e1ac431483e100b605240388864810f1ac431483e100b6052433180a300060fb41808261067e35e2038c00307f20fb202dcc6f0bc6016a033c8c50fb61d3c3e987a705ee0c3437983bb0e2e0c5419384ad13a1016e02d82a718da1ac459a80e70e5a019c31486b1010e17145c9405b854e18a4358812107fa016c2e28a9b00e103561ad80d4810f) (ReplayFast.packedGroup 6 0xf40da8063004b23640298083006e01a40338024807b012c2a788a309aa00244af861f007a05d41aa804b0012257c10480e10c8900f603188d88017002c102805a8017012c01689290012257c27588e91086002c22c803d0c3a020c46c8323019a23f406982f70c8a203c3ce8a0b07ae0f741de83bf06da0f4a01ec04b005a24a4004895f0016116403480cd11fa0bdc2d08937011e024c048807c8017012c2e7800b018a017c03188d9005a020a005c04501ba0bf407180d90ade02cc025800b0af600f402c80cf06aa01a42fa81fd0ada15bc04a81c5017205fc0f883290162017403a80d505e2002c2bd804b129a05d403c403d819e012c1aa8069114602d4058803c81b302cc02582fd019e002c2bd81df0a9e016445140cf81b2033c17e40dd889a113c01e40d9809600b4059800b08b215ec069c8fd129a24a417b8267101e19142fd85fd1429023e033808f0171033e227844d008a00f202cc823129901162b5837d018a0d7201ec069019d002e004804b008a002c37788d88017034c022803d02a2016415182d506c608943cc800b04790166112805881a705dc01e40cf811602e2022cabf007b011406783230079033e059802f019d02ce025800912bd00f60a7803b01660b9c01e8220808b0024016804510c6018c06140458012036402280d311410366004825104ae235c031c03b00c503561aa81df0679034e12b804100c500f601e87b5046d013625b8cff0cb20132067c04b11b103360ef840a80ab015450340cb806200b41f7401980e2004c00c826e8027036c0388012806b00d43d040b5843e058204fc09f0169000607c8000819303ec00040c586ea0002060c0f7000102f623f800081771a1c25440138d4e004a05cc69d002502d634f801281630d4400940ad8616004a054c2b30025029e15b8012814b0a9c009409f8b8a004a04ec1bd0025026e3558012812f1aa4009409583f2004a049c66d002502463358012811f18cc009408b8c6a004a028c1e700a1021e12b8ac880bf13ac02f4085801218da017c253005d020e09283ec802300441f640818c220d4c1b288ac80ff0d3c009407b8622004a03bc24700ee092203ccabd033d01c6158801280df026c000406d84a601b40b6823f01121a64395806480db2b240d3802300c901ae676800080d30ce400940678696004a032c1110749018e191815a80bf017c17e895a80c311b4000405b81ea000202ac46b0001014e02b88d88097012c333831303b60002028c2470492063c05a404b9af2012c0298313007e1a12025c3130cca19f4024c32b0001011e0ba87d4808b222c0018894802b02f400a4041914600fe1438000807b0244000402f857a229c0614017828a000200ac0130c7a00140048015007a235200ac013002a18f400280b7013e034a00ac015002e00bc0094037828e0002017c63d000a02dc069802f062a037a017c0b70c7a0014069802f157e04a446588a2805f23f45078055114500560048013005e10bc20d8315002a00f401f894d006e08d201fc09f002900f604f895a805f005406f8017005e04c41e88009129a1b0404782850c1a335c087402f805e2cbc00a402f8c7a004c00288d9129a037c009800912b618f400288d9046a069447e80b7058a24dc31680650091005e009863d000a02dc00b83ed084e034c4f4803f050a00bc4e1894c806f010447e402f801202dc31e800501a627a4142895b041a00dc616865d0b0a00bc0768aa518e202a449b402f801202dc31e800501a627a4142895b084e23f4017803d0792010200bc3ed002618f400280b701a627a41428017114500fe18783ed0bbe0264034403b8506000201bc27b13d100be04c802e8063024c000402d86620002015c1f3048d009e04e8000803b2fe4000401b841a16140ba80b90eee1ff42eb8647000f16140ba8819101e1d1450580790cbe029c1098081031100060188869003a221c0138881009621f400d8883000e191c40c874500021cb40bf8078803b000400e828511090076025887d004e22042c2801b110600ac43b80070c8e2054398880f141620643a2801d10d201e41bd88cb020602ac5dd817f03ce168c1cd84d3039221c44f4822713b9009e00082bd110a141c00088850d8a00ac43b80270cfe1a042c78cfc804f000444286c5005621dc332878319fa36f200ec02b00a221da003c001005621dc00d8883006221a412b884701322714442400190da011c436804b10fa001c443801b11060184442800100762054398803711020c4c01f880d137a187c0158877003a1a4c32b865d073e09fc435401d8076001c44380450b6a0004016812710da012c43e801b110601844078885102a1cc401b8881062600ac1c88877081e21c4505880d131a187c4378485020e0de41bf836b06360e4c43c8847003a0c34249812f05ea0bcc0134045800200b4093886d009621f400388870036220c030888500762054398803711020c4c015839110ee103c438803f101a26f426a861f0d2a0294242887906d60de201fc86d009621f4003888700c2203c442829110d600ac0008391141600fc01d402d90da006c441802d144221b4015804b10fa0184407888500020e44505803b0fca00fe062857b19a22c5c434402d805621b4025887d000e221c00d888300c2203c44280010722282c01d861f035a))) (q (q (ReplayFast.packedGroup 5 0x94400a8006800308ac000803d0016003c104800700060fb401680210096009c0a189370c4200a407f88fc8043003c000803d0016001c00183ed005a008417c802700aa1efc012895b126e188408c402180060fb401680270286008447e8aeb004b00fc03d839e804308240ba83ad00521884499400f80922362005c0010292012402b804d12bd001e05188648003000402488a28003005401b803d000e012c03488d90412002c1f6802d00620c6c065837706f2003c1b180b10102000402e805b02d5002e034800b06ce0d5401283768017012c0ba88fd008e0bdc0058095013a00841b48937062e18843228c99101e05fc5058a410391008604a806900960de41a2806700fe24dc18b804f0c420572003c049007a05d400a88d912b616143bb803d0042001c01c4015802a257c024caeb00f6012402fc03f0d01016e06d80a9013d00660a5801880b302940458076807b00f44da4051873605c2026c30115a627d2022c9e9084a09740608034802f005c02e80a700a100f601f894c805300a412b86450e821f3a01cc02f0c8d007e5498936802310345908bf501120bc406380a1007213544f284f303ae074450f4005800a020c01f8c62801b02f40138b20800b001430e8083129a0114451802f0c8220344de800d00b20f44002861d023200f44ad400d802223f4002861d008a00bc32088150e6220643a286f112fe205c40688a3129a020c432801f05f2013400683a3126d0156013802d164101361e8837b00090036002886507e223f4451802f0c3a19044068817103225fc3788745102a1cc400f82f912b60d54006808d05920b3c13b8127004e00b402a83810192047c05d400d91fa228c002802f0c3a19044068817103225fc3788745102a1cc4432801f12b60d5417c828b052222fc026820907e200bc22e800c809b0be430a810b0ce10036138811b001a20643a2819f02fe0a7426a81b501c1007e3e489bd11d2210c0028133009a0a4c14a805b091a12dc67f801f00be0854032405f8266288413b806c803f0a5414980050f4e187400f821707422fac3a48b4307b5016e02d88fc809b04cc00288fd0f9223a46148757009a016e06b8936809b001430e8d89091a01345214011800a0114017861d0c8220643a288a3129a00440788864802300140088083000a1874022802f0c8220344de8059813208ec0398d7d126d011661e8082807b012c004895f0023004418d861d01322bdc4f4823d114600bc13b816d0c82082440c8a1f0e8a049c55640119b020042012c04b07a200941b3806300a500961e88355001613ac01e8335036a018c0258024807b0f441aa84eb0096) (ReplayFast.packedGroup 4 0xf410481750012257c3238a21103209dc527897f0e8a036c4dd8087033e0a2c47e817f011609c412780d7023500260ba8209004e094409980030012256c2c28051047609dc007cc2b14de1d74011874b1416078427c81570dfe010a005c00f0026002c424401391b2003c4328099002600bc045823b047a01cc13b816d126e28e440c897f0e8a0824574401390ca003c04c823d015e257c004862f1396109c0228203002e213a007c22b001e049c01e83ed0002236400a802f041205d4029884311d2257c004895b0b0a283c47e81290fda03443ee87db0fae168c2d285ad12fe1f243fe8013015628ec5278c2d07320b3414783b7051600cc00f401591b2022c007812707da000401e8053015e0054323881912fe08246bf82cf04ee293c00b828b01b609f200ac95f041205d4004895b141e23f409480d10fda168c3ee801312fe293c168400f8456236400a802f001d004e04580bf0056022c06d8071002609d4549814a802b08ac46c808b007a003c323881912fe1d141048175033e05fc123828b00e2293c164400f87da000401e805312be00244ad8a0f11fa10bc01a400781b611741374001800202b401d8058800300040a483ed0006003c0034001987a0002007cabf0001002e02089e8800308ac000800b005e003a005c0010292)) (q (ReplayFast.packedGroup 3 0x74000806f15e90006115800915d6000401e8015016e003406181750036002c001813304120fb43238a21017a2064407827704f21a0c378874514161a042bd80871776026c41188f90bf622ec0088006801b002400980150002002401e81490b0a085c128817500a2173c00183ed016e2bac01f80bd00be1a0c04b88fb011600340078279185a01c400380190c91003e2c2821704a205d402881330006003a003c03f00e22d840038649134604ea009c03f15d6004c02f867f00c202f4042812a802b002403585d28027025c04d89588017141c57588d5182e017c09c867e801308ac00588d904a2000409980b700a6) (ReplayFast.packedGroup 0 0x3789c1003a000400281488003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462697 : (runProg 6 (evenMask 217) (s2462697,get4 s2462697 0) p2462697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h22 h44 h52 h58 h62 h64 h66 h90 h91 h92 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462697 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u22 Z1184 22),Z2205,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z398 1),(R Z3976 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1536,Z2375,(R Z3207 u122 122)⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,Z1752,(R Z2589 u122 122),Z3380⟩,⟨Z918,Z1957,(R u22 Z2760 22),Z3658⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z1217,Z2262,(R u57 Z3002 57)⟩,⟨⟨Z493,Z3996,Z493,Z493⟩,(R u91 Z1580 91),Z2418,Z3260⟩,⟨⟨(R u71 Z748 71),Z4134,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1822,Z2641,Z3436⟩,⟨(R Z993 u52 52),Z2031,(R Z2805 u86 86),Z3712⟩⟩,⟨⟨⟨Z247,Z3933,Z247,Z247⟩,(R u91 Z1384 91),(R u37 Z2284 37),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨Z552,Z4064,Z552,Z552⟩,Z1609,Z2468,Z3303⟩,⟨⟨Z791,Z4150,Z791,Z791⟩,(R u37 Z1874 37),Z2684,Z3512⟩,⟨(R u22 Z1028 22),(R u57 Z2076 57),Z2837,Z3757⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3956,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1461,(R (R Z2354 u14 14) u62 62),(R u57 Z3124 57)⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,(R Z1654 u92 92),Z2511,Z3322⟩,⟨⟨(R u1 Z821 1),Z4166,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1906 37),(R u37 Z2710 37),Z3617⟩,⟨(R u22 Z1102 22),Z2154,Z2890,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3835,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u22 Z1193 22),Z2221,(R u57 Z2928 57)⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,(R Z1550 u86 86),Z2385,Z3225⟩,⟨⟨(R u7 Z716 7),Z4121,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u66 Z1758 66),Z2594,Z3386⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1974 7) 37),(R u22 Z2772 22),Z3665⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,Z1228,Z2266,(R u121 Z3026 121)⟩,⟨⟨(R Z514 u27 27),Z4051,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1588,Z2434,Z3291⟩,⟨⟨Z764,(R Z4138 u62 62),Z764,Z764⟩,(R (R Z1842 u44 44) u52 52),Z2645,Z3445⟩,⟨Z999,Z2048,Z2810,Z3718⟩⟩,⟨⟨⟨Z288,Z3940,Z288,Z288⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R u37 Z2291 37),Z3084⟩,⟨⟨(R Z570 u44 44),Z4069,(R Z570 u44 44),(R Z570 u44 44)⟩,(R Z1628 u64 64),Z2483,Z3307⟩,⟨⟨Z799,Z4154,Z799,Z799⟩,(R u37 Z1880 37),Z2688,Z3521⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u121 Z2093 121),Z2847,Z3762⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z3960 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1471,Z2361,(R u121 Z3138 121)⟩,⟨⟨Z635,(R Z4099 u62 62),Z635,Z635⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2537 u81 81) u97 97),Z3331⟩,⟨(R u1 Z830 1),(R u37 Z1910 37),Z2722,Z3632⟩,⟨(R u7 Z1145 7),(R Z2166 u122 122),Z2898,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3860,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u22 Z1197 22),Z2253,(R u121 Z2937 121)⟩,⟨⟨(R u90 Z478 90),Z3988,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1557,Z2392,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4126,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1788,(R Z2615 u52 52),Z3403⟩,⟨(R (R Z966 u67 67) u81 81),(R u101 (R u71 Z2000 71) 101),Z2784,Z3690⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z3897 u14 14),(R u66 Z179 66),(R u66 Z179 66)⟩,(R u57 Z1254 57),Z2270,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z529 91),Z4056,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 Z1592 91),Z2450,Z3295⟩,⟨⟨Z776,Z4142,Z776,Z776⟩,Z1854,Z2676,Z3486⟩,⟨Z1006,Z2055,Z2817,Z3724⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3948,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1411,(R u101 Z2311 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z577,Z4073,Z577,Z577⟩,(R Z1632 u64 64),Z2487,Z3311⟩,⟨⟨Z804,Z4158,Z804,Z804⟩,(R u101 Z1889 101),Z2693,Z3589⟩,⟨(R u22 Z1089 22),Z2117,Z2862,Z3769⟩⟩,⟨⟨⟨Z360,(R Z3968 u14 14),Z360,Z360⟩,(R Z1496 u89 89),Z2367,(R u121 Z3149 121)⟩,⟨⟨Z685,Z4106,Z685,Z685⟩,Z1712,Z2560,Z3339⟩,⟨Z868,(R u37 Z1915 37),(R u101 Z2736 101),Z3644⟩,⟨(R u71 Z1161 71),Z2170,Z2907,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1201,Z2257,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u90 Z482 90),Z3992,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1569,Z2406,Z3246⟩,⟨⟨(R u71 Z740 71),Z4130,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1814 u67 67) u97 97),Z2623,Z3427⟩,⟨Z976,Z2025,Z2796,Z3704⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2274,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R u91 Z1598 91),(R (R Z2461 u44 44) u64 64),Z3299⟩,⟨⟨(R Z782 u14 14),Z4146,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1867,Z2680,Z3506⟩,⟨(R Z1021 u92 92),Z2064,Z2830,Z3746⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3952,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2329,(R u57 Z3116 57)⟩,⟨⟨(R Z595 u92 92),(R Z4077 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1641,(R u57 Z2497 57),Z3317⟩,⟨⟨Z810,Z4162,Z810,Z810⟩,(R u101 Z1896 101),Z2698,Z3613⟩,⟨(R u22 Z1097 22),(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64),Z3780⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z3972 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u22 Z1502 22),Z2371,Z3199⟩,⟨⟨Z700,Z4110,Z700,Z700⟩,Z1729,(R (R Z2567 u52 52) u58 58),Z3357⟩,⟨(R u90 Z905 90),(R u101 Z1937 101),Z2748,Z3652⟩,⟨(R u71 Z1174 71),(R Z2195 u44 44),(R u57 Z2919 57),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3831,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1187,Z2217,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z401 1),(R Z3977 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u90 Z1538 90),Z2377,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z710 7),Z4115,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u66 Z1753 66),(R Z2591 u122 122),Z3382⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),Z2765,Z3660⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z1225,Z2263,(R u57 Z3010 57)⟩,⟨⟨Z494,(R Z3997 u62 62),Z494,Z494⟩,(R u91 Z1584 91),Z2420,Z3261⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1825,Z2642,Z3437⟩,⟨(R Z994 u52 52),Z2033,Z2806,Z3713⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R Z3935 u62 62),(R (R (R Z269 u2 2) u5 5) u14 14),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,(R u91 Z1387 91),(R u37 Z2285 37),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1614,Z2469,Z3304⟩,⟨⟨Z794,(R Z4151 u62 62),Z794,Z794⟩,(R u37 Z1875 37),Z2685,Z3514⟩,⟨(R u22 Z1032 22),(R u57 Z2080 57),Z2839,Z3758⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3957,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1468,Z2356,(R u121 Z3132 121)⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,(R Z1655 u92 92),(R u121 Z2516 121),Z3324⟩,⟨⟨(R u1 Z823 1),(R Z4167 u62 62),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1907 37),(R u37 Z2712 37),Z3618⟩,⟨Z1129,Z2158,Z2892,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3854,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u22 Z1194 22),Z2250,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z444,Z3984,Z444,Z444⟩,Z1553,Z2386,Z3226⟩,⟨⟨(R u7 Z720 7),Z4122,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,Z2606,Z3388⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1988 71) 101),(R Z2774 u62 62),Z3666⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3885,(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z1230 u86 86),Z2267,(R u121 Z3027 121)⟩,⟨⟨(R Z518 u27 27),Z4053,(R Z518 u27 27),(R Z518 u27 27)⟩,Z1589,Z2435,Z3292⟩,⟨⟨Z765,Z4139,Z765,Z765⟩,(R (R Z1843 u44 44) u52 52),Z2646,Z3446⟩,⟨Z1000,Z2051,Z2811,Z3719⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3944,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2299,Z3095⟩,⟨⟨(R Z571 u44 44),Z4070,(R Z571 u44 44),(R Z571 u44 44)⟩,(R Z1629 u64 64),Z2484,Z3308⟩,⟨⟨Z801,Z4155,Z801,Z801⟩,(R u37 Z1882 37),Z2690,Z3528⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u121 Z2096 121),Z2855,Z3763⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3964 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1472,Z2362,(R u121 Z3142 121)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4103,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3333⟩,⟨Z833,(R u37 Z1911 37),(R u101 Z2729 101),Z3633⟩,⟨(R u7 Z1146 7),(R Z2167 u122 122),Z2902,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3861,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u22 Z1198 22),Z2254,(R u121 Z2939 121)⟩,⟨⟨Z479,Z3989,Z479,Z479⟩,Z1562,Z2394,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4127,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1791,(R Z2616 u52 52),Z3417⟩,⟨Z970,Z2011,Z2790,Z3691⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3899,(R u66 Z181 66),(R u66 Z181 66)⟩,(R (R Z1256 u26 26) u27 27),Z2271,(R u121 Z3037 121)⟩,⟨⟨(R u91 Z538 91),Z4057,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1594,(R (R Z2456 u44 44) u64 64),Z3296⟩,⟨⟨Z777,Z4143,Z777,Z777⟩,Z1858,Z2677,Z3500⟩,⟨(R Z1017 u92 92),Z2056,Z2821,Z3741⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3949,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1412,(R u101 Z2313 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,Z1634,Z2488,Z3312⟩,⟨⟨Z807,Z4159,Z807,Z807⟩,(R u101 Z1891 101),Z2694,Z3596⟩,⟨(R u22 Z1091 22),Z2126,Z2869,Z3775⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z3969 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1498 u89 89),Z2368,(R u121 Z3150 121)⟩,⟨⟨Z690,Z4107,Z690,Z690⟩,Z1723,(R (R Z2562 u52 52) u58 58),Z3341⟩,⟨(R u22 Z871 22),(R u101 Z1933 101),(R u101 Z2738 101),Z3645⟩,⟨(R u71 Z1167 71),(R Z2191 u44 44),Z2909,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1202,Z2259,Z2999⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3993,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R Z1574 u27 27),Z2408,Z3251⟩,⟨⟨(R u71 Z742 71),Z4131,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1817 u67 67) u97 97),Z2624,Z3432⟩,⟨Z982,Z2028,(R Z2801 u86 86),Z3707⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2276,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,Z1603,Z2462,Z3300⟩,⟨⟨Z785,Z4147,Z785,Z785⟩,Z1869,Z2681,Z3508⟩,⟨(R Z1022 u92 92),(R u57 Z2067 57),Z2832,Z3752⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1448,Z2330,(R u57 Z3117 57)⟩,⟨⟨(R Z596 u92 92),Z4078,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1647,(R u57 Z2499 57),Z3318⟩,⟨⟨(R u1 Z814 1),(R Z4163 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u101 Z1901 101),Z2700,Z3614⟩,⟨(R u22 Z1098 22),(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64),Z3782⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z3973 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1527 90),Z2372,Z3200⟩,⟨⟨Z701,Z4111,Z701,Z701⟩,(R Z1734 u2 2),Z2568,Z3372⟩,⟨(R u66 Z906 66),(R u101 Z1938 101),Z2753,Z3653⟩,⟨(R u71 Z1175 71),Z2197,(R u57 Z2920 57),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3832,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1189,Z2218,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z3978 u14 14) u62 62),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u90 Z1539 90),Z2382,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4116,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u66 Z1754 66),(R Z2592 u122 122),Z3384⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R u22 Z2766 22),Z3661⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,Z1226,Z2264,(R u57 Z3011 57)⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,(R u91 Z1585 91),Z2430,Z3262⟩,⟨⟨(R u71 Z751 71),Z4136,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1831,Z2643,Z3439⟩,⟨(R Z995 u52 52),Z2034,Z2807,Z3715⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3937,(R u66 Z284 66),(R u66 Z284 66)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u37 Z2287 37),(R (R (R Z3076 u44 44) u52 52) u58 58)⟩,⟨⟨(R Z568 u44 44),Z4067,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1623,Z2481,Z3305⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,(R u37 Z1876 37),Z2686,Z3515⟩,⟨Z1041,(R u57 Z2083 57),Z2841,Z3759⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z3958 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1469,Z2358,(R u121 Z3136 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4095,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1657 u92 92),(R u121 Z2519 121),Z3327⟩,⟨(R u1 Z825 1),(R u37 Z1908 37),(R u37 Z2716 37),Z3619⟩,⟨(R u7 Z1137 7),Z2161,Z2893,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3858,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u22 Z1195 22),Z2251,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),Z3985,(R (R (R Z461 u2 2) u14 14) u26 26),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,Z1555,Z2388,Z3231⟩,⟨⟨(R u7 Z722 7),Z4124,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1773,Z2607,Z3390⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z1997 71) 101),Z2780,Z3670⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3886,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1232 u86 86),Z2268,(R u121 Z3028 121)⟩,⟨⟨(R Z519 u27 27),Z4054,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u91 Z1590 91),Z2437,Z3293⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,(R (R Z1844 u44 44) u52 52),Z2674,Z3449⟩,⟨Z1002,Z2053,Z2813,Z3721⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3945,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u91 Z1392 91) u92 92),(R u101 Z2304 101),(R Z3099 u122 122)⟩,⟨⟨(R Z572 u44 44),Z4071,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1630 u64 64),Z2485,Z3309⟩,⟨⟨Z802,(R Z4156 u62 62),Z802,Z802⟩,(R u37 Z1885 37),Z2691,Z3534⟩,⟨(R u22 Z1083 22),(R u121 Z2102 121),Z2856,Z3764⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3965 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1473,Z2365,(R u121 Z3143 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4104,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u37 (R u1 Z1677 1) 37),Z2547,Z3335⟩,⟨Z864,(R u37 Z1912 37),(R u101 Z2732 101),Z3635⟩,⟨(R u7 Z1148 7),(R Z2168 u122 122),Z2903,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3862,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1199,Z2255,(R u121 Z2940 121)⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3990,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1563,Z2401,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4128 u62 62),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1799,(R Z2618 u52 52),Z3424⟩,⟨Z971,Z2022,Z2791,Z3696⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3907,(R u66 Z182 66),(R u66 Z182 66)⟩,(R u90 Z1331 90),Z2272,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4058,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1595,(R (R Z2458 u44 44) u64 64),Z3297⟩,⟨⟨Z778,Z4144,Z778,Z778⟩,Z1865,Z2678,Z3501⟩,⟨(R Z1018 u92 92),Z2057,Z2824,Z3742⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1413,(R u101 Z2317 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z581,Z4075,Z581,Z581⟩,Z1635,(R u57 Z2490 57),Z3314⟩,⟨⟨Z808,(R Z4160 u62 62),Z808,Z808⟩,(R u101 Z1892 101),Z2695,Z3610⟩,⟨(R u22 Z1093 22),Z2135,(R (R Z2880 u52 52) u64 64),Z3776⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z3970 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1499 u89 89),Z2369,Z3187⟩,⟨⟨Z692,Z4108,Z692,Z692⟩,Z1724,(R (R Z2563 u52 52) u58 58),Z3351⟩,⟨(R u22 Z877 22),(R u101 Z1934 101),(R u101 Z2740 101),Z3647⟩,⟨(R u71 Z1171 71),(R Z2193 u44 44),Z2910,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2260,(R u57 Z3000 57)⟩,⟨⟨(R u90 Z485 90),Z3994,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1578 u27 27),Z2411,Z3258⟩,⟨⟨(R u71 Z745 71),Z4132,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1818,Z2627,Z3433⟩,⟨Z991,Z2029,(R Z2802 u86 86),Z3708⟩⟩,⟨⟨⟨Z186,Z3925,Z186,Z186⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u37 Z2278 37),Z3052⟩,⟨⟨Z549,Z4062,Z549,Z549⟩,Z1606,Z2463,Z3301⟩,⟨⟨Z788,Z4148,Z788,Z788⟩,Z1870,Z2682,Z3509⟩,⟨Z1023,(R u57 Z2070 57),Z2833,Z3754⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3954,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1450,Z2340,(R u57 Z3118 57)⟩,⟨⟨(R Z597 u92 92),Z4079,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1648,(R u57 Z2503 57),Z3319⟩,⟨⟨(R u1 Z817 1),Z4164,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u37 Z2703 37),Z3615⟩,⟨(R u22 Z1099 22),(R (R Z2143 u44 44) u58 58),Z2886,Z3783⟩⟩,⟨⟨⟨Z386,(R Z3974 u14 14),Z386,Z386⟩,(R u90 Z1532 90),Z2373,(R Z3205 u122 122)⟩,⟨⟨Z703,(R Z4112 u62 62),Z703,Z703⟩,(R Z1735 u2 2),Z2580,Z3373⟩,⟨(R u90 (R u66 Z910 66) 90),(R u101 Z1939 101),Z2754,Z3654⟩,⟨Z1182,Z2198,(R u57 Z2921 57),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3833,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1191,Z2220,(R u57 Z2926 57)⟩,⟨⟨Z410,(R Z3979 u14 14),Z410,Z410⟩,(R u90 Z1545 90),Z2383,Z3211⟩,⟨⟨(R u7 Z714 7),Z4118,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u66 Z1757 66),(R Z2593 u122 122),Z3385⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1973 7) 37),(R u22 Z2769 22),Z3663⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,Z1227,Z2265,(R u57 Z3013 57)⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,(R u91 Z1586 91),Z2432,Z3263⟩,⟨⟨Z758,Z4137,Z758,Z758⟩,(R (R Z1839 u44 44) u52 52),Z2644,Z3443⟩,⟨(R Z996 u52 52),Z2035,Z2808,Z3716⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z3939 u14 14),(R u66 Z286 66),(R u66 Z286 66)⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),(R u37 Z2290 37),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z569 u44 44),Z4068,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1627,Z2482,Z3306⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,(R u37 Z1879 37),Z2687,Z3519⟩,⟨(R Z1049 u5 5),Z2086,Z2843,Z3760⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3959,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1470,Z2359,(R u121 Z3137 121)⟩,⟨⟨Z628,Z4097,Z628,Z628⟩,(R Z1658 u92 92),(R u121 Z2525 121),Z3328⟩,⟨(R u1 Z828 1),(R u37 Z1909 37),(R u37 Z2719 37),Z3620⟩,⟨(R u7 Z1139 7),(R Z2164 u122 122),Z2894,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3859,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u22 Z1196 22),Z2252,(R u121 Z2936 121)⟩,⟨⟨(R u66 Z477 66),Z3987,(R u66 Z477 66),(R u66 Z477 66)⟩,Z1556,Z2389,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4125,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1787,Z2613,Z3397⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z1999 71) 101),Z2781,Z3689⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3895,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u57 Z1253 57),Z2269,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z525 91),Z4055,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 Z1591 91),Z2439,Z3294⟩,⟨⟨Z775,Z4141,Z775,Z775⟩,Z1852,Z2675,Z3469⟩,⟨Z1003,Z2054,Z2815,Z3722⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3946,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u91 (R Z1393 u89 89) 91),(R u101 Z2310 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,(R Z1631 u64 64),Z2486,Z3310⟩,⟨⟨Z803,Z4157,Z803,Z803⟩,(R u37 (R Z1888 u5 5) 37),Z2692,Z3557⟩,⟨(R u22 Z1087 22),(R (R Z2112 u73 73) u97 97),Z2859,Z3767⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3966 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1495 u89 89),Z2366,(R u121 Z3144 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4105,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u37 (R u1 Z1678 1) 37),Z2551,Z3337⟩,⟨(R u22 Z865 22),(R u37 Z1913 37),(R u101 Z2734 101),Z3641⟩,⟨(R u7 Z1149 7),(R Z2169 u122 122),Z2906,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3863,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1200,Z2256,(R u121 Z2942 121)⟩,⟨⟨(R u66 Z481 66),Z3991,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1568,Z2404,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4129 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1813 u67 67) u97 97),(R Z2619 u52 52),Z3425⟩,⟨Z973,Z2023,Z2793,Z3699⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3915,(R u66 Z183 66),(R u66 Z183 66)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2273,(R u121 Z3039 121)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u91 Z1597 91),(R (R Z2460 u44 44) u64 64),Z3298⟩,⟨⟨(R Z780 u14 14),(R Z4145 u62 62),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1866,Z2679,Z3505⟩,⟨(R Z1020 u92 92),Z2061,Z2829,Z3743⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3951,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1414,Z2325,Z3105⟩,⟨⟨(R Z593 u92 92),Z4076,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1636,(R u57 Z2493 57),Z3315⟩,⟨⟨Z809,Z4161,Z809,Z809⟩,(R u101 Z1895 101),Z2696,Z3611⟩,⟨(R u22 Z1094 22),(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64),Z3778⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z3971 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1500,Z2370,Z3188⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,Z1726,(R (R Z2565 u52 52) u58 58),Z3352⟩,⟨(R u90 (R u66 Z904 66) 90),(R u101 Z1936 101),(R u101 Z2742 101),Z3651⟩,⟨(R u71 Z1172 71),(R Z2194 u44 44),Z2911,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2261,(R u57 Z3001 57)⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3995,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R Z1579 u27 27),Z2414,Z3259⟩,⟨⟨(R u71 Z746 71),Z4133,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1819,Z2632,Z3434⟩,⟨(R Z992 u52 52),Z2030,(R Z2804 u86 86),Z3710⟩⟩,⟨⟨⟨Z187,Z3931,Z187,Z187⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u37 Z2281 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z551,(R Z4063 u62 62),Z551,Z551⟩,Z1608,Z2466,Z3302⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,(R u37 Z1873 37),Z2683,Z3510⟩,⟨(R u22 Z1025 22),(R u57 Z2074 57),Z2834,Z3756⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3955,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1451,(R (R Z2353 u14 14) u62 62),(R u57 Z3123 57)⟩,⟨⟨(R Z598 u92 92),Z4085,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1653 u92 92),(R u57 Z2506 57),Z3321⟩,⟨⟨(R u1 Z819 1),(R Z4165 u62 62),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1905,(R u37 Z2706 37),Z3616⟩,⟨(R u22 Z1100 22),Z2144,Z2889,Z3784⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z3975 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1533 90),Z2374,(R Z3206 u122 122)⟩,⟨⟨Z704,Z4113,Z704,Z704⟩,Z1750,(R Z2588 u122 122),Z3375⟩,⟨Z917,(R u101 Z1941 101),(R u22 Z2757 22),Z3656⟩,⟨(R u22 Z1183 22),Z2203,(R u57 Z2922 57),Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462697 ok2462697)
