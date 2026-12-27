import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2373647 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 1908901) (lf 53331750395977) (lf 68726792233005)) (node (node (lf 9961593105864873607174) (lf 3457393) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 9076798002144061472918) (lf 9445818463007429755056)) (node (node (lf 18143619751945) (lf 126455380754476) (lf 18143619751945) (lf 18143619751945)) (lf 9298023808194401697948) (lf 140202699612375) (lf 1153060609606910140)) (node (node (lf 53330676293663) (lf 16644751446) (lf 53330676293663) (lf 53330676293663)) (lf 127008023060679) (lf 131407277777123) (lf 3358995))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 102815948431523) (lf 132506252353681) (lf 130307497500845)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (lf 12550856883) (lf 9150593986187843141784) (lf 1859763)) (node (node (lf 102815008792731) (lf 1491023) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309471) (lf 123710025179297) (lf 9445881521099734106302)) (node (lf 2885984291) (lf 12101532530700077023240) (lf 128108608659657) (lf 3490077))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 14698602707) (lf 132507192090855)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 9076653868811560468630) (lf 68725718605853) (lf 1153058410315186392)) (node (node (lf 103914386186389) (lf 117660629778496) (lf 103914386186389) (lf 103914386186389)) (lf 565315) (lf 6913024035) (lf 9482770504547611443392)) (node (lf 29140078338053) (lf 1794253) (lf 16175145161) (lf 3244337))) (node (node (node (lf 24740957888517) (lf 3424615) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 117112082825364) (lf 62129722499121)) (node (node (lf 117108525670533) (lf 10469531676) (lf 117108525670533) (lf 117108525670533)) (lf 7010609527555859234970) (lf 53332690034775) (lf 17114816731)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 97926681115943859833552900) (lf 13134550210374361710628) (lf 3383707)) (node (lf 1324114368627269638) (lf 100344827939109294114897932) (lf 1941613) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (lf 1044931881714614408) (lf 62127843385361) (lf 132507057873069)) (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 136903762043093) (lf 811091)) (node (node (lf 1261021641035644936) (lf 102266661453876) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356244527) (lf 9371954918371161129118) (lf 2089087)) (node (node (lf 53330676293661) (lf 16644833376) (lf 53330676293661) (lf 53330676293661)) (lf 1646665) (lf 9076870068535266394278) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (lf 12550824083) (lf 6241869851) (lf 16712130791)) (node (node (lf 120409073885339) (lf 15033876576) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833775) (lf 141302345441441) (lf 9408965512754617893054)) (node (lf 6644129827) (lf 128107668906183) (lf 16175145191) (lf 3211559))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 6936768500368374268044) (lf 1744981) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 2039991) (lf 68725987057741) (lf 8389615707)) (node (node (lf 846764701413228692) (lf 14227767363) (lf 846764701413228692) (lf 846764701413228692)) (lf 1614019) (lf 15369789603) (lf 3195139)) (node (lf 11611185315) (lf 1794243) (lf 7315742819) (lf 3473717))) (node (node (node (lf 9887797121271134789636) (lf 3359083) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 52232641372183) (lf 111225344864161882050265136)) (node (node (lf 7822230218758660702340) (lf 123155772080156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9224218816401005428890) (lf 69825498701855) (lf 9372081034554964132026)) (node (node (lf 12819112095) (lf 15301640271) (lf 12819112095) (lf 12819112095)) (lf 125908377215173) (lf 1062977070778040516) (lf 3178765)) (node (lf 12282355879) (lf 13758931085) (lf 68726792478821) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (lf 16174686353) (lf 136903762043081) (lf 2056439)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 53332690051153) (lf 1720444884831944766)) (node (node (lf 123705863954589) (lf 16644882534) (lf 123705863954589) (lf 123705863954589)) (lf 57729259986953) (lf 9076870067985174806694) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3195229) (lf 13221666949) (lf 13221666949)) (lf 59926672416811) (lf 6107603027) (lf 62129856897071)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 169328347856932) (lf 14967070875) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 2031798) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 1153045214564843680) (lf 141304358969585)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 136905372803301) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 12215058456) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 51132995575837) (lf 8523833403)) (node (node (lf 1302559) (lf 15301640259) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 8634112179769926238370) (lf 3285391)) (node (lf 11611185285) (lf 5436448837) (lf 109412288176133265261609002) (lf 3391803))) (node (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 1540278906820018198) (lf 132507192107241)) (node (node (lf 10256777031044682629126) (lf 138548935098396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916399599773) (lf 105785658228184424664121374) (lf 208915598884972)) (node (node (lf 14966579355) (lf 2031823) (lf 14966579355) (lf 14966579355)) (lf 125908377182341) (lf 1062975421309026468) (lf 3162383)) (node (lf 127005875364007) (lf 647239) (lf 62129722662989) (lf 3342661)))) (node (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 132505178579089) (lf 139104396091565)) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 136903762026697) (lf 2056419)) (node (node (lf 50031738707987) (lf 12886392896) (lf 50031738707987) (lf 50031738707987)) (lf 106115691405487) (lf 1585320401457250336) (lf 140204578824415)) (node (lf 8265006124671624741008) (lf 57729796874249) (lf 62129454243913) (lf 3277083))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (lf 11068532859376786292748) (lf 102157552558725185994768402) (lf 69826438291503)) (node (node (lf 10134659219) (lf 1490951) (lf 10134659219) (lf 10134659219)) (lf 169328347742228) (lf 68725987057755) (lf 16577650871)) (node (node (lf 10478164982626875818004) (lf 125356808634426) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 175926223028256) (lf 6913040483) (lf 141304224751841)) (node (lf 1351717) (lf 8560262142083443753096) (lf 16712016101) (lf 3440941))) (node (node (node (lf 13490135177) (lf 3457381) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 119311307415701) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (lf 11585104749883086422042) (lf 105181121531399715726983196) (lf 16980599019)) (node (node (lf 2080595991) (lf 2031811) (lf 2080595991) (lf 2080595991)) (lf 46734143692805) (lf 55531981545509) (lf 3416479)) (node (lf 99517413499013) (lf 6241755205) (lf 16040943843) (lf 3277119))) (node (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622125) (lf 9076798002144061571270) (lf 9445818464107210014896)) (node (node (lf 6715326495144419672198) (lf 116559775957036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100905971869) (lf 140202833862875) (lf 141304224768237)) (node (node (lf 1318945) (lf 16644735060) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 13208364209916567371814) (lf 3293455)) (node (lf 1368201) (lf 1695943) (lf 62129722466349) (lf 3424585))))) (node (node (node (node (node (lf 286739) (lf 3260747) (lf 286739) (lf 286739)) (lf 1450121) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 10330320810210796666888) (lf 16644407340) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298023808194401632412) (lf 140202699612319) (lf 140754468946108)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 7896134315035445444742) (lf 131407277777095) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 129205167038635) (lf 8855446076609906966728) (lf 139104127393965)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 12282388643) (lf 1794139) (lf 1728691)) (node (node (lf 120407194837147) (lf 1695926) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866551) (lf 141302345490641) (lf 9445881521099733975230)) (node (lf 3422855203) (lf 114912455614661) (lf 15638257893) (lf 3522845))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 14430134419) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499317) (lf 53332555767885) (lf 2056315)) (node (node (lf 103914386186381) (lf 125357211287616) (lf 103914386186381) (lf 103914386186381)) (lf 581699) (lf 7181459491) (lf 9482761497348356702400)) (node (lf 55528894341157) (lf 1925325) (lf 16712016073) (lf 3375413))) (node (node (node (lf 9887652997286160605188) (lf 3457383) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228243495) (lf 118761551593620) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 10469629980) (lf 117110136348821) (lf 117110136348821)) (lf 9224227824150620029098) (lf 69825498701915) (lf 17114816699)) (node (node (lf 6375858207) (lf 16644636744) (lf 6375858207) (lf 6375858207)) (lf 117111747322053) (lf 13134568224772871192612) (lf 3178761)) (node (lf 11745419427) (lf 14027432133) (lf 62129722712165) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 62128917192721) (lf 139104127639781)) (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 123709622509769) (lf 811059)) (node (node (lf 1261025489527685128) (lf 109963242962996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356244511) (lf 9371954918370892693662) (lf 69826438225983)) (node (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 40136939708425) (lf 8781695141208057757862) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 8855446076609906933904) (lf 62129856929895)) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (lf 6863008549520194945170) (lf 6376087579) (lf 16712130775)) (node (node (lf 120409073901723) (lf 15302312036) (lf 120409073901723) (lf 120409073901723)) (lf 140200551833759) (lf 1153045214564909264) (lf 141304359002361)) (node (lf 87650737709102135901454371) (lf 119311039013061) (lf 136904835915977) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488486564) (lf 1531274456545771588) (lf 140203773485287)) (node (node (lf 29139004465171) (lf 2031623) (lf 29139004465171) (lf 29139004465171)) (lf 2039989) (lf 53332555702301) (lf 8389615675)) (node (node (lf 846764701413228684) (lf 14362001475) (lf 846764701413228684) (lf 846764701413228684)) (lf 1630403) (lf 15772475619) (lf 3227907)) (node (lf 15369281699) (lf 1925339) (lf 7315742763) (lf 3506485))) (node (node (node (lf 95117487743109) (lf 3391851) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 1540282755446358086) (lf 13577312605488510795824)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 9224227823600260169882) (lf 69825364451415) (lf 2072701)) (node (node (lf 14966595743) (lf 16107044943) (lf 14966595743) (lf 14966595743)) (lf 117111478853765) (lf 1062977070778040484) (lf 3195149)) (node (lf 15503581351) (lf 15906480269) (lf 59930565189677) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (lf 1466419) (lf 136903762043033) (lf 2023651)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705583) (lf 12986944728738600452128) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 16644964464) (lf 123705863938193) (lf 123705863938193)) (lf 57729796874309) (lf 1908841) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 59926672416805) (lf 5704933395) (lf 69826572574767)) (node (node (lf 1812127763) (lf 10200743943) (lf 1812127763) (lf 1812127763)) (lf 169328347856916) (lf 14698569883) (lf 17114783927)) (node (node (lf 981886983952621714) (lf 16912924796) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356162593) (lf 9445746397715736690848) (lf 141304358969569)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 132506789388489) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3375461) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 9372026984762365821102)) (node (node (lf 29138736029701) (lf 10201096216) (lf 29138736029701) (lf 29138736029701)) (lf 34638576050203) (lf 68725718556701) (lf 8255266875)) (node (node (lf 2214846491) (lf 16107044931) (lf 2214846491) (lf 2214846491)) (lf 46734412161093) (lf 1876069) (lf 3293443)) (node (lf 15369347237) (lf 6241787981) (lf 16040960235) (lf 3440955))) (node (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 1540282755446259734) (lf 132507192107217)) (node (node (lf 100615985488019) (lf 12215222316) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021037) (lf 105785658228184424395685918) (lf 208915598884956)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 3211535)) (node (lf 8486322024707295297670) (lf 778319) (lf 62129722662957) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 132506252353737) (lf 132507057627309)) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 136904298930377) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 1491011) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405471) (lf 1585320401323032608) (lf 140204578824383)) (node (lf 8265006124671490523280) (lf 12101532530700077023300) (lf 62129454227529) (lf 3326235))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (lf 11068532857727317475340) (lf 14430150867) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 1491079) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 53332555816989) (lf 17249018103)) (node (node (lf 10478164982626875768844) (lf 131953878499386) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1441187619047604256) (lf 7181475939) (lf 141304224686305)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 15638241481) (lf 3457325))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 118761551708356) (lf 62129856946225)) (node (node (lf 46732801122309) (lf 98966515908636) (lf 46732801122309) (lf 46732801122309)) (lf 105016045559963) (lf 105181121531399715726917660) (lf 16980599003)) (node (node (lf 4228112411) (lf 17046683715) (lf 4228112411) (lf 4228112411)) (lf 55530236715013) (lf 59930162274341) (lf 3449251)) (node (lf 125905692565637) (lf 7315628109) (lf 16040943787) (lf 3309887))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 8191327264458147414166) (lf 8892402629997261095088)) (node (node (lf 7895918115861830975622) (lf 117659287601196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100905906333) (lf 123710025195679) (lf 141304224768189)) (node (node (lf 18144022470681) (lf 123159664394326) (lf 18144022470681) (lf 18144022470681)) (lf 56630687899719) (lf 13208337187768711561254) (lf 3326223)) (node (lf 1908903) (lf 1827023) (lf 68726792429645) (lf 3457353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1908913) (lf 62128917192777) (lf 132507057873125)) (node (node (lf 1433745) (lf 3506545) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 123709622509781) (lf 1007699)) (node (node (lf 10330320810210796666888) (lf 139649520484396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298023808193998979228) (lf 140202699579551) (lf 139105000063164)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 8486430125394151096454) (lf 131407143526599) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 8265082710607389065360) (lf 8855504637150434525356)) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (lf 12282388627) (lf 6376104027) (lf 1126035161941164210)) (node (node (lf 102814874558611) (lf 14228570196) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866543) (lf 141302345490593) (lf 9445881521099197104318)) (node (lf 6644080675) (lf 128107132035271) (lf 136905372803303) (lf 3359011))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (lf 130304812884133) (lf 14698569875) (lf 140203907735783)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 1581239) (lf 68725987057749) (lf 8523849851)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (lf 680003) (lf 15504023779) (lf 3162371)) (node (lf 55528894275589) (lf 1794255) (lf 1925227) (lf 3391797))) (node (node (node (lf 9887797112474236461060) (lf 3506535) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449600047) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 69825498701911) (lf 16846250171)) (node (node (lf 10805829787) (lf 14362001487) (lf 10805829787) (lf 10805829787)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3211529)) (node (lf 12282290339) (lf 15906513101) (lf 68727060930667) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 3539315) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 136904298930391) (lf 679987)) (node (node (lf 1261025489527668744) (lf 116560312827956) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 69823350956091) (lf 9371950412022486253726) (lf 1720444884832075870)) (node (node (lf 53330676293657) (lf 16644866148) (lf 53330676293657) (lf 53330676293657)) (lf 57729796874311) (lf 9076843046387410583718) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1728595) (lf 69826572574827)) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6107586587) (lf 16712130743)) (node (node (lf 120409073868947) (lf 15436529766) (lf 120409073868947) (lf 120409073868947)) (lf 7084410014100092207262) (lf 1013431976446263456) (lf 141304359002353)) (node (lf 11476967587) (lf 128107668906181) (lf 16712016103) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (lf 8707655931444491223180) (lf 1531274456545771540) (lf 140203773485231)) (node (node (lf 46732801122323) (lf 2031751) (lf 46732801122323) (lf 46732801122323)) (lf 2040001) (lf 68725987057693) (lf 8523833451)) (node (node (lf 846763051944411276) (lf 14362894422) (lf 846763051944411276) (lf 846763051944411276)) (lf 1728707) (lf 15504007331) (lf 3252619)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 7449960491) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3441003) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 12617996332616565440534) (lf 13577312605488242360368)) (node (node (lf 47830433718291) (lf 131951865233436) (lf 47830433718291) (lf 47830433718291)) (lf 103916399665325) (lf 69825364418591) (lf 68727732019293)) (node (node (lf 10671579287) (lf 16107823216) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 8707908163813707907236) (lf 3244301)) (node (lf 15503646887) (lf 1062963875027648652) (lf 68726792478765) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 58827831861283) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (lf 3959857203) (lf 123709622493385) (lf 2023635)) (node (node (lf 32437539397651) (lf 16644472884) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705567) (lf 1585320401457348640) (lf 14093884496544365527102)) (node (node (lf 7084274890716363292816) (lf 16913465468) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 44535120437257) (lf 62129454243941) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3342685) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926672416781) (lf 6107619411) (lf 69826438324327)) (node (node (lf 5570224147) (lf 10469212167) (lf 5570224147) (lf 5570224147)) (lf 1387137825643986964) (lf 1126021967331868826) (lf 16577781975)) (node (node (lf 1286173) (lf 17047142526) (lf 1286173) (lf 1286173)) (lf 1441187619047604256) (lf 1153045214162190496) (lf 141304358904033)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 16175145189) (lf 3375405))) (node (node (node (lf 13490004101) (lf 3391845) (lf 13490004101) (lf 13490004101)) (lf 1433647) (lf 119311307530437) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 11585104751532957909034) (lf 68725718491165) (lf 8255135803)) (node (node (lf 4228128799) (lf 16107724912) (lf 4228128799) (lf 4228128799)) (lf 55530505183301) (lf 59930162520133) (lf 3326211)) (node (lf 15369412773) (lf 7315529805) (lf 15906726115) (lf 3522875))) (node (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (lf 16040583343) (lf 122610110881943) (lf 141303419347177)) (node (node (lf 118209782145171) (lf 102266124582956) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021021) (lf 105785658223678075989245982) (lf 1711436586065690716)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 8412634141899923931268) (lf 1892455) (lf 3244303)) (node (lf 1368229) (lf 909391) (lf 68727060930637) (lf 3342663)))) (node (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (lf 96218878664867) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (lf 12282405043) (lf 136903761928345) (lf 2056371)) (node (node (lf 10404369013426501148690) (lf 1597622) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117047) (lf 123710025179345) (lf 140203773386943)) (node (lf 1335331) (lf 12101424440460528091144) (lf 132506789404901) (lf 3391773))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 11068532859376786243596) (lf 14698586323) (lf 110621361578709332567638062)) (node (node (lf 10403111059) (lf 1597575) (lf 10403111059) (lf 10403111059)) (lf 12819292339) (lf 68725718605909) (lf 17249018089)) (node (node (lf 103914654638235) (lf 16644522042) (lf 103914654638235) (lf 103914654638235)) (lf 1441187619047604256) (lf 6778806307) (lf 141303956250849)) (node (lf 55528357404707) (lf 1695949) (lf 136905372803273) (lf 3522861))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 118761551708308) (lf 62129856913457)) (node (node (lf 117108525670547) (lf 12215091228) (lf 117108525670547) (lf 117108525670547)) (lf 105015911211163) (lf 105181121517887267174711324) (lf 16980598971)) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (lf 55531042021381) (lf 13134568226422340206660) (lf 3514795)) (node (lf 1368103) (lf 6241755149) (lf 15772442795) (lf 3350935))) (node (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 9076798002144061571222) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 7084401006900703232156) (lf 140202833862871) (lf 141304224653501)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 98530627489893313900199942) (lf 13208364209916567142438) (lf 3457297)) (node (lf 1450149) (lf 1958095) (lf 68726792429613) (lf 3162443))))) (node (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 1908873) (lf 53331750363153) (lf 139104396091627)) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 119311441764553) (lf 1007667)) (node (node (lf 1261025489527685140) (lf 12215287860) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564735) (lf 8265145767599913156766) (lf 140754468831420)) (node (node (lf 53328528777233) (lf 131956428636256) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 8855378520966094717072) (lf 9298240007368015970476)) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (lf 12550824099) (lf 6241869907) (lf 17114800375)) (node (node (lf 120407060603027) (lf 14362787926) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 141302345441489) (lf 9445881518900173848766)) (node (lf 2886000675) (lf 114912455614601) (lf 132506789404873) (lf 3178789))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 8043744303020015894674) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 15033171975) (lf 29138736029715) (lf 29138736029715)) (lf 1499289) (lf 53332555767837) (lf 8389615723)) (node (node (lf 720662262378037388) (lf 16644571200) (lf 720662262378037388) (lf 720662262378037388)) (lf 811075) (lf 15772459235) (lf 3187075)) (node (lf 10773348923200854310916) (lf 1925327) (lf 7449976939) (lf 3424565))) (node (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 52232641470487) (lf 13577312605488510992432)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224227824150619963546) (lf 53332690001951) (lf 16846119099)) (node (node (lf 10805829783) (lf 15033172047) (lf 10805829783) (lf 10805829783)) (lf 112713432342661) (lf 130307497435301) (lf 3227913)) (node (lf 15503515811) (lf 15906480325) (lf 62129722712109) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 101553901283135817486237712) (lf 139104127639725)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 123709622509721) (lf 1666398938913718322)) (node (node (lf 10805780631) (lf 117659824472116) (lf 10805780631) (lf 10805780631)) (lf 69823350956079) (lf 1843297) (lf 1720444884832075838)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 44535120453641) (lf 9076870068535266164902) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3490139) (lf 11074183301) (lf 11074183301)) (lf 26941055131661) (lf 5839167571) (lf 69826572574823)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 17114783975)) (node (node (lf 837756402579759250) (lf 16107618416) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588483047582) (lf 1153045214564909216) (lf 141304359002337)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 15638257865) (lf 3195179))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488486540) (lf 1531270608053633044) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 2039961) (lf 68725718556749) (lf 8523833435)) (node (node (lf 846764701413179532) (lf 15033172035) (lf 846764701413179532) (lf 846764701413179532)) (lf 1859779) (lf 15772442787) (lf 3260675)) (node (lf 125905692565667) (lf 1679437) (lf 7181459499) (lf 3359035))) (node (node (node (lf 112710479126669) (lf 3539307) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 1540282755446358038) (lf 13577312604388730732592)) (node (node (lf 47830836387863) (lf 16644276252) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021045) (lf 105784551419033653416149022) (lf 1711436586065690716)) (node (node (lf 12819095707) (lf 2031695) (lf 12819095707) (lf 12819095707)) (lf 117111747289221) (lf 1044961022799544484) (lf 3326221)) (node (lf 127005875298467) (lf 663631) (lf 68727060930661) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 10994520702001000833058) (lf 123709085556881) (lf 139104396091597)) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 136904298930389) (lf 2023603)) (node (node (lf 50031738724379) (lf 12483739706) (lf 50031738724379) (lf 50031738724379)) (lf 11732696719070832476190) (lf 12986944728738600452128) (lf 141304358985967)) (node (node (lf 8265006124671624773784) (lf 17047683198) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57729259970569) (lf 57731273498697) (lf 3244315))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (lf 11068532859376786292772) (lf 5839151123) (lf 69826438324271)) (node (node (lf 82814444134824463330082835) (lf 11543085063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387137825643986964) (lf 53332555817045) (lf 16577781943)) (node (node (lf 10477894764999764770828) (lf 123157785346106) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 175926223028272) (lf 1859683) (lf 141304224751857)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 136904835899593) (lf 3391789))) (node (node (node (lf 13490069641) (lf 3424613) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 117112149942421) (lf 1974385)) (node (node (lf 29139004465157) (lf 16644243480) (lf 29139004465157) (lf 29139004465157)) (lf 11585104751532957909018) (lf 105180088500219139439820828) (lf 17114833147)) (node (node (lf 6375612447) (lf 2031683) (lf 6375612447) (lf 6375612447)) (lf 55531042054213) (lf 59930162520101) (lf 3350935)) (node (lf 15369281669) (lf 5436448781) (lf 15906726059) (lf 3244351))) (node (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 119311441649815) (lf 9445818464107210014928)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (lf 139100905971885) (lf 123710025195735) (lf 208915598770268)) (node (node (lf 14966841503) (lf 131955623329876) (lf 14966841503) (lf 14966841503)) (lf 8412670172895966150788) (lf 13208364209916567371846) (lf 3260687)) (node (lf 1450151) (lf 1712335) (lf 68727060930605) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (lf 102816082665643) (lf 132505178546321) (lf 139104127590573)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 9150562459341049888920) (lf 1859795)) (node (node (lf 87421711769747) (lf 13423263816) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309487) (lf 141302345490649) (lf 9445881521099734106334)) (node (lf 2617548835) (lf 12101532526851584983048) (lf 136904835916005) (lf 3440925))) (node (node (node (lf 1122439) (lf 3293535) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 14295916691) (lf 110621361574202983892762670)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 12819292311) (lf 51133398294557) (lf 17249018073)) (node (node (lf 86322065875085) (lf 116561118134336) (lf 86322065875085) (lf 86322065875085)) (lf 175926222913568) (lf 7181492323) (lf 9482770506746634698944)) (node (lf 55528894275619) (lf 1679555) (lf 16712081641) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 3408231) (lf 24740957921293) (lf 24740957921293)) (lf 4228243499) (lf 972894631594852500) (lf 62129856716849)) (node (node (lf 117110136283283) (lf 102265050841116) (lf 117110136283283) (lf 117110136283283)) (lf 138001260044443) (lf 1826911) (lf 17114816747)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3547567)) (node (lf 1324083581831888902) (lf 7315496973) (lf 9224444023324234498218) (lf 3375425))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 9076770979996205891734) (lf 9445818464106941382832)) (node (node (lf 18143619768341) (lf 125355869110316) (lf 18143619768341) (lf 18143619768341)) (lf 9298023808194401697964) (lf 140202833862815) (lf 140754468946156)) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (lf 98531217785703672605851654) (lf 13208364209366475784230) (lf 3490065)) (node (lf 1351817) (lf 1712209) (lf 59930162339885) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2373647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c3c84b5581aa0aca5a9c84f0f960aca0fcc1f905812d4624a8462969f21642af4a57885e0d5c2278a570ab92d3629f8541134d2d2e262844c96931a142264b2586ae2c9240ec44d103a213c45086f2968f0ad45a2c68d08992d0e07584df09052d0637a8abf08992cfe3788a090cdd297e377885994be216252aca550f212cf62f786f08f1f22443c747938b5a1b023afc75f0f251dce3b980809677279c0864b3987c61a0259bc37b166b14e42bb4b33817604ca598c69b0a6a0f8c22d45ab8b561b02128c07704a12cbe20780811016224c3b84b2d8f9e0b52595c7e313312ca62ce856a964f101428d480190020eea4f2c1830671205e4f28816964b14e42ae4b2386ae166c2b24b2181aa2c7e0c68106960b02f45824a37946e158258ec35714812c6e36b8b19932e0b2449a4b1783a615aa58ac49b162716dc3604b118d3216ec2b54b0f81aa113a401c8330ea30eec3a88802961b01dc1294b0b8d362c261b1848708b52c1e13581b104552c160b681329607213c3c84b018d321bfa4ddc9bb0f1d2bfe179822304a116862a286b5070216842c64a1f943e1bc257ec9c3066d2bee2af86830de128963438a2495f3063450986f095ef035415c4821914e208257ac081062e1ddc43a87d895e705ac053808c95e310f42304aef8a8a0da42d0856e95db075c1b8856e95d713dc220847895d305e419c4ae793a22b4a572c43d08b5229645288a70f850a26144808c95c715340f3858c95c31a643904adf86a2290253ec6d714f92b762e0868095b70d8c22d47fd883e02323a3c7470ffa0eea56cc62f09ca1c4a56bc8950e912b5617284b10e512b4e36286f095a327443784acf91222272566c16f025d2a5e2e9865304ea09bc171419b8e0e1c0c3038617152d065e0cb808303352b2e0b884b10a112b26217846e873f0e7c04c839a958f0354159868d089d2b1636882d495871a1c3884ac18c920a2433f4abf913a20664488818957b18d43864abb8d0e1bca55cc7a1011a2ade090832105c91e8610f87a0956b0da42b44451886212f42284ab38c5e1992558c7ff07750bb617682e48f430c7c171475d8eba1e82557c72b0e050ade14a82b6864b0c94193808c955b1cbc555c4fd0d621c8a554c69b08f91d863b087cf05ad2a9e11082e8953f10ec22e431b953e04da18cc31906352a9627287109523059417282e902d22a42551c28501192a8617a870282830b8c0a082ea953f1d6c3cf4a7994f204da54ec5bd0d812a6e34f845c9533104429a4a978db60f3250fc71113fe225a42eca1f10b92a564f0844e95271a9c39586c0952309b40464a8f8a8a15a2546c61f0ad51e7644d879c951728d415c4a898a8a15ba543c6110ad52a1614686190d012a0e34d8704950314ac29a816b032929fe1f386fe94fb19143904a7b8dae1bfa3e2c2b90eb31d643e24a79938e0cfa53bc6e305d529d61c086b508fd1d663ac8a0c94e71b142fe86f094e3134c537c6cb0de529b634286f294d71aa4355838694d31a4c2b54a67903222443cf4a658dae1c0a531c69105c92986423851894bf220c44f4a5d86d215ba0f1c1c9050a078c1044a5b80320d241a583b494b326dc2b0431b8636023252bc8591106206a52ac84f1141294e1338169011929460e5856e8f471d7c3d14a4f902e226c43e47bb91061eea526c87d10ab226c42a4a4b90aa1d6443e866e94931d64423851a948f18643804a45887a1172521c4cd02752906217844e947f1ac423e4a3d83a6082251dc8950f2928e63f087b791361eda3dcc7b90f8d28de344844e8f7322443dc42af866a0abc51ac9a30fc128ce44a87ae946313ec25a4a2f8d3e15ba4e3c9c70f3928b620d83b694570da42b4869f08b528a620d8534944f10fc06148579122215a512ca05066d288e354859f0d8128860b88130943f229c43d4a1d81020eec3b988950ffd286e3f4833e94331a7c22a856e942f16c43604a15892e1172509c9c3067d28463f3884d909e2132507c5151132226c4234a0d8fc20cfa505c43b08fd28264e0887c940f27fc43d4a058e1e27be4f788a490c322444304a038b7215aa500c11105ad27fe45388a493fb218444888aa93f71b7435249f9887e1a924fbc5450b4616224fac16d017a03e24f9c8ab104b224441249f1887a1a924f7c8a70fbd27b63af87cc93d710ec23c49e98ce614c24f3c7c513cb226c3c649e38bc21bc24f0c9cf0f95277e26986f2910f221c34749dd8102013c3b888930ec51dee03682528eaf02043ab877a93b7133428a49d983860ac24eac5b113a9275e1a8844e935b26b422649d58c2a15aa4e9c18d067127463ad889c939f1d7440e49cd852a0aca4e5c5bf0d0106b6129824f035a08aa4e2c18d138927264e18338938f226c3f049c586721bcc4e1c7e11383226c44c49bf884214c24dec8a710b926ee44887e28edb00140408749112a1dca08ac13b0272019c08a876d0e9b00143a5c74d0e9526e62af89b78f9226d6441885893670a5415849b18882120a3f4c75f0fd126be164891e863b0c7419182fc935b1f844d5c89b102d26a604180850659269e00283bb0e96223c400475b8eb61f1a4d2c421052219fa3aac0050eae1d524d1c89b0f891efe04082830ee2224c3df49a183260644046499f8806132c28d499d8976138428a499b86d2116a4ccc27f066d) (q (ReplayFast.packedGroup 6 0x11e2442c84d11092f6606884c708992f5e2a2859f0ad52f563688bca97a72a944934bd18b0e1634139865293e71c344f9846a979f12dc2618806979b1b44186833713de2f2a200c40708022f1a5e5c62f0e1d0dfe3a987f306fd2f2629c857a962712445894b798c321c1a558c00d15612bfe4b88b7915fd2f1e27184e914392f16219844c978712443604bc190ee18ea201c40314392efe23d847d008a1104221801706992e8600287b304312de638187070db21b6c311800c969b1aa42d54aff8e061c1c36c86db0c462ac256ac3071573137c3914ab1802e005441f4a7793760432531c6a90e6e28c62d286c092b313340c4813892ab0bc40368248929b1a6c22e491d88421cd429a48bf84f6179450e48bd88421cd4340477b85e21dea453c7571085226e1108bb1002d22561548ba10029224e21f845a91231b9c25a488f8dce04b427b84b48d6b11ec23e86b5070922362a386a491170a841918a7691130aa415383c891070a5c14c874c91030a8419186e305c521d602880ac825710f4373812b146121be34b8a6290db0484170486b8dee1bc426084d50d8e2002434c2a705d1218e35184608b17162c349858e909f04b41e448418d460a9c3d3c34908c1071e3a2874d0f4e20042fd81c681170bc455c4087810e022a00cc8c9003120fe466883e906f22ec41b47dd918a1f72213c6db15fd0f3645f83cc869701141a543f987f2109a1c3c3f9070d0e0e1fc8382870b0fe41c2437f87e20dfa1bec3f106f90dfe1a1837e86fb0d0c1be43cd917a0f3200bc0170799003600683cc802b00541e6401992aa006241fc959003120de48e80188fbb253400c43c9879200621a5c34b00310d361a68018877f0efc00c4349869200621a7c34f00311e6e3ee879a8f131f743c4476f8fba1dba1ddc841077502064208080800b21040024831908220fa3a7c8750e9d10e644784388f57223c3d54785911e1e123f9c88f0fe520be44a8ab08e9322543a4482d912a20c23b5c8950ed51dc644987708fd7224c41b47bd8fd61ef2404c89110111fe644887f8900b226c402477f91361dfa3e8c89b0fa11df6427877c8eeb213c3ba4829909e20a204fc883013d204e44188809023220c43147fb91061fea3d2c8a70f4906ae45381aa816f229c05b468f911a1a3a404c88b0d1d2016444868e8ba321b42e847a590d217423c0c86f0ba11dfe43585d0895f20b4257477d905e12ba21cc81108711de6409843887c320241f043bb900a0eea0d5c7a5035502de3c080b6813f1df404f47758efe027a040c77901011dc63b880808ea71dd404040058ea600123a7c74f00092ae61508ab88f5f0fd43d74a97868e2d320cdc34903350ff61fe8a9695231b9c56a408b81162a424eec03713b915b62d1856c95ff10f425a4af38c1e2bfa3d0c2a10f41077e01d81de83c300ec0f04439868a10e231ec3f50c79103e1f7840e86bf0d041af463b87ea18ea31fc3f50c7d13d61f984f489df0fcc27744f187e613c21b0c34106c1013e01b804e86ff00f41bf437d807a0df2206c3ef081913ce1f984f281e300e40784a6b87fa2de21fdc3fb15e5109e1a58a6a86e70d241b9405b807e016a1fbc3f7084d10ae1fb842a884b0fdc212442987ee10a2211c3f7084503ee02080fa81f3010407c465187fa19420f9c04303e514261fd8508888f0d34223437586920dd2329c3fd0ca515461a785508a1b0fec286450787f6141a285c3fb0a150e1e1a5838687070d2c1c1465587fa19521c2c34b07092dde1378b7695970fec56549f5808227d25dec41d01192eee31785390af12ee627e852e8eef1ddc0404ad7800a2b5c3c14b7f89a62dfa544c5a315111d263a48004976f22944e647d58fd61f52529c2d70f861f3e45387ce814f029c5294aa385162a8a5dac4fd0836122c2954887914e221a143c28f050e02325d9c22105c52ec637282e2975f0a2c046487382361d2e002874b0f2d1ffe20e852c8f5f0eec31d87ff112a21ca3cac8950f2a1ebc08d800304312eb6217897e97572d141594ba98de6274415c48cf8082010c46786b305812e9e27e8728974b0a841788ba097470a845d0c6e504460b8a5cfc6430e412e7630a8572965b229c1058b2c973713b42758a1c9733192c3904b7f81b22dfa570c6290cd912061fd83f70a6511ee23d869509011dde43a877685cf19145708b6c85c30b9c34e82e0972f186c33e437786920dda5cac5a70c8a19fa5c9c0570159182632186090cf92aa635884fd09162aa439147cd8fd61f341584b918d8a1bca5c7c1d3151115b60e985450ad92e36217844c8f8f1b143e34b8b86520cac0464727818a0aca392c7270d221c925becb7d0ac52e263028b878a8e15aa5c2c42f08e12e0e202866e970316cc2b44b7f8f8e0aca567c54516d91f1e3e38acf0de52df61a883b896f703ac26f847c96f315142a3865496ef176c1144b7583ae15aa5b9c1c9044209225b8c221036d2dbe21a84e108d51fbe36287108e8b224c3a280048ecf223c3f7449d911e1d9a02cc49d0b8601641dc4b6d8d5e19142c34b6b8d5e15343524a498c2e1bfa44cca4911312da606c842f16cf0acc5b2c9e108992d8e2308463087612825b0c4cd0de5201e40383ba93cf279c0814b5f83ba0b025aec10b13760cfa5adc22905d52d6606a8b578f2204325a9c1050f23) (ReplayFast.packedGroup 6 0x31664ff8c5880b7021402d4d258fde348e4f789d29a431dcc45187491a3f27b468ec1bf056122fe14085f5117d346e27687ee9a07340c1594d1989fa11e423d869b088603e40b987229a2f10ec24486ab1a2b05d422e4d138e7a319a688c8a910aa1572684c4bd14392dbe3648b6f1a121bca687c6c90de534362fa86f69a171bcc37883db09722002518c6a9146133a63178ce89a1327044114d0789ce138450e481b9022206a4f3c9e705713416067818316772cec15c4d03818a1172680c2b9056233fe0698882953b126454e4cfd8ee61d4c3a48883018e0aca5b2c0d516ca228c44e89ed10322eaa5b2c0d515761bcc5aa868516c933ee1b48aef08c606e406282b899f310d4275862f06f627ca67bc30f06222872679c5e519e533d613d88bf143a33ce36386f099e30a0413d80ef15e933be319862d1439283e50786f293770ce44dd810a8457074403982530492175c11549db830a276a2c7c5ad0b1d33b664088a08dd30f041e1854d0dd21a9265cccb9108d33ae2f7859b167d33a65e589fd0af92cd62ca862f16692eee2ca8bba99cf18bc59b4ce593460ae2671c4e509ce2bd2655c5bd195533861a8855c99bf0a8c35b81ef058105d623f847902ea02e407c4cbb9976274a508ca110a3133165eb8cc50ad133763b8876900c9336e202851899b3211442889ff0fd21c4c32e833c99af0a0419f4cd38c3e334a64bc33d192e19aa503c30f0c6609ec5038712999b1b346664cd5885e11aa669c1d317ad3346187827b06792216205818f0502221428c4ccf8876116a666c6cf1439332e34485768807102c2014cc984be2bd233bc5b10ad20f8c340867704d21952535c6810cee09a45354cc794fe331601983729987033c3c8c791020d33061bd8576997f1c7c39084df060e146465eca1106791fc61af87550fe132ee51a82b28b571aa424c85aa997326ac22648ab86521942432c57710ca218441488ab08d61a146354bc38d562f0a65bc42f089a32d623589ab104532ce4d18b549963060c2268817902e041a657c8870f8532b62378bdf020d32ae24d86c099531ce4633419b8c221c040cd86990ad1329e3958720994b1ce43814a1b943620aa3c9c6a90f25328e64b833e994315142c64c9f81d6137c35a4c9d963625b2543c5b5150d326e48b86cb126506060c08338993327841594b59831a2d6219dc33b0cde325e40987e4992b09fc2fb833b13861bc2649c339146a3042648c6ab091227aa53bc27104e61c82209c41307d909ae06987c5067e007c53b41b184d606c2647c0d3190a04343c689a313560ad40128b0e991b071415a4c85803e00846424bb3854e2eca114c2a9024a0b920d8c1b104510a26148828899171cf436085a50b7a0e123fdc2c9126519661ab853906f6295c5208815103626f43fd85770cb20e6a336c7df0fc61f944de878f102615dc086838f0cd932263f08c87934626ac5634c85952a0ad2641c40d0cd13206581884d020e2dec28a4c7f88b6117463ec03106e92ef6297853509fe2ef263dc4f90a5d31e621a8437134d31de15182a5069131d607780ed0ed92e5e1478419172d31c61b48c710add31ce27e89ea973f1b9439a83230d662e7a638c69f08bd284e50986f698df2b4c504ca090ccd31b64da889f0de131ae272870c98d31bc4504866498cf1aac24686c098cb1cf420d849b0a691e6e16a82d70b96046c3cd8806889710c425e844b0de5318e399848d1771318626f846a940f281c3364c5f81ea110c53a4c5d8d4e1ccc58a417b822605ec09c49c5898a2712225c89d1032112a61fc735187d316e219844e98b3137c3f7415386160ce40a982d68f5f09743d74c578a7e221a627c6430dbe1c7a438c8010a7a1d32301c4fd189d0eee30183bb10e131560c5833e9007200c26b46ef899e17d43774c5397e6306450e4c5183162fc2627c48b0a5d313622086a4989701340864c49836a0922623c82108e131160c58752988715242b84c418536221a61fc4fd137e2e2c3924c3d8d0a1b4c36a8c3b87b2201a61cc17f067130de2e68218986b06743a645f180ee0fb22adc5f10bc6156c4038755086603242274c3389be1c424b6c6110dfd0066308861d12da005c0068015003130c620d8530985f220c4004c2d83160432615c7b1043530a60c48338984f0f6460e4c25807200dc0854c23909a1462610c34d069e1a9260fc3ef07e614621ecc44d07b2113a60ec7511066136a60dcc1309dd30661a28341089d305e0bf830b0671305630f870482c305fc0b08106982710c4252844c982303544e64c0f89ca03c256bcad701e130361fa83f30e19302e1a28347110d0c5636884e906290c4e36883130c661c3a604c0d517d9301e2f086fe97ab0c345ea4885910a19b2602c5190cbe1c4a601c5e30a76157a600c0eb020d2e0621884b708990c5618a871086cb0d945c04bff92e21c1c38186070c2e1b6c5584bfd90aa14dc2af4bfb8db2182c3824bf98e5e26225fbc30d13c92cce0a78b3302952fb64e6830d17d92fd635386ad12692fce01c803702112fc63ac89cc97df27340c68bed946a0ce25edcbdb08fd2fae27480f097d30c3c188875297cf1b441868aa497cb174c3284be3817203ea474c18d030623a2491c923002e003400a883697c310bc58f846f17bf20843c54bdd949a199a5edc0f70a12))) (q (q (ReplayFast.packedGroup 6 0x265c4c48735132537d60a4814d014201e26f9c9a3138237c655d82b281af035c4414def85f6187c36d8704954f0bc409486e711122a9a5e2c4991335109606a844c819303245e243ab8b6215cc53486810d820f8c1d584248cf319fc1f286789bdb0e142414deb88c22d8c6f4c5b31b3d379e58d87029bcb07044414de38c0a190c33e4de18c2e248a6efc129029537762fe81c315ce0ae26ecc07304a51d860888760968f26ac5a342b78bfa070c15b48698dca21a215bc6cb056e274437a4bb1843e09222ebc6e702520b92262c5d71761069e18689170dba24cc37286e712461a6c0d384c5124a0d8c6ec845a9bb707140e341a7861a245c36e8933034e13940c686c3141d376624c8930834f0c3448b86dd0dca1b9c491870906621a642878927034e24ac1b2873f162624c20d3c9271262124418689170dba24cc37286e7124637640c683cf124222e448d8311061e1b0c348869b0de6283c44b88a31142137c27187e9109a11e428d8379070224b40d3809d1a5137662628b0b12491e1e3bb878701e1324615086b90876282c6488bdb00822b2c37389f105d606d458b4dd78d8a354456986f30bf612e450e4cff9346270415c82b119fe365a502ca0506713756153854d03922dc268ac43b1a29374e05182089ba304a40a64b69898e2da26e7c5bf0d8136ae09488909b3f1a7c2b44cc597ea1b0256fc0d115bd322e3548cc48cef184c33b43f987f2322a6b3c43b1acd35c602180450b1533d61408cf48cdb16643364d4787de35c2683cc1f1a8d10061f9840099c70fcc6714cef87ea33ba201c3ef080532161f98d0698eb00e463a4bbd81b632125cdc3f3173512062408bbc978f0fcc5e34b178d3e36aa2cec59d162d08ae005822a99f31b3c67c4c79868a31e232cc5990cb12f6e35c8bda91370a9c44d42ed8b460bb2673c59519cd34ee30d8d3a85cf1abc1734c8b808a322a225c6c9089521061548840964b165c5924d398d6234e2594c545165132ae39e8caa8b1f1aa42c743658c260d92447c443111d021e04180869ad71ab46b54cb18d72367a00cc60b00312c4e3558b12956325c455843f9808a0fe21c3c045070d0e160228384927b34cc49e4adf89a632c2523c9ab15bd217639b8a468afb21742be481b8a7210bc1bd83570af6206c2274dcd8d2616dc52e469784460ba231ec5eb0c79050634886970281372e0c6827f1425016e02d82089b9310142cc839a9b8f274437b4dc586b607142b0490f921636944874dc392be36944be4d718cc235c26e0c979087626026dfc5390b2e157a6dec59906f6332e41089bd199611c26ddc2a5107d36e64c88db783da1adc6504db591621f545624db381c220fa6d8c7cf1589350606a8d408753120c1d4847c9b5f16ec2b44ca18b4632826d6c1d706e215ca662c5450b0e2f441e185d319890e0e02283829b57116c22e803101720d3a6d4c1c30be635d26d3c5ef125617842fb8bd703a623ca6d2c5990c5e21926d1c54d03ce16226b6c2791ad92f262cb8bc89b4310fc2304d9f888603d42414d9d880e063c28d4d9b880e14626ccc2f1024a05326cbcd511a1536562728aa50d0a11aa6c9cacb09051486290851d01590cee0c684050675363e1b88d8e91330dbc01a4185880a061426688989aef05b44454c6d8bde31b46bb4d919092336a6c7caed01c21a7c2304d8d887e02e42304d8b90ba199a6c4c5e10ad1361e2fb8ad29b0b0ffc02383b282db02f40b641a78a7226f43628a1d0ea617a431a87a50f5615fc0d381de9b070c3c31c870e9b031784335442987ca10a21bbc37707ce1a0265cc189098e32e26bfc5e115a535f631785950bde31ba6bdc0d109a620726bcc3e706ed25064a0827f11f5251649f827f11f1250e4a2827f120123fe4a1827f11fd21662f788591aef17bc6bac5390b2a157a65cccb90a2935ce29c85950af135c62018d6f8cbe1e926b6c7770f32287408d86d305ad35ae35986b9132e13944c0416d82da03ea6b4c0d300960432109c80104261d4a6b3c48508b9359627c86e10e45358e01483769ac30a8c1a54d5f89ca06246aec6c5099a283a5b0c6c516c10bb62a281d703960d2c2c6429f853e0bb2432c37b09ca2194341868913e5356e21d848518fd35664b8860b0c3a2ac26abc9710c2e181c5584c4d84da09c40db49b18dc21ac4626448f87921f741a580410d6226c207cc3cd002a005c1a6834b0fba13f4358848308f2123c07c42ab802e0aaa6aac445017612d26a9c015001a039a155c015001a0f341558c20945312545144d518d8e17a43784d4f889e1a242ae4d4d8976138c28a48718a7621c23a5c4ab0e9604725a7cb4f14e5343e2608d0e9a97070c2fe82b11a931a1c3784a5988ba116c062835114b20ae26a3c25b0a36145404e81630ea5351627e86b108f1350e12e82590af135061ab844e94fb1cb43578a7c819706fc0e288830e92032c1594d3f837e1d32141c1c3050534f630b87049a770a345864b178a8a185458b47fd972a02643fe4acf8b3a2b3a69cc4fd0e6a1c7a04cc6450d5e1c7c0bb8720812b026404a85189a6f048c25a4d3580ae0eca44cc8990ded34ce16489169a6327b467e4d2f837633f2696c43b09121172695c6c70bda1bc2694c18d067d349e35387330d812d2e2628b6490b321645694a6d938226ac2628a6d1695) (ReplayFast.packedGroup 6 0x261e3988733130d1c06179870081f3003407c4ca78dae329a572c5710c4218345728ab083df07bc2c64e3d911a0db2504ca090de138ee16388d69c7316b42e183849c6f1b6436d836c977f10ec5df4e358c360932719c417156138c66b28ab09c5f1b7c5584e2d8dae1cbc38f4e2b8b5219142c54e2985f6268431283e50a6136ce06e8db29c4f183c5584e259b56248a35fc6bf05610b1616289469c47188c5584e218c1615c270fc6131561387611488369c3717842fb856b03a6240a70cc4b9038d385e1ed83ba9ac3168c2a28aed1ac21a9270ac72d0e05384e19182a1058135860f68d611941347e68f88a296872d0c66d4e11829205340b380a10331383e17a82e4961310ec5844d61854a3582706c48506da333a705c495153114ce24585328fbb003400a80170fb90db61b8836d1c130f3400a80170691381e30e8a7a9c0b0db431085729c07190c5584e0194ca20fa6ffc6451a7137663978dd89beb226c1584dd98dae13f421d84851ace28fc52587030a5e02e40a280e69a7f34fc6cb4dd58dc60a843524dbb854636ea6e9c36d08c1370e1b580e108c5367e396896c88f3123423c4d798082011423f4d5395661c8c39085051a9f192404644819342120268cc27f1a51337e1cb855e88f313f423c4cc5831a284419c4c918bc215aa63ec3691b3e2f12626c5ad18cd30fe0e08d2e977f0bec3828a4b08b6188c1ba498f99e6314a0b7c43b131d016602c816e971701646a940f980b203e2155c05905551ff602c87fc833701640cd428980b20a225bdc059187d003602c800c802b016400a4b1780b22efa00bc059002d029e02c80a6956701645c5432580b20c92143c059050d022e02c808a811b016404649a180b226824f1c89d13c526e64dc82b094eb1b8c1538b6a94cb03841b78462912b01645d18895001a3082014cd51037e071a013c1d1041200a4013846294bf15141b686a50dca1b9c558497183da16bc2458c5f07022bac2c6854b0a9a2ac44b8883e93c327846a0426785ea099a526c10716f6336a525c45b00621172501c45b08ba29fc63e475984fe1d645aa47c78f8e0ac24c7c4871335262e36c86db156126162208daa930716c468941af8bc206ba4b8c36708220eba4b0cd2d01ba038441b834b192116864c8898112c616844c6495f8a2a0f4c28c49438f0a03c2489c9951206264c36e86190e09244618683389217153434f848714ea24060208b1691ff26442df898e80b301644b848f7964a293433248d590aa36a2434c7ab17d11ee617987048d7f06fc67e418f831e335a35ec27f0bee31ba35dc37b08d5162625488be8927321c4544455824a0bc40a440d781ae0ae2211c63507750fae17a8706878f07ec16043c583a237621dec1d10056094a1dcc6b11a310cee52f8b24848f09f450e41b38f7208da0d7c89d15a5002e00582c9059a2462005c7fb0b12299400582f50dba1aec381400b8dba0bd4005870480f31524501400b8dba0bd4652800b00b30f141e383bd0592248a005c2a70dba0bd432b8331035e313411382e310d204842a786a5079605bc38482cb0016004c2f0860b0366111c6bc807905920cbc0428429125623dc2e1805909220ee203cc7090662002c03c41b3866206bc626860b044e0bd44348121054e1b74171854f0d4a0f2c0b7870900161c0c0d9807980f20214164832e836710ec1c38657036610a421180570152170c24c8247076906ce21d838702de0cc400586bd06ea091c22a85c3076e0b3c02b8198835f05bc38482f50dba0b2c15383c10e061ce438285e10c3a0fac1f383e50d7a1a940d981af036a0b8c174812115960cec35f845a86770c1c1988901070a23dc47f898b1306257c6628599067611e424988d49203004400580130b860164074814f0332029c6e948f7866224042ca862f121609fc4a288f7164a215c43f88fd080a2aca485c5950cce21f442a890b150623e459288f692172434592890a92032404489894312ea26144b081c31646166c2028a4a921f09fc54146bd8e120cc416582c9059e1af435f83b908760e1c1d78cc5125a243c13f894111fa369447b490f99be243c4884cdf8c5e2a0c4794cc59316370c4c143b9854e002c00980e9088e053c0a6808703322b2c4fa80a308f60ee41c24c4d82de0bd436e82cb054e002c009801702520ba46fa81b513e20b3c0744aaf8dba0bd45574a658ff60b2417a8a6512692a0e2f98a8297bb125c6624a839b5216545ee4a038396280a2c4c6570a9a1aa40f385ad0b120b2449986a90a9a0a9c36e82f50d4a2abc17a86dd054e0ff45414baf893612341c14b73866e270c5394afb82be041a553c12102952a8e4d588551a9d226e3e4875b136a227457d410f8026337c08780fa8bbf0d5c48f4457913a1a2c42b855e8443079c6ea416f844200440058aa705e205bc44d82e100ee04840088aa316e50c664c689930bde2652133c6dd0e05091e22b814e82df00441238dff014e099c18c816f175d0c66178814a848f0884008800b154e0bc4153807700da005c18c83250a9e21a4372816f01160cbc6268275048e177a6ffc2210022002c55382f1054e07245b9895500ee005c2a78869189a05bc0464bd397a624a222fc36b01c2117a6a4cd49056537f606781830f8929963958a649bf7240c39989049bf324d439989289bef)) (q (ReplayFast.packedGroup 6 0x22da3bfc0d513462eac57b84c711da236439b896d038623aa25bc311031a035425b87e10f1a211c0c78d1911662c7c60f8be911b21e143c144b781aa2eac26382b480ff3aa40c680d51d3a01fc45888a9115e27b43af89ab105221344598b1f021a0d144d5818d01aa2eac25b8b5480ff089c754818d181234cc03f86dd0592156a03fcaa506220c1c1138ea9031a302469980d51d3a01fc3bf87e10f1a211c0c788b3163e307c45bcbe90f0a0ad43c1cc8b098e2faa3bfc6dd01aa268c4d58bab16aa2bdc1a28b81098e130c14986870d161a3438288b511c60b8c58785e10416009444186658efe200203fcaa5061e0c4418382271d5206346048d330dba0354114807f0fc21e34423887d1a52063c68c810d183e09dc64b8059112a20dc00d8e8700e63a6c4ee892b04a6101466d859b0bc21c2c332407f9d52063406a8e9d134626ac5d5807f16aa2bdc1a284c31a32070c3ef87e30fce20843c7884d11662c7c3c1810c8ab73a1449742b58592237204ac40b012a1c2c6c0870480ff2a9418382271d5206346048d3300fe22e444a88b680ff089c754818d181234cc55283070dba08a474e89ab068a03542ad807f011e325c02c8c0f112a20dc00d8073056a06e457989230252383c0a586a3033205ac6d542b593562e044d186dd168e0ad426182930d0e1a2c441870505c620042f0820b0eff18b43bf455b831a302469983070dba08a406a89ab17020c3c1888c9700b23a2444a883700363a1c49581bf124226ac187831117d21dcc519855b042e1d3466684c30191225636e8c0f00b21ab41508ba51c1e04a444a4e8993562e044d186dd168e0ad426182930d0e1a2c3828cef05c630342f0820b0efe287264bc2c911e52a967548e9d031a035419c8cbb0fbe1f843f186870d1a0a5c14c89ff134626ac3c78aa50e222c3c57b834511662c7c274802515ad14466778e8b1d1209ec2888c969d4f3a747534ea99d3a3a9c1134ccd999a2874677853b0efd3a9e16488d0981f188c3824b4793462d1a113c979044e3a744c488d716962652469c6b703da27da25bc4c311a5089e74e88d7131225e40c68c09127a1b7460784c7098612dc47782f51cc2263411381c31d4e240a11dc7df13fe2b0a113c989031a302449e86dd11de0bd4730898d01aa232c4ab896f05721f143e587c90eb62c0c3dd87e3021a06044e98097060e0c3c1148931143a0a84753822705c6240c41f820b0bd6006c66e823a980b1e2c3c789ff0fc621246024ea78dba0bd472a4e8386ba2c3a72dc68d052e0a646a08c3f8e921d940274c0f9d3a235c4c4897901aa06344658bab0fc21e34423818113a60cfc58f85151a0e13943c28beb81e2252614c8e8291a7234c3c148c1987e340231bc8c109ba20cc3a886cd0e221c3c27486370eed1e0e346829705322c3c01087490e8a1e0c3f6835f072a0e2c28c8e5b17d5234e346829705323504587835d0e921d943c1804f00f6303c04a48c18d9e138c3884345868a0d044a48b0f11a522ce01c88c1164222ca752c797023932660668c9918b52b8e2d68ae282fb05f40654ea38d0a0f646664e218a8e3882646c92d125e249c6d2891e81971dcc3a980cb01ad2b2e0dd8748928b2b2c175493f927e0bd417d8d33128a2f3254ac807003e1d5206dc0db06ba2a546464e83819a3a0a646c0db191932f613f8cbd164d316e0668c5a9d430fd41f987129d3f07441044e9d859e3a6274bc1d71d2d3a6e0e881c9106d3a66163893097630a145d84e97839620da74ac88303760ac2749c2a90d493a4602c82f10d461a6c21e843f069a0b8c53282230019217642e892e8c4b0f9c3124e8f8fbe27fc5e9454d8a9a3a3615389fa8313062426689c89d1733bc666870e9d131c4c38886cf19dd3016602833c96f30bec5bc46978552049434b80149d0f1b7417a8c149d0b1cdc3814e8388662d9a0cdc7370b62066a4e4c9c9172100b601683749c9f0aa47274e6b8c3e1c0204dc09b1cd53a0602c883e9cff0c3448b4d938886364c0614e4f8886393a73ec6cb1cc939ee66d8962921f18bc4874e7986d216ec1da4b7596ea0dcc2b44e77920639d617987029cdf17047374e65852a39924dcc6870d0626e263fc43d18fd39ce19c87df0fc227fc4d18ac3056139c64418d969cdf107c1db44b382be11ba223c4b3088d39b64af899d143939ae04e85189cd328d44884e678516023212cc2590afd1e9e1a687a681b3134c06c4e65995e26ca380c6dd0e0127be49e8be713de2442731cbed12792eae4d189ab1755398638287030c221d0269ec039007a11ca113c2f50dba383c1718129044e005c3818d3d0e81397e13e833e9887187c6214d9b85f6379a0c3c1871b3539761798c1483030c440c04e5b89ca33521bfc3f106fd39664ff8821068636544a54e57807200f45c288c281af035c1584e558e061c1430c87409917139472a4a35946a26ca2cfc59f191539562178e4c81b303643628b7f0d1a20720f8c1f1156e02320f8c6b703e20c7c1604e539aae1c120f7c54d03dd03960718a9e81bf037c0728c209ca306fc3a442bd857a26c2727c1250185393606c8cb89c97193c1948728912b0f3444a4e4994960d2a5cac41f17292e6636f8b989c8f1b8428087289c8b1b8c1144e43874a0e12720c6e10a021c7a546c1d3151938fe310860d1561) (ReplayFast.packedGroup 6 0x1fdc3c382c9059e234406a8ca9125e249c47988b304fe1c04699891f04ce2c5446e8693030637f419f81b90fc2291c2b747f78c3e2c0454647019a121e1c1f7873905920b3c468892f0c5e0354459827f1a66099c46e81830eb20cfc345866c87df3a9c164892f0f0e342428783ee89271c3c1a8849287df24cc49088b9123622921cdc67706e6126c0ff8a2c8053335c68480290e721e1c1f785bf059232a41cd82031d4e18e606a8927163a207c4f68c1115ee34cc0e188f307ab1864380439b9a1200a41f785bf19520b241678787089215d41c3839b123e0e7e2df873910b10e6e1ab88d101aa321c42f88230fee395c1ab85970a72246c493837b14ae1aec2bb839f073618d431c83d517350fbe3c3802911ee0fbc16482039a121ce448f849b04050fbe68482c91d4e0fbc65485ad12590fbe1ab8c8711521f8406a82ad125e2484493859b163a207c4f68b5507de1a1c34583370e1e196c52b48f79a1200a43c388f7059229fc65485c3123d29fe68482c914fe14e439c891f0b86126c36086911afa34cc368829518221f0c4ff888717aa2eb26bec92f121e39d447948f79a1200a43c38ea705920d5c64388a90f1a217c39c892f17aa34cc13380d50b2e24bc46e862f121e2cd40c188f3021a1c041c785e111ed29fe16788d091cf099c47348178306034440b8b1c90b3126c20d8a2d19560ebc3488a7f1ac500a60148cd687eb1b14695882f10021dfc3e1875b13fe1f8c6c18c69067100ee5f58359190d00a63fd88590b7e34243c380291a26342475382c90076247c24d873d04072d34496403b86ae321c4118e5716ca12f436283f501aa246c4938ddb148100a62df8d091a260b242ba8ea70b7e342439e8449070e00a424d820280531b141fa8029123e2d9425e80d510362c7401d891b1bb5316e6998295195e3042014cb65097a1b141fa853901aa37744ae88c31296165c1ab802886ef0b2c483420388360ebc516820300aa0dda452c80f042f1b1410b8bcb114a304242cc859164b0b2449740299bb62b1c62d87c90eb626d444e8b251b8a00a42b048598596216466bc2c91255085e06a86c50c5e2f2c45888a90fd227046f98337042e0ce242cc7fb1d4e0b2442c4c6982fe384242cc5ef0d8a2b4c44b88a3113a27fc3f489ed10ae30341f7870f066e0ce4319865d050205fc5d4890715ee07140df88b919f90fbe1878311120e22e448d8af716aa07140df819f910633f46228cd682fb1fa44f6833706720a0413d817c823f165431785ef0d8a2b4c42c8d7d18d2225c140827b07de26f44ff8bbb0e1e00ec0cf811e9d771eac0ef4eb98c5e19b24fecbcb13fa339a2cfc59f14453ade44b88a3104227fc3f486bb1b061c3c19c863503162e6a33bc3c30ced2d7e5af857e9bb7207c40c89ed113a2d5457b8ad314e6354414b82991bb527ce3f48eb487eb259421783f107ea0fcc4f94eb5867205e46324c4582fe3112759c1c519f92ea61a083470ab91bbe4d0814a8b3f2ebc2cf42178dde12f413d817f042d203e31786c5061a0c3c188880f05022fa42288eb3042f22fc1408773146609fc67a882f112e228c29f87a513da085c14b8b5488a3035425e84511751203e4078eb3899e2d92407c0d5101e062c579c33f0fc209ac4e4480f86220c3c579862f0d8a2fa43ab880f08a233dc2f28cf318de227c2cc88131d631034335445181aa12f437988a3113a27b440c8b5508a23abe01288828d2f1a5c3728014963f2d9426780d5190e0d644e44a5594aa041a4e4c9c119e62c7a4e1c183139121a64e189de823f21a40ef40f381e6047c0614ead81261efa755cd570dfd3a7639d8e9c83b31cec2da8611160215a20e6c1d9039a20fa516c5c114593aa6378889d10ae2c944c646bb885e1aea74ec61116022a1a74dc4bd0de5206e2cb881a848f09e412347d18d8a1f444e08ac504621bc2708c18b0ee511160928e111b32030c03b869b088a1a5a4e3c18d01a2131c4e34e8b909a307a743c2cb1ca534263848331089234223c3c2cb1b0100e601c87868887110c07a847c9bc3394c48a4c278b6a26325a4c8a709dd1c1e6138b488ab7156c49786db0db237843834d099a120b2c7434353868200846778353009d1c1e49787370e0d217642e88f29d13007466e49c7867e271c09c4e879ca63422742c25d0f7d394e16189309bcb1b744c28e529a13089c6848d818592241a684c2271229251e2e18bc2844f089c4758227128d333631688009233187438248eb85922462123cd2b048d089e11388ea992f06fc0e28c8b838e220c0638cba97d727046958b1e968f1b143ef87e113fe27046f9870f15a612f426786350776071458f49c989a62722595c08b051e1dea476c00301e1089e11388ed096d2c7e4d18df3056612f46174af38d8a035457b87c50eb6062c44e8b910dde33cc68448ed844e23b47538b4b0ff518de3f3884d0fbe27fc4af86370a292a96164892491db01fc475c9250592089a45bc4310866046a459cc11061a1d6c595478387b212a426d466581aa1e744d18bab026e2d5457b84bf09a2008c343868b052e0a64382874d0bc219923bfcb551bca2bda03fc07f044e12de16489288497183c111824a80ff089c74e8ea901aa06346048d330dba2a94188807f05e60bd425b877f0fc21e34423833f11662c7c0868c1f012e)))) (q (q (ReplayFast.packedGroup 6 0x39726a9c73b12d933a639d8a030dfe10f46ab4c3b8c5e16642bb4c1b8d2a296252fca5f07092f560e08d2b0466200419b8883100a1f825d6c70b0aed203e753880e954f1b447324a318ba62f5a459c7391165285e39c8b150d2a2f124c1c69b0dca1b9c469c36d08b522ce1de869112d91e6e01681468f2b1b9417547818e7a28c235bc9c11afe29a2332c43b1ace1aac6548e3902e90ef639e8a168737291439d8d57129a1bfa197c66f07fe14aa16ec3950cdd09b61bd859919d1094e356898284970f6c3cd40d7873600a412580d711a624f4465896f1822302436888b3052a1f0c0c1817f0f9e27fc56282d706261c3c38884ab18d218b43ca424b81ae0c3449e40e98d6e07b416040d78cca035c7438d5311a603f4384844906623424014891511de0354074890310b224c2074c2f5119a1b7402c80e904a620fc039824b05160a1404689a1154d094e46682a9024a08a4174826d04462684197814b08aa05dc03b8d551561092e17a88cd03a201cc125824904a6087c31189a1175a2ac2074c2f5119a1b7404583bd032601b4145814b029e049416e80e9005e2552332c30701ae354c36e8e8711a63424014891511de24c406a82f505420b8c6b0820b131a12741de8903038617cc0d982b8877b0bd415085d70dba08a4466808b00b219745d1828b0779127617a82a10bae1b74114827704fe240c02c865d17460ef641f8e23077905660ac80b30071035e46980d11d0e354c384844906620c6c03f80291196255c4b780d70fbe1f844ff89a313562bdc15980cd0d0e1a3414b8931093a21645618bcb0e1e240c4c8862d13ee26346a081c512c61d544b8898109d630ea24ece870636234c06880d70fc2268c15982970d161a1c14980cd15ee1e743f4802912de255c46581831aa61b74168830706a6240c17982e305ca082c08881370272008c26884bf0eaa3054403898d0c5a178c3c043538622033406881830efe1e5c5f4805f026e04ec25f811c81af234c0c180d706710c6e014891481af234c0c18cd1067e00a4465896f11a63a1c48a89570306354c36e893105420c1c13f890305e60b9408882e3041619943c6828117d2234c06881830b4222c440f83110eae210c3b9876b093a09fc684850f1d46043408380d7183600e4386894917aa12fc1a940d781a210bc52083d901ae0084033831a9bab06d42a8444789160e12060c0c1088d005e00680171841358636e85d712322fec5584d538cae15b2688c0f51c9d1df6218877c93ef168c4fb4cef8dfa38a2438c03710e1310e0e78c42983f307c7364961806e396a101c6c504050d06244896081af0d0406b465d85e21972653c2f51bc92dbe25c8b6e83e30a840f8487181223a221a3c34710e1326635b8d6098fb1acc6a949718d6e25c262dc73b17fd303e17d8afe912b0bd444a4bd585323262079c2a501e52ebe17d8c0e975b0bd46ef424b85e6092a1bfc03d06fd2ade1508ab69733015c737469785e21a5a5c7c6d71c292bf636e8e0e95c71acc7254ac78b6e31f255fc6b31ba929fe2d18b8e88871ae42214a6b8d522b8a52bc72f1c0d291e3588e46945b1ac47204a258d4e329a511c6b31c250fe63578b9883df1adc0f743e9975e0fe2016c3e9005927de2a28a8c90b3266413f87df0fc227fc4d182b90566070c3438a25131a2f2c42c49838d6e2642066c0cd05320aca47bc04101ee0232407ce9911ad035e06b8eaf056516864f687a301ae0acc09b8023110515b601481571329085e0c180d1020d055e0148993005224c401488cb12de203c1cd895711a6085c4c880d507de240c36281ed0d6e055c56985e10bde0c642b689f706a218a438788a913562c7c2d0415780521b1444b88a313fe1fa43f7870f0672055c31988d091a700a449880291c7521664c8862911a5203e188830f073600a4684850f12ae232c4b7885911ae203c4c888d115a60c642d185451c3523464b788cb12ae228c44e87e913da20645aa8af7033e009456345a1948216820cfc297033d21660148e988e0f05846098c528e03062c140833c8d9f2f2c29c8d108cbb016446682e30452087c41f89a100e6053a2cfc897114627fc3f4870f0cba0cda1f7c27f15fa361a1cdc0291bc1080e36686cf03af1a1438341af80e620fa014cd09089200a42dc81af07361cf416483ef1d3a18440ec81d704060e241b9841503fb07f434043ef9d4e3424014839b0e7a0b244c185b90f0e0fbc354854514462ebc65081f51266249c217870087df0b240d7892c873706bc0148d090e1211241cd87390592080c1c4859f12590e6e3fd8ea70f0e06bc01482c90b7224b449785451b4e2b4c45189ed16aa2bdc34681b90e010b3e19c870f02fe062c67741af8052342438484490aea0fbc39e8983070e06bc74e861103b2075c580839a835f1e1c68483ef059e00a44c182c911a215d41c385b91266249c21781af123e126c5168cab03fe1a4c38041af8f0e34241f7873d00520b244c18927085e1b146bd88dd0aea16e41c481af0a6e1a4c360885918b506be06a85b90e12112433b87010372075c15c83730eb606bc2b448599a120fbc39e80290592260c49385b90e121a7c2a3885914d617843098ad31246225c6d58821114b137c35d4859882a147471247018ad615bc2f0835115a62afc58743ef9a1200a42dc83ef0e72) (q (ReplayFast.packedGroup 6 0x18ce187831114e6070c4518a610fd227b419f85879a0231121a0c357085e2c3c2258dda8087010c3fd42a78b721aa42a2878119422f442c381f51461030e4c18e1a80870d044078de50086030c49e830d05920b2c49489d3120e24840ae422583ce24a2061c5b901fa0b24061848908761aac68b83850a8a2bb44c182a70d49030e1648ba912520ddc224855303ce0c4418780c3123e246c45c89270d52016c49641e79c1e249a061c3830b7211242a9870906220c3c48f891b1172249c6af88dd1b1e016c496854514d6161c1de88370c8210fc15480dd024a030c1128d8c80b71b140c684e5141e12e4264837b1b4a016c31a81e718d518160678a5516c115a6309856882bb092c14a86c50fbe302c0ae43618d5a10ec6bc82a1070a34b45058bdb01721b9c6678a4b0d4a15241a442258d4a1b9c1b641e7916222a445787e9138221346948d2b0c65016e4008a1d0ece0134203851910a221243af87f91ad20d841ce40439bca0d0440780fd0e12125c3c385b90592089435485450f022bb4302893d1cfe092c021843b1af2248448d88dd02ba327c19b807903ce368c13b81cb0ba6016c32940438b72151457686a9092e0b241c188dd14d6328441b8043087e327a302c5b90a8a2bb424b87810d520b2438483bd07063894153c2a9054e0d2a1dec6a914d62f4441b86e5191508961a08de5092e16e41648787101e03f41c28c6f0cda089449e8e7f04960a541648921123624bc0ae873d077a0ce419b869302f2275429788f309be1f4445487ee844b125c2dc82c90282089446e849705921c2445d892f0e7a0ef434986950cee327c03c85e10c0a2b4c491889718b236aa112c18315160ce40dc892f0fc21adc1de4141892e16e41648709060e22ec497873d077a1a4c34a89d510de327c22e845b00f20504302822506da195409589a5011921be46e8183019e21ba4eac1d313a921be46e88b91236248418382ad066223cc182886f02221af413e805f14f11af6187831117d216844518ad31a56343c3008a1c8cdb203c35e830d0cd91af649686c5179622c445487e913820ce419b8ad3123e248448d88b9124e05fc67c88be8cdb203c48f8921123622e445d892d124e166431786bd11e6074c4bd866d11b931be24b8e108cdb033c0c1862f0b32335c637833f0bc219b429b856a99af0c3c188828117d21dcc51d8cd68497060c0678bec82bb0a5418686c50fbe1f843e789ff1346270416b87ef139a2b4c537815d0956031c1254e3b92f623ca712c43b13061a9270dc43b15d622347064cd7819e060c3178cf9117e2b4c44b88a31b7a1684076811c991710fc749434186821fea4ddc41907d925ee183830d1a7a24f21a0c34119ad13b606380388683379427684890d5610ec6bc8787101e1b1407e82c91a2e247c490891b11720e1470d8929031a25ec46e83411376322c19c4341925222e448d89210d8a1c241838311061e39fc1a088f30bfa070c5308af8868301641a04e1b9c7222e448d89210d8a0fa449785ef08ae21dc56981c5037e225c45189ff13da33b41d0870f11ba340e3148da3193d33b6188830f19f9322e3f0804b134627047388d0294c329cc13e88a30ea627b4680497b819e13346768b608cbf00f43f0878d067e040c31dc04d0f7d00f60df81c5038600f2276c4ed19ad18ce04d87be89db1e1c6f2880f0592322c48f8ba909da386c4a5897b0cbd13b65d486c506220c3c48d88b9124e24a40c684e5141e132425c84ed038a06fc53044ed88ae18cc276863a9917247c64581c3038a06fc7128927006e070c479892f092e1cf42df828d0d821a5422d8a4b06ea0f8c714c61b0d01389624b86c5060e0c441878e7f1242246c45c88bb124e23cc69e88dd0306033c711892d0f0224bc2f7887715a627440654e238a720dec2cb8b9b009a2eb2645c457092e24bc3c0873d0b7e24b436085390b2e306a4bdc1bf038a070c362894b118625ec4e98d250fc2138c4e08ad31b2e35446454ba98d8a30344b388af031a3a2a530c8651aa217a445188a115f227b4426809b19f921964008cf711061d3402680c716ad197e36288c312f633fc3f089d28c67062c3628cff09ca101c53044ed8b2e0dec362818d19fe13944328b6f108e257c28c8635080e33da1d0c1bf038a070c0c180cf06721f8401ec9a313820acc5698d511a1e0a640e340378d8a17bc2cd887715a6225c451889d13fe1fa44f687f910ae3a843878711066e2ea4319865f09da33f401e803707412eb60868b570f161a3441089bd175a11aa5cdc30f18ea2fa4441879090ef0a042048cea8c770c3c18886c517d2020468088770f861d6c4ff889d15a635442fd863b17361c3222bc5ef0b362b4c22b8df4894f165c29c8b4f023e0c3c18886c5009601343df8be91bfa34043e384a71135386e70789289c2b17d44014d3d9d22384a612cc2517be34f2545c183019e2a2c19c49bb831a26ea709c059193f117422d8a4b01ba0d224ddcd25193e26ea374c43b1af211746678a4b01ba0d241ba8c7700b21ba23c0c4970f0138463558d149c1f13946924e07894a10d42354de580522a92253c5fb094d17c620a861b0be11f1e6808883195d129e3468df50f8e17a425388029bc300a44864b4f8bfa2d3a6efc02d06ea0f9c12647b98dba1ee263fc6230c1e31fc5584d7f8dba) (ReplayFast.packedGroup 6 0x22bc45689c1105220445698b9107b6381c4018cf50b92171c12c87be87eb2f2c6c187be86431b143ef87e113fe27043f7870f17962b4c5c884eb0c6a385a18dc6c50306033c19c87df0fc227fc4e08df30e1e2f2c5698d0f09aa108a16fce0f05be11543f489ed06720cdc0bf818b04f223043a942df8d8a060c0678a8b06721f7c3f087e313fe268c4e08df30f1e1fbc1598ad31a1e135408384670d162f52128c80f0aa62654362896f1196255c06b8157058616d448a8b65097a133c75b8ad307ea240c1dd81d30b8e124c5ce405b806e010c4ca896312de232c4ab880f060e0c3449e82a100b6119435c825112f237040618989031a0b0c48a85e911de0b7c48180590d6e36cc6e942df831a0c3c188831b0642228c5698b911a560b7c1ed84b90f12091c1358b5d11da2192190c18d0fd21d7c694810d021609f4276431b861e0c44025804d17d21d5c16f88a313da34bc68042df95a62e4425c85fa84a30c1c186893d12de232c4ab880f01ae264c12888ef058624541908b65099e12f406a803b0f1a0b7c0268c2c85bf0c3c188864117d1094606c82c30635016e0218037070636dc4c88963101e2604186893d05420c3c18883070aa626544b788cb12ae18144bc82c3122a016c4c486531206074c32f88ef05e2016435b8db30c4201dc128865d05be053232fc37b060e060c067865f021a2d5c3c5878d0d161a3441089bd13822eb4235847115a6164c38580eb0bc229a45af465f819e060c1bd830f0622012c0268b9b052e150415987c30eb626f43f18c3b0f7e0cfa329c37b061e194c33b845513da197c0c58c451a021af60e081bb19d9197e3af86531ad2197a22ac82b11462e4470384548cbf0c3c3f4875f067e042c13e8be90cbe31d233bc65306f60c3c025804d17d2197c63a8ced0e9a1f0c21b8c468cbf220c36281bb0a820ac43e3875b086a227422a46538306033c329810d16ae34143c7829703821f8c72f8b9a8ca7033c0c1830f06220c34362804b009a2fa43bb8b9b0d7a1e6400181bb0a82047421a87c68c0b203c186893d060e2654362896f1196255c21781571af623bc16189150c0a0c8648181d305e20c82302cb65099e12f406a830f06221b14302803b0f1a04340c58c450c8328743bf89d11a5500ee06a803a8c0b0c3c188804b009a2fa450e877f110614fc657445595a62e4469583db100506be02c82f1029e11540d745fb8c0217b440345758dca2232061c4850876333c52f80c2868312f4218881c806f010c4988043132a26344b1896f1196255c40780370681028e36289c5101d00de4078043006e26240c68995131a1b144b788cb12ae028c16189150ada0ce469287e109c6270467f8d971aa2325c56940a38542203c0218037131206344c6899512de232c4ab80fd0e120cc418385750586245411386330876240c2f488ef00b20bc435b80771b6634440a6814f107e04840cc80a303a222622f4c6b91aba181426f80eb090603a41c24575860e203c0218037131226544c6896f1196255c07e89810942357c1618d0911de24544bc86331206129e35b805900ee29943294037808624c4021880f12ae232c4b78963132a263401b8341927a0d0422bc2c312290d0618686c502ba0a542b68911182e0cdc0c582e10bde115c13d8ad3038a06fc69888a285c31efc12e82571b6a1c3a01bc0431262010c4c6899512c625bc4658957101e1c241618915006e1ae4170866d11de0d044c884a712f212142b686e9120515b653981c316e6228c13c8a610fd230e2253c80f12ae232c4b789950cda23bc06a8157094e37744814341901e255c465896f0cda23bc23288cd0a72165c08f83411326240c02c84a712f237042428c9e894f0d5c64387e108ff2ba409242e18086263401b82c3122a0a844ca896f1196255c40783070c66240c170899101d2088407580f5107e074423f88ef05e21adc69d856d12f21214532447f901e255c465896f0c810b86021880f12ae232c4b78995131a0b0c48a863312060c1c01b86b908ca143c4b18575070a0b844bc8dc1090a11fc07580f5094e23bc02c8e010d6d129e08f8633061e0c440c180cf0cbe033c0c184a713cd0b864c6811f1326203c4ab88cb12de18cc48186c506ae2d9406a80d91d52321c22584cf11de17a43c6812519ee05e46254037901e010c1618915132a258c4b788cb12ae26041c182e10cda23bc2fd89910cee240c373899308ae07140df80368dcf07b446685a9024a162c32389a08cef29cc0e18b73112e09e453089ff1a3517ee4078957119625bc4c082e10cda23bc46685390b2e047c4c9834112060bc40928179134217ec18f81b9064334ec35b412580b20bc414688cd0cee1adc190831f011a10840368875024a052a35bc2f105422e942eb8ab08cef016417880771a76052c0e88125824a20fa2fdc6c5067239cc50287e109d618d44d188551a0236fc2fd88008cdb0e84545434183862d3a170c80f12ae232c4b789810542233407e83070c66240c1a0899101d203ac0b6864111de0bc45d285d705c22ac410f80770ddd19060c180cf020e1e344d1803d05710d064078957119625bc3198903060e0d044bc82a10a1e047c4c9864111de0bc45d280590bae2ac469d807703a2194e41f80dd1b3119061bd85970a720d040c180cf175a012c25381bf1c45))) (q (q (ReplayFast.packedGroup 6 0x183c31187a10a52149c28f8ab1084e04ac096811102520234477828b0306033c0be833910ce1f84673879d1322094c09b82211842017443a434b8386243c4cc899104a61f840f68bfd0b2102ae15080a312c6263401b898104a2245415a897905be316c4c9859b0dba1c142f0880f12de232c4ab80fd060e0c4418782e502da03a44c88ce70156219c24e828113da032c47742df806e1b7440780a312c60bcc17a890311de070c0678d0505721f244da89310542067c4c9873b0dfe17846ab8dbf087a094c4fd853719be158a15ac80f0146258c01b80d7085e264c6a0873b103e27b457b81c3054f0f5448142518146394a055cce70c5e362a051c037101e03f40518de501561aac244843b1af206dc1648d17070a38e4128854515da0a9c49e86d11252274c3ef89ff0e1e1c4431484df1b461ad41a580b91a590a9e2a6839484a3203c07e80371bca02ac0db84890592345c1c28a631c720b2c355843b1af2028c128893d0da2241c49489d30fbe27fc3878d03054d0946128890712520a9e48f892b1242246c45c892f11ba101424941b789120b2433240ab9bca028c01b880f036e02ac2a986dd06c20b242dc83830e120b7c1ed426d8fbe20844ff8d94815706dc2dc870905960e0c6f280a3006e203c1988739092e108c15387f705921b0422a8695194a1bfc50a845b0c3a159c15a893d05fa051429a83f7014a02ac10481dd0da2247c493892f04da24b215ac38305920ad448f41b78596028c01b880f0a9e06dc2a9c93d05921b444948e8f13a506de0db87370592099c11dc907124e24a411d88dc836f0b2448f892f0592154c494818d080a139466d8c05108a21444238cd9104227fc72c87e910aa281c7508bd30e26241c4958701067a1a0c3428d69036d154e16489268a9f0b2c6f280a3006e1ce424b82c90f26153c49e85530b7e1b0434a869104b1153e24b87390dba153c12c85bf0d2a1b022a9c6d1123e24bc493892b13fa24b22a7c49705921ce436e82590d2a1b042d684ef8dba241c4958d7d125913b62028cc4898b27fc61986b4892706340678a8b02fa331465d81c510a222c427186871106267c666870e88ab1a6c36c86db11a5108e24b88b287b7323449443bd9a462f9a190c709044e243211dc4e5019e30a411d8cba836f196c2af846f037e31d2051c037101e03f4384830d127a028c2dc83210d56379421d81b71a2e0e142a2854d15da0e564fd82a906950c8636e838300522a94164891f056a24a419083618e6e25b2190c3830b721c2464682df8a8a2bb41de42b58dba1c2439c82670dfe0a9c735896d11ba178449688f3125e060c2cc862f04fe328c33341b78876122435586dd054227ec2a283851c360d82051c6dd01fa0b2c05186ab1bca122421d8259059224ac4838d1512520e14531854d125e094446e891f031a22e448d8921061e0c440db81c5037e0ad40c78be90e9a02bc72442b5819e1f843f189a30f1e312c06541b78b36033c59d82b9009a1f2c3e4884d136a336c4cf8c03178d067e13f81c31bf9028e4d783070596360436e830f06221bac07e81b705ea08a465280a31256248448d88b9124e156c494800b031a139441b8cdb003621443f489ed031e067c35f41b7859637946c086dd061e0c4415a82df11d206dc164832111e60bcc42e43219256248445c89271252070c46e831b89ca033c59d82b900961f2c3e48b03109a26d4083895f1a9a1464076834707320e542b042df8dba125c12c87030d2a0b2417986c111ba23cc2df818305be24ba15ac2cb1b020c3c1888737164a1ce40dbc2b511d20b244958921123622e4493892909ca06da16fc27f067e09ac3f1878f019e37f40868107038606ec026895112d231d44be4251887635e436e8bbf05ea327c3828251199d096639c8a0284a33a342a78624836f336c42887e913da055e0c780ca81471ab444a804385421b7417a8afd0e0a0b8c0b684c503620b0201bc043006e24c202dc6c5138a0ce419b817f031609e43bb8757107a17ec2778a1e80770dec4c840378086265401b88cd12de232c407805b04a2119416189150076240c0e9815712f2370405188ef04b224f40ae829513a626242428c9f08ba07941518549018a06dc159820b1b621f0a12cc043101e232c4b78995006e016c16189150076240c0ab8979014623bc12886b901fa0a8402c80c31b66344441f837116c5055e0e986c501ae055c2da8b9d06a2321c3f088a906720cdc387817f03163a1201dc043132a0b0c48a803704a2119402d8963007625e46e080a311de0b7c12c893c85bf203c1f789930b6a1194466896f1196057414a8c1713a60ce419b8989031609e43e884850eee22a464f883d0fde072c2778b890946383212cc043006e258c4ca805b04a211941618915007625e440783ef132616d405188ef1b1e36ec6e086b912de232c4ab80fd0aea030c4c4818d13a634943f087e309be138c4e0878f15a62e446958d6907b620044418dab19760db40628b628147010c4ca82c3122a203c01b82510d72016c1258189127a262415080c28077203c4b788cb12ae028c5b284bd099e00ec3f088a906720cdc3f7817f031609e45a44251808626044b18037070636dc4c8837b101e016c2a989950d8a25bc465895704a20b0c48a8e0f05be0c6c1908339066e05fc0c583f51152) (ReplayFast.packedGroup 6 0x24f4118898c80c700dc019880f0146094448a8043119a1c2436e82f511de060c06780630156262408989d315161f8c0dc878f020e03ac05b89930b6a18445438a690ae62ca4350854906e20e146108a0b08b2364a05bc0a312c6203c01b82f511de060c1288915019e02ac4c4811313a61f8c3c7810d009a1f9c4268d4d0fbe27fc17989030dba25bc46589570e120cc432b80b7197a267c3a084e9180e1442089c0a3015626240318251122a203c01b82f511de033c0c182f312061b7402180330876258c384830712621ae41508c9913f622344c883850a6e152408989930b6a184408c80f51b5a20fa08cc2a10d720b0424181b11289044e68c827f1d7102ae031880f014600dc17a8043006610ec12880fd090a359c52580e70552030c35c893080c7028c1288915101e00dc17a88ef019e060c17989030dba00cc021846512c625bc4c681c3033e0ae44c987cb0f921d6c581875d136a1f8c031898913a637f40838931060e0c3c13e80eb054203a40ac8991026e08d46df4063890a33a2019c80f0146094448a896312de232c01b8709066225e411380d701aa264c031893d061a1b4414a8c110f861f2c3e4875b0f9e273c4da87e305ae0b54019890305f623bc0c1811316ae0cd402682570f7d00ce49e850f122a25e406a896312de255c375822d04220bf409a80ab131a076474e835100662c3c229837308620f3c60e40ab81aa070c1ab8d4108a61a2421885630bfe3072031c0a3006e094448a87090662089c4bc80d713261cec4b1896f1196255c40786dd05e60bd448188ef00c626340ec8cc71d39018e0c180d501ae070c1ab8d050572321c025804d0f961f243c688a9139e26d46a0845312c228dc3428689086213442cb85630bd633dc15782790f5e1c1c38a405f994e1d02021c0a312c625bc4ab8037101e2604021805f127a094448a81871312018c62d899301ae02ac4bc8119120623bc30f8aff1bde2fec60a8ab106da115403b852707d9061e18683bc80c7028c128891500be24f401b898112c625bc4ab880f00c6240c17d88ef0233033c0c182950da20c3454589e50fbe1f8c3e789ff0f1e0b543878d69021a041c13081a1009a31d2031c043014600dc03180ab1326354c71b81d88157017c49e80a300860e0c13f8bcd132236dc49840638146094448a805f127a010c4078981006e25e406b842f182203544c987cb03b2273c4eb405f8086028c384803706621b740318e610146018c4c4880f0086258c4c0838312de232c4ab803705de0bcc17a8915120623bc4988db713220dec02f826d1851017e272805f06f6033c0c68311061e02ac15c81c103762e6a02fc18d009a09f4203805f030e027c42540ab89ca1f0c3e5882113fe21342358c1f0d0a2af2031c0a3006e1b740218251122a02ac62d899301ae25e46bf87030e0a240c6ac843d00c604644cc88ef0fbe1f846d589ff1346137c28f8ac30e4e2912031c0a3006e010c0558c5b132635fc4818251122a26044b1896f1196255c407830712620a846b0806311dd02ae0518251006e0bcc17a88ef015604660518915101e033c4818043006e2a2c0dc8e9d126221644c940ab8146094448a880f006e0bd447782f312061b74021898112c625bc465895700c6354c4c94063819e060c13f8dfd067e09ac0dd87e717360134204805f0ee9010e0518981101e018c4c4818d13de028c4c0806313121394407818d04a224544c68963006e1bac0558043016e244c084c1c31ce502de27689888087203c01b80a312c626044c68251122a018c4c4818d01561b7437580fd060e24c415082e502da03a44c88da51226028c4b1898d12620a84183880f01fa00dc4c08251122a018c4c4818d01561b74172816d01d226442cb85390e120cc411384a112de232c11681c3063623bc60d8042815725bc46582f305ea240c47781c30635018e051898d04a22454407898112c625bc4658957006e1bac28780ab127a0c34368829505be316c4c982b500c61f7c3f087cf13fe268c16a83130e1e27344d9862d018e034c0df8ba080c70ad4125834b052a1b441868701182e0cdc13d87730eae1dac4168355038a06fc67e8c750e92018c3e187cb0eb6031c21b80b7023220844ff8b030212221c23882cf09b2155c2ac838f07c10d562cd86d1061a26cc3e187c913fe26d438787111806196c275880706aa159215ac30d05690b7e01b80a3101e258c4c0898d04a22454055893d0da20c3416f89930e760d84146861905f61bfc47786d90db6033c55889cd082a1f0c542867d137a164c2d488ff0c522cda1b0c9631302263448a893d069625e414a8383119a25bc465833112060bf40e189b30f861f3c16a82d712620844107811106c2264412985a903da07bc2c5858d1b66191c34f846113421e6a1b0c1c313661f244da85390b2e36fc7328dc50bfe31e2118c2df052a1b44186880f0146258c4b788cb006e092c47782fb1206070c73489b302fe062c3e187c90eb61f3c4ff89b50fc60b5438783370422083411880811b7e2f021a5c42f13c2304216fc30d101e028c01b824b11de0bec48182b5838628d44cc40ab814602ac498412d9b6606ba055c0a312c6263401b898104a2245415a897905be316c4c9859b0dba1c142f08703101e0e0c466896f1196255c38482a107fa02ac1a5890318fe)) (q (ReplayFast.packedGroup 6 0xda42e181ff145e2f1208fc2c91bca0e1c495811f04960b2c0198499101e24cc45d8907124222e448d892f0cda15b465588dd11e61a541188c9f00b224f2125c2cb0066126440780fd066224cc45d8907124222e448d892f0c661cf4479897b0225047e164892d059224cc08f892a844f24ac499811f12590896067817d197622c45614095819e0c3c188818d1a521f843f187e50fce268c3c78813109a032c04a810c83fb34a451c823683b3126c652869b0db21b6c525845b06c638220c0c093027505de47980590d2e20da02fce91193d010e68081bf1d6500de019880f01fa1c2419880370086017c35584910b860b241658bc300521bec37e8321158e34b4667843b1a2e03141b58381125206344838e6301730bd40738013055202ec05c86a508fa15441e585dd0a1205dc175414b8e6e2a7202fc043006e00cc1c4880f05920b2c0a5890700be24a40c68927030e139449e8c251256248417982f511e608ec46e81c306220c3c0678d051bfa0ae404b87cb13ba1dcc3ae884d0002018451d899d023b047409b405f8932170c0c0805e836b061c49e41818dfa2b1a0a5c7090662089c6f040438ff600cc0da804302de203c01b82c9059624a40c68907125624840a5893d02ba24420a5c91b117224840c0866d0ada052a0c0c91b117224840c68311061e18cc47982f111ba050606784cd16c237cc45187e113da1e8c19f81410195010e01981b505921b144078043006e0e240ec80b71252225c45188a1031a27fc3f4884d181a0ce419f8181061e22e449384e50a32257c04d8b2e83b30b2440780370596241c494818d1256249c2728e0f175230946ae891b0c66237447982f11cfd06d601b8331059600a419041418126290a021c03700661c24198865701ae1cfc02185b716260b2c190849900bf16ac1b486c1070e0ed40ff8dcc80871c2401b83310cae1cfc019880f0b861e1c5e182c9126606d473f8224806f00cc01480430e7200dc02f85b7142e25dc20d861103fa3a7202fc0370066126c0218739169a00a42e182c919521b041c3869500be28540a0814518ca24ba0a0c033101e03f4198892f0227106c5cc8a8080bf126c39c8b4d0b8632a41c3839f12ed00de01980430e72017c50b80371629017e019849b00861ce45a6878700be170c16486c10d2a1a4422d86ff06a21784089893d1cfe1b44495892d0b2a1b3a089c6570e720ab4277405f8066126c0218739169a1e1c014880f066225d44b9893f121e239447c824b05e624f2021c7fb008600cc6f282c9101e1e1c05b88a30fd2017c1288e7f125e1e040a0405f8d8a00cc6f28043016e225c4ff82c90b86044c1f78bcb11e6017c49641138f0e1b140198de5008602dc44b89ff181a228c4f687e90592170c407830f1172246c08988f303a6297434f8bc480870b24499803305921e1c362804303b224f473f8231181a25ac4f988b08463203c019815d04a1076616489210462010c3c380330592203c49581d914e6228c3f482519d6a24ba118c04300660b243c3849b101e03f4198892b125e248445c891b0c66106c39e83e911e62e641788a8080870b244078787055a0cc402181b5127a0bfc73f815d182e08b419b870104f624ac05987b311720202059c2950d8a17bc59e88970b3e1f3c4ff80b31be906d602181b507de0762021c6c5181a25a402188a883b323cc17888dd151624ac48d88b9074106d649589211172246c05586330297237417888f2822716dc13f833f188a2f14680869f0372297205bcad30bc22b1a059cac50e1e06fc61b40ab8d8a2cf445189ed0fd2060c336833f19a20c44051c2810195017e1b48aef048a2a3a021c9c1167900de3568029124900ce40780a312ae232c4b7896304a2245402f893d061a1b4414a8033131206344e987df0fc21f8c3f387cf13fe268c3c7884d05ae2b1418a870f0e2235a405585cd04c2138c200851b006e06844d9403790e61d342658800806700dc05980330086028c24280b71206044c22a8c148227028c05980330086359c062843b090a116c128891500be24f414a86d1061a203c016824b05662fb447787c302f21d840a540b7814600dc059803318b6264c021848504a2245402f893d08760ad413f898d179a115405b405f8e12028c198880f01fa00dc0218251006602cc089805f12061b7472a405f8146203c07e80370086094401980b302261b7438483311cc2028c1288915045a203c07e8037008600cc0598113131206343848331131a070c4988119060e042454584df11de017c133411988760a8435c89fb0dba0b8c0da85dd16ee1c0c2a881b10e0a1d041608675120211dc2c541138dba10ec2428d670e0a116c52583e71ab6356427b888f130a039a059c0330146094448a80370e120cc44bc822701ae018e62d89928067203c0518251122a258c4658957006e0cc4031893d061a1b4414a8033131206344e987df0fc61f3c4ff878f05ae2b1418a870f0e2235a42e6826109c602ac059890317420bec0d08a8b11dd02ce116820f05fa04d443940ab818e02cc083403380c624f4368830d008600cc21d8037101e028c12888cd01fa12146b38a4b0156240c17d88ef01ce2fdc05c84c50fbd02ae0518037015600cc021848508aa354c4c98063127a10ec13f8bcd016f264464c89308157028c128891500c6) (ReplayFast.packedGroup 6 0x1b144b788cb12ae0fbc0598993112e228c2d989ff0fd227b42b7870f06720cdc0dc825d0b0d02de019800b00b600f408f8369092a02dc48181d315c902ae005803d0066016c24a88cd053a02aa08fc4950d3e266a05bc00b00b600cc01e8369092a02cc45187e913da16ec05b88ef16a2266c06fcdb30d3e294205bc80f001625bc46589570306033c19f82b904fa1af2059c05b006600f41b4800b132a12546c38ad3132617846f4899a81570da42dd81d50ade31c434986990a92037a01ec00b1262002c4078957119625bc4c68995004e245402f89030066016c24a86c5007a19b44778095127a057414a8339066e305c0c582e1101e002c4b7815d066e0ce44ab88cb00be09ec6348a330165025646684a700b20c7c6d989a1035d00f6005880f12ae232c4b7898d132a009c48a805f120600cc02d8495060e0c34188830f127a129c4778183019e025419f8dfd007a1f8204ac00b101e255c465896f00be240c47780ab13260a3401985c10836033c0c1893d05421b1407e870906621efc0478093012a228c4588ad30bc219ec314870d09be14b40ca816702ca0224074865504461e5204ac9ed0f460ae4159813b026e071414c84c111063a9202fc6330ad9016e005899500be25e449880b70016035c4b788cb101e047c49e82c3122a035402d8094823f002c05b880f138623bc06b8993119a00cc161891500b6240c0e9861516222caa02dc80f01aa002c4b788cb12ae016c3f089a3138237cc3bf8d2b097a133c400405b901e002c4ab88cb12de1b1408f8339066e016c0bf818b04f211443a9411f81aa0d045b284cf01961f844d189ab17d6036657b80251481032e19c833702fe062c13c82470ea6228c4f6877e816f002c06b8993061a24f449882c3122a02dc47780cb1206074c1468615006e0bc458640cb901e0354005896f1196255c065818b04fa0cfc3e287e1038237cc2678bea8197203c18783110d8a002c4b788cb12ae2fa43ab84510efe17ec57340b7901e03541878311061a035c362800b12de232c4ab818313be134c45187e913da1e8c19f813b06a63ab202fc00b12f23424005898d12f2265401389151262002c02f898112de232c40780d51bba035c4c9803308361b144b88991016e270c47780d906720cdc065817f031624f45db83f481b3203c06a80d7001625bc46589570fc22d1c67240cb801611fc48140b78016255c4b788cb101e035c4c980d51bba240c14680330b821b143848307061a0c44187893d016e23bc01b82f1174a01dc30d824f0cf6087c32a40b781aa060c4ef84d311461fa44f687a3067e0604065405f8016203c06a8ddd1206255c4b788cb01ae264c362842f01b20d0449888ef1bb62c3c1a885f1006e017c49e8095981205744e6829502fe062c19b87c30f7e1f3c12b8ac480bf233435b8125063e268201bc00b060e0c3435b893c80530e0462f85a703de0ebc1db883f06ce358a013ce53001700cc0138de502de203c01980fd004e1aac24882cb1bca0b2401481b70296345c1bc8381120e1bac21d8d79006e248445c891b125624b4494892f031a243c59a88f310ce1fa44f6891119a224f436e809502fa2374005805e812b246c45c8921060e0c445d9815700bf327c46e4029804e3794019816f0066009c2488de50592203c07e802908761aac1658933120e248445c891b125624a402f8d250ada19b44e984df11ba057423e8b0908be24f44fa889102ed017e019802709223794164891b1172248416589070876203c01b83071cfe069c31988f31766010c46e845f1c39010e1878311031a0502014c0330b86009c6f282c9101e03f46378d130702089c49740278066009c3548de500522bbc0fa82ed087e2f12014c033004e1aa46f28043029600dc0ec86eb05960b24014880f124e241c49088b9123624a4497892b09ca017c112818d06723314205863680bf0b2401980270d523794021814b125e00dc0ec8929123622e449084990596241c49386eb101e0c1c73f81a700be2374114800b1b8620da02fc30f062213940c680950502032c0ff87cb0c5a213460f4043804e00cc6f2849905960b2440789330086079c1b48aef11263a5a021c0270066379424c82cb0592241c3c0892f1b4e2b4c45189ed008633ec4954043804e00cc6f2849905960b244838781125e369c56988a313da1fa448d88b91242203c05588dd00be0ce419b870102fe09ec021875280bf246c45c89211176203c3198e3a804f00cc2e18037070e379424c80b703b2009c1b4819b1cf20ebc02b8429158d009e01b80b70592156c08f82c9124e1394407892b125a246c45c89210596241c45d818d006600dc6f280b703b21bac24c80290b8618bc2ca890f110a23cc02f823b15b2089431b88ad067a24444088277127a2eec36e800b03ba2ebc64f8027087a05da02fc2c90596241c496890f11e618bc407892709ca1654442891b1172248445d818d0066379424c8037060e39fc0d38bb303fe017c46e41ff861e0c4427280cb0f861f2c4ff884d18d61b3460f411f806600dc6f280b703b212da05bc0331bca12641c382c9101e170c08f82cb12520634499892703ce13941b480b7075e22841ff8c2283cf24a449988bb124e241c49088b9123624ac0f386331abe0c1c73f88f31a7a237208fc0331bca12641c3811f1cf2))))) (q (q (q (ReplayFast.packedGroup 6 0xe244c084e5030e24f417a88ef019e16ec05589930c2215cc0dc8dfd05722a2c13e82790f960c443b8884d00fd02ae067818d06d209fc68c8dfd0fc61f9c0dc878f109a2bbc0868519070e3612030c00b0662203c01980270052010c02f89890e1205bc73089810dba06d202fc369092a047c4cd843d00ab35646d74043804e00a400580330e120cc402f88ef00aa010c48182fb181e39543a086f913160d8c03b84128087002c02a8989101e0634013802900be23bc4c68709066201840218915038639a449e86dd0542099c38287411aae10f46d585d709be0c1c08440438016263402f88ef00aa01844c48027005200cc40787090662010c49e81871302121c072404381c61b741338ab700861d046ab843d148a36ac243850a80c3002c4c4880f031a009c17c82f5122a24f40e18e6880ab009c014800b00be23bc4c688cd0066125402a82c3122a018438280ab120625ec04a8baf0c1e24f455886d1052a291406289cd0f861f3c4ff82d70e22044426f84268157009c019800b0052015402f898d11de0b0c48a80610e0a178462d8993101e125446680fd0e1209fc0e1890f056a2644129893d156e02ac0bc80b7087e10f421d80fb0a1a1ffc0f840b78a9a327a055c33f0f8a1f8406289a310aa2d4415883510d16158a030c03300521254013800b05ea0bec49e8903056a264c1cd873b028a28a202fc00b131a009c375880f0306017c1618915019e2fb449e80ab0cae018448980610016263402f82c3122a26244078183019e2fb449e80ab0cae00a4013896f119600cc1c48709066208b40e182b90f8a2a2c3e5827d04f20c1c188884d02321dc44c0807f901602da030c00b131a017c16189151312203c0c180cf17da24f405586570052009c4b788cb00660e2407e870905e6240c0e182b90f8a2a2c3e5827d04f20c4442687711016018403f80b789ca14644af840e80ff0a8436e84491302370403f86b908ba292c48580b880c3203c0c180cf0f8a09f400588cb04f225bc54583110ee628ec15c87cb109a1d745818bed005200cc1c484871a0a3534083898113ba03b4030811c8157009c36e800b101e1c2419889930e82067c73b407f889226046e086b913f5017e09a800b131a009c01488cd00660cc424a805500be264c1cd873b0836316c06286ff0bc2355c30c843d08b6292c1a88c770576245405582fd05721f244da85630a6e14e412989fa80bf00cc00580270052015424a880f030604d44c688cd01fa0b0c48a80cf033e2fb4481893d05420bcc3dc87a115fe183c3118ab1087a29140958a4b01ce02346aa80bb083a14941748243047e2e4a02ac4950d362b6c4c540438dba0bbc38240298066002c4bc80d7132600a40138d090c221cec58083651316354a014c00b1262002c4bc80d71326009c4b789570066203c38483310086017c161891500fe0354287873b083602ac57b87c30f961d6c4ff89cf0fc600a429a852b02f2137c19a82770b8219fc31482030e2900a6407800b12f20b0c48a83310e12009c03f80d7132600cc39d841b01562bdc3ad87e30f9226d43e58b0301aa017c021898d03060cd405b89810d7200a44c885390226040c075841b0e76037c0878d570c2e181c02a84f7162d044e29c8047021f037c2f085c116f9037e13b8adc80bf203c019800b004e25e406b899300860c1c186893d05862454198870900fe1cec20d80ab0542017c06f88ee80bf1cec02f40df80b6106c39d891505421b7407e8331026a37f413b85c10d02355c303852b022614d454084f7096213ec1c3810f010a2d6a05bc42f101e2bdc3e589cf161e0d7421280d507b21d6c3f18b030016035c4c9802712de232c01983890306341410b84bf066a03b40778347154e24f415380b3812e09e44ee4043801625e44c680d71326009c4b789570066203c38483310586245403f80d50a1e1cec20d848b130210bc02180ab15162bdc3e187cb0eb627fc4e787e304060ce4388817909be30c2055c915131a070c48185c11509010e013800b01ae264c39d896f00660e244078307061a0c44187893d0542016c481804311de017e17a83eb0bae355a02dc73b07a9010e0e18af71bfa34143e5827d139e3a0c4ee403d81a232e2013c0430016016c019802706d200f447785bb1336037c231403d801600f402d8033004e26544c48d5f00a705bc4c0404380162654013803d1312016c01984871302357c477803786d223342dd8d8f006e072c6d98da10f4d00de1b48a1914ba11842a48db2804f203c005803d1312063402d8449132a25bc4658957131a009c48a805f1262240c01b80431c1e0ce40c48d25130237040ae88ef09be35ac49e847d057e129a021c0370016203c4ab88cb12de2654013891500be240c02d803d131224c4183830d008624f425388ee806f002c4078957119625bc4ca8027122a017c481805b007a2624498803301fa0cc424389811c1e357c0c38311061e23bc49e805905e200dc1508db301560d8c03b883f029a053c00d81210332023c0298dd717d200d4451888303721f32055c00b007a26244ca8d5f11de203c07e8331030e111449e403d801600f448a80ab126100f6019800b00b600f408f8369092a233440780b70166240c57281db039e06e441f8a8b087e327c47740b3816e002c407803300b600f408f8369132a) (q (ReplayFast.packedGroup 6 0x78c74f8a5a84db002c0c4875b10c22d54608868b052e0c5c2bf8ebb0fad06263f1889d031109761278657005e0c1c1e083c30822194412a8085011209bc12e830b127a0a84171888b026204f4296425d879e0f044b788cb049e080c06a802f04da23bc09881831116097449e828117e109b61e788cd12de232c06a800b0a5a05e412e8281067e2fc43f0893d062e268c04587d70efe240a12ec0d500161d4c57a86cb18222fc4228875b04a7227467a418789fa25bc465820301aa2c7c5b282250fc21e3443e84d311de055412e82530c962ac42208dab127a1b2c18488d1030d094e5b284d311de232c4b78b1f10fa0e243148657005e0c1c4c883850b32094c12a825b06121944333893d174a17dc481425381aa2c7c3c6815516ca133c25e8225005e1acc005825115ea094c50e425d840603540aa8b6509a623bc25e83890c5213f44668657005e1bac1e083c304ba193c0f689a104da096c184893d144623dc20b852d08ee36dc18c898d0b36199a136c1ff11a233ca12ec3c301aa05545b284bd12de195c01786b3001619444c8838504aa094412e415582aa2bea12ec3c3078225bc46581ff15ea094e363853f005109465b284cf097a0354216868d09062d5407587cb0eb6041c4e7889d02fe263a127c02f049e0b244c9424f840600bc1838b6509a60b240bbc6b30e6a1c8432186490e4613fc5558d65089203f44668ab111de069c4d0841500de05dc48e424b8b4a2db2101ce87122a0396164802f9d0e0c1c01783090616241c608875b113a002c4988bf5052a03545a581f11172246c49086cb14de2dfc02986f1099e23742f080e519e633d46288a1c81cb24c43998d65117624bc07286df124610540ed84ff03dd039649780e5085e080a017ce87005e07c211dc57f0af20e441be41f1920e2d2c4944167922a2d2c4c44119883207ba017c1f102ce24f4371802f0d921b1c34286870a1e3a1c183800b120e24c4490891b117237e406a8b55016e1c8c3e187cb0f921d6c49384df10422c0c4e78813113a29045c68061044e1bb411d874719ea202c08c423b84760fcc4b780b7036108ee07e8449068a035436486c7044a314a017c1670a1e24f43718e87060e002c48389311242246c45c88bb1bf2035405b87230e42249c26f84ff0c5210bc6bd8b65068223742678225044e2bd412a825f011a268411d880104862cf4378892b0bc217dc62e88f3123e0bc45d9806d163e08a40a78823106e00bc35d8bd71259090e06a88a3113a27b440c8b550086290211dccf30bca225c45187a513da1a2c5aa423196ca133c06a8af2844f05540af8cac844b2d9426780d503160a04579419b8eb61f8c44e819a830f33cc06a8b650682133c0c34167927a1b8c00581670d0e1a144988bf5125e3a1c18382038e6a2aac3908645070e190c39184df1aca143c483893101ca248c4968b55082a1f0c3e58821139e1aec587891f06a2126c2de83ae83ff255c465896f15620f3c50e41ef8512272a0d9c1c303662bda0b3c93d0a1e1b8c74383070016112407e81ef04c6241c498892f1176039406a8bf51bf2069c21787211aca35ec321864511ba248c496819318ca247c40d892b0c26059a0f7c50f127a1b8c743830703e224bc39a872309be07bc0aa815f120e039406a842f195907be0f881ef125d07c6353893083df0c1c49e86e301fa002c22481ef13be1bc42f088bb02cf1cd439086430e4613fc6b281a70512059c45e85bf1561059e39a872309fe069c1448167117a16fc4774167882a1cd439086490e4613fc55581a70512268445e806f123a059c2df849e83df0c1c39a8aab0e46137c44b88211cae06c445d8af5011e069a0f3c73509fe1c64143867c80831cd427e872503b6191402081b683b710540ea41d9891a0ee20eac7250a6219244d041cf934226fa0dbc4fd0d221a6c5548dec836b31b44c641b187e233544b241a78e6a1c8c39084ff1a9d066e029818999e601840c3ca1d19ea31520c0c06f028d05762878df713261c8c3908d6509fe05720bbc49f02cf0a245c9416584ee2e4a0aec8cd0c92190c4d0808d156201bc5994157896228820a2c00b11de26244c98145021e044421782eb15be03ac4988a23173e06c20a2c8ef13120344269810f0272299c5c641418e9a023c3a9412584be099440387470ea21dbc405883d028213c43da87b7104221f4235866b0cce0e34092406584be099421785f7112e228c44e889f10421ef440c8813047208dc335866700460f5c03287690ed61fac4068119024a112c520838d09e203fc2364141847208dc01180648257176c0d8412580fa09947584105889e046418b807b02be0414010804f072e0b7208cc07d04ca19ac3338393081902e64ab894f0172256a089c98913021ac45d3410f9bee0426555898081cb24c449389871555038e0ad809315e9037e269879d138204e44ef81110d860a7c48280d791fa23ec6fd8aaa8173252c05bc733155501fe36484bd0ef901862678d0c80a71b2474d40439d5e2bda019c93b11be24240198af711ea06e40e18e9d127100ce39d8b7880530a5465789cc804f3a543a6400b801624c4030800b008600a4013803300fe240c407805f13120bcc49e818700a501fe03080330052010c0b7800b058624544078033004e00a4021805f131206341b4896f1196) (ReplayFast.packedGroup 6 0x2c5fa830716361cac39184df144a035401e892711762ab4280850512521c0c17a82f311ba23cc2638bab0fc2211c68c8513125e0ffc32189230c2e07ba01ec72b030600f455788e8807b2ab4473400592621acc01e818d0316060c10180d5009210bc0c380b900160a3c58d8005060e25bc4ab88ef13121cbc6b287230e42137c27f805b127a0c24608829518d21d5c3e187cb16ce20b43e78821139e2b2452083d9187a0d4426d8887095214dc16c81a918ea036c1ac898d00aa258a02dc46501fa0bd411480fb119a1194224819b144607ec0f481f700b60bcc095888b018212c40b8808d0a0e059c32885d9157d016e440805b0bb6194201ec9570406012406a842f030e02e4005803d0f1a1e3c4d189ab0fc62d546088a41067e010c12d87d7062d00f64ab896f04060354024842f030e02e4083810d007a24f41848c11052a2fc43e187cb191e2d9c04b87cf139e31d43ab83d9187a221c2a181a918a612a416c403d8092080c06a810701da03ac498895712de02e42178465051e0c1c00582d1144607ec0fb807b05ea0bcc4778903007a264c3ac827f052e09ac19f874f0e8a1f843f287d90ec6202c4d58bab10260f645ec84bf020a179c4d3403d8d6623340058b1b0e5a1c8c39084df025600f444589890962069c0b3cd57117901ee51181e903360a84359800b16362204172811100b6264c03d88ef05062e8c32887290e422a440b881668507002c58d8903025609fc4e38bf90e4101ee4408a2303d20a843598ab70bae01ec09587290e42059e397850680b70a8417288810d661cb43918721096205c4095805b0a0d0126005828f16360c1c0248aad13010126024818d13110126024898080f70b8c11182e50242391451188cf03ea07dc046877b0c46005a024c2b50406232c005828f16360354183896f12ae24c4024878b0f1a1e3c4d189ab17561f8c42480cd15ee2d546088b810986131c19f82930d0e1a2c3468297127a23bc12d8b0f05ea175c01280431102269c3e087d70416171418b8ab100f6058c48c8519131a0a0c2f18d6e8093255c4b7820311960a3c06a830700160554083810d0092096c04b80030eae00e457a8993019a0a64219894914fa1f0c5e789910da6315a024c26b067e1f844d180cd054e2d52001c0d5021a041c0aa804918220a545f887c30f961d6404b89cf0ee61d5c01c8167187a28cc00184330432173c443404980162bd418b818f00921f5c14f87e0856b0c1c005828f16362ab44c442af858207ec0fb868084e7336c0268272853f220c659428f853e0a3a153c29715ad0a7e00287fa82cf06343e5884d139e2c0c3e180d50016059a147c0051329018e0318988850f1cb45ff4273914e13d2136c09713b909a649786430462248a00ac3cd0029093e3978de6848f1cb46b287dd0463185c53d42039d0e1e1c48a4015802a005a0c4c06b0499059e3bb883d1702043460c84f50a32336c4ee8021089e1a143448d468233185c08c4005801600144cb82c90016001449a4131812e2d5a017c17f03163322002ce87000a00bc03fc2c902cd019620c828f1c5101063598307127a2bd41508a23011e233c53b808c800b080c06a802f0d660c1c032869b0d861b8c49e83090616304414a87c30eb6302c02081e30262062405c800507e601fa0c4c89d00a6230c4b2818883c7227402988cb12de0622020c6c30dc624f4608875b113a1bc437984cf0f96273c14a87c3181620845bf80d50082119421780b9148200a42e4855503c606c61f981b083c730443ad889d00a61f2c4e78b0301aa314c1dd818b048e2fc2020c2c9008104c639984fd091a319c23c87250a56160c72140418dbe1b844c9898111de01045584065805e0b240324125868632d41a2400581aa02e4217818708ca002c03f81b11056208c4f689ab019a2bdc5aa8c1114820a5c18b8025000a1f6a05cc4651cae2f7c5f9407f96ca12f411280b880cb080c06a807f085e061c5b284d3099e12f4232824f0a1e00bc183800b01fa255c465896f11de089405c825b061208c449e82a10262066c0b682e505e2240c2fb806519e604920cdc2a101d104c6005802f0a1e080c127807f085e2d9425e84cf09a603540c388cb12ae25bc11280b9061224f40cd82550cae1944098419b84b623bc4b78957060e17145d289030bee04920c3c163044d04c64c8807f08ca0e1c10188cb12ae093c4b78225119a2d9425e842f0cae035401786b30dd60c1c394872109be13fc291851f044e02e412a826504b60234072896300ae0edc1d885930b760d4418c8a41149e199a072cb1f10461aea05cc00b15ea06243ad8c1080ff0394183850f022618a44c084fd119a25bc465800b0172093c017818712c6122c4b884431322078c1e5864d0bb609a403f8151061624f415082e31116066c0984269919a080c06a802f060e096c184893d05420b8c445819b11de060c269833f04bb37cc3f0419b827a04843ff808c80ff080c03f819b182101fe101850f005e002c49e8af5062e222c0c582810fae1f6c088833f0fe620c43f3837d09e601fc13641e389fa093c0c38963091600bc4b8844304ba264431488cd12de232c32b82030d663a1c3758307066203f4558865109462bac12a8085011209cc137826906f209b4185893d05420b8c4458129032a0c1429683a5074e))) (q (q (ReplayFast.packedGroup 6 0x6c464e8929031a2d645908335124e10bc52080ef177a23cc495835701650366101801b00162c6c19882ad01b224ba065c2ad019624ba06cc6b104ce29ec1188607055628b42208501096a192439181230659032e53d82670462181c06582ab032213e46b2832d0c9238b2030c6b1155a13f403081691c5a09d419640d7852a245a065ca7b04ce08c430382ab09f227a471640618d622ab427e8603135238b4298867300c102de0018c93127901fe3358629197d01861f283f680a7192433989a10a61010e0b4832c8037006c49982c91329006e7438161003601fa014c6cb0051006e74381610592006a012c6b3091a13f423c847b0d360afc05b401b80362454001896f12ae232c4c9802516ca0ce419b84bd099e05fc13d88d119e9006e00d89150c8a032c3598003089203f446688ef008605e40c98c93156624f437181a68087233439a8b7b093e089200dc043044e245406a896f12ae232c477899300362d9426780530fc2268c4d580d91391014e4ab80030672014c19b401b9196255c4b780d50a1e002c4c084fd0916110c0d187e11346270457b8c1100c224f44e486e30646006c0e08e8101ad068e465895712de000c19c8337133205fc13d890303c631143ad8d01019a2d5460881a30e9a24f400d8e80844f010c065891482ef064c55940cb81961f844d18c11127a1b8c191817683e31cd45da40cb92ae000c19c8179025603544c080b916ca12f42678003067205e439a8c3109f2106c29a833704ee25bc47780cb1206182455885f10c360eb4340412b8e6a106c27e853280871acc095891512ae010c012c0d50fc237cc26789a315ee1f8c3c78c8717e600944b789c91325010e4ab838500060ce419b89630086014e06a80b902fe25bc4c9827b00a6090c622404380060ce40c5817f066e25bc46589811326014c27e8b1f04f6228c44e878d04a231144f68819161e010c5aa412b844e24540f886b30fbe20840958991114a258a113c915089203f40f88465093e1cd4001833902f208962978535123a13e420a86b3119a2ac455986df034d07c64c086b3000613f44ab812b067205fc0f8412b8e6a1f844d188cd11de3044095893c83e3232c4b780030672062c0bc833709fa1cd432b83850d662d9425e84cf137e14c406584150f7e095447b84830d461a6c2208d390c8600520b0ce87126205840f8818703df000c198873303d63134483891b1172248448f892f124e2c7c11287e106720cdc0bf827b00a6090c3a941eb8e660fa42df8645049635c4173858f134a1a640f5832501320cb20b0c16103e2061e24d85c31a4d05860c381f101cb0e14001800b01fa143c39981d9120e246c45c8921123e24b4497892701aa2c7c0728b650fc21e340b084bd099e0cdc2788cf5048620ea0c3c1f10e620e1400580fd0a1e07640c3817f120e246c45c892111ba247c496892701aa10bc1bd81ef0f861f2c41089cf0d762e1452083d9182613c40768359152e20ec41c8883105e1b1c44341ef81aa22ec398800b17ea2bdc5aa8c1103720a4c69986e30256137c27c8cd5104626ac6438b1d06a224ac2d88b890ae6184c00a418781fa1cc41c281d90a1e000c0058907123622e446e891f125a249c06a8187066a1f7c3f087e31042268c4d58c870f1e1aec5aa8c13008606ce0b0883b09e1061e06a89211172143c0058277030e1f0c3e581b310422c0c0b086ba830f22ec2df818683670dec21780d50f861f2c41089bd1606273c35d8b851ad2043452083d9182603b40268397152e13c46a188a6830f349c1bd80d50e62002c5fa8b5518221a2c699812b09be147466a867f1056208c41386290ebe321c4088577072e0432095c6e30255059e38e89a482571c7c3918649039e0c92092c4150c36079a08cc5c11349041622084b480a701840298cf481f7240c13f8df681b72654536898881831e3c10b4091852a2d9a02dc42d135900160c180d10271000e00282c90006002c4cb405581a21d7c08680d103061d7c3d18217027204ec0488158800b002c49a8003800a0b240018203001600145fa8307051e2c6c395872309be035402a8be101da063407e8449085e049411380b912421c0c02d893d0612304414a87c30f961f245b38c8f16ae2da441089cf0f76130c46e846b148229ec17d838b0bc203ec479405b8006080c005800517ea0c1c1478b1b0e561c8c26f8055085e099c72688dc80ab0014164800b040600141478b1b0006016c199818b030603542178bf5060e1cac39184df044e02e41568929124223746b280c1194a099c17d82ab127a29ec47983cf14ae0c2460882950bc224ac3e480db03861eec02a405b800a0b2402d40fb855a0cc411682fd026a21c41368239047a083c0e187f080b7000c10180d5085e002c0028bf5060e0a3c58d872b0e46137c1138a251252359413480c11246295c0248a7b125623cc2f081c304fe2bdc59d805b0f861f2c3e4825f1042273c3dd89b508d62c7411e8da901220dfa060ca250e5601ee2e986fe80b7295c53d892b0bc206ca02accdd047901263118a7a807b211c28a400380060b24002400384060ab4147800500162fd41838b1b0e561c8c512803d127a0c2460889271242246c45c87cb155a14042828b03125206340248003125d012645d872b0c92190c0468119055500f6101828f000a) (ReplayFast.packedGroup 6 0x134c0688993004a26045c6881f0fd20cd413b842f119a24c4359803f0c8a1c841918ab3127a1084365867d0bc22d0201fc00f0306265426980d1132600944c08b8d103e1e8c09d875f021a007400187e9066a025c002842f15be03b440a895712de232c4988991007e010c49e86cb022e2d0411a83df022a2a5c62040438d662e7c1918e30807f26444c98025001e060c4ca84d301a226045c6881f0f4604ec3af810d003a000c3f48335012e00142178adf01da20544ab896f11960f3c01f893d0d96045c5a08a97046a221c14d8114807f264c012800f132a26042178adf01d6233449886b30a1e060c09a83230542288c0a281a703f60192012c02512621acc27e8c4f0dc22ac4466801b12621acc27e8c4f0dc22ac4371893d08ca003c4ca84d312ae25bc46688cb01a2060c09a8003066200fc559871b011e2e5c1818043066a1f8402289ab1689010e0078931007e0ca44c886b309fa313c3708ab1082a1b8c361869b09a6014c02181f112c500fe371893d0dc21b0c35984fd189e1194269895712de233446580d10306000c0db872501d603dc3248adf042e023434684310f161e3404780450f9e1e744e0833505aa05ec37a82570b9607fa012c8cd126231f42108aab064637fc35984fd189e2654007803f1562110402a868d15be03ac012848280ab265449e86cb011e1194269895712de232c0c18003008a0cd403085e10dea225c45187cf00aa095c16a406184ee1a0415f8060808b1b2c26980d103061f84022879d138204ec1ef86f480a7134c068818304ee014c340805d00c204ec07580c10f3d00fe4988aab064624f44668c7d011e1194007899509a6255c4b788cb01a2060c00183cf007e1a3414d844d103e1fa43af87a300aa0cd4086813b04f2007408a403f926200fc007406189060ea41c2405384ee1a0449e82c3035a245448182b7184d011636584d301a2000c3ef87e10fc61f3c3ce878f05aa05ec10b89ab089a03242188943042500fe4ca8aab064624f436588cd18fa10846ff899106521acc27e8c4f08ca134c068813500060cc40f889bf12c60e1405380a11962010c1f6803f06a20c0c1808453039a2054596824c80871784309833b131900fe4b780d10306000c1f681ad06a2240c229881f0fd2015413c833480672ab427e86b11c5a09d46278dff149200cc021832d025605cc1c284830d46110400a403394921ac427e8c4f155a119419380f9088212d416d8702804b111c23e401b882a19142d486790e4a029c29840198bc217f461388bc802321a419c400f8006006c10180d5001e1cac3978011004a24c41918989031a274c46587df0fc21f8c4de89a313562eac3c7896f12ae033457b8b551702130c590810d003e1a2c346829701d61d143aa89a7161e288c0cd87ed0fea07744c8862b0afe08ec6b9837b06bd0046396872b1325003e0308011001e080c005801b16361bac0018aa1006600946998c110eb61f8c4e9801911fa0bec3814019800630443ad87e313a6231c4b3894f0f96273c3e187cf01aa09fc00c402580060094608875b0fc6274c4c4403380c20b2400782030016006c58d870304ce0bec012803318221f0c41081b101fa11243e589cf068a03545818bf30eb61f8c3e782950006240c4c48981031a2d645908b81085e0cd404b80ed01de0f646b64033801e080c00d8267004a30443e5875b0fc62c0c53d800b16361c0c03086b300162c6c0018993119a26246ab8c7d031a2c8451684410a020cd407586450ce612d42418385027a050c0b24025926e063405b400f801e0184008c2c911dd003e287806104060354005801b16361bac001844901fa093c13382fb14f6003c49e8c11052a1f0c3e5875b0f9e208458189cf0fc600cc008803f085e2e341ec8345004900fe1018c110eb61f8c3e589cf0f861f3c28780d500361bac0018331118625944a588fb1282006619a817f03160a5400c82d505ae08343bb8799106622dc3c18b668067143c0058b1b0dd6000c481896f12ae09fc19a817902fe062c0198981085e2e341ec801905aa0b5c108820d0952314a019c95712de233428786b30dd62ab427e8ab31c5a14c42e98417156200645008104801f006c005826700c2080c00180330f861f2c4e782c9001d00960d8803e802300945568c63008a05da007c7cf04ce143c06a86eb001e00444a9896b127625fc14a8b8d085e0f6401fc019110e0b5416b85cf0952307200cc6d30daa075a008ca7b0d66112407e801114820d446ab84f91c5a1914338867300a60e1c295803f0766127a008ca7b0c0e08c435988c50fba091c55984f9032626fa007ca7b049e1acc58d8465155a13f41948e2d0ba6006400788c919dd003e53d85d30462014c00780070022123c1e6401994f61acc27e8e2d0ba62c6c5568329193a00643288545057900ce1568c1100650186101801b01662374030800304ce035c5aa875b0fc6274c49440618cae0ab40058b1b0662093c13382fb14f6035c2f0806116aa1f2c3e489cf136a24c45fa81870196295c06c84f91aca38b44d4827507ee0cb40b48530819703540658a410bbe24aa065c8fb12ba032c4be40d994ae182c15540cb83862c8a059c8dd0662000c00d800b1636080c4988bf501960354381826705f634cc06b8c110f861f2c3ad88211606273c3f180d9125e)) (q (ReplayFast.packedGroup 6 0x37c05a892f1a3217dc13f81098fc2284c57c826b1346132425c86870d8e041640080f9820a0aca05ac927060e24cc001892511e6248445c891b0e122fd40c6850f0e622a7448f8383159e24b41bd8b6f01f234a413587df0fc21f9c41089a31382213469580b509be313c39186990d861b8457c836d1b1102d6235847312be02d4013880081f324cc47989211172246c45d8003124a09f413c80f9127a326c06b830b0eae1d4c2fd86f1114627b43af82b31ad20416063802681f30c1c3848bf505a21b8c57a87210e4605442838129111227c4175854916ed037e4998003124a22ec07e848901ca24bc2fb827f15f2037c64d40e58e122fd43988dce81bf05bc358843b08ba327c0ba8a75070902de05b89311266000c16581790e1224946fc88f31252241c053849717ba17dc13f85350b2616e41ff892b167e070c4dc40db8bfa070c6df40d9919a36cc3d3884113f103562428c7281a3233401b84811532047c55a864d0c4d003e37188cd001e032c0b38324819b0d442b140cb919a1c846b281a70c860a44064ce1f117903062e085a90b6a258c4c8898d0bfa070c4ec80bd936e36fa05cc003124902de49880b70e12000c16589251bf223cc494890704fe2f7419f85ad0b721f8449688d5125502de49880b3930e1c2400180a7924a24a449785bf17b9028e2818d3681431acc0f483290581024619186b30e461c840ab8651017a066a03dc3c700c9018e27c8daa80b70a2c4aa4055829a02840a4404780b208a417182e5077e087c0908e67078900fe2dc8a3c806b01440e880348007002c00189970592002c00189348023260407e80eb02da2f8c656817903060604477400f919a1cd438f87230c920c94002c8cd039d000e0088005001e03440c18003007e24a426383390fc22eac483403384ba0ce2008c2c90021001600882c900221ccc0078005006600fc0c38047189a0e0c49380d10306000c48d88b91242241c48f892f00aa24ac40b8b1d01de207c3f489ed066a09ec051405580162fd40018cd3194223cc0fa827f15120cd41a88c88808f03f4008803f030e00cc0028733001e0e140ec80d10006060c49380b9125a143c005891b120e247c4978659125616e43fb88f304fe0cd43ef87e10fc620844d189ab0f1e1aec3bf8c13036500ce0058005163600443998bf508920cc4655803314920b2c02386110b622c045ba4047920e247c31c892a800b00fc00289330022061c0f780e4800b03f41988011007e061c399800f03d60fa40ec893301a2060c2698927085e02e44968b8d15be246c483891f103e03bc076809116ce0dec3af87a3052e32dc6b4874b000900fe16580118022003c49880d10306000c19c87e1008e2624263803e808f0344001818306721f840238993138226ac498800b0a1e1cbc4ca84d314e21bdc6f98b8d127a17dc48a832301bd011e396873501b50046007801101a2060c0018989098e24c419c87e1007f2eac22b40258d661c0c53d8c9d0c0e355c2208501096a1c8c16d8acd00260a942a889b08023000c00781350306034449880250022002c58d807b00aa260435983310e0629ec02d8723064624f402383350fc21f8c4d1878f1822085c48a80eb05ee00fa023c93d01a2060c09a833104ee0b0c48a82fd052a2d5c12289f703da011c4c68209069616bc4b1405b801e24c4012801114f6002c58d8703000604d40c180d100f601544c0895712de233427c84ff1ab201844c6808f00c62ac42e2854b07f2183c02d8903097e134413f882f066a1d943f087e313561e3c5208b1d021a0d740274063801e24c4012801100162c6c3818003026a060c03d83310092240c13f83350fc61e3c031821680ab1acc27e871f0c9623345568ab306460cac05380551561029e53d85e109fa295c0248417131a240c295827f09160cd44b187e10b360d5c551407b926201ec19480a713022644005800f004a004458d86570d661c0c53d85e1016602dc5f2871e816f17844668ab3011e10bc4ab896f1196002c58d850f001e03440c181350006137c27c8cad1ab22ac4077898d0b8a183c2ea85950cb2240c02d827f097e134419a8a1d105e1f94318880d1026320a059c931119a01ec559808f0652029c4c0842f1322255c465800b001e00940088b1b0cae1acc068818300060f0c52b80490ca22634481871f0cb209fc26f8335195a1f843f180ed135621543c78a411aea04341ae81bd187d01ee0538981085e002c0078931004a004458d86b301a2060c09a87210e46137c65680eb00f61acc0058b1b0e4235943818657066219445588a7700920b0c51182fc814f002c0078931004a004458d86570d6613f4556871f065201ec328405b8d66240c18e827f053a0cd402d86a4802303440c18003132a134c19c80110fc21b0c36589ab127a2e34191810880c703ac01fc03f03da03a4511829d05f90186359808d1566193c3904055888212d409782a5196216144d840538d662acc0d340458b2622f2012c9310a1e003c09a8993004a018c022800b16363aaa022c6b31aca29ec30c803f85860c72012c99312ae25bc465800f01a2060c001899509a600944c0842f171a2b7c40a881f01de1f3c3f4875f0f460cd4086813b012e007401f86c30dc62d0449e823507be0454033829b0ed20b5412b8770807f000c0078183132a) (ReplayFast.packedGroup 6 0x245468c87e510261f844d1818d04fe03f402f80630209043e4c0895712de258c1c18405009a36dc3358c750c622642082cbf1136603140dc8a4508c62a6c6ac83690ad6258c2c98b8280c700dc250405f887605bc64c8963132210142cc866e802f1b5c35982f505420c8c48c8bfb0bae08a400b402f815e1b5c359872f0dfe034402f8d590c160e0c27c8d651b6e22ac716400f9206009c4ca82c3122a003c4c685fd038600bc36186e300c624f2017c027120626541618915001e26340e185fd12ae25bc4658709005e063408a80df00f2260403787cb0eb6226c581884d0fc6227469483390de234ac37b827d04f22bd40b186c90992057c417880d021614641cc840e80df06340e185fd000625e44ab896f119627646a582b9020a1a2c14b88a3113a228406280d304fa09e43f4875f10ae213467e83390ac6157c0af816306a2118c243810b0a320e644b1402f920626541618915038617f4017893d0d96018e56889b2805f26541688903058624540e185fd000625e44ab896f11961c24031898100de04143e4875b0f761f8c11b833f005e0cda082c1c30bfa352c68088a30fd21ef419f8337046e097c622406f86460a844c48903119a1acc384827701f609fc39089930c5219143248053008626444d0842100de382c056896303f2165c6df837b01d6332c42940638646262448185fd12f2255c4b788cd026a1c24232843b090a13f4555810f0226018c51f80fb0c5203dc05a8a8302f226442968ae30c9638cc046400f804e26541618915000625e400786990d361b0c37186e10dbe24f41b68461018a36cc4e681cb0eb6278c2b8400f804e240c4ca82c3122a000c4bc895712de232c07e800f0a1e063406c8993020a24f436580df0bc217b408b8981024234a413587e11346270407c8d0a824318042f682950d9609f413c8233190a26cc50787c30eb612e43e787e302a6287208bc5b51b1e36ec46686b3087605bc64c86a5111a0e142a4834f1b6632c46f5850106d904160018979119625bc4ab89950586245406c89930b6a363c0c6870905a204144c080790bda18040848d2904d61f844d189c101f220043648d0a81f3220c07c41098c0217b406c818d04fa09e41198c8502121f0c3e5875b10422c0c42687e30a32145419c84b915ea20bc0af880d08e6042c1c7840e821306341588d010d0e200425c8a0e80f3063403c81091a5101e60c6827d04f2045c03c87c30eb620843f1889d06721bc46718af50d0a12ca08bc18d0d0e1a343788897114620843f4833919c612cc57a407985660ac406980c7037631d467e874509ce1d8c08b80790de1045e44b88a3114220843af884d08e6042c28c838f009d0416466843b157e15241a78db31a21037e14a86cb0de22be444b88a304fa09e43e787e913da054c4e689b30ee6034c0638aca816f16d46c78dbb119a1acc21d816f19321a9444683850a920d3c05b8cb081b317dc13f8d1915f21f8434386c91346270415980d3020902de466850118fa2ac41b6861300de26ea007c903132a0b0c48a895712de232c384800f1bee03ec2fb80b7127a1b2c14a8116816f26542fb800312f2262406882c3122a255c4b788cb0d6604d438482d1064602dc19b87e10fca1edc4d189c110261bc437b8cf30d0e1b2415982b11006034c06381bb07a60f743a6866b04721ec4130821a816f0a8416885f7130226240018979122a255c4b788cb026a037c0bf818b15ea099413180b71b1e048408f8a5d03960362090c98112c60e0c6db89910b320dec2be866681bf17dc0018a13067e02d43f082650f6e268c4e086f119e61a1c36482b30562200c06980c703760f743a68c2b0471003e4c48903132a0b0c48a895712de232c198800f127a0bfc365829501be264c2fb827f022f1bc444b88a30f9e1fa44f68153067e26644e689b303160c240698d2e81bf233435987090cae014c2da815d0326269438e89be81a31acc21d848509fa05bc64c838513d5003e4c48903132a000c4bc895712de1acc09a82a106462aac39089810c52003c4c985f704fe02d40bc80b701a2258c1c18db7132216641bd8667141221fc34188610aed02de2c983c70b76168c33380eb12c626446de887a816b284c19f87e10fca270440986f119e619ac36483d31005003e2da800e804f23cc00180270dae24c439582cb0e122fd41988925120e099c37f893d0bc201fc49580b5038626cc3e4875b136a1f8c05b8d19125e2a7448f83831b7e24b453e864501320cb4138858e816f249449480a7092e36a43c9892c80ff1b5c39586ff0bc2000c492870917ea02bc2dc892f15262f7413f8499125234a448f818d0fca1014409807e816b122421d8947140502be36b8d9e804f000c05b818d1262249448d88b9124224cc47982cb120e02d419c87e10fc6268c4e0878f1a9624ac2dc80df1b1e009c49785f704fe325413580798d920412013c9271a9624ac69589211172246c3848bf50e622a7448f83831ad22b3c496837b16de04142f0860100f2200441b80af004d041669586f10dee1a1c2648104816b24cc001892511e61c245fa8307016a24ac2fe81c3022a24bc39885bf153a039448f848907060b9c49685971b7e226c42b889d1a9504562fe8d1904fe1f8457c89a30d0e276205ac93311e6248445c891b000624940c685b91b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0278a5d132211a403e85370c56077c2bf40278dae260447781831206000c4bc895712de232c3598331058624540678027131200bc4c9827f1a3237f40cf826b0fc61f943f381bb131a1e3c409884d020e04344ce899f01da269c2f38703021e0c742dd8ab9015500be36b86b30e121c0c18e82fd0e461c8453e864314f632746ab843d09622afc6ea888a804f245436b89030d660cc437f87030bc20c7417e8d650e42355c6ac85d31326263413f81c305721f243dd89b5046e36a410589911116193c0484019892a0dd2007c0251302001447781831206255c4b788cb006e1c244ca8019058624540078df701f6009a00cc995004a260400288ef0306240c4ab896f119600dc38482c3122a003c4c48019132609fc013c5f7067e37f43f081c11346270407c886a803323bc0678183000625e44668331005e12544b18383008a264403c8053004e0a4421e8019009601ba03cc6990dc61b8436f893d15620a544e680c10f9226d403c80db131901e61b68568804f233402982910032009c037c98d038602f415c404583da38aa013c8cd00a61acc2da804b019613e425a83070646044449e86cb052a294c4e6400f819e060c266800f1be6009c506402f91de033c4c088cd01fa00bc216869b087a014c1488421003214ac26f804b131a070c037804512c501be15c87c9136a1f0c4108b3b08d60e2c1c885648097108414885b51bc60322022cb99172a0e1a017c8cd005e1b8c37086df127a2ac414a845b082a2cc41f380c115022b0429583fb117900be466805305221084295845b005e13e41b18e03023100be466805308421acc295845b149613e46dd86a50a6e38f44c6837503860f9c0228a58804b001447781831206000c4bc80370d6610ec01786d7004a1cbc3968989132634643f187e70f1e21341618915019e067c4c68c9900f2121c0838963070a2d0a012c005006e00bc36b800312f210ec477818312061acc07e8025132609fc03789151bb2033c4c48d19033e1f8c3f287e7131a1e3c409884d1932264403c848712c616640254079887629344cd896280df0b0c01b40258dae1c2438182c3063a29f4012402f91de060c4818995005e09fc2fb833f0fc2268c4e082c3122a033c6a4402f805e26544778183120625bc46587091bee13341618915019e37cc01987e1067e09f413c805f15ea056c4ac879f0eba1d6c4508df080bf29bc4e889cc805f26540018979087623bc0c189030d660cc407e802f04fe17dc19f87e113821bdc2668989090a13f4295847d0a5e03dc0548194805f265423288ef0306240c001897912ae25bc46587091326006c4c484cd005e121c4b182c3122a033c6f980330fc21e344238155067e041c6ce82791a0e056457a85a1114629ba017c8ef132a000c4c9801b131213344bc843b0306240c4ab88cb0d660b0c48a80cf1be600cc3f0833f005e258c0b7898d0bfa371c037402f9be6211c3c68c811ad2341c3e580f88037119401781f100360e12025c40515c232fa01bc05f1262012c01b82cb11e6241c0cf807f1255012e02f8931000a237447982cb03061cac3848bf50dae000c492891b1172248449780a7120e03940a5850f019e1224057891f124e24ac0e182b91a0a1f0c3e587c90eb6012c02689bd16061d744da87e3020e03b40778079060e0cd413c8c750eae1dcc04082970a7a21e451d87ad016624b40f08645013206ac38f8507041e08bc251811c8167165c1bd8dbf0c7a15da03cca2514fa18a449685390b2e330202fc0051262017c03c80b31266133447985f71b9502ce47888e1116a238c46c80d90596236a03cc8dd0e12000c49288f3125237e45ee85b9059624ac0cf890680bf24cc4798931016600dc26687090006249448d88b912420b2c497890701ca033c2448df3124e1f8400780271a5100de00288dc8037191435788cd09fa28b4627801b156100be4bc89811b8212146a24027831a048408440178fbe1f843f288211382204c378832f0d0a3182002c0050592009a007c0df00f100160138903001e005c4c680050bc217cc53d872d1325001600189790586245400b898d000a26240c681c30dae233435980fd005e24f44d987c90eb626d43f18d1913261cb437f8d57087a028c1448037060e0ca455980cd00be0cd2066c6d70e5a1bfc6ab843d131a233408285c10ffa015c20f8991070e14e406683b2820b1284501405f8dae1cb437f8d57050e28b428086450ce6109c4c88143027a36fc0b28962806f355c39686d7119a1c843918a7d0c9219cc338850113220e1c04685391b7e158c4b183511a6900be17a8b8f1102264c105827f03f900160e1800312f21b5c4b788cd11961acc09a87090e5e1bfc55085e1127a26cc3e587c90eb62c0c3dd89b510261f8c002899304fe35d411e823713220844106802f02f205fc0c5875710f218fc01b8963092a382c63d848115620ca41fc40378b36159433483d106b63372017c00312f225bc46688cb026a0cd4183830b0e421c8c6b283f90c9e13fc55889a1011a0f3c705808f19ba35a44b140058e5e1b5c46680531aae021427c8004802f000c4bc86d70dd6255c4b788cd026a02bc4c9802f131234643f3884d002e24f402f85e10bce17e40828963006e16ec5154105831a000c66d8b27094a1d4441984dc80bf262400189790586) (ReplayFast.packedGroup 6 0xa2c05383f90bb6174c4c8888b02da055c511843f03ba07d4446824d131a01746b981370f46219a053c6b31aca245447780cf1326255c4b788cb1562023c1e7878d0f3a268c4e0813705660ae46798d0f004630ba04cc2a1043e35dc0504041819e255c4b788cb01fa010412d833f1bfa1f843ce89a3138237cc1598cf31a1e0a5c26a829901231d444d3879900460472047c6b3122a23bc06787210ca230040cd4041927a25bc46688cb0e122bd4020808f02da023410f888a80c31acc183872309be1c843148043130226544c982c3122a000c4bc895712de232c1168083127a1b2c14a8309061600a406280d3018e01844c48a0f099212e4048818f08162842048c773143a014c3a44061932a24f436586b30e461c844c988cd09fe0194359872309fe3594287893d026a1c84558807700c202140c98651028e2c1409980bf01d101864ca86cb0c52264c4ab896f119a232c0468061050a09bc4c8808b016a1bc414088970ee61d242a08053110e10d40ff408b8bc20c640e9824c81030a5436587570ee620d43a484d70a8210d42548e7d0d1e06843ea82d880530a5436589cd00be2fc43e1875b05021f3c44e808119e61bc43d988bf086a12a401482d903520862041c8cd01160a8417880850106175c0378506808726544c982c3122a1acc0018979008623bc06780910d861b8c37086df127a0c2c0384091860e25bc46587090e462aac26f8989099a37cc02f87e1108e063c19f851704f6198457a86f702b6228c3d189588087000c4bc843b132a264c161891512ae25bc46580430d861b8c37086df127a2ac414a830906162c2c4b18071018a034c063846106da01ee4c6831910ee166c3b98e511be901c64ab896f1196273401c875b131222747068b3d1319010e001897908760c1c4c982c3122a1acc4ab896f119a232c19880fd0e421c8c55585010a0a262400d893d0d960c241858039018a034c063804300cb0fe42ed85d30c9a2644046806d051609340dc81d30369010e49e82950d96264c4ab896f119a232c55880770086023c04287730ca21d2464c898d1a3e2cf2029c6cb19e617942a182150f4a225a021c08d0332051c5828133017e028201cc9cd00be2fc43ad84c90972094a00dc8cd01160a842538ba5010a11d407486508023265402180fd0006001449882c3122a00e40c180cf0036255c4b788cb045a01fc019893d099a1b8c19180111311010e4ca800512620b0c48a80390306033c32b896f119608b402186e300f224f2021c30701fa000c00289310586245401c8183019e006c359872300fa137c49e8011131213346f9884713b5004615086b30e46137c1618915119a014c27f80430842186c15780eb00221a343c8401b826a0a3435988cd0662006c4c48197099a017c019893d060e1b8c390872318fa190c2808ab100e210640328207015900e6002893105862454001897912ae25bc465822d01fa23bc023893d007201ec4c4818d012201fa03dc28d119a01ec37086df1562186c09284150cfa1c6c0ed407b851a233403d8053032610844df86090e3a13e45cb8ab080ff0a5436583390fbe1f843e789a313820b5416b89cd136629bc37881a10b9602c425480d3038d01ee3598d65008e2334390872300a601fc32184ff1b662ac45f182a300f5024618388ef007200144988047127a195c1618915000625e44b788cd119608b407e80910d361b8436f8ab10c3601e4062894d08c20d8c1f184a103ce075203cc30b06120a5403c4091800a24c44778047127a0c2c18483070586245414a86cb0cae1acc4ab896f119a232c11687210e46190c32484df00fa0314063807f1312283c25c84c90122023404787bf0eee28746948af90f32172c3ef811b0f9e0b62048c50302e205ac5588077028d01fe35987210c921c8c1468053134210846b284ff00da051c0568b05026602fc0fc407d86160c2414a865712de232c002822d00f32fc409887be8073001449882c3122a011c49e82950d96255c4b788cb045a000c00d8989031a00e419c87df0fc21f3c4d189c105aa0b5c4e689b314de1bc40d085cb0162034c70c40478646011a01cc003003626240c6897908760014146865712620b0c48a86b312ae25bc465822d060e011c49e830900720c2c03c869d0dc21b7c558861b1612258c03e80c501a6031c230836f07c60abc33e80f50c9220fc47b819d028101f614a8bf10c762d4a03cc00512620c1c023893d06160c241618915052a000c00d8989031a195c4bc895712de2334465822d18fa023c3df8d2917e21f8406980b7134633f468e898c807300144988307008e24f41848003003626240c68465051a195c16189150d6625bc46688cb045a03ac0af8039011e31f434e86e10dbe0b0455881f5160e01dc71a403980721efc0638bf0808f233437182a105e21adc30d804680df23344d0804b80b204b2022c8ef035e24f436582d7023612b4255846e806f1a6437086df1c7e0db42b8402f8b76047c52e4027899a033c012cb271be6211a007c5ef0309001600282c9006d001601b80050006232c4b7895712f2240c4778183004a260400780270e5e1cb44c4899304fe34643ef87e30fca1f9c4de878f102621344ce899f05862454067819f04d637f4083810d131a06e40dd80ed134e1d242f387650f52043c1c485bb15de)) (q (ReplayFast.packedGroup 6 0x2aec15987cb0eba290c07189588047096c06789ed0f460ae41598a4312b20a5c011809302b633f200fc011066200643a1865713120c1c4ca800512621acc1618915000625e44b788cb045a03f44778047127a1b2c14a83090616007c4c0807d018a034c063808314de132425c806305621f2c3ad8b03109a1f8c19f87bf0136137c39486451322025c54b810b08ce39f2031c6f10bc226244ab896f119606e40318d3f1319018e2da8063153615aa041c657132a001449886b312de232c1168897114622843f4875f109a0cfc3df8097013a026c085851b09be138423384c90e52221c3228a971321007e002893100220cc400c874311de011c49e830b06122654365898905862454001897912ae25bc465870901fa119400f80d3018e01dc53786f1099212e42f08117131a365c1a3874d087206fc73e4077818e195c4b788cb045a228c45087e90ebe213419f87bf012e042c04e80f10136146c3c284a5107613d200fc01106621d0c32b800512620b0c48a896f119608b403c4019932a00140088931058624544ab896f119608b4384850f0e6a37dc00c80cf00ee260400f88a319e6343c0478083067e37f43f087e3134637cc3c782b309aa040c14b82991529020e465896f12ae2654116801f114633cc687808f019e020c045816319861a34656408f819e020c07680ef01160cfc6fe87e10f3a268c6f982b309aa0a5c048401f819e020c3f4801f19e20cfa045c27b05022bd203bc8cb12de255c4ca86b30586245400c80cf010624f400189790e1210ec24284fd147e03ac03b4083939a0c2c02f8bf10eb61354260825280ef0b0c48a800312f208b416882a100ee074c0214077932a232c4b78957003e228c067898d167a1a1c3c84043805e030a00fc0cf0fd227b43af87a3067e0ae4159810304f60a0414b8299003e2bd43a2815b0ed204e409b84d500cd0066287899505862454001897912ae25bc46580fd11de006406980c700862604020893d0d960c24185806f0de20c6403b81d3005d01de465896f12ae2604365806f14de000c67986f10bea200c252843512c60e0c6db899101020dec1408a1b08d501be14a889711461f3c3f489ed067e0ac4140877319fa28ec032c1a50342221c16c84350235010e477850f060e26544bc895712de232c232848501a2044c04a898d063218a449e80b50d960a54184830b0502348459e401992ae25bc465822d00322604020805d1279010604c806e803312140688095131a24f436589cd13a22cf2008c00312f2001438489310d66004436b82c31b361c0c48a88ef05e6033c49e801913122fbc00280110082183c53d4041800a000c4bc89310d66004400c8989060e010c36b872309be1c0c179893d06160c2416189150036264c14a87091b3623bc067818312de03f40208a7b087a178430f898d020a0e244e68bf116ae1f2c3e4828113ba21344da81c500421464331856480871acc36b87230e42233421d85010a0a010430785db0c9a176404686a5051636ec0e881888083012455840198dae1c0c17987091b36012437f861f0c1e2ac421e84f91aca109c56680090176117400c8af08037186453d401192621acc001897912ae25bc46688cb000a265416189150022264c020801b02f2060c0bf818b031a23bc4c4804b008624f44c086cb052a0184062807b05ae04440a3806d00ee2acc6b28e2f00c901ee03080d3052a1b2c3e987cf0eb61f7c44b89b3066e1bc413d88bf19fa10d40d2880880cb24f436589930d6623346b287210e4613fc0328ab100ee051c5828133054a03a4050865080c30a5436589cd00be1f0c3ad87cf0fc6227416b83370b121bc200dc00512620044020899513260b0c48a86b3000625e44ab896f119608b407e807f067224f43f087e30dc60c8c3ce89a313821e3c390872319e6006c04c808311de033c5458d0f056600cc14b829909aa023c4d385db0046222c088813680370c8c371800312f2006c27e88ef1312014e06784cd006501064ca899305862454359800312f2255c4b788cd11960c1c02081790306063447789890096359449e8309188a31a4416804300a61a7434d86df15620f3c03b8b310076031406980c708c2051c3a6836f07c62c140ce883f0a62028416081f901e602340fb85208077017c01d84a509ad014e0018979008205e40c68989030623bc021898112de232c025893d061231a44168c45132a1b2c35983071aca0ccc0c5817f13260b0c48a8957119a1c84391862909be13fc01d80c501a6031c07f874d00a601841fc85db0ba619344c8808d00da0a2c045824d1412074c2ca898c80c325e4477804b127a1b2c4ab896f11962ac40ff83cf00ee10d40a3846f02222c1409980bf104a12bc0748081132100ee4c086cb131225e44e6805f0f861d6c410889d167a1bc44c685f503a600bc26b8963070610d46db803b08d5010e2428bb8808326544c982c3122a000c4bc895712de232c11680431302010434d86c30dc61b8436f893d15620a54184830b0052031406980c708c20d8c1b6807b12c501060218981060e26544c982c3122a1acc4ab896f119608b439184df00c223bc067803d1312010402ec309061600a201ec0cf099a37cc01e404181fa24f404c82a10586245447780cf0d660c1c39086290e46264c0018979119a13fc020815b011a) (ReplayFast.packedGroup 6 0x24ca018c6e30e1210ec2448bf51a5a05d40188221070900c66bc8175070a29fc2a280310d4a0aa41a4402f88761c245fa84891af2384a016c001059200b2007c8dd125e247c007892a805b0ddc00040298e121ccc5ee84970f2616e42a840218912251c3c983851a2d007e45186f680330004008c2c90171000e03f805d00f100060028003066203f446689790022006436b872f1ca62454000801f018a033c47782fb0e0a00a421e80a3148a2bc4250836b12621acc6dd86a5004201b41458055024e20fc0e48c4880430664046814902da028200fc01100321cbc4c480051ca6000448a872d01fa24c4010801f17de24f200fc323003d0086002801100321b5c397872d1326394c00089310d6603f4183801f127a0c241858915052a26244c08931031a000c4bc895712de232c01688ef005e1bf401b898d17e227345ab82810f961f244f68771160621344da8763020e267c4ce8a1d0da614ec2f18020806f26244c088cd01fa27dc0e98991006e2a342b9803b0a920d441b4837112c612841e4837b148a37246aa87f909be364201bc0fd0b7600dc25086a3149636ea01dc1d3151a38142a38ab0806f24543c880eb078d00be14a818d12ae25bc4658c150e0a26342f0802909462fc44e68b5705021f2c3e489ed0ee22c0c42689b50ec6041c4cf8a1d0da614ec010c68f08ce336c28c804f0cc600842ae402d931206340018979119a03f417d8705005210f44e687cb1606041c075802d193e36cc250846106d636ec1e48127144d00b615181e50581007e35986d705e60a843d08ba305ca05b43dc819b005219445484001922a1cbc00189790dae0cc407e843b126200dc00080c5019e23bc17d8baf153e118460a8705090e00b40148375029e028c0174001922a000c4bc8931006e24f4397898917de000c396872f1312063448a893112f200dc49e803b06160c24183843b0d6211944c986d712de232c38480010dfa010c280801f148e01041e58135127a264c6aa8045025e263404489f70ca1010e0018989031a24544bc8037127a00ec1858309087611944c9896f11961c24021804188ba121c02089628087000c4c4818d122a25e401b893d00760c2c18483070d62264c36b8709008a26340e98042808b04d400189790876119448a818d12de232c07e8bf1139a010414087c312c61d5c4de84870fea292c1be8dbb01ce1a9407a8c5f0a6e0b044c881dd0b2a15ea021c6b10dae27dc0b7804308b2310c71085730ae22ac435083c701ea11d441f8729005619441f680850855010e21d8ccf149636ec71e4041852a06344e68b570f96213459384bb04e5000614a846512f21b5c4ab896f119608b460a8705131a00a4251801f17e2273408882810f9627b43ab87730eba1dac09c81370996287403386d30a7600043bc868e80770c2c184830712f210ec23289930dae25bc465870911de0bec382860f0052128c00f8a4717e2273413b82810f961d5c426884309ea00ec22e84871cf500ee6d9813f054607245b58249043a194201bc43b0dae233417982a106461e844408abf05ca2e8c5d98d7f0f7215440148241047e07b40cd8a47109e23dc2c08051041100be0cc8085051608aa014c6231c4d007e2808426803300444ab896f119600141168331132a24c416189150032007c4c48743031a01fc49e804700a623ba00fc019132a0014008893105862454001897912ae25bc46587090a1e37dc00f8179030605fc0c588ef009624f43658061018a03fc080802f130212144a68028805f232c4b78957000625e4477804b127a018406380d3018a0a54365850f00f60b5c0178a6f19e61bc42548e14805f23bc025893d052a1b2c16a89571196225c451882113da01144d9879703421d32014c6b301aa121427e80d106f2118c296898d06a20ffc1d18b3d12c622743fc839c803f1c24008850f1bee1cd400c8995000a24c41618915000625e44ab896f119608b403f8339127a1f843f186e305420c8c4d189c10f1e33cc00f80c5019e1974477401f85422654359895712de232c11680fd05660ae43438297053206e43788319005e010c4b180411ad223bc68781c680332654002801112620b0c48a800312f2255c4b788cb0e1200640bc818302fe062c0c6833311de26246fb804b0e6a24f43658309188a31a451d882d003e031406980c70e9a00dc242894d005100de4ca86cb131225e44ab896f1196260401b8a6f0de20c642fa81d3005e02041c18db8806f0a5444b88a30f9e27b403289b280531acc06a848509fa0344231852d131a0ffc1d18ceb12c5007e4ca86cb131225e44e6875b113a1bc418c85f503a600ec01b80d080330c1c4ca8005002224c435982c3122a000c4bc895712de232c1168709066203f400c869d0d361b0c37186e10dbe1c5c49e8ab106120c2c00f89890e860a3430d8029018a034c063894d08c20db41b1836f07c62634250867b08ca0f1c03b80f51b2e30d441f402980220cc43848005045a265449882c3122a006437086df0dc624f4184830b003e1d0c32b896f119601e200fc6c30d36000c4bc895712de232c2878df7003e031406980c7129a1184242836d1302263459e80cf00dd007e4ab896f119601c401489808033265449882c3122a255c4b788cb0e1200644c4801f019e13346f9805f0fc20cfc12d80231146))) (q (q (ReplayFast.packedGroup 5 0x1182009c539031a1c8c39084df0c52283c2bb84c910be270467f88051aa206fc63c400d805a001c49e800f0002006439984971a4e061c3c980e50b2616e406b891b11722484499892f1256326c493891f125a17bc6fa8877167a0dec29c81c5037e225c45189bd110e1fa42bb8437182e18c43b64007805a00640008015000e125c24c800d11d22374499892f1252009c48f400d802a00640008007092e23a401686e30e122fd439888dd126624a406784cd007a2b540194009851a16fc0e989d50c2a16742a486810756029404281f3007d001e016801505a2003c0008019000a1c240728013000e23a400489290042033c46e400983a616e4638892911ba24cc497891f019e061400b8c90800f03943848bf50e66349c3c981fb0b2616e410082051176246c45c892111ba24cc497892b125a17bc29c845d087e007c41b8007060e0c940be806b006a216c6704007800e1b8c6b280090e461c84035807509fe0034326808c803f1a8c34f8b708027000400c80e5005a005437182d1001e0ab43848bf5000a03f4062801311d224a401081d30b72381400b801f17162bb44f882a901cd008645c892111ba24cc497892b124e13342f7803d0066284c273808a802f23a40e985b90a8a0e1c494801711ba24cc497891f099a009200bc3691cf215cc1d780570851004e00a802d055a0064000800501fa005c07380130041005e01680010032349c2dc82050402164c39987930e122fd40c380e5002a003c002802b00120c1c48d88b912422374497892b124e247c4968183151605f41bd8339037e219c4518bc9126617bc43580170f5609ec0ef400980121b8c6b287230e42055c014800d0446174c126402987861944525821f0d460baa010cd270b72081410080fd055a1c245fa81870dc6039c21f82a90d4a00a42ee8ddf08b5005637180190002001419880fd00b20bc400a8497004200bc41b800703a201cc5d88dd100620034111824905160c94436808c80630bc40e880731762001c1b7803510c6053c043808c805f0bc41548444802b00640028059000200843848bf5005e1b8c00381d114ca1174351843d1d220054192822300b500be22e843f11760d32010c0e101ba20da007c02d0002006407e848900420394399800f127a035c4948023018a34b2011c18d05661d6c3f188b9182e246c4908933007224ba00fc60d170d003e00080fd00320084399848901ca00b4002802f11d224a400780311a5a24cc062892f003e00cc26688dc803f23742668df30fc20cfc48d88b9124224ac01185ef003d00c621d8bc4801f000407e8019004212240728733000a00bc4948031001e) (ReplayFast.packedGroup 3 0x174466d82d313ba007409b400d8e561b5c3848bf5092e012437f81870c3e183c12c843d0555002639586d71ce9001e001800500020b24497872b0035000e00082c9005a00640008005045a003c003893d01ae0034001891b11722484499892f1252326c493818d004601fc06780d3018e0c24185806f14de33cc59e86f1099212e440384031256178445f8a1d0ede2b1c19f8069123e1f94026809e80070034016800701ae24f4007800100321c245fa8005045a1cc42df828d153a00241c1891b1172248449989291256326c493891f031a000c03f80c501a60c1c173892d06f6165c009869b0dc21b7c491861b1672)) (q (ReplayFast.packedGroup 2 0x24c416388d7058a002c4cb800180020b2400080030e5629ec00380010006001400887090e56366c3c380090596003449488e901ae24f436b8bf50bc2187c311860f0556128c46e80cf123622e4490892b05662fc45ab87cb0eb609ec140875d109a1f8c4cf89d3182e0c1c50e8a250e461b4c29d862909be) (ReplayFast.packedGroup 0 0xc16688eb1d4e002c0008b188007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2373647 : (runProg 6 (evenMask 217) (s2373647,get4 s2373647 0) p2373647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h30 h44 h58 h59 h64 h84 h92 h110 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2373647 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 (R u84 Z1011 84) 92),Z2022,Z2773⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3829,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,Z2221,Z2911⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1549,Z2420,(R Z3206 u122 122)⟩,⟨⟨Z768,(R Z4144 u60 60),Z768,Z768⟩,Z1799,Z2621,Z3401⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1054,Z2057,Z2798⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1274 121),Z2274,(R u121 Z2943 121)⟩,⟨⟨Z628,(R Z4039 u27 27),Z628,Z628⟩,Z1591,Z2468,Z3259⟩,⟨(R u1 Z817 1),(R Z1843 u44 44),Z2676,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,(R u121 Z2102 121),Z2833⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1393,Z2339,(R Z3099 u122 122)⟩,⟨⟨Z684,Z4071,Z684,Z684⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3315⟩,⟨Z881,(R u101 Z1891 101),(R u84 Z2692 84),Z3547⟩⟩,⟨⟨⟨Z264,Z3787,Z264,Z264⟩,(R u7 Z1145 7),(R (R Z2168 u110 110) u122 122),Z2875⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,Z1494,Z2383,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1737,(R Z2565 u58 58),Z3341⟩,⟨(R (R Z942 u20 20) u27 27),Z1931,Z2753,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1019 84),Z2030,Z2783⟩,⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1215 84),Z2252,(R u57 Z2926 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4018,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1555,Z2432,Z3211⟩,⟨⟨Z774,(R Z4150 u60 60),Z774,Z774⟩,Z1818,Z2642,Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),Z2061,Z2806⟩,⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1280 121),(R u37 Z2285 37),(R u121 Z3027 121)⟩,⟨⟨Z635,(R Z4043 u27 27),Z635,Z635⟩,Z1597,Z2480,Z3263⟩,⟨(R u1 Z830 1),Z1852,(R u84 Z2680 84),Z3500⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,Z1123,Z2117,Z2841⟩,⟨⟨Z444,Z3932,Z444,Z444⟩,(R u92 (R u84 Z1429 84) 92),Z2343,(R u57 Z3111 57)⟩,⟨⟨(R Z701 u110 110),Z4085,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3319⟩,⟨(R u84 Z891 84),(R u101 Z1898 101),(R u37 Z2706 37),Z3568⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3801,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1165 71),Z2188,Z2882⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,Z1498,Z2392,Z3155⟩,⟨⟨(R u71 Z739 71),Z4120,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1752,(R Z2588 u122 122),Z3372⟩,⟨(R u84 Z948 84),(R u101 Z1938 101),Z2758,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2048,Z2790⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1227 84),Z2257,(R u121 Z2935 121)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,Z1563,Z2437,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z788,(R Z4159 u60 60),Z788,Z788⟩,Z1828,Z2646,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3743,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1080,(R u57 Z2070 57),Z2813⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2317 101),(R u121 Z3037 121)⟩,⟨⟨(R Z647 u69 69),(R (R Z4047 u27 27) u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1606,(R Z2485 u110 110),Z3295⟩,⟨(R u65 Z849 65),Z1866,Z2684,Z3521⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3764,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1127,(R Z2142 u58 58),Z2855⟩,⟨⟨Z453,(R Z3943 u27 27),Z453,Z453⟩,Z1447,Z2347,(R u57 Z3118 57)⟩,⟨⟨Z705,Z4091,Z705,Z705⟩,Z1712,Z2537,Z3324⟩,⟨(R u84 Z902 84),(R u37 Z1906 37),Z2722,Z3591⟩⟩,⟨⟨⟨Z289,Z3816,Z289,Z289⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),Z2886⟩,⟨⟨(R Z519 u27 27),Z3978,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1534,Z2406,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4127 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1758,(R Z2592 u122 122),Z3382⟩,⟨Z961,(R u37 (R u7 Z1971 7) 37),Z2765,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),Z2053,Z2794⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),Z2263,(R u121 Z2939 121)⟩,⟨⟨Z618,(R Z4035 u27 27),Z618,Z618⟩,Z1581,(R (R Z2460 u44 44) u64 64),Z3251⟩,⟨Z809,Z1837,Z2653,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1100 u30 30),Z2086,Z2824⟩,⟨⟨(R u65 Z415 65),(R Z3905 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2332,(R u121 Z3041 121)⟩,⟨⟨(R Z675 u30 30),Z4059,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2490 57),Z3302⟩,⟨Z864,Z1870,(R u84 Z2688 84),Z3530⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3780,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1135 7),Z2158,Z2862⟩,⟨⟨Z459,Z3961,Z459,Z459⟩,(R Z1472 u30 30),Z2352,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z716 7),(R Z4098 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1727,Z2551,Z3331⟩,⟨Z907,(R u37 Z1910 37),(R u101 Z2738 101),Z3610⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1184,Z2217,Z2907⟩,⟨⟨Z540,Z4008,Z540,Z540⟩,Z1545,Z2411,Z3186⟩,⟨⟨Z758,(R Z4137 u60 60),Z758,Z758⟩,Z1765,(R Z2616 u59 59),Z3388⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u101 (R u71 Z1997 71) 101),Z2769,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1013 84) 92),Z2025,Z2776⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u20 20),Z2222,(R u57 Z2923 57)⟩,⟨⟨(R Z567 u28 28),(R Z4014 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1550,Z2424,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z770,Z4147,Z770,Z770⟩,Z1813,Z2626,Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1058,Z2058,Z2799⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1276 121),Z2276,(R u121 Z2944 121)⟩,⟨⟨Z629,(R Z4040 u27 27),Z629,Z629⟩,Z1592,Z2469,Z3260⟩,⟨(R u1 Z819 1),Z1845,(R u84 Z2677 84),Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,(R u121 Z2106 121),Z2834⟩,⟨⟨Z436,Z3923,Z436,Z436⟩,(R u92 (R u84 Z1422 84) 92),Z2340,Z3105⟩,⟨⟨Z686,Z4073,Z686,Z686⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2506 57),Z3316⟩,⟨Z882,(R u101 Z1892 101),(R u84 Z2693 84),Z3563⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3789,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u7 Z1146 7),(R (R Z2169 u110 110) u122 122),Z2878⟩,⟨⟨Z485,Z3969,Z485,Z485⟩,Z1495,Z2385,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),(R Z4111 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1749,(R Z2566 u58 58),Z3351⟩,⟨(R u84 Z944 84),(R u101 Z1932 101),Z2754,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2031,Z2784⟩,⟨⟨(R u71 Z331 71),Z3837,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1220 84),Z2254,(R u57 Z2927 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4022,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1556,Z2433,Z3231⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1822,Z2643,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),Z2062,Z2807⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1282,(R u37 Z2291 37),(R u121 Z3028 121)⟩,⟨⟨Z641,(R Z4044 u27 27),Z641,Z641⟩,Z1598,(R Z2482 u110 110),Z3291⟩,⟨Z833,Z1855,Z2681,Z3501⟩⟩,⟨⟨⟨Z156,Z3761,Z156,Z156⟩,Z1124,(R (R Z2138 u44 44) u58 58),Z2843⟩,⟨⟨Z446,(R Z3933 u60 60),Z446,Z446⟩,(R u92 (R u84 Z1435 84) 92),Z2344,(R u57 Z3112 57)⟩,⟨⟨(R Z702 u110 110),Z4087,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3321⟩,⟨(R u84 Z894 84),(R u101 Z1901 101),(R u37 Z2710 37),Z3569⟩⟩,⟨⟨⟨Z285,Z3803,Z285,Z285⟩,(R u71 Z1167 71),(R (R Z2191 u44 44) u59 59),(R Z2883 u64 64)⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,Z1499,Z2394,Z3158⟩,⟨⟨(R u71 Z740 71),Z4124,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1753,(R Z2589 u122 122),Z3373⟩,⟨(R u84 Z950 84),(R u101 Z1941 101),Z2760,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2049,Z2791⟩,⟨⟨(R u7 Z337 7),Z3866,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1235,Z2259,(R u121 Z2936 121)⟩,⟨⟨Z602,Z4029,Z602,Z602⟩,Z1568,(R Z2457 u44 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z799,(R Z4162 u60 60),Z799,Z799⟩,Z1830,Z2647,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1089,(R u57 Z2074 57),Z2815⟩,⟨⟨(R u1 Z398 1),Z3895,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2320 101),(R u121 Z3038 121)⟩,⟨⟨(R Z651 u69 69),(R Z4048 u27 27),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1614,Z2486,Z3296⟩,⟨(R u65 Z853 65),Z1867,Z2685,Z3524⟩⟩,⟨⟨⟨Z180,Z3775,Z180,Z180⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z2856⟩,⟨⟨Z454,Z3946,Z454,Z454⟩,Z1461,Z2348,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z707 7),Z4095,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1723,Z2541,Z3325⟩,⟨(R u84 Z903 84),(R u37 Z1907 37),(R u101 Z2729 101),Z3593⟩⟩,⟨⟨⟨Z290,Z3820,Z290,Z290⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),Z2888⟩,⟨⟨Z531,(R Z4000 u27 27),Z531,Z531⟩,Z1535,Z2407,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4134,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1760,(R Z2593 u122 122),Z3384⟩,⟨Z969,(R u37 (R u7 Z1973 7) 37),Z2766,Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3712,Z35,Z35⟩,(R Z1049 u5 5),Z2054,Z2795⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),Z2266,(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),(R Z4036 u27 27),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1582,(R (R Z2461 u44 44) u64 64),Z3252⟩,⟨Z810,(R Z1839 u44 44),Z2659,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1101 u30 30),(R u121 Z2093 121),Z2829⟩,⟨⟨(R u65 Z418 65),(R Z3906 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1326 92),Z2333,(R u92 Z3085 92)⟩,⟨⟨(R Z678 u30 30),Z4061,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2493 57),Z3304⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),(R u84 Z2689 84),Z3531⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,(R u7 Z1137 7),(R (R Z2164 u110 110) u122 122),Z2863⟩,⟨⟨Z460,Z3962,Z460,Z460⟩,Z1476,Z2353,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z719 7),Z4101,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1728,Z2560,Z3333⟩,⟨Z909,(R u37 Z1913 37),(R u101 Z2742 101),Z3611⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3826,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,Z2218,Z2908⟩,⟨⟨Z541,Z4009,Z541,Z541⟩,Z1546,Z2412,Z3188⟩,⟨⟨Z759,Z4140,Z759,Z759⟩,Z1773,(R Z2618 u59 59),Z3390⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z1999 71) 101),Z2770,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1014 84) 92),Z2028,Z2780⟩,⟨⟨(R u71 Z321 71),Z3831,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1209 84),Z2250,(R u57 Z2924 57)⟩,⟨⟨(R Z568 u44 44),Z4016,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1552,Z2427,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1814,Z2632,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,Z2059,Z2802⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z631,(R Z4041 u27 27),Z631,Z631⟩,Z1594,Z2471,Z3261⟩,⟨(R u1 Z821 1),Z1850,Z2678,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1120,(R u121 Z2109 121),Z2837⟩,⟨⟨Z440,Z3924,Z440,Z440⟩,(R u92 (R u84 Z1425 84) 92),Z2341,(R u57 Z3106 57)⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3317⟩,⟨Z884,(R u101 Z1895 101),Z2700,Z3564⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3791,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1149 7),Z2170,(R Z2880 u64 64)⟩,⟨⟨Z486,Z3971,Z486,Z486⟩,Z1496,Z2388,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z733 71),Z4116,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1750,(R Z2567 u58 58),Z3352⟩,⟨(R u84 Z945 84),(R u101 Z1934 101),Z2755,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,Z2033,Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3841,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),Z2255,(R u57 Z2928 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4025,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1557,Z2434,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z777,(R Z4155 u60 60),Z777,Z777⟩,Z1824,Z2644,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z2064,Z2808⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,Z1288,(R u37 Z2294 37),(R u121 Z3029 121)⟩,⟨⟨Z644,(R Z4045 u27 27),Z644,Z644⟩,Z1600,(R Z2483 u110 110),Z3292⟩,⟨(R u65 Z843 65),Z1858,(R u84 Z2682 84),Z3505⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,Z1125,(R (R Z2140 u44 44) u58 58),Z2847⟩,⟨⟨Z450,(R Z3934 u60 60),Z450,Z450⟩,(R u92 (R u84 Z1438 84) 92),Z2345,(R u57 Z3116 57)⟩,⟨⟨(R Z703 u110 110),Z4088,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3322⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37),Z3570⟩⟩,⟨⟨⟨Z287,Z3805,Z287,Z287⟩,(R u71 Z1169 71),(R Z2192 u44 44),(R Z2884 u64 64)⟩,⟨⟨Z497,Z3976,Z497,Z497⟩,Z1531,Z2401,Z3166⟩,⟨⟨(R u71 Z742 71),Z4125,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,Z2590,Z3375⟩,⟨(R u84 Z952 84),(R Z1957 u110 110),Z2762,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z2051,Z2792⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1242 57),Z2260,(R u121 Z2937 121)⟩,⟨⟨Z605,(R Z4031 u60 60),Z605,Z605⟩,Z1569,(R (R Z2458 u44 44) u64 64),(R Z3237 u59 59)⟩,⟨⟨Z805,(R Z4165 u60 60),Z805,Z805⟩,Z1831,Z2648,Z3443⟩⟩,⟨⟨⟨Z87,Z3749,Z87,Z87⟩,Z1092,(R u57 Z2076 57),Z2817⟩,⟨⟨(R u1 Z402 1),Z3897,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1312 u28 28) u58 58),(R Z2325 u110 110),(R u121 Z3039 121)⟩,⟨⟨Z652,(R Z4049 u27 27),Z652,Z652⟩,(R (R Z1627 u28 28) u30 30),(R Z2487 u110 110),Z3298⟩,⟨(R u65 Z856 65),Z1868,(R u84 Z2686 84),Z3527⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3776,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1129,Z2145,Z2858⟩,⟨⟨Z456,Z3954,Z456,Z456⟩,(R Z1469 u30 30),Z2349,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z713 7),Z4096,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1724,Z2547,Z3327⟩,⟨(R u84 Z905 84),(R u37 Z1908 37),(R u101 Z2732 101),Z3596⟩⟩,⟨⟨⟨Z292,Z3823,Z292,Z292⟩,(R u71 Z1175 71),Z2203,Z2896⟩,⟨⟨Z535,Z4001,Z535,Z535⟩,Z1536,Z2408,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z749 71),Z4135,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1761,Z2594,Z3385⟩,⟨(R u92 (R u84 Z998 84) 92),(R u37 (R u7 Z1974 7) 37),Z2767,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1050,Z2055,Z2796⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1265 121),Z2269,(R u121 Z2941 121)⟩,⟨⟨(R Z625 u5 5),(R Z4037 u27 27),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1586,Z2466,Z3257⟩,⟨Z811,(R Z1840 u44 44),Z2674,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1102 u30 30),(R u121 Z2096 121),Z2830⟩,⟨⟨(R u65 Z424 65),Z3914,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1368 92),Z2335,(R u92 Z3096 92)⟩,⟨⟨Z681,(R Z4062 u60 60),Z681,Z681⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2497 57),Z3307⟩,⟨Z871,(R u101 Z1889 101),Z2690,Z3534⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,(R u7 Z1139 7),(R (R Z2166 u110 110) u122 122),Z2866⟩,⟨⟨Z473,(R Z3963 u27 27),Z473,Z473⟩,Z1487,Z2354,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z720 7),Z4106,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1732,(R Z2562 u58 58),Z3337⟩,⟨Z917,(R u37 Z1914 37),(R u101 Z2745 101),Z3613⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3827,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,Z2219,Z2909⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,Z1547,Z2414,Z3199⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1787,(R Z2619 u59 59),Z3395⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u101 (R u71 Z2000 71) 101),Z2771,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u84 Z1016 84) 92),Z2029,Z2781⟩,⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,Z2251,(R u57 Z2925 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4017 u27 27),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1553,Z2430,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z773,Z4149,Z773,Z773⟩,Z1817,Z2641,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,Z2060,Z2803⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1279 121),(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨⟨Z632,(R Z4042 u27 27),Z632,Z632⟩,Z1595,Z2478,Z3262⟩,⟨(R u1 Z823 1),Z1851,Z2679,Z3488⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,Z1121,Z2112,Z2839⟩,⟨⟨Z443,Z3925,Z443,Z443⟩,(R u92 (R u84 Z1428 84) 92),Z2342,(R u57 Z3110 57)⟩,⟨⟨(R Z700 u110 110),(R Z4076 u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3318⟩,⟨(R Z887 u20 20),(R u101 Z1896 101),(R u37 Z2703 37),Z3566⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1163 71),Z2183,(R Z2881 u64 64)⟩,⟨⟨Z487,Z3972,Z487,Z487⟩,Z1497,Z2389,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z736 71),Z4118,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1751,Z2586,Z3353⟩,⟨(R u84 Z947 84),(R u101 Z1937 101),Z2757,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z2034,Z2788⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,Z1224,Z2256,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u92 Z578 92),Z4026,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1562,Z2435,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1825,Z2645,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1079,(R u57 Z2067 57),Z2811⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,(R (R Z1309 u28 28) u30 30),Z2299,(R u121 Z3036 121)⟩,⟨⟨(R Z646 u69 69),(R Z4046 u27 27),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1604,(R Z2484 u110 110),Z3293⟩,⟨(R u65 Z847 65),Z1865,(R u84 Z2683 84),Z3519⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1126,(R (R Z2141 u44 44) u58 58),Z2850⟩,⟨⟨Z452,Z3938,Z452,Z452⟩,(R u92 (R u84 Z1440 84) 92),Z2346,(R u57 Z3117 57)⟩,⟨⟨(R Z704 u110 110),Z4089,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3323⟩,⟨Z897,Z1905,(R u37 Z2719 37),Z3589⟩⟩,⟨⟨⟨Z288,Z3809,Z288,Z288⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z500,(R Z3977 u60 60),Z500,Z500⟩,Z1533,Z2404,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4126 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1756,(R Z2591 u122 122),Z3380⟩,⟨Z958,(R u37 (R u7 Z1962 7) 37),Z2764,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1044 u5 5),Z2052,Z2793⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),Z2261,(R u121 Z2938 121)⟩,⟨⟨Z609,(R Z4034 u27 27),Z609,Z609⟩,(R Z1579 u27 27),(R Z2459 u64 64),Z3239⟩,⟨⟨Z807,(R Z4166 u60 60),Z807,Z807⟩,Z1834,Z2650,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u30 30),(R u57 Z2080 57),Z2821⟩,⟨⟨Z410,Z3901,Z410,Z410⟩,(R (R Z1313 u30 30) u58 58),Z2330,(R u121 Z3040 121)⟩,⟨⟨(R Z673 u30 30),Z4058,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2488,Z3301⟩,⟨Z859,Z1869,Z2687,Z3528⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3778,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1132 7),Z2152,Z2859⟩,⟨⟨Z457,(R Z3957 u60 60),Z457,Z457⟩,(R Z1470 u30 30),Z2351,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z714 7),(R Z4097 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1726,Z2548,Z3328⟩,⟨(R u84 Z906 84),(R u37 Z1909 37),(R u101 Z2736 101),Z3609⟩⟩,⟨⟨⟨Z293,Z3824,Z293,Z293⟩,Z1182,Z2205,Z2906⟩,⟨⟨Z538,Z4005,Z538,Z538⟩,Z1544,Z2409,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4136,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1763,(R Z2615 u59 59),Z3386⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u101 (R u71 Z1988 71) 101),Z2768,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1051,Z2056,Z2797⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,(R u121 Z1268 121),Z2273,(R u121 Z2942 121)⟩,⟨⟨Z626,(R Z4038 u27 27),Z626,Z626⟩,Z1590,Z2467,Z3258⟩,⟨(R u1 Z814 1),(R Z1842 u44 44),Z2675,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3755,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,(R u121 Z2100 121),Z2832⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 Z1373 92),Z2336,(R u92 Z3097 92)⟩,⟨⟨Z683,Z4070,Z683,Z683⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2499 57),Z3314⟩,⟨Z873,(R u101 Z1890 101),(R u84 Z2691 84),Z3545⟩⟩,⟨⟨⟨Z261,Z3786,Z261,Z261⟩,(R u7 Z1143 7),(R Z2167 u122 122),Z2869⟩,⟨⟨Z476,Z3964,Z476,Z476⟩,Z1493,Z2382,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4108,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1735,(R Z2563 u58 58),Z3339⟩,⟨(R (R Z938 u20 20) u27 27),(R u37 Z1915 37),Z2748,Z3614⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3828,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1197,Z2220,Z2910⟩,⟨⟨Z547,Z4011,Z547,Z547⟩,Z1548,Z2418,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,Z1788,(R Z2620 u59 59),Z3397⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2011,Z2772,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2373647 ok2373647)
