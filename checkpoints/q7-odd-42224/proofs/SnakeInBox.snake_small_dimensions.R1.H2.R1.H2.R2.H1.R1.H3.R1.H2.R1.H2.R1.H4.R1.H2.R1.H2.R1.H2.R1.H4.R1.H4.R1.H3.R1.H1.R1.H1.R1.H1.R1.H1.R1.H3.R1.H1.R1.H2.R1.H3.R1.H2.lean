import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 696403) (lf 3227907)) (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 9224371956933029675162) (lf 3424565)) (node (lf 87421443301523) (lf 12550774941) (lf 1603336999258325028) (lf 3391845)) (node (lf 106113677893785) (lf 55531042086981) (lf 1957999) (lf 1695879))) (node (node (node (lf 2483200005) (lf 102266661453876) (lf 2483200005) (lf 2483200005)) (lf 32438747504683) (lf 119311307530389) (lf 3162383)) (node (node (lf 11879587985) (lf 13893173320) (lf 11879587985) (lf 11879587985)) (lf 3959840787) (lf 139103322218709) (lf 3350935)) (node (lf 119307817394327) (lf 1135012671697289372) (lf 9076870067985174806694) (lf 3309935)) (node (lf 8338730055520019054755) (lf 12101460473106039078920) (lf 2056439) (lf 98966247473176))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 11068262641749675245580) (lf 1540282755110715414) (lf 3490073)) (node (node (lf 46730922074117) (lf 2031823) (lf 46730922074117) (lf 46730922074117)) (lf 12148170917) (lf 778271) (lf 3162443)) (node (lf 14832345237) (lf 96111964126363120197550110) (lf 1646761) (lf 3473789)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 8389615723) (lf 11544002604))) (node (node (node (lf 110512261243017) (lf 116560715481146) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 119311307448473) (lf 3408169)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 1107989974220062870) (lf 1013431976446263456) (lf 3408215)) (node (lf 14966841503) (lf 12953575601) (lf 68726792429613) (lf 11543085063)) (node (lf 1368103) (lf 909391) (lf 1711436586065690716) (lf 94569274638376)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 679955) (lf 3293443)) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 12953460905) (lf 68725718605909) (lf 3359031)) (node (lf 819742003734659206) (lf 12953493661) (lf 15369543845) (lf 3539301)) (node (lf 123708011454617) (lf 125908377247941) (lf 16040943791) (lf 15033491552))) (node (node (node (lf 10000375941) (lf 109963242962996) (lf 10000375941) (lf 10000375941)) (lf 10994736874783114616866) (lf 990910679573217428) (lf 3293455)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 139103053717709) (lf 3473729)) (node (lf 972861642219094152) (lf 35738356244511) (lf 1892553) (lf 3391859)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 2056403) (lf 10201096216))) (node (node (node (lf 40133852209157) (lf 116560447045686) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 5973385241) (lf 3277083)) (node (node (lf 86321931657363) (lf 125358553464916) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973036711974) (lf 53332690051153) (lf 3293515)) (node (lf 2214846487) (lf 105015911309487) (lf 7315742819) (lf 3383707)) (node (lf 99517413499043) (lf 7315628109) (lf 1007707) (lf 12886179904))) (node (node (node (lf 918828891648401540) (lf 16644522042) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189365801) (lf 136904298930329) (lf 3522857)) (node (lf 7822230218758660702340) (lf 11585104751532957909018) (lf 7181475939) (lf 3539287)) (node (lf 53330676293663) (lf 680003) (lf 13429788191944845393964) (lf 12214255623)) (node (lf 56628003282983) (lf 1958095) (lf 139105000063196) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 1333091880732508168) (lf 1744981) (lf 3449251)) (node (node (lf 5435957257) (lf 15301640259) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 68725718556749) (lf 3506487)) (node (lf 48930482233367) (lf 16980123805) (lf 61029808365607) (lf 3457383)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 130857723101360) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 5973368855) (lf 3211543)) (node (node (lf 12013707411) (lf 14228774996) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 1826911) (lf 3227973)) (node (lf 50031738740763) (lf 4362592303) (lf 15503794345) (lf 3252619)) (node (lf 29140078370853) (lf 1794255) (lf 1126035161941164210) (lf 13892780056))) (node (node (node (lf 40134926016521) (lf 16644489270) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 53332287332425) (lf 3522851)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579116744491030) (lf 12986944728738600517664) (lf 3342673)) (node (lf 6375596059) (lf 1581121) (lf 7449960491) (lf 3506559)) (node (lf 95119098552453) (lf 15906480325) (lf 16980598971) (lf 1278031))) (node (node (node (lf 385031) (lf 109964048269376) (lf 385031) (lf 385031)) (lf 26941055115281) (lf 1117012018828214424) (lf 3440941)) (node (lf 1677910035) (lf 9224227823600260169882) (lf 15504023779) (lf 3318163)) (node (lf 53330676293649) (lf 1728707) (lf 16980484325) (lf 12885426183)) (node (lf 88858040197222780681601030) (lf 53331750395921) (lf 210014909087838) (lf 11274936360)))) (node (node (node (node (lf 1089541) (lf 126455380754476) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 12544200349672429731908) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 2031811) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 139103322218715) (lf 3440955)) (node (lf 10330573015638421454856) (lf 16979959965) (lf 1612349146651181094) (lf 3244397)) (node (lf 87650737709102135901454371) (lf 44535120453701) (lf 811091) (lf 16912539772))) (node (node (node (lf 319495) (lf 138550545711156) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 1540282755513466950) (lf 3375385)) (node (node (lf 29138736029715) (lf 15302516836) (lf 29138736029715) (lf 29138736029715)) (lf 169328347856916) (lf 6510338079) (lf 3424585)) (node (lf 837756402579759250) (lf 4228341807) (lf 16711983273) (lf 3375485)) (node (lf 55528088969221) (lf 1925339) (lf 16712130777) (lf 126454038577176))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 123709622493385) (lf 3260711)) (node (node (lf 99516071190661) (lf 126459138850916) (lf 99516071190661) (lf 99516071190661)) (lf 855784546461073558) (lf 1013431976714764496) (lf 3473749)) (node (lf 12819112095) (lf 175926223028256) (lf 68726792478821) (lf 1277959)) (node (lf 99517413499013) (lf 1695823) (lf 2072701) (lf 15302099044))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 6241869851) (lf 3309873)) (node (lf 2080563219) (lf 16980123835) (lf 1876069) (lf 3473761)) (node (lf 88521357631641) (lf 55530505183301) (lf 16980484269) (lf 13422362631)) (node (lf 100617059377319) (lf 15101206733) (lf 1720442135247568958) (lf 125355600674856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067101294636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 6107603027) (lf 3252619)) (node (node (lf 1695903) (lf 13422362691) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 1810525) (lf 3473717)) (node (lf 100615582834835) (lf 16980074669) (lf 13134568224772871192612) (lf 3424613)) (node (lf 123705863938201) (lf 55531042021381) (lf 7449960551) (lf 14227767303))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (lf 32438613270563) (lf 121510599237781) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 123709890928797) (lf 3375425)) (node (lf 720660063086346376) (lf 1564735) (lf 1892581) (lf 3342703)) (node (lf 1351717) (lf 7969930299079227113608) (lf 2023651) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 11068532859376786292772) (lf 1777753) (lf 3522841)) (node (node (lf 46732801155093) (lf 16912449615) (lf 46732801155093) (lf 46732801155093)) (lf 12148170901) (lf 123160269275294) (lf 3195211)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 16711753897) (lf 3506557)) (node (lf 95119098552483) (lf 7315529805) (lf 8389615707) (lf 12080873524))) (node (node (node (lf 7379382255801213173892) (lf 123157785346106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 136903762026649) (lf 3424553)) (node (node (lf 117110136348821) (lf 16913465468) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 1013430876934635680) (lf 3424599)) (node (lf 1318945) (lf 106115624206496) (lf 59930162339885) (lf 11543830572)) (node (lf 30239321546787) (lf 1712335) (lf 208915598770268) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 14698586323) (lf 3326211)) (node (node (lf 2214731789) (lf 14228676692) (lf 2214731789) (lf 2214731789)) (lf 12953460881) (lf 53332555767885) (lf 3408183)) (node (lf 1253401) (lf 16980123829) (lf 1062975421309026468) (lf 3359079)) (node (lf 123708011454609) (lf 125908377182341) (lf 1076488969238724782) (lf 15301640199))) (node (node (node (lf 13221601413) (lf 12080242740) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318601250) (lf 972894631594852500) (lf 3326223)) (node (node (lf 5570207763) (lf 16644636744) (lf 5570207763) (lf 5570207763)) (lf 12282388643) (lf 139103053717661) (lf 3506497)) (node (lf 972865490711134344) (lf 4362592315) (lf 1892521) (lf 3424627)) (node (lf 29140078338083) (lf 1695949) (lf 1859795) (lf 13087473688))) (node (node (node (lf 40134925950981) (lf 123157516910646) (lf 40134925950981) (lf 40134925950981)) (lf 8707655931444491223180) (lf 6510288969) (lf 3326235)) (node (node (lf 99516071190675) (lf 126458065109076) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711958) (lf 53332690051105) (lf 3342667)) (node (lf 4228128799) (lf 105015911309471) (lf 7315742763) (lf 3408255)) (node (lf 125905692565667) (lf 14027432133) (lf 1007675) (lf 1278019))) (node (node (node (lf 918828892453707908) (lf 138550948364346) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622125) (lf 136903761928345) (lf 3195179)) (node (lf 7822230220957683957892) (lf 11585104751532957843482) (lf 6778806307) (lf 3244381)) (node (lf 35736342700049) (lf 811075) (lf 15906726117) (lf 12214919222)) (node (lf 56628540153895) (lf 1712209) (lf 8255299679) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (lf 1333091880732491784) (lf 46734814781461) (lf 3482023)) (node (node (lf 3288604689) (lf 15302418532) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 12839366271999406669900) (lf 3522871)) (node (lf 10330320810210796666888) (lf 12148121757) (lf 56631493189671) (lf 3506535)) (node (lf 2886000675) (lf 927851487757353094) (lf 1007715) (lf 2031623))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 6376022039) (lf 3227927)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 6510338139) (lf 3227975)) (node (lf 1270064574955216914) (lf 4362592287) (lf 2040037) (lf 3449251)) (node (lf 55528357437477) (lf 1925327) (lf 16712130791) (lf 116558433779736))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 53332287332377) (lf 3178789)) (node (node (lf 86321931657349) (lf 126458870415456) (lf 86321931657349) (lf 86321931657349)) (lf 105015642841255) (lf 12986944728738332016672) (lf 3375445)) (node (lf 4228112407) (lf 35738356162593) (lf 7181459499) (lf 3539327)) (node (lf 99517145063557) (lf 13758931085) (lf 16846250171) (lf 1695900))) (node (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 1794139) (lf 3457325)) (node (lf 30238650343447) (lf 12953542837) (lf 15369789603) (lf 3375457)) (node (lf 10625612834976808763408) (lf 1859779) (lf 15906676941) (lf 12886007872)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 210014909087806) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 16644407340) (lf 1409359877) (lf 1409359877)) (lf 11342749833) (lf 12544200349672429731860) (lf 3178761)) (node (node (lf 9731940489) (lf 16912449603) (lf 9731940489) (lf 9731940489)) (lf 3691405347) (lf 123709890977949) (lf 3473723)) (node (lf 10330573015638421438472) (lf 864793395117523100) (lf 1612345298024710182) (lf 3309933)) (node (lf 11208532131) (lf 12101460473106039095364) (lf 811059) (lf 10470227992))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 1417261) (lf 1540282755513466902) (lf 3408153)) (node (node (lf 46730922074131) (lf 15435874383) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 6510338079) (lf 3457353)) (node (lf 981871590655615122) (lf 4228341791) (lf 15369576617) (lf 3391869)) (node (lf 29140078338053) (lf 1053962173398220994) (lf 16712122584) (lf 16644243480))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122169894) (lf 136904298930389) (lf 3309863)) (node (node (lf 117108257235077) (lf 16644866148) (lf 117108257235077) (lf 117108257235077)) (lf 1107989974220161190) (lf 8302034753247350751392) (lf 3490133)) (node (lf 14966595743) (lf 1441187619047604256) (lf 59930565189677) (lf 1278087)) (node (lf 125906229502117) (lf 663631) (lf 1711436586065690716) (lf 15436316774))) (node (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 6376087579) (lf 3326257)) (node (lf 3691175955) (lf 12550840493) (lf 59930162520101) (lf 3490145)) (node (lf 106113677910169) (lf 55531042054213) (lf 15906480301) (lf 13422878792)) (node (lf 127005875314855) (lf 15101206729) (lf 3162371) (lf 126455112319016))))) (node (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 5704933395) (lf 3260675)) (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 53332555817045) (lf 3506485)) (node (lf 100615985504407) (lf 16980074653) (lf 1603340847750348836) (lf 3457381)) (node (lf 106113677861009) (lf 97926681079912863791333380) (lf 7449927727) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 121510330671253) (lf 3244303)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 139103322218701) (lf 3408193)) (node (lf 7969714099905612644488) (lf 35738356244535) (lf 16711999717) (lf 3482023)) (node (lf 24741763391523) (lf 876611) (lf 2023635) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 11068532859376786243596) (lf 6510288981) (lf 3195163)) (node (node (lf 46732801122309) (lf 16913129596) (lf 46732801122309) (lf 46732801122309)) (lf 99517749035156) (lf 122610177917086) (lf 3244363)) (node (lf 1302559) (lf 106115691372719) (lf 1925227) (lf 3539325)) (node (lf 99517145063587) (lf 6241755205) (lf 8389615675) (lf 12215091254))) (node (node (node (lf 7379454313395251101828) (lf 125356808634426) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 136904298930377) (lf 3457321)) (node (lf 117110136283269) (lf 1531963) (lf 1859683) (lf 3473751)) (node (lf 35736342749209) (lf 565315) (lf 68726792233005) (lf 12080021511)) (node (lf 56627600613411) (lf 1695943) (lf 16980599021) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 14295916691) (lf 3350935)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 7084346957107568115856) (lf 68725987057749) (lf 3424567)) (node (lf 18143619768341) (lf 12953428125) (lf 1892455) (lf 3408231)) (node (lf 1335331) (lf 8412634141899923931268) (lf 1941713) (lf 15301927012))) (node (node (node (lf 11074183301) (lf 13893009460) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 990909030104334484) (lf 3457297)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 9298167940976811278492) (lf 3522881)) (node (lf 972865490711117960) (lf 35738356211743) (lf 16711999689) (lf 3506547)) (node (lf 55528357404707) (lf 1794253) (lf 1859763) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 6510288921) (lf 3178785)) (node (node (lf 117108257235091) (lf 16644735060) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 53332689952801) (lf 3178833)) (node (lf 6375612447) (lf 864796144299262110) (lf 7449960547) (lf 3441023)) (node (lf 125906229436579) (lf 14832771277) (lf 16980599019) (lf 1597596))) (node (node (node (lf 139271) (lf 12885450816) (lf 139271) (lf 139271)) (lf 35737416622121) (lf 1117015867454554312) (lf 3244331)) (node (lf 1237015) (lf 11585104749883086422042) (lf 7181492323) (lf 3277149)) (node (lf 53328528744465) (lf 1614019) (lf 16980484331) (lf 12482723847)) (node (lf 56628540137507) (lf 53331750395977) (lf 8255299647) (lf 13087604776)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 51133264076869) (lf 3514795)) (node (node (lf 5436088337) (lf 15435874371) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 12839492374438441861196) (lf 3359035)) (node (lf 10330573015638421454868) (lf 16980025517) (lf 61029808136231) (lf 3539303)) (node (lf 3422871587) (lf 1035941177349128326) (lf 1007699) (lf 2031751))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 5570617367) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 15034081376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387137825643986964) (lf 6510338139) (lf 3375433)) (node (lf 102815008792731) (lf 34638576148527) (lf 1876169) (lf 3187075)) (node (lf 29139809902597) (lf 1794243) (lf 16712130743) (lf 123155503644696))) (node (node (node (lf 79790579942186610048679940) (lf 105565599039546) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 48933972287513) (lf 3211559)) (node (node (lf 99516339658901) (lf 16644833376) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 123709890896033) (lf 3391829)) (node (lf 6375596055) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 10200743943)) (node (lf 125906229469349) (lf 15906611405) (lf 16846119099) (lf 14228357204))) (node (node (node (lf 1187975) (lf 13893107776) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 6376104027) (lf 3522861)) (node (lf 2080579607) (lf 12953542829) (lf 15504007331) (lf 3408225)) (node (lf 10625756950164884619280) (lf 1613893) (lf 15906676909) (lf 1105987)) (node (lf 88859811120685952352403462) (lf 12396576851988690042896) (lf 210014908956734) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 12544182333624451366932) (lf 3211529)) (node (node (lf 10805715081) (lf 16913031292) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 139103053766869) (lf 3522875)) (node (lf 119307280507029) (lf 1135012671697354924) (lf 1612349146650951718) (lf 3211631)) (node (lf 11476983971) (lf 12101460469257547055112) (lf 679987) (lf 92369177608216))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 59926672416811) (lf 1540279456575832086) (lf 3424537)) (node (node (lf 46732801122323) (lf 15436734566) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 778331) (lf 3490121)) (node (lf 10805813397) (lf 4228309039) (lf 2040009) (lf 3416479)) (node (lf 55528894341157) (lf 1679437) (lf 2056315) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 12482895930) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 123709622493337) (lf 3326247)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161174) (lf 1013431976714764448) (lf 3539285)) (node (lf 12819095703) (lf 1441187619047604256) (lf 68726792478765) (lf 11274616839)) (node (lf 125906229436549) (lf 647239) (lf 208915598884972) (lf 2031772))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 12953460911) (lf 14967087323) (lf 3375413)) (node (lf 3691241495) (lf 12550840477) (lf 1603340847750594628) (lf 3514795)) (node (lf 123705863954585) (lf 46734143692805) (lf 130307497500845) (lf 1695751)) (node (lf 127005875298467) (lf 15101206673) (lf 3187075) (lf 16644374568))))) (node (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 745555) (lf 3285391)) (node (node (lf 927837191354318982) (lf 1695811) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751733905) (lf 68725987057755) (lf 3522869)) (node (lf 711652314142883974) (lf 12953493677) (lf 15906676933) (lf 3506533)) (node (lf 123705863905425) (lf 125908377215173) (lf 13503516619794991923246) (lf 15033171975))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 58827831861283) (lf 990910679573217476) (lf 3260687)) (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 139103322218653) (lf 3440961)) (node (lf 972865490711134356) (lf 35738356244527) (lf 2040039) (lf 3359091)) (node (lf 29139809902627) (lf 876635) (lf 2023603) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 13893025846) (lf 22541666164741) (lf 22541666164741)) (lf 15906218155) (lf 5973385289) (lf 3244315)) (node (node (lf 10182981044251920580612) (lf 123159530176596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1499191) (lf 1843297) (lf 3260747)) (node (lf 2214846491) (lf 106115691372703) (lf 7449976939) (lf 3359103)) (node (lf 125905424130211) (lf 7315497029) (lf 1007723) (lf 12483526714))) (node (node (node (lf 1207006484530044932) (lf 126456320278586) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1450033) (lf 123709622395033) (lf 3506473)) (node (lf 6641530511650192507012) (lf 11585104751532957909034) (lf 6913040483) (lf 3490135)) (node (lf 53328528793625) (lf 581699) (lf 13429720636300764741676) (lf 12080701492)) (node (lf 30239724216359) (lf 1827023) (lf 16980484317) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 981901281160872082) (lf 3416479)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 68725987057741) (lf 3473719)) (node (lf 13745439023113) (lf 16980123821) (lf 61029808365639) (lf 3424615)) (node (lf 2617548835) (lf 6912811079) (lf 1712305) (lf 15435874311))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 990910679573102740) (lf 3178773)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 9298154428528259072156) (lf 3547567)) (node (lf 1269787) (lf 4362592311) (lf 16711999657) (lf 3539315)) (node (lf 55528894275619) (lf 1925325) (lf 1728691) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 5973286937) (lf 3359011)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036613654) (lf 12986944728738600517712) (lf 3211601)) (node (lf 2080595991) (lf 860289795624386718) (lf 8255299691) (lf 3473791)) (node (lf 99517413531813) (lf 14832738501) (lf 16980599003) (lf 13423050824))) (node (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 1008925627771322520) (lf 3309867)) (node (lf 30238247673875) (lf 94905178124557991190806554) (lf 6913024035) (lf 3342685)) (node (lf 53330676293657) (lf 1630403) (lf 15906726061) (lf 12483354682)) (node (lf 56628540203047) (lf 44535388905489) (lf 7449862207) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 125355869110316) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 51132995510293) (lf 3547567)) (node (node (lf 5436219409) (lf 2031683) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 123709890978005) (lf 3391803)) (node (lf 10330573011789929414664) (lf 16980025501) (lf 1612349146651181126) (lf 3178861)) (node (lf 6644097059) (lf 1646665) (lf 1007667) (lf 16912449543))) (node (node (node (lf 188423) (lf 16644472884) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 6375923735) (lf 3326231)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 169328347856932) (lf 794719) (lf 3408201)) (node (lf 102814874558611) (lf 4228341815) (lf 1876137) (lf 3219847)) (node (lf 55528894308389) (lf 1925315) (lf 16577781943) (lf 125354526933016))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 53332287234073) (lf 3227943)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 135801968320663) (lf 123709622460577) (lf 3424597)) (node (lf 10805829783) (lf 175926223028272) (lf 1941613) (lf 10201653272)) (node (lf 125905424130181) (lf 14832738445) (lf 1135045110511911098) (lf 15033663584))) (node (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (lf 11215841098488869093392) (lf 6241869907) (lf 3457327)) (node (lf 3691192343) (lf 12953542813) (lf 15772442787) (lf 3440993)) (node (lf 10625756967207516225552) (lf 46734412161093) (lf 16980484301) (lf 1597575)) (node (lf 100616656707747) (lf 12396644407632502292496) (lf 210014103650366) (lf 123156577386536)))) (node (node (node (node (lf 1409392645) (lf 100067638165556) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 12544200349672429617172) (lf 3244301)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 3959840803) (lf 123709890928845) (lf 3277119)) (node (lf 88520954929289) (lf 1135012671697354908) (lf 13208364209366475784230) (lf 3285391)) (node (lf 15235080355) (lf 12101460473106039095304) (lf 1666398938913718322) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (lf 59926403964965) (lf 1540282755513368598) (lf 3473689)) (node (node (lf 29138736029701) (lf 2031695) (lf 29138736029701) (lf 29138736029701)) (lf 169328347742228) (lf 6376087583) (lf 3539273)) (node (lf 10537312397) (lf 4228309023) (lf 2039977) (lf 3441021)) (node (lf 55528894275589) (lf 5436448837) (lf 1024123) (lf 11275567144))) (node (node (node (lf 110511187435657) (lf 13893058618) (lf 110511187435657) (lf 110511187435657)) (lf 11745452199) (lf 136903762026697) (lf 3375401)) (node (node (lf 99516339626117) (lf 16644882534) (lf 99516339626117) (lf 99516339626117)) (lf 1107986125593821334) (lf 1013431976714698912) (lf 3359063)) (node (lf 14966579351) (lf 175926222913568) (lf 68726792429645) (lf 11275395112)) (node (lf 8412490009117514285188) (lf 778319) (lf 208915598884956) (lf 16912711804))) (node (node (node (lf 1433735) (lf 16644571200) (lf 1433735) (lf 1433735)) (lf 97318390276241) (lf 14832853147) (lf 3391797)) (node (lf 84022336846697872777953286) (lf 16980074677) (lf 1603340847750594596) (lf 3375461)) (node (lf 88521223381137) (lf 55530236715013) (lf 9298226494919463764140) (lf 1105999)) (node (lf 127005875364007) (lf 1728595) (lf 3195139) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x293636d82be81d7003401f8005007a03ac0914a039406177a3b7c85f0edd0f563ce81b70f6d0f361e683d50b21292e26084bd12a1292620984188c9b19340394399899e0e6421c417380e605cc326c6210e6a1932523c07900ee0d3a522c3e707c61382521c5bf0bbd29061d583b1095d189e38f8626947f06dc40b4a3d852227624e0c4b710c50a0e14889c0831701dc0c582f505051a1e35782910d0e0ae2209c599082614024cfc2dd05b604144cf46818b7e1a0250dc347068a021a308ca1b0c220ada4b9c1bd03621fe2476c28712e5028e02e80a2875f0ebc4764a3b880210f24e0c68105711dbe3b780868d031a044e085de94730a4c15e44b3880e12cc21c4a378b7e17d22fdc7350bf6000a358c7310d6128d6076843c94670e6c21c86f78dbe1ad2371c4d10dee1b8a518c70b0cbd28be15c8a2d9252106a365c6cb075128ae0f082e2945304644ee835e944f139c4e989ed09fd289608d867f0571288e2d28426944312ac2144481893a120250fc3f3073d25ee16f82dd04c625ea4d7ca13135e177a50ec2c50b5e10aa50dc5970b36178450cc70509fd285e200844706f610744bf84fc942b13b427788f09427123420d4a11920627fa507c5950835283614882b681e703cc07788fc941706dc504c29105751b5636a839d0e7a1ada503c1e105bd259e1bd8966940b167420d49778dbe197a332c9770cc9280e4d7841a940307dc4a749ff81ee0b2a4c3c38f0a351c164c3870493fb1684321c45b0b7518f6399863c8c2f185c32146238c4601ca4fdc67f023523a62d484e30796109a30cc61901ee23a2309c6130cc927e61fa80730d9a1cd431049f783f60b6a4fac8ff0425198e399866293e70c8c16e49f185320c940f589d912a6084247fc8ff0cc527be47f86b88d8b1b141d4492d925a1b524f6c7010cc1259e27384fc8e4f139c200841d12ce1b4c3a4872693d7114c0b7811493d314042cc841c883f114420f49e786f625ba20fc37b083d279619182da93c71154029811a93c311a42dd49df8186107208fc11f0439142e1c4850a8d8f1bb4303c3a90c0e1b1a320c6fd0c81277647f863c8c231a0434186110c261cfc38285e10b2613fa4edc293123d249615182de82fb05f449249d983d60b22141c07905060d3c1b149d7806e00e416649d589fe164c2ee49d383d6082a4aec59712b927460f5820e928f05bc4a385dc939f128422d842e939b030c15f46df8e921b7a317c185050e0d8a063c003018e17ec39a862e9397062427149c9865e0d5a3a3c7470e9219f2360c6890e710a2e06d842a84fb0a2c13e80868bfb17f436083a8938f0a4c15b49c58e6e17fa298c3950a620e4a4e1c5bf0bb92706399873e937f100421d49bd873a02441cd49bb89ce14624dcc5cb05cd26de2cb85f4936b164c2cb8501136723e415b49b1906e06dc46d49af8e7e1b5e39986d6935b0cdc16549ab8b2e177a09bc137016926a636183a88c1f183c36a841c8c6f070c10e460d8c6e0ea430686ca934f12dc2fa49a58d46172c122c4b70c321d1c2fa424183f20d2416c422b848209142a5822a8b5716ac21449a3896e134a4d0c34305b9267e0fc80869333118c4cc499d89ce26024cdc9290839266606b8128932f0d7c4cac969057d264e1e883cf0bd126461928354931f16fc2b085dc931b241c28d498b8b8a177a4c4c6f509a525d612289750bb9261e3928740930b07dc15582de93070624234812a930323e4280497f8e0a1c9436c497983f225e41a282e18b4e0b824bec1f705560b6212ec25d12f705640434979868a0b624bbc6130d0525d63a086738e4a19ca4b9c27b010d1c0639e870092e3102c21446f78c221bda4b7c401083925b628084e710f925ae31886458e6e19124a2c9450da925a647386a48cd71cdc335488b9116005a4b3c4010b3d2596235846711a9258e3c288b1010d25861fd84e292bf11ac23088cc816b103405a46718ce21c0e399870290b321643b780168a2314442f946598e3e19624aec94306ad256e2da85ba92b30c94482495792821bca4aac5a10b75254e344865e92a301cc1d486230e6e1b0a4a7c2db05be0574083494d8b4e0b124a5c4a30851252622d84a10851251e486835e8d571aac37dc6fd0df51cee268873b128b1cf437a49438be624c649887468e1f1ccc38746938c2e1a4a4a0c7490e8d24fe38787330e9924f615182dc927717442d849398e9a1a36399868c926f10ec49ac74d12671ccc37149318e921a8a497c6170d0d19fe33f892d8e7a18ea495c59f0bbe1c9c3a48738925318543424927819a10342144925830e021a491c7270b3d2486144817b06c5015e03980570c421cd430d462b80e61834315491f83620ada48ec1bd056d246e0db82b692330a4c2f082b90db723ac39f46158c2a1b6a48bc29305712456200841a922305bc4884913921a0d62488c359121f177c486c6a512171cf439d490988c616ea483c6ff0e171d24385490584de07ac1aa82c912071a8c344c7490d112406003801103bd23fe39986a691fb000c03985ff0e6e188a301c0030c03180c30048fb89fe23e634188f78e4a1c1247ac29105711ab630b86ac91e71cf436a48f180060ea430087310d8923be25085e891db0ee425748eb8c221a02474c6890595239e39e867e91cb216c432886106f610621dbc3b7002d) (q (ReplayFast.packedGroup 6 0x16ec2218315062e11bc2328a95152f09bc3e04a958a4e14cc2da87c10f9e1f643ed805306f6139c0d98a910e121402350c5790d412a4e18b87c4952319a430b8a88910b221440f4a8f92822a362e5832b134d2a2e0d984fe95130a8c10982110346078416282df016e2a1e0768116950b0b6c16f815d150702bc0834a8182de1f5a53fc847002a002c009872494fb10ec53dc6df0c7129e6131819b040129de18a880c94eb0dd428047ab8f4a1eac14984010a661edc1ea853d0a4e1eb43dc837b09ce140437f89b5124529ce05e8a71818a23c2537c5f114db24d421c4a6b86f61402531c48509161b2a52fc32b06ad1c760b881a7036a1c723d5c7a30f4210042da85bb0886297c3da84650f5a149c29987b90f6e0e3c1bd84e70f56140437f87070dbe1aec21c839b09620fac26f4a5f8b76131c237c53d08dd1eae0d986b3862a1e7a037c06f0f56233c3de886b11c6298c52f43918c121acc1c84a6983d6299e273851a94c7030c14c833714c627fa532c37b13d1298e34588e7057606dc530c53311b9297e440883906121f7a52ec6b90e991eae03787ab10aa296e18887c690b3002c42c47ab80de1eac19b887f0f7623341858757106d21be005886e94af12d425d8950904f01340b6811a8f9b1a4c4ff47ab80de1eac41383370f99189611184ef0c491f3652b87cd14b30c443ea47cd85321f3444546a1902215dc00586a08dcf004c3734a5790ee1d5e06180f70ead2266202841a904f209c18583110f85209e4118317104d1fb618788228f571e9c18583370f420c3c3cf8299123e19f434489d90f0903be3ee8319103501be077829100de233c3de87ab10d501be148806f10c21e9415a8805111609bc47386a513910ad618c87c680df0a44192889914ae1fb44458783111222bc409889d03621a8c15a868904ba250405f806e94af1e7c52ac89d144f1a94473891e91330a443b183190fda1f54445c0c305711fb619287cd8c3219f23d5c0c30572226433e476386321e6a077c7ab10d620e43f6881d0f9a1ef2037c9ad01de222c0378762942301cc39085868fdb0c4c3ef47ab8f560c643f64893800619bc11447ed91261eae3f687ab13530c5c41047ab8f560c5c3d047ab864a0a6418b87ab10011a8600980150d4125662e589a691331a2444c489d84de0d5a44cc299065e27fa3d5c26f0f551fb616387ec8ec70cdc14c87631359216600a801310b1224e3e183150fbd223e00a80130de11d8e16480f383ce03ca19ac3350ec5222e14c85cb13720ba42fa822308f618023f6c7ed104d2216185883c90df0054009872881e7078c07948418366289a413c7c30f920c2c3ef47ed8fda1f12405c4450f691fb63e087c70f361efc3e6c26f05320c943d5ca1106ad1e1629387b88f030c2c43b47778366084a3b1c29903ce0b223afc5a908511d6e154822f038607dc0d085a305be0b6c0828349010e017413f821c8eaf0a4439a82b90e93239c345473d852a0a5c30140b5856202d239bc7bf036e1f6239ac29105951cce14882c88e6312dc51b465386da10b20e0c5fb0c06194c362855f03811cbe14c8958802f1e2400b472d8f321cb2395c7570e551ca63ca87288e4b1dac392471f8ee61c7a388c7670e211bf63c2888a8de31d6c37e46e78f1a1bc2364c75f0dcd1a863b186c889031dec35043e58b9e12021b7c3e506dd0eee3c083ba872b0f941ca439387ca0e4a1c8c3dd06ce0e421ddc7770775005600a83ba8017002c1dd401380260eea00bc88f002d1cb644e80168e571eac00b47299132005a392c841002d1c7e43780168e23209c00b46fd8f9a005a378c893002d1b9e3f680168d93202c00b46a1910a005a1dac3b5002d0dc61b8801686db0db400b437386e6005a305c6a10c1519ee350867a8cbb1a8432e464b8d42192a1d4c6f1075101ce378807280071bc400146058e3e181232bc7310cad18ce39886328d671cc435946af8e6e26a22ffc7370bfd188639a862083331abc0cc46698d5e19a233ac6af0ce918b6399862c8d731ccc35c46298e7a18a234bc73d0d2d1af637e86e68d771bf435e425b8e4a096a04cc725013119de39287108ca31c9435d46258e9218922cfc72d0b3d193e397859e8c5b1cac2cf46298e52167a1d4c6c90751096e33b825a833319440cc46258c9e066204cc62d013101ce31480728c43188403946098c4a01ca001c6090005181630280028c17182c001439988960e62079c03701e51b0e1f086c2942b0dac50a4057806a015a474c44914a914c624f88e88903102c240436f86de14c2120c2a9048126b614c89ac83eb00e40fa41f1807207c207fc03701fd07ce01c81f287eb0f6c1fa438586ca0e122c3c3e10b0d015601a8054872300ec1c843f787b60fda49ec5b51279019601e806480c700f40314107807e041a084c03f021108060208200881f0dc4207438d86da0e32262c3e70989130e1f384c2872b0dbc1ca439386de0e4a2c5c3e90b15295620080f70875189e3138072938b000c4e2863094a70a5c14a81b50c0517fe2ff800280b3016410e4a518d2e1cf43a5469d86f60e7234ac6af0d3909763a486948143028412e49238e92248a38ec0bd11f9191e11881a08c0304cc00186010c8d1b0e1d485870d861cdc38e4a4f88ce0fec26d402980ba028c09683d7005201aa502ca050571) (ReplayFast.packedGroup 6 0xd7433b86a893430aa44d04abf836e2afc2cd859913360aea55fc1b7157d2d5e15189df127a0b7c0cd834504012d5622e85af16a7128c06b842896a319dc3474b4f805e0e32591c55b16452d36203840911e112fe21e843f0812180c25f4b4b846a06825a4c2ab055a0db225fc6c5097e18225a3c0f501e223f207cc9510d8a12e430180f9137d2d1614d829d0bfd2d0e5a1859b0b3227645988438968707ac28d87150e261a4c35e89d90b3a10e2371c4530dc623a25a0c3090f8d2cfe26e84e309620fac21c86f7073d2cf654585610e8323dc3a085dc847b114424685df0e7e1c0c36b873906f6107c59e8b330832157c2ac859d080a104c365823d0372182a36dc6db13152a2e2b08a8a925b10744968116967b0dec59dc4fd0b32106259cc3fb08ca138a59bc2e9015a2cd617382e90a9604cc32586ca9667100c2448b290bbd2cc635e8690965f1f0c186880092df11244b749df85460b1236ac45506ce0da41b288250daa277a596c6510db1245622489149427114c5094911891a2442595c90b0bbd2ca639f86d708312c464598b10964f09bc4a34b25880a1072591c4e915152c6e2588a3686530ca458d835896430a7c2758628963f0a842028628963b095c128820a9637051c1744b1984a21b0a58bc1f5041d2c562cc851a93d31b1427586028e3709b419883568cf719ac31142798e0223cc1c181b913d101c62b383a90e3501b6365867b0c1600d401c806d00e209e41084b1388061062588c787111a2542587c27502d60d7a586c7d706262052363c6c709252c2e18483070f812c260a782e8960f0a9c3924b0586d20d9420c4adf93ae1da2553caa715be2542079c2c901e60b2a581c16b0c112c0620d86ca95ff084c0c7821095fb15441144afb918a005400580130e592be60b7835895ef15c42f446e78ae21b9a138c27104251b9e45c8577002a002c3734af587f6137a579c0ed05b92bc619f833d0c452bbe39e86c495db0a5414b81b515d528ae1918a2a95d7180c4424ae9809a05ac08d4ae78836181a572c037006a0462571c315062e1f02570c37106e616c2376c3db07be134a20dc41b078a1072303c6070dda125256fc36906ca107256ec16506520d6256dc26d064e0d5a56cc16502aa045256bc40308ea106a56ac14b029a17d20bbc64d02ed2b4e1f083df0be12b461b4836b12452b3e14f823d835213ac209892280df01bc3f387f50ffe1ff411e8ad1158e2b3a4cec7f313392b3e3f28325159d2b463f3823d0fca1fa418583370fea2b3e3ce87570fc52b363a786770a2d2b2e316874c847b1f9c11e8ac98fc62b1e18b87be847b1fd411e879c933b002c00a80130d9108f611e87e90b6a030c48b86850c2a19f436f82930eba1fc42dd8443133a1fbc200841b083a0ddc1bd837d0ff214943fd838f087210f423a80f1142a2aee2e58922933b030c48b867d1282119454687f6847b0a4c061830f0fc214cc29e85270ff225cc3f787fb06f6267415e406f80de08f442988cf0f7a21ac47185b5157620e429e88ad00a61154299852711ba23841bd84e7071e0e7435a86bf0d6e1c2c54887010a3608142804ac582de24c61958a8d12620d62561c0c3036e2ada55dc0c3156214cc342868311ba185447b81b7156e2ad629e88ac95630a4c4454a5f896e17c211ec23d10d21e0452f87ed10fe2abe13780ee94bf20dc14987bb119a030c15c88e70d4a1fb452f887e8fdb0c443ee47ab81da0b7a3c0c3170fb916f636580f50c5508f63d588610f661e0441782930fda21dc1878813036214cc29e85271192228c46582b700a6139c33e868304ba184c47b821309fe099c2ab823d06c617a419185bd05cd1fb6430882f052614cc46487ed036e25a415b47ed8fda204c549c32b11391fb618c87d48f031ecc4308315102614f429988a31192014c0d98781062a204c1378a928f5701bc3d587ed15622ad45578abb0a6628fa55dc0c3157620ec2da853d0a66149c2dd885b10ca219c221837b09ce2afe28087090e0e24bc30a82bb0b3a277a55dc53d0526222c33e825d0d0a1a0c29988f70c2a030c55d8abf156e2b0618887d8957f099c149880d114e149c454836309ce0c8c27f8abd847a26e255dc29311161a0c309821300a62ae618887ce955f030c42a880713b606c429e85330d0a1a0c4388aaf10f52ad618c830f0f912ac60618ab10a6628fc4e686850d06185447b8ab504de205c29e880d156f11545324ab58a6628fc4e688e70d4a1a0c309821306ae014c1958ab38a7a216a558c533156119fe4e6867f13c52ac606183190fb21cdc29e89cd0f9e1a143418aaf88aa0dec30a88f713d12ab6061891711ce1a94555c32b06b1223e005888e947f06c451f4aa98d0a18544ef4aa7806e00d408b46658cca084a552c6770d052a7e0d88996910b0cc419986088fdb01bc3d58885103e16d454f87ed0a6620042dd88330366110c29e8527105220d4029837b1547139c28087070d762a861c7839c953f1124200853d0a66149c4148833106a014c1bd84e7071e0e7435a86bf0d6e1b7c38586ad11e61c0421e851b083a1404086820506bd2a7627384fe9537182c3684a9393ea297a442c7ab1526221418a85b50b76110c18588070a66149c43d887d09ce06cc29e8871071e014c1bd8a99873a140454ac7010d6d2a4e3d58a930b6a))) (q (ReplayFast.packedGroup 6 0x260c064815f02110d061c7839706811eae234886308c621842f3c10f10d60e5c036883b03d60e3c24683418682179a3b6c90b0dc10d0627c84e716d2146c07cc6770db101b62da85bb088614fc29e85330a4e1f9c42d886510ce01b43d2890908d20d044aa886080db1eac42a852710ce16d429988650a7a216c29f87e70b76110c029806d10c6116c430838f06f62d041ce8b2d12dd01b63d588550b6a03e4410853310ca149c433853d0a7e1f9c087886b09ce216c151838f00da146c386870115161db23d5c5b501f220842dd885710c22e7422d87a5143a2e22036c1e10f5601b242bc10f10d616d429e885b0b76110c42b87a508d22de242bc0f9104214cc432853d10b60dec293886709ce215c36e870912de140405b885d8346277a42bc0f9104216d429f87e70a7a216c02985bb08862a441378b888edb0c1c40240f9894a149c07c88610a7a216c5ce87a51742218c22b8a2d10aa05bc43380530eda215c42e853316f621941368275036e139c4fd80bf071e2e045cf8b47052a0ada5d0c0f916fe21825cfc67d0d0a1a0c38586410c26145c28d811904262c740f28275168d27ee4fd82be973b16d44844b9b816e120c2144b99857e0adc5cbc0bf0e792dee2998b7b16c92b0e31186090bfe1cf405c82b8945b28b4402830d0f8d28b6087886b0b7e14fc29985270fce21945b1886691cb164c2ed40f992b6110c208810f10d61db442b885d15861e94235846910b6218c200848d0a66219447286d30db21b7c385865111ee141c1bd84e7071e259c28084b3137a145c28d855f0ab206fc0d7825701f128160618a2d0e8a1cfc49786d7140928b606189ab0bbe222c2ca8a2c957f0dec55f4ac38a7e14cc3f38ac310c9147e0f0851e958706dc4e686850d06185447b8ac315652e56381873f13851d060db8505136a1d025c9c99b057d2d060618b4110412e46198833312a1294e15f8a53057126be200848d135d1cee39d85de971f250451b4b8d925e0ada4eec35913ba04625c5c26506992e263e3831310092e1e0f0851c970b15644e14b83927e14725bec0a501fd2de62008863091a27042df85df0e721cfc3a186df0dae1a7e37d8399083118fe241842901ae1f1a2f1c0dd03b60a9a266c7050bc50d06299886512122de2036c86900a60e3c22584c700da0e7c35a86df138210fa036c10f10d607ac0f48b8100a60e3c225876d10ba0fcc036811902ce1334313843f0d3e24cc1a0874d146d01b60f48b8110aa14cc43284e707da043c435805303ca0e3c225885710ba18e431d863f0dbe1c2c38086130ca212cc21e851715162df41ce84090a8e0dfc0364b8180a60e3c225876d10ae21740b781190c7218ec31f86df0e16242c32884b3087a10fc1cf85950b3212e426483ed07e621a428b8951021e151c2ed886a96ff16d4321491393860cbc4894b7d821e21ac54584ff100a06dc183882096c32d8421f4b6389ce2cf24a4c94915f1281e348868d0d7a1d345b146ab8d56134a49bc2db05be0c8c07689370bed25164a28418851f0a3c5034b7b836e21925bcc37b10c12dde200843896eb03b40954a5b8872166428b4a1781b610ac01381289353127421442b581ee11344ff859d0875043e0878863142e1e9415a886108a614fc299853d0fce1f1c432885b06f62afc4d442b594b6215450b87a5021e0ad44108315100a2876431844d02de2dd42dd853f08be1f9c299885b00a609bc43281b314390ad650b87a514b621540878b750b76117c15a885a96eb218c2da89c1107603dc1978b6c856b296c42a8a170f4a043c431816f0a7e14cc3f3886500a606dc15a8b6496e716642814b718e16145a33fc0c30cfd2dbe0db8a9c856b09bc15a880496db113457c86a30dbe25045b1c43b0b2a269a50bcab3142e141a539c485091629ca50bca5b10aa043c50b8861121214fc2da87e710762d8c4314a178bce0dec087886308a214fc3f38955871e100442c89c1087121662738858929325a415c491b8522246a42cc6e10dca1c0432886770a020e74103851a8a5b14b428b45e78a662192296c7130e1e1af43a684390b2a297a283c52710cd12664bf8418821f141c4308401021e219c2d9852d0a4a16ec42d8865088611a41bd88590f49043e24c85e70a0e21842ab853d10b6043c2b88864821f111c1c7840109ce0dec50b84fd0dfe1c1c36f86bb087a10e41cd839d09620fac08784d908d21e92283c49908b612842dd85a5084e252428383d1005e14f41c644998932218422d84a112aa17a224cc53309312afe0618abe955313640adc15b0989126643284990b76110c23484650f4a216c1bd840110b32aa43e344a58a7e1f9a24cc40110ca217c3b6885710ba16842d985e910ce120c252849909ce14f45b4885910b61b4c36c854506f6111c1c786df0e16194447b84fd0872145c1cd89bd097a13042c283c312a12dae491867c95530c5c18c8821100a06f45544b698802104442d844711c92aa655489cc96cf0e3c5a14b618d7a1c4a50ec2130cce198c32086a702320d5407680f7064624f441d46f98ca21be2108c8ff04210a9e1628a1d054e0a945b04b6593ea0d7a5b1c9c108960e3c1978b4296c30e2c1b6432d865a2d7e0b4835896bb24a415c425f8f920c4c403419d84be067211bc1bf057506760ce823696b70a4419782ca96b3) (q (ReplayFast.packedGroup 6 0x254c4e94b95972a2dba60fc8d9036e20d260ec68311d623dc39f89d49837105c2ef4c198e9617ca5eac5b517a92c1620e89291415186e58280bd0bfd17ee2fd861a982f030c3dd49c5818a02f44e28b7c8afb128c26d450b92821cc20e5c1cb0afa142a60ac29113fd304e25b8b8e9823269c4254c0f906622dc448884d11b21db443d4c0d86ae25a448d4c0b80a2287a604c3370591301e473890b13560ae2602c065024909e60608278913302ec44c4957896e255a601c73d063d2ebe4758bae977f0a4c5df4b078ac206cc4ba42a5854a2c1a12cc5f504b217c259dc56106f62cea600c61512292ffe197884c971f2be45c786a297fb24bc5cc4b978b7e2e144e185df0abe121c4a84ae191ce242c15f82b7172e2f324a1c94306b1175e2da89e084c32f1c16d81a104c20d321dacae1076e0ed42eb464d836a069c30141758c9a05d25e5c4e703d6146c38a870f0d261d345abc9b713b12a9627381eb14162a9428d4afb8af615bc57d4b4b80ba048a4fcc5b516ad1d6e007875a89ef13dc5a54399891a16fc2ef87391282297c22286df080212dc39f86d708321d0c37d8399134e09644df815307c200dc26884cf012a0efc4fc4b6d896e2db25e0c36517952d362278bc0967f00e459f4b47806e2d1a525c3df1495295e1ef8a56935f11144d74b3386d22d324bdc20300dd0bbe5db897a853f0a7c1774a01801e28024aac44712a9170e2e18b328c4b0a7c312405984fe01625a5c2af16952d4e22e8b52965f2c2c597486f918221ba1b7c04306dd0e56021839485df171411182ee97f716842d1826104ca15525fcc9ff17ef1a4c3274bf588fa13125bac04516e903e62738401071e111c1bd851b01f210725f9c0ed02c6049a5f8c447071e1004273837b0a021bfc38386df0d76185421e839d083a2fbe0768045016e04a25f6c7150cd2082a5f5c9230dfd036606c8be983a60b125f3c6ff0a012f96093809d00c92ea600d80c6962b0b3454a868f087a19dc58a43258b8a0c945d44be383d62caa5f0c051009623f25efc497093e00525eec37f037e14025a9c5a516a52f6e2468a0497b30ab43944bd781860dec20e4bd586860aa416d405983a201624a7cbb7129d0e4e021839286930aa40fc834905b52f4e27a8372940300445004bd18dbe10e2535c4e714d52f3e1f984d2930f139c4c34bcd970a0c7a5e5c37906fe23c25e4c4b7134e165421c4bc785be057416d4bc58b7e17c2483c9070a2d2f0e21e859f8d7a167a559c6bd0e0d0b4655982d097830e3c07b8b610a2d2cee2f0873f0dae1c0c59d4bbf837a0af25dec40d177616bc1624bbb838a074c1b844cd885610a41ba8483099a13f25dcc42b08520f3c1c64bb7807e010416f4bb5816e2ece0d182c494030aac5004bb1866216142f94acb8b962a3414c8aca97572eac3a54baf8e7e263a5d6c6df137d2eae485898e9017202c224844d118d202e40587b2832305c41a982e70322093447e4ba98532276436085de957f01940954023824e008c09549458fea11143fb488f88aa2afa3e9c7d3111d0b864a284ce85b30b8416c452d871e112c25b852d0b2616645374ba7918215dc2b6886e974b014c22b811a81cf004c00580e69747200c0d887e492c311644b04b2d965a0b325d0c1b7052e02e415d49e989d227a25cfca19131d2e6e082812a82af04b40ab8128971310a421380b706ea260415f4b81856e166c2804b7b836e1412434c06d10d10246048808d09a52de658a843896d3242c47984190b2a17822e0c5c10aba17725a1c16f06bd12962468453140901b603684a496830a442df89ff0d161a34485874d1386177c51b8a7d8be611d41e485470d8d12e60b384b914fa0462283c4c1146d01b60368506967f079c0f188fc965b081c08b485b85722e6c2ef409f86ea109a036c53d00da20ec0f5809f10b62cae07b844f071e2a5421e859d0b320b34559cb510a352a5637486e50d2619dc166859b0a3528b60b78453091a134250ec16f134e046430b875292af17d44ab84d0938315640d488f092ab03dc1c78a3a90cb038c4a54857817603042ff47ab891225423b6c1eb065e16fc148873305061a2c3a2875311ce17742ef85f3146e246c48f83c90b0611d4038428385221ab4497869305060d5a31fc0d7085d179e4858660813f027c559434f82ba0d3a04fc09f0949132e27e8a9507350d062e184b30eda177a18fc5df0bba0f2424386c485070b2410282b6821f16fc14882830592081415b867d11d6250439f810e850716fc345868d12161d34087c5df099628da04fc7a5013e141a064c27502e20d7a04fc09f071e01b441d81eb021e21ac2df853310ca139c28d8b2b0e19027e036883b013e21541c7810f10d6120c0648861088e123443187c708d2060c1978b4309621372064c483021e027c23189090b4a10a406e80d7063d027e3d580c910c2027c31f85a51211027e064886105060e5c3d580c910c2027c431838f021e21ac4e085bf1212112c2d2842b06ea0d040b1873a868304b4093804501da0e7437b843e813f080c0c489090b4a0d042418497050604b4215802700ca01dc04f84c509c10a0e087886b0b7e01b441d80b701ba0a0c410434189c610a421380db079614cc1c640c98f560e3c036883b03d6100422385e710c606241a08483167e13743e38045025a) (ReplayFast.packedGroup 6 0x1d4c356892f0d2a2aac1ab8917138e2ca605e80c5032127ce0908b2888c30d5c35186a51282239c4db891e843f12dc44d87971186233c10f86a30d4a1b7c4a088e7137e247c07689f3136d087e13784b706ae0d7c191817105ba2bac0768bac814f235443f87fd0fba12dc41b8897117e2d3c2308393043e21a42e5829306562a343a9874b0d5a24bc34a890b12ba0ca417488e3122e262c4e180a7090e123c59a421f81ae1e4c44b88bf0a1a0c141808137043e238c40d87290b7e00645d986a511ce242c48f8bd78b82300a5d9c1b104de1c6c1ab835f066605c431586090e461cf415b867d11d6250439f8bc50b82161a5a7c837119a0e645a74aeb836209bc33e86a3123e0afc1ab80a981520a540628aea93cb06c45d9421f855216dc27a81fd0602148440d858104de279410f41378552040c09b4bb3967a15842cd88c096b3012c39e4a9f84de2a7a5a7c8e306320c1440d8869166f06c459b44bb8b7e12342ef8745125e1ce44a082b7057e02a414a80c50bfe180c3118885097628da59bc9c712d22a4a594c17f05dd2c260e281d30e512bee5848b36948b0b140e98bb8948301140914a2b873a26f402a4a27814e0642145c38b0515286650c85dc943706140bd80868c6f04b42158027177115ee40d857b0ade21ba2b9c5730ad621ba0ebc1d7038e1ca213fc0a7018d02863ca82df05b2028445e405980b209fc31b87288c7f12ac31f4a07888a112c451419182d2064202fc05f010d028602d802302520284016821c93db0d5c515820893d7120c214899f81ae1f724bfc90b14852576182831910d22a4c40d48fb9652290a476c16515850dbe1b78520918b07e4043401387160e241dd8013002a0db2460cc1d056d22f61558bd89173237444788ce916b00fc02082d89163259c4bf88749143231c25387d4910f078419182d890eb11545eb485f89421a02423c40b133921064b98a3f0fc101ee03d8c28905b01ec476481180f62f7a073c07b01cd002e03d800a802701ec009475b80f61d6a00ac07b00291fce03d8a1a814301ec05047d380f6267a177c07b05dd09f603d827c82fb01ec0be408780f6021a3d8c8fb056d1df606189ea8d43157c363402f884e00bc2144681884e10a44c98b4e8ce31a0415b45e593da1402272c8cd0fba12ac47143c189a20f04269442185520b7a207c53f11bd0fa625b8a0687cf02e405f860a87c714842728bb309fd0f661c7843887670f044a843b1896e26fa1d5c40d06e10a361bd896e843f257451383568423292c2f840b3897a10e203dc07b10ea0f8c05983e91182164414288110a4e22f429f87f3186622e410f82111189087e2738084842301ec43a83b107660eac18887d2810b16fc59e407b918214fc1a88c33117223043f9807b118a149c29e88bd1142021442385b5081e16ec4168443043e22d410887b1173a22c411ec37b080212dc1c78859087108464608c33117206dc1f483e3016614f4450859104ce084210fc8c10a7a228461988b90c8611a4458888f0f61021646083e907c602cc29388bd0a7a22842c882670fe630cc45c83e7065e07ac04288b517c60e3c3d88a6708d21c5427086ad184502163f988c10a4e22f4197853d114230cc45c84b7071e2f2a03dc07b108e1fcc46085270a7a22f445081eb010a22d4197821f13c22f8c3d8421f91820fa41f180b30a7a228429388bd0b22099c61988b907ce16e4270838f02c62d645334085918214f44508527117a211c19784b708962d9a03dc5d90fe630cc45c88c10166221c3be83d907c60fa42da85bf00f620b40db85910a7a099c4508085116a08f44588b9d0f620846029816f16c9021646083e30a7a228461988b907ce190c458888f0f6211a427084d903062902041c0ed087d01ee041807b1141020e29e88c080f723041f180b307d216442da807b010a0d4414682670fe60a8c10f87b100a60bec1a880850106217c1a6832b05b60d5c0f08210881f02cc042807b07c60fa42c883150519087e3f985bf118216d461988b9110e1df41ec8b9d13c222c411e88b4833f0cbc5c7419b83d60b3a09dc299181102ce46080b30a6622e2059c6710406087c2ab83b1010a020c1d983ab09f21a84408857f0a4e21042da80b3054616ec17f830b0bca0d3416d82010022067c0cd85b1058a108420740b38b6a22f4101882d16de1c24356892f13b621a405983230686227443a40b3855217441d8808501060bc4182813b0166004410082e29083149c42388bd10222914420830b04de21d2522c82d052226ca420c84710822042350c6710af21a824c6c4e7071e26344b346a187622bec2ab88870efa16fc35088b50a4e14f445e88a109ce2e5441682fb060e217c43a832b13861ce43a2873f12821ab43818bb1146e17cc4b384fd0b0622c41bc845b148a292c0b1827506b51a864e187390e7e25043818527117a2dbc41682fb060e217c54688748ce330bc3f9424784e6254211cc291065e0b2210fc3b1010a0ecc10f82470af21a843738239185e1fcc2ab8c2b117a0be417f8875105a2dbc3388c30848f0ecc1d582470afe30ce29988c0986309bc0d88242921b272448689c2985f14fc4604c2d836e2dbc47c89c6936706dc4d98b6e9857149c4604c29978e0d240434c2786ae24344c74c2582a60452611c16306b930865f1887092a7)))) (q (q (ReplayFast.packedGroup 6 0x28dc5e28bb10792121c199860c82f3233425b80a711be257c455838f0f2a225c45f8169088625ac47185bf0fba0edc3a9874b0ea21a5448586bd1386290c21f84b308720f242ce813710d20cac57d413781ae2314120813702f20d2c04343b781ae12dc5468a37076e21a24b5c0a711be257c455838f17d212dc22182c702160c1443485cb06562a3414987530ea21a5435e82e9087e12cc056814f026625ac07f460d8b0625440b88bce876f0c8c09b8178833b160c3064179855223144be88b505b20c9c16e8179026a168409182f10602016c1db819c8ca70dc432948c580ba05fc091451982d2150461c4327916a231416c421f8b2617ac28c4169814e110c0b487e910f221f443f846b08c621c443b84b708020e3c21c8a2712ed05a610f8169064e277c06a87d6864f05a462f88d7043e2d6405388d308d622941c78463118e16d415184430fae2c344f9832701da040c51d86e11216263c46881dd039a005a193c5b5064d317e0b4821f18af0c5c3eb4a79927a29e4492449989ce0dec24c850096b323540b4c21f014e110c0b487fb0ffa11ac23187ef0fea12dc200838f087224cc3a68a8d10d20bfc6204169843e029c2218b5908d6118c62b88a3119614b41c785830b0a317446787d511121e0c45782fd062621a40b4881298bb0c5c3ea4c5788d6110c62b8c3305fa21a454683990ea2238445686bd071e2dda193c93d124a098c1934c5788d6110c18b82ff10d22a343a886bd18962dda5acc21f014e110c5ac8c5711be238c4af88ab0a5a0e3c2c1858517d21e4c44b88bf05fa0c4c434881b02d30cac546826f0ea61d2c3a886ad12161aec35e835b181612cc0b48951091e290a62bc31717d12d6661a8781043f029c221821f104621fc439886d0ee21fa443c887d08d6118c4388877096e10041c784390dc229244bbc53310f5087e053810b043e20c446a88d3116622343c387f70b6a11ac23188a5118e10041c78b5911ae16fc4bb886906560a4c59b8c5d1386290c1e484891832315c0384c1989da160c3148c1898bb1ce43a2825d0d5a0ca24bbc4430fee1f5c4bb8c5b860220525acc8d508c6231c20087f711a62d6443485cb052614cc4688c57836e139c61ecb6b138d2d66469846b114a0e3c23188c708861fdc2da89770606205210fc0a70886087c41b88350fc611ac2318829105e12dc200838f087214cc532c82f1066289e1bd8858843f029c532821e92ef0aa413781b118ae227419182dd05b603b40f089771475087e10f895f08860b1c0858c3d08c61fd446588cf115e1e0c44488a3071e14b43ea858316b2204c1808869151a1d4c356892f0d2a289a62cc5bf096e290c39d83410e8605a40b886fb12a20fb42674c3d92be110c45f88970f26237c3fe88e3115616fc29684b7071e160c3ee8c5910d22a343a9874b0ea224bc48586bd138e245c18f8c3d087d316608582c7088622fc44b87930ffa237c1c7852d0b062d645d6c30110352d6625b85bf04de06c4230833316b210e421f859d081203fc15b863311d61cfc18f4b5983621ba4370892f0cd2242c48f821316b20c7a4bbc9770415087e2088c41186a087c208886907322eb210fc4430b6a10441cc821f0fbd315e35186a70dbe198c51d820b01da07842104a65814e110c53287fd0ff611ac23187ef0fea12dc200838f087214cc37089330ff21c043a684e706f62a34280886916530c0c4204a65814e29945948be98fba118c3ea4b2988861f7423587cf08221f6c1c78b770dc214cc5f44a6596520c144348a8d0ea61ab4497869512ba118c5324b29814e1044594846b169d1186137846096531044221846d060a01b41958c57165200dc6184c57966e0c6440c4b2985260cac2e58a8d08021d4c3a586290d5a24bc34a836b09ce14cc5558357122e271c45b8b2884b3096426884cf15aa315604a817298a70d5c1ac827502e931461b38369096e10e2627c63501fd313604681748653172c1498aab15b60ca40ba832b01260d5a625c7db071e1f3a624c037007610fa02fc03d00bd2fa63e187cb0eb21f443ea87cf14921f621b9c4f517d20dca623c3b1119d3116137835e98870bec54bca9706ad310660487fe864f035415182dd1856048a176c25d12460ba417684e9064e19ee33d8228987f02940634c3d814a1932538c295052e29c261dc4d1078212143574b5f86662d7a5bbc4b716ed0e461ee83909793250436f8367179129ce14b80fe8f8f2a343e3486b951a21aa532c7f5144f22bc444878310c20a4c2e5832b1556271c48b82e906ae06d45134a4986f61c0447981b714911c7638e8916832306441ab4a498a02107c53284e909d629ca20fc37b0e0223cc524841e823b040c08e8b090589029e29380a70fb9056603b81590246009403240a7814e149c18b88e310fe235417e831310d2206c546874b1216263c29188da987310442364c2b81aa0bf4162834d004a30aa61bc317186b0e644714c3387321f7a618c4b712b224d44df4c2f8e0a1412615c07700c930a61cc88ac814f14ac29380a6972706dc1bd8b9298472c742f94c0987321fd210fc2a9060a0c0410f881c963b1b0c38d88ff1639300e12c86c30be12e063a9874b125e1c045c04bdf92d2271a5ecc39911011a7e200874b0ea223cc35e869e975b0cac14985cb11361e5c46188cf151a) (q (ReplayFast.packedGroup 6 0x1a6452b841f119e1cc43a986ad113a0c4c409441f98520cbc25b89eb16ce226c470852511ba0c4c20f4a5797be295c4174bdf865e2f7c41489eb10712f7e1978399115a2cc45e9c52711c11a66268846b062e0cbc2218699114612dc5b38bbb8a4e232a34cc32f08860c140368a8d0ea61d4435686bd113a314434c4b578a4e20d24ebc03707d2275a268c84909a22d3e1cc885289a31344487c3050755134618b84b7109220fc40f84610d310bbe3fe82ef10fd133e2688c55099d0bbe00f82ef169e243c4664b4f969e21fa5a4c32f111a22cc51e876d0d12235c351889d06322052578c89d161905ce19e833f096e07ac1c78b770dca1b7c32886770de6302c28e817315e2160c61d4b31871e28f45988b7696471fbc3fd838f16ee24cc3a68a8d060a01b252bc32f119e288614187530e611a66182831900da20043b0880f0d3127ae25b848d0d3e1cc220fc41f1039025e0498096883f0dec13781b306ae1a8c35289410e02107c5918501091612142c98c22921f0bf418b831310d2238c40d85cb113a1234487493787061402462c55114ad20ee40b837b10191836344894116ad0eae197832b10750bbe1978850838b07740e6872882ff2ee4018842a826f0a5414b80c681b317145d440a789920e6a00fc0a712b6007a050c2a3038a032c06c401f81420a8c00f80a702fe04dc0e2c06100b600f406e82c5038a07541d58bb884ff040c177812682ff0284151801f014e032c09b80d981ba04a416280d9007e07145dd836d085504de050827f11a9032e06581030251028600f853f11aa21fc050801f014e14ac46f87dd026e112c1db413791c604dc0768399119a035c25b85bf02fe16944f58a430e761ce40b186df025a10fc030838f115505fe471813701da0e6446680d7096e1e540bf812d00b6017403088bd11561f4c1c78323087e24d4398417f91c604dc08280ed096e1e540bf8087069221a454687510d7a10fc1c783b78a8222aa09bc399119a1e5421083b7026e16943a5886913d6242c4c5442181ae04a409388c500b60bbc2d78b4908550286050887e81a7036c38f40a18fba029c00f860d0b6e10840fd85d9014203b4081810501a6233427280d714420c142d585af06de2e2c16d40d3896e07ec2db8401088a10ec499874d151a21a4154807b126e01740bf8581025a0dbc0698bd29443035c5104bd781b61ca2306c01f0a821f745eb88370c1a029c31f83750632237c455881b09ce112c1c784b7037a020c5f3460d940e237c182860c884300fc020807d00fe22d4210834c97af2f5c46d460d91562334306886897af14dc00f4bb3938e19f4475825d0d4e0ca24bac5bf04de263c2b08975184e1d1419983310d5a0d7c045817497530a4c61e47b18b2e164c3d84b61854616d449e82db01da0ed60f0895882f30bec0ec81c9177210341da40838dbe020c0bc49f3967a201a4acc98708960e3c5b0444186b21a8c352894111ce26dc15b434b87322372172c1b717e1007e053895b11aa21fc05387fd003e0a8c13f80dd058a1e044718c6310d20cac4ac87530e961ab44858ba884ff0d2c466401f88821ff45ef87dd082220dc3c988970216007c43485cb06560a4c4ac8753125e1a5415b891705d2069c0da827e803f104408582e5060a238c25b8bad0f26225c45f846106660cc45d9871d000306c41378c4502e2188c33580010e8a17044f94001800224bc33a801f057d2ece0d885bf17661a94473890b17ae0ada5efc8cd186a2f7c3ee4c678362265444e4bdf919a1ff441b8793112e22fc1828bde92d72a34410444191aa21fc61b896b0ffa267c434832b014e2a343a9874b0d5a242c22082a3058a1e044718ba99752319640d83130fb92ea6137898f06b6236c0b181dd039a049c0818728888321a40538a8d0ea61ab45558ba902c6238c09380ed088125ae61b899f186e029c5e788e312d6318e17e87dc98c3236c62fc4e7151525ae3ee88370ffa042c4b58163112e1044180881b188a1c7635286a711ce198c38e496b8ffa1044085812701da11044b54c37986e30d44664c37986e30e63c08836986f2f3c45f88970f261ff44668bdf8d3221a25e7c3050fb90276093809d05dd2ea643487dd12bb2a343a986ad12b925ae41b87fd112e1f744b586a50d4e0c04473866316b31c7440d4441896e1d2c3a8870112161af45218483085e0dd422088db1362139c2804441870e27ac45583ff071e11024b5c7dd106e12dc3fe8793112e22fc5e285830602206c4b589f3931e257a4b5c745125e19a438e401f803e08aa4afcb5f0e3616fc52185dd091e121c038895102e2311204bc09709a51c7613781b1123e084c15f8295052e00d45d44699951a1d4c356892f15561c6c5af871d138d18b63168698910f2f7c55546558812029421e416997562a32053c0a70a7e05a2306ca8d071e1d4435e8b76814f029c46a451986b20d5c049826b02e909062ff865503e105e64a08178823b008406340a790fe029c1518169023a029c0b4824112be0d2e61b87dc848311b42088be901ba0a8c16281d511b6073c40d831711c62eac1db40a7814e21fa0bcc6df0e1610e42ca85990bea221c28d40a7814e110c28c8837117e225c3c988df12be22ac1c784b702f203b421f86e10dbe24cc48586f30e9a2a3443487dd060a238c2df89c31486) (ReplayFast.packedGroup 6 0x139c38589230bda19e20b8c1b706ea0c0c403891f0d0623dc293896c826f000443f409b8b4a16ea000c0010f7e007c00087e5065e026c3ff84cf082610440b9810b0e621d4c356892f0d26047417e806d135a0d640768163121d04763ae87eb0fc60a4415b8b5b047223d4087c18f01f60472000c09b099e104c0b9801f0002043c3e2832f026e1a8c4a0873117a612dc3064137865e1f7c3e180dd0e62310c3a9806d0d2626b45f98358821f000404d8413099e05cc00f810f065e04dc0b8850b0d4505c60b984cf0136000400f8413021e0cbc09b85bf113a05c40368adb06ae2d7c13a820506260a641978765105625ac25b86230ea631ac322866b0d261a540f189ad05ce0ba407d83a6840b0cbc4f5873682e30bf41808800826f20e45e984b705fa07ac635806c821f1da441f88450ed6214c40f85bf05fa0eac60887530e961ab4485889d06ae2d7c38d880304ea178c5cb884c8003007c00087c5065e007c04d80010f8a0a44209841102160b3c08787de8003026c2098411003e042c09b832f06560ccc19883ab107e214c18088030e3a211441f87691006000462288eb02e21cfc5cb85c112bd04de20980d70136133c2088173003e042c09b8291040a0b3e35186a50d12239c1678b5b0472078c27a8291056e23d40da8c3e89eb226c2df8ad0840b0a4444e810f0f2e230c27a84b700da21ac2e58c6b15b62aac1ab8b5f0ea6078c1028171125e1a4c34a82bf0c4e01cc5ad82e705d20294324866f074f04cc1d38228821f0d5c087835889eb0c0427a41378ed220fc42288530b7e1cc425b87530e961184356890b06ae2d7c38d85df0bba09d4241848f090e2e5c214842f00e22134205854500250006422883f0ed2200c5d1891f000204dc15f44f5913a0d5c1ac810f1039026e00f84f50826133c0b98ac90f7e1f94148832f01ae18fc255830500da172c54687530d5a1a4c34a8aab16b60ba40b180ed025e04940a1802701360c64034c3d300d113d626784f5137601b45108a97062a1f0a54bca8d0ea61f043568a92944301b418b896b0ea61ab45498c2293d707ac25b8c6a93770bfc49dc3050f8513d626784f5127601b41978283187524ee182830305220cbc52a8a970d4612dc30687378a4e206227ac01f09ea0eac34cc3050f8913d625b846110060c643e242af89ea0aba287c737138d0abe157893a899f007c267850f0ffa21444718837065e1cc43a986ad0fba0cbc510450f899e30e21f8c5870d861c8c1f8862a899f007c26787fd10a2238c25b8c3c899f1ff400f885105220cbc52a80ee8827104c00f883d0d320cdc42a88771646104c43b89eb110212342df801f107a1a6419e833f0ee221cc4dd810b052212dc2228401099e1bcc36f894112462ddc5e2850f1693149c43e4b239646208a4f5c413003e20f434c833710aa0c143e44699882621dc4dd8699110211144f589458a7a21c234cc4130f9226ec20987e9003e20f425b852710fa07ac635830510a912ee1f487348827104c62084b708261efc20989bb0976144e29387fa8977104c00f87e513761fd41978945060a10040368c6b151a2b2c3a885130d7a10e2209c4b708261f5425d89bb088a1a641978b670a7a1f3a209c4bb065e104c5a488cf0e620cbc3a986ad113a204c1418313105d2d2625b841309760cbc4dd8bdf16922f4a5efc32f03d631ac03682fd0a7a2f7a635c5cb027624e42fa4c69860201b262ac68b11ce246a582c0c507062c125efc44517bd30f619782830ea628da524c451149130ee3a98a8c882712dc61d421f836e0a440f58a3d09ce1a2c34788e70e0219dc505821f082618a261dc9bb09760cbc182806d0b9617d43a986ad15260a0c61bc31718470c64400490f81aa049a30dc3dd07c22ddc49a85f68977007c42487c5096e111400f861b0756243c25d461b8c36214c5a4c48d146e25fc3a5461b96920c5c40f44bb89760bf440f44bb90a612342df83310666211441f87690bbe1cec39f81710dae221431184bb034e06d4326873d0c362f9e2028a2e9693118418c8802937730dc43f467983d626ea13bc0730cf209da49bc1b9126d2cc624586c289a307ac4c3417382e613443eb490383d60cbc17f831510c6205444e8903027513460b984d10f912c8e17f8bd889a305cc26887be95e30bfc03644d182e6007c268846b08861f143e7832f096e2d9c34cc5270fb513460b987dc859f00dc01c82ce85df007c428417382e6118c46a817308c621fc0b98463003e0bbc3fe846309a21a6419788e30e621d4c3568a21913a2576189881a8d33118c42844d188c6214441b832f08c6288447142ef82e6118c3fe817308c60c144ae8868805700ac1c64173803e05cc42587f710f20cbc17784d111ae1a644188b0d05fa2bc413788630d46309c14c868911a2276429288d294af09bc6134699911a22cc3b6841e89a3134418b883089a3212c3fb8b49083f149c46942ef82e6235212cc3c908ea27a20b9c2ef08d6110c00f81730fd21f943fa832f0a4e1fbc4f58b230ffd05ce177846b0886007c085841f10e621b43b8883d10ee21c420084b709a222042df848d13d61a7c12c81730dea21f4479852508320dec43d44d185de11ac00f841f107a042c26883171045134643888770ee221b443984430a4e21f40b98b30883f11ac22184d1065e))) (q (ReplayFast.packedGroup 6 0x2a7c3fb44f184de06c44ca8354895b14cc25644cf8806101409944bb8a7e1fda256c30510c60cac14985cb0f6a030c46881bd057e19f412e82e91372088429f87f71016030c0de82bf11d61a9c34286150c821e1c45985d904de2ba41aa81650c561bbc2008915083611e424a441f87e2107c061816f155a01b418183050f822a7c242c53f0f7d09160b780c306b225243518597048911fe0368435860a1e6a20fc41f00d21d8a20fc3f100d21e7c3cd83050f4a2cdc209c53f0f390fc646683f100d223543dd84a511c50fc603487bb119a23540b78aad079f2f3c4344237852e08da1e2c0c312290e9e1e283c90a090bbe05e8b5d04090b264c08a0c83ab014459f418f92a627620abc561122504be2df832f0d1225040978735086628da0a1ca51137104962df8291065e3064097867d0d461ce450688f5024a270c5218021017a122424881c1142a063c3278693047104be148832f0d12250449185110471049619783590a32052456a893916b501a6000853f00d1043e0de853911a101a603488d481fb2ebc48e4069800214fc03440b5881626a2034c87f01fa000400f8069016a037408784631212169c2d285430249043e087885082530754153410f91c60cbc3ee873105fa0c4c3a9874b10d2206c356869512160a641ab8abd138502d605a806901fa007c41b84110216214419788970f26043c4714069800214fc3c08068824b0b140ea8a4480d320dc000853f01fa04a4034844b11561f7431f8319070e206c18288db10d206f40b9406982520bbc148832f01fa000425d80ed0bb210443ee84e501ae18fc18c830510d2172c54687530d5a1a541ac82e902c604bc092814300b601740344129821603f420882ef08860cbc14889d7112e2fa425d80fb060a0c64434881b151a05cc0dd81ab0ea6031c34340fd81fa21dc00f8849065e04a44678001119a055c41787310e96242c3ea83131026263c0c8c5391191055e07e8877003e21241978129119e22243c1810b021f0a443988753125e1a4c47a82b70592043c5ad40fd82522f6400083a70a860e9c0948157140e0e641e78839080212dc45688c311360cbc0c8806d10d6172c14c8c3115961d4c34f80fb01fa1a5424289b905d2154c099864b14c5064617e8c3282af04a41d383cf0002281c0c883990fbe01b4180815685c30b8439f43cf803e2d3a170c7030dae2dcc20c4157903a230c3cb889b065e055c29c82e0874f04a461a43258a5e21f2094c0010a7e04a20c8c32f0522275c25b840109762a3430d8acb01f61d4c1b586ad125e1a5448b80c503210b8619784bb01fa12dc30d84010522275c34486df12822f2411c8b77134e17dc2e385c904ae145429783f1115223641bd8b3105c104a6466812910fd0a2e0c781f282531e0441b812905160b3e18c87dc85170cbc45f88970f26206c3ee830510d2172c12281578cfa1a8c47a832d017a055a105c0c50706266c10541918b962aac0c889c6846f02f45f3420b818a08da102c0bd164905ce4e387471519055e33e86a311ea28341ab80c5035609cc13588fc82530bbc05ac53f0001026e0ab81090251000600f81730002212c3fb8879016a081441880dd0136235c46a852711a6082c1458814841707ac06e832f0f1209bc44e8c270d4e234433182a70346082a145c8d710f216ec2d2842905f6120c192886281370004102883110f21fdc00f884b01360bfc4318315102a0a641978a930d461a244ec841e840b02d4208800110f21fdc00f884b065e2234459820511ae16fc61e82830e8a1d4c4e18a7d1485081604d800110f21fdc00f884b083e0cbc51e86890d46227440a80d386321f5a05ac00110f21fdc00f884b013602d40698831083e07ac102821f84762c32102c32f102a22743518689027604de43182fd0fad034e46388d70b7e21e43fb884b065e223445982830eda0a443a2875314aa270c52185f30a8e0f2424485fd0e2e159c58c8c0c816b0004463809b10f21fdc00f884b02e602d441880d311a204dc18a8814826f107c0d98bf10a7a2292069c5251206234a05ac0010136231c43c87f7003e212c197829114aa205406988d1016a107a069c533013502d60f5821f18d60c0c431409b91aa000609b85270002034c4408413026e1fa400f883d02e621f4102882301ba026c2158375016a21ec273828b0e621d2c38085010b76068c4a6428b910216fc19b885505f627ca05ac0dd10fa026c2158429079e007c41e877305160e1c15381cd10e21c7c225838f01690ac63a8874f02e31af433b83a6816b12dc24180dd03d622040b8833710aa0bf4256847f016a03b454a843e82e312dc398860d0ea61ce434989ab13b1034e2098137000205cc16780d31046037421581710b76169c29e82af82fe0b120b8c7730a120a9a069c2cf026e00043f4801f107a104c0b98291099e0cdc42a82050b660abc0b880cd01a505c62e885b3055e0ac443d817108550ac614584f10e3e0ac42d842058002007c41e8137099e0a443f4887d03d6142c05b897714162a9433e8689040a10d4166450b80021fa400f883d10fa07ac0b98413026e0b3c267829108560dd4299887b036e139c28086ff0d121c2c10282cd086a29a2267c83d0fd2149c25b887d03d628f434786910cee1af44a283a788960e3c5bc42cf8b4a04dc0b985ba840b) (q (ReplayFast.packedGroup 6 0x1ac4276840501860afc33f86850c821854224896f08a60e12023c1110912124419983310b7e100c0b58885172213b40238405836a069c326873d158610145b54047818616fc15f86850d0623ac49786410c261a9c20084490c9e1cf40238a8713d9100e199833101860d7c4cb86a50d4e06d40d388e70c7a2b0c2248ae88223030c2df85df180e1d14352892f161e222c57689cc821b0cbc2df864b0e360d645878165021a18fc39c89c30bbe12444a885470be61d4c3498630821b122420185df0e721a240cd8111021a280a325c6a30c7f1a24318c0f70335187e18987e08c371a8c306c71b06b2053462945fd865e1a8c344870b0c1a066c21b8a6883ff07fc0fe817d03be0094096412783460bfc16285fd00d904060be812d024e017408080868c1f060c06a812c8bfb02dc2e582990e4d17ae4c785610e7e1c0c4b3437380b61ca20ecc4e7071e1004163870b1282248c0ec8a6717620a5431a865903e107762c9870b03ba020a147c70b09ce299c147892286df130425e84010d5e292c31889bd16fa183c35b41d988020b1c36f8083124628ec2608a72839307640e4872880bf119c0be8127025a041402f415982b20a8c12288df0b6e07ec16d82df178e040c3ca83510bd61f741b982fd17160dba122c52f081d05660ac81370bae1e044714159848a14cc46f85b7072e0a8c1a885eb058a0714081892505ba05640ff8c630699091612287fd11b60dec63285f7931e15840d98c2e8bd703543ee41dd8bd6145a0e6c2a30fba060c06a82c5038a07340ee81030246019403c8c2b04020b622f8c55f149517b62ee873f0e06259c46d45e38802111c1ec45b18a7a16ec29987ad08861edc1c78519944e28ea28ac1e10a2a1bfc3cd83130f3e317c24545158e1614f429987ad130e1eda288cb090ff9142e3f382fd0f7d061e45a87d300ba061c09642458bae04da10fc5b713ed04de12288d5048a12ec12288d5048a0d44208808f106204dc62b88d6826f0d44208808f048a20c409b821f102a09bc613853311a112d60b58622826f0d441228411011e20c41958136891714cc3db43f58df61bb21d8c81b05c30c043ee424586a2104412283f500d20b843de83b100da0cac2458af887630d44208824507ea0b8404783b105fa1f7a245c6a3128221aa1fac35108220fd4245848d12fe1bd2256c935136d114e060851487eb0914034850a87630fd403487a1065601b4197881f055216d4191845305ba03b425686f30dbe0ec2256c839091712dc51643f5907212342df80690f4205bc229895685c3091461a424786f60b842ed4245848a315c12343f195ce283a122c247048a0fc418b82ff00da0cac0b783590d4625043e343f18f02091a1e2c9a515f103ce5a280f2863f09bc3bb4247811e0c7c3f1853f048d006e00d8056863f023c41882470f860c1461b806d06562274351894112d5091e0478836848b01a404781918f42044e18b879a81230144109408f80d2023c3d3887910ee114c0488bdb110102460478113011e02443f4853f10fd024604780910bb201a443c88770f4e114c061877110e61f24182885505260ce419d82bb0d0a190430a86fb104e18ac36883c50906122c3d3887708a6209c4bd8163174a0fd44d14091811e0244089c113013206c440383190f91044e047887e8123023c03487a710f221dc43f89cd0cfa1a1412e89410122026629f87e88123190422980c30ee221b4413809109161f2418288550b960a4c4dc85f50be6094c462409181863002047c06907e212b404787b3118e233c089832b00da024404c87f5048a204c0de8190848b0c043ea4099865601b40d880990fa902463d988c7119e044c1978849065601b415485b506620ccc19188af11121e0c16e80ed012223ac353873f1686290c3ea848f090e02640ddc5c1048d0266180881281231ecc463816f115e22243c18b99056e22142ce880b096e10ec37486df0c2e1bcc048811880cf16fc0b78b99057e187c44280bf161e09d402686a30d4a1aa44a389411216290c18f848f0b82151c03385f1099202620d5c8eb0e7e2e5a089c5bf115e22243c18af9171e1a8c35284b51282239c48585f31386290c2a383c90d961b145cc8245035606ec089860a848b043c3628071035e06fc0e081138e7a02e44a4410f836e06c4038408f895a0fc4288824511ae1464195806d011e16c43fb8113021e20522d8c1b10acf2054089c3010fad023e197884b065601b415485b50646030c4e686850c82159c0b58997011e2bcc089456791d61cfc52187d70912270c1e4832b00da0cc41998b110b82316a28cc7d70a321fdc2b38ab100da16c462d42b98b7e1a8c35289411216301c2f989c3091212442c18071037e0ae22d8c567021e27322b3c5bf0cfa23ac4a086a70e7e17cc1ac83571386290c128816b02ca0f242a38489162114663eb8787111a22cc0618c67094a20545588c68894b16fc33e88eb12821a9c39f85f306b21c6c58789c31486059431183c90a8e1224357424587e212b428884a508a605bc556806d048a0c8c19788530b6a0aa416e80ed0efa18e436f8c468a2b011c08d451180d2144215cc8e7180e0ae42448aee8a231ed4285c3990f7912b61f8806901a61ecc463816f083e24c4036441f860a1f52069c3f100d2107c06987b5018620542568a810a7e) (ReplayFast.packedGroup 6 0x2062028c26f0eee0d54028814902e906460c8832f147a1a2c473891b141a210418c87d8832321340db837b09ce1404384892f138e1a64036418f807614cc3d680250f6e0f541bd818f0d0623dc28084e70f09063e4e3847e807706442998025026e149c2eb803b106a27842d380110fb500ee09b8415065e00ec41488a714ee011e13781b3031e0a64578403b826e00ec2348833088e0e3c17f831500da205c13781eb0e5e0a644f8816316ea2c5201dc1eb065e04dc1bd84e70452011c181806d0b960a6409d868b0d1e1a5c3808629163e19dc17389670a0224dc1b48a690cf2094c2a581a90076224a023c469100227842d38046882b175c234881f108621345f881b3062a200a0c8c191004908a6273826f036617944e94155860601b417382e9045202b43368603088e2c12092c91b0cfa1a2411c81e7065e30342fa85f304ea055450840918b662782012c53d024a009404887bd0ffe104445685331171049601280910f7a1ffc41c853d115a0494172c85305732f8c5e9412594c20dec02984550b6a149c47087df06260e3c40e839d04de2a4435f40918a7a009409b87ff012222b423485330a4e237417288e0812311a441c85bb0a66175c2d385b30a7a237442988e1115a07ac023cbf1176a03e2012c025008e024429e85330fde1154502848901861fc43f5875d0ff2279c36e86d7125e1cfc44589cd1386263c5c28295052e06fc0e04091808e009404887e50a4e04dc3f887eb0eba131c3fd811188020492048c1370bae1e72023c53d004a011c048410d836e273447584a50d4e1cfc198833302222c3c5c284910f55011e29382b9113e220c3bc88a9008e06dc2738437139a1a0c25288f702221054280404791061de444f810d10861f3c0618047094a319c5588c69101910de50284890922030c0db89cd0d0a129460e86410c2a0cc4199855915d22a9a15cc2b306a2223c21b82b30c0211542df85b10571180602986d48b6310041b742b9911e14cc06188d90f160ae2048c0910049100e1ef840289db16fc33885df0b361cfc3818500812304dc04887ad113e220c2eb88430eda035629388a88123024429382b306a2035421bc533181d0dbe1ee83e107be29ba06ac5bf036e0dec3a08b810abe1564569836f146e17cc26080d506d60b2441f40d58b7e06dc1bd8b8115a61d042ac855f088e10045c980bd0b861b1458e8633071e1db407f80d486df0dec2238401065e0cc44278769107e0e3c513843d06de10e2048c1370bae149c3d787550f521e6c16385bf026e131c3dc838f086e13e404884951386290c24884890a3a01c42c184ed159a17ca28ecc6714aa170453840918f721ebc3d487550b6a0cac03682a901221456180879e812309bc0d885150dd21b7c334809115d51456191838f088e10042f1843d0bde03b417181e117da147221bc38f088e10043d787a90eaa16fc1ea87b709320dec51384910e822e042f1843d0ab22ec41b74025804a1f8c29e87ef0a4e1fec29987f90bd6187c3df40258a4e00920cac6030c0219b4175825315f903ce35f8753073a10dc51b40258a7a14cc012819501e620d4414829b97c6207a079c0f311b2229c5f1884c81e703cc454889f1086220c3bc810c81e7112420085bf00a60dec2e185150f1e22ec44a884f01ee03cc496855f0ab202ec06086c513d2180c0f1829b0352083c334864e8a2b0dec2fb8053089210042df8be3071e211441f8803144e0e7417d8a3b0d6a1afc35b806d12821ab413c8b21176218c20cac0250b621454414883510660dec029845509ce20ac41285bf082210041c78a65073a28ec35a86bf0d6e1c2c4a089230d5a09e44c38bb1032a18c65878b468a2b16d42dd84430cb216d42dd84430b7e18c428a46598b6a229c2028053102e09bc44e863f87061a9a318c5bf0c6222a42738b3d06262032318c4010b6a16ec22185bf00a60dec2fb831310320e3c513839d0c6228ea28ac4010fb61f3c3ec8c4b0a2a014c1bd839d0c6303b414786b48b6316c441a882908aa014c419837b09ce10441c78a65073a178c35a85ef16e116c6195806d064616d449e85bb01da110c17e87d90a2b10043ed87cf18960356513843c804b14cc29386310a2a009441a87651056207c41980d503bf14f441440d58bfa04dc263863e804b14f428a8631026e19644f085a700221f143ec8137098e16c2008c46903060354307890f058a0c4c01281df00ca004403b81088b631f6c3ac87d1189617f42d84659826e131c3dc87550f5e1e8c3db87ad0bfa18fe1c785b186ae0d6438d8bcb04ea05360a681748a2b04dc2da863f0b6a04dc4f082a30f7216c4076851505bd18c6195806d065e196429386308cb3207c325c2fd0f8918c619181370b6a18c431fc9e10f4118c62da89e1127a1ee407685b08837059458143858dd21b7420084490872106c25e8384870718f43318a8881e70cbc2df85dd1226243439c873f02ca05ac136868912821c0c315862301e617cc39183830372161c2a68502892b1ce43a289410d5a183451b41f3853216fc344825d12820cd417485f3146e11ec361419385ce064c0f9440586261f62201cc3d10890e1624a89148573011c2528c671116273414a81b505720d6438d8b0f11d9011e2da85bf06560cc4199806d055204442488489008e09d41a988851722))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc4ec4001856604dc1a880310022233406e806908ba000406588e2800300c41598137002223341a8800110a201a422e832f01ba1e5408987fd02520d44034845d01ba1e543fe8bbd0852120c2df88db014204b42ef816309aa1ce43a289410d5a17cc1ad858104ce1644295840f0aae139c266411380620acc09b8011119a03741a8806908ba1e5408988db054e071420685090855044e008800106a200c41598137119a0374428806908ba0cbc52b881b022616bc20681c90589044e4a587dc802300c40088351008f011c03440a180c2016c5dc404788c6037429986430a7a169c2d282ae80230acc09b80310002017c101835100d211a4299853d0b76169c00887d48063000415981370f661eec209878500621ef43d1832f0a661edc02386b280631e8c19787af0f521d5401887b501421ee439887530e961ab4485871b065a03245cb85230f6d028601887b50f460cbc3d181eb0a7a1eb439884b7056100c63c2845b0b7e1e8c19781eb0a7a14cc3d687b7071e261c5e585fd0e1a12c41ac890b02c6177c24184dc80030acc09b8351000200c408988cd0ffa028422e801e82270acc09b803100020d4402f84630142073202fc53f0fe900c600084130f7500061598137000200c402f88cd11c603741a8806908ba032e25080b50ebe01e65d385e880bf00c41018351039900c600081130f79000610182b3026e0d4401880cb039a233400082a301ba0b140bc85d900be117403c881b04de068c46f88bf0f2605e45db85bf0406236c0ff8561131e2c1c16d87390e8a0c8c4a086ad0cea17cc51b835b0486094c2a884c1011628420e6c5d7000105e62da8436819700c43c287ba813b0f2459a40318b7e080c15182b3026e0d440e680690bae233406e845d058a068c04e85a5085610a41ba80310906032c13f88da8197139c28087050bbd027615180dd058a11742ec805f10362d8c46d8079838a040c04e80ca80bf0a8c5db80dd058a11740bc81c900f2017a13fc1c5070e040c5f280ca80f301e413f41cd8b7e1eec3cd83130f3e2d8c2454137804a20dc09b88e3004a1e020c9c5f30b0e15442a689b9080218b20acc2990d1209744a0813b137217cc12b85510326161c32e8722826f16dc434802502b2214441b85c7039a237c09b81f38a561ff209bc137004a1e4c45f87dd0b7e225c26384950bbe12444ae8a930b8207cc35141cd8b6e21a4012815910a222fc3c987bb106e04dc26385c70fba11fc3fe83f10786073223fc29903d6276423f86890c3507362f288aa82b300943dd883702b230e40e64159804a14340ac85298a5222aa0e6c02511be238c2db88370b8e07341db83f10bcb17ac2cb41cd90d2172c01288e3117e1e4c09b84c70ffa12542ef8483039a17d43a986ad113a31920e6c7fd0f761f740c188df117e1e4c26383510962183452786a5039a31943808c608b93157c27e45c7865621a42dbc02518c620da2cbc53711b5165617d881a8597058c4bd417582ea052456a85970595064e14c85cb032604ea1f8c3f11035152e18283030f8105361ac8357012605320edc44b18b106ee13581ba82f3076c0bc44b58b8e306212cc3df04b1111622684b480f70aa403d42c1888a2dda0bcc2c102f1133e3ab8b40874316fc1d044b9889a2872130c2ab04c10d06243834084b30dac12c44b581ea12e2080c00d020111fe19b8c6a87a70dac4f4407b976e01ea177c29705dd06160c28b4a839713cc0e5402b87a600aa152c2a3054910de2db88de8787119c1e1441595b22b5c55343f18fba0c4c41b43c380c2183a1d0c5c70b9216541f84035806a31321c8c6c113590e1622388f51252279a1c1c40113ce07d4369428f931e06f4526428d862620620fac38f0dbe28d414740258a7e00920f8c1650969049e22389e68077195c0f840258a6600ec01287f9024e07d43f180c307061a1430a853d051a1fba1c1cab1139a2ca403641f580762b1c012415583c203e2093c03b026e00943ce85d70fca1fe429387fb0a7a139c3f7837b024e1f8c164884106321efa093c37b0bae1f9423485bb0b4e111c0938bf0807714f401d406f89ce07d201dc53300de00940aa803b070601b43e78385063220321c2c137114e06dc4e6867d04ba172c195829305ce0ba44978779113e030c2ec84c709e208840b2816b0c56189c3778649099e2ea4273839107090e0e037802504f30c143e7406f807604dc01281550186014c22a888f082214cc13c806d052628940b1810b0bb201bc3ec4279860a1f62037c4a700dd0556299803b004a05544148229862e1f3a0aac137004a0554419893b00da1d944128229047330dc3e142298656172c1bd805308aa04dc263826f03661ddc32f86610cce198c47987010d761a9c55b850507420d5456788570ac605ac0c7c6cf07ed055617f806d065605540c782990656014c571826f0eee186432f415582aa063e18b87d882ab131c18b83150f8a1f2c3ac87c10b6a0dec029845504de06cc3bb83831522198435386bf0dba1c2413c8355074225bc280850502d60f0c1fb80bb09d62a6a01dc137004a00ec299818f0bae149c0aa8843114e22a4197819198aa28f20aac2b3098e06443c788bb112a236460f884f06f6246c4da832f05220b2433e868311d6166427584e90d12097430986a716b608e40f3805102aa) (q (ReplayFast.packedGroup 6 0xc441b88cd117e1e4c44b867d0e720afc15b82e1018a1cf40a9881a815302a4018818f008902a601887fd115600040188837117e225c3b683510f7601a446687930fba131c5d988690802111c09285c3015223ec24a84910221063e29188de82a71704362414786460e3c36f870b1476178c07685ef0a3e0b62092c38f080216fc1be81250dbe248c51d85e3052a0a5c26081458c0a313a088c51d175902a61c781110cfa1ad415f82b7137a02a2092c67d0e72306c15f4111871e1b7c38585e300a317bc28b40458062011446f805103e5015629588de80a300c402288df0a5200c400088370f760d4403488cd11b606dc02a88e303aa23ac35386830c2619f412e8689098e22fc3c9889706f626d4092859b09d213ac0888851065e1ccc5ad81e700a2206c181886905d20b9c056814f0505044601888db000220dc3dd835100d2233402a88e3036e0dec09281d50d0623dc34286150cfa1b7c163811109d613a42cc859b06f6141445f87930f76225c223812705de106410586030c0a120c1d382590fba1b1431a89bf030611cc5be84dd028a1312088c8e3036e0dec09284eb09d216642cd81d50d0623dc28288eb0d4e1a1430a867d0dbe1e4c44b844305de107420c820b0c0618141d382590e3218d44df856916fa09bc0a9814906a901560008031106e236c0db83510f7601a426388bf0f261f745d98975028d011601888db008a0444471805510a215040188001106e233427388ab06f60b240de80ee80ab00c446d80450a82015401887bb008a080c00088cd106e1e4c44b88ab06f62fc4223838f031e06fc0d786b50da628ac10285fa80ab00c43dd80450406139c00088cd106e0d440348793112e110c23388ab06f60e3c0c786b50da61bfc1ce89bd040a2f742808055035e17ea0c7c38f03ba0762092c50111f20752088c03111b6011410188cd000220dc1a887bb00d2131c45f8793112e04940888850824b00c446d8045119a04942a080310f7616fc00088370406236c45f8793112e22ac1bd85ed0bd615645f88447037e06bc17785c30381049601887bb11b601142df8001106e080c466835100d2131c45f88970886119c455837b0bda07641c785c30abe156435a839b137a1abc0c7404580621eec000883706a201a446687fd036e0494273850d039a238c0ea86830c2623dc280837506f622ac0008031106e0d443dd8069119a0fec1ca840107460114109826f1036076c181886883b7172c5d441d5938e0f3a0e6c001006220dc0db83510f7601a426388bf0f2616fc59e81c98fba2ecc0a3c81b026f0c04434412589ce22fc3c988970886119c455838f06f6100451385010932178c37f8707097a130438586bb130e145c1cd89bd03d2160c1d940318a6600c2009c40b002610bc06d83710396005208ec5a90ba617540098426813f2e0c2f9409186460cac16d82a9104100c609b835100620724034811d013e237404881250ff1024604f803106a201a40a3809111b1051e0008031026e073404f835100d2047446e8b9d109a0a445ff84c7039228f434588e70d2e075443485cb05d20b9c0a3857911de16844f04147947a1a3c30981eb052222dc40b8a3f04de24141108209028e00d20eac5d111de0c0c2b68a3f0dce0afc05b80b4813f14fc04f41258942150c0ed85ba813f00040188137039a04741a88069013e2e7409280910ff504961a881c9036e0d44034812510d20eac2e58293138e19f4344825d15be0ba4173852711c2213c25087330e6a02b40a781e3036e271c33e8689066a149c45d88eb0d4e1a0c309829315a2094c274827f1322084c0b181d5167222a2141c1d5042609fe13782750cf5075602581d4824b149c47083050fb5027e08e8001006204dc0e6835100d207242738b9d024a1ffc3f2809f13fa23bc2bb85790ada267418d80d70169094e5d483ff1711027e25083030ba221044778a0d0aae15dc2b68683133a23dc205809f0a0504961a884e700d207240db8253036e139c0c88853024a12844348b890b960ffc5d44253865e0eac092c8530ba212844778b890aee15b42058a7e823b14fc08e403b80761b1208ec001006204dc08e81250487149c46c41258ff20d442868b9d181d04760008031026e073408e8527173a1fec427878f1176049208ec001006204dc0e685bf06a210440e484e7173a090c3f28291025e19f439c885b07fe2fdc08e4243806204dc5ce84e70b7e06dc2018b6304861db41b282c8848706dc018813706a201a45ce81c91006090c5c483ff01b207fc434424389461f120ffc3010f89076e2d285a10d0107361a8806912122d4c3e14137806204dc2998025039a2124464805f065e009448d867d0d1228f45dd41258b7e0cbc48d82830cfa1d143a98689170a049439a41cd86a2175c0344137800204dc41741c988d201a2018c0010062104a094c59d056d00c63d0803102521ef42998527004a1ecc3dc81c909561e6a0e4c0250f661edc10183d509ce2e242d485e90aae30b421a87a4838b112c08941298f421ebc3d481290f461db43c241298062256a089c331071e14b40898583091e076a089c38f0a5a0d042c18b91181627bc06440318f4214cc01287b308b61ed410183d502e61e9401884350f7900c610183d5004a1ecc22d87b50f6e05cc3d285bf0f36279428a401189ce) (ReplayFast.packedGroup 6 0x51a0a6c00105fa21a41958a5718262c320a3c44f00a62a043eb8b65028e12dc136827501da2e3c08c83330c76242c5cb41478b6a0a8c49e82df064607841ac88ff041d044e00085bf0226051c441877910860cbc07b819b0d161a24346890b0d461d342ee8b85161e1c6c2f88a36828f00042df8b6317c6207c40183130f8904d61f083df169a2112089c5bf16c6051c00080130b7e2d8c5bf844f016604441c784b7171e049409a8112828f20a440683130f9d04d61b2812f90b23142092c03700722562088cb0d106104060e28c1281670f8429688b28027004c01288cf0166009402f40c7865e133a059c025000202cc5dd40ab8d8e124c27480ab0dd5000e0db867109da290c14a829706fe1d1400186ad0cd2196c38d8b1681670094451844f004a1e0c4578889114623241a8808f098e0282055cb990e7a2daa050c1b7008a024c5ca8559071e0284363847508721ba449986ad125e1d345878b99110a28da050c1b709da19c45218295052e1ce45e086df0165024e2ce88c10ce2156423b86c6808b0de42af8740806b0cbc07b84b88063158459340138a7e004a015c561173d004e012882f119e232401287f50b7e149c4658b6310260c4c3ea400186a2000401887bb00d200d40228013012626c4038802a81271284088402b88ba032c08e80db0942068c3ca883711b626c404981bd0ffa16a42e685cf1036109c43782810a6200ac116817c8027004c29a801300620004022807b936201c62a087fc8027004c29b8013040600c447185bf000220dc02287bb06a201a401a8411098e22fc3c9889711b60284434832b00f62144038812f02b101c6149832b035e06fc2df867d0e72245c4e184fb00e2031c055862880f700c400987bb00020d4401a807b0fb9028601880a111be14ac00940a1806200043dd883706a201a401a80450346004c46d81bd10360a040508851024a238c26388bf0f26139c08083ff026a0024117802b028e120c4088a4309ee1ce40f086890e65051e01887bb06a201a401a845d084d00ae015838d07a2092a09ac001006220dc3c988bf06a21eec03484c711c6004c0928035008a068c46d81bd10360a04050885109ce04041ff845d023a236c214842b099a125c24f802b0aae21bc119824a82030a442df862900e1028622e875b023a04040fc8349043a169405041018f2a0402092c031000220dc02288db037a206c14081a30f760d44034803508ba0c8c19788510eb60aa408e81870b4a2ee40508a1705ae087208ec0cd17ad004e01888ab11c616fc0008837008a068c3dd835100d200d422e8795117e225c3fe89b10362047407f812509e6206c49385750a46237c3b68851117a0e3c09a886906561f7406b894b0ebe004c1188555034216040f0809e826b00c40008837008a06c41d8412581fe249c394411d806200d41a887bb00d2128c3ee411195ee1744250845d124e03fc39480cb15ee035c18d85cd0b9e072c43740ff871603fa022c031006a0d443dd8069008a11744cf80ca8127128434088ef08162e9a022c001006220dc01a83510f7601a426388bf0f26011404987dd00f6214450688e700e101ee03484a308ba035c2d58b5503062d4c3ca8421030e04b408182d500b60174394807b04c2070c18e410182fa04041b9812c81ff036c2174093808a00c43dd835100d200d422e832306560cbc434885105521f745a980d7030d011601888e30b7e000441b87bb06a201a401a845d0822131c45f8793112e1ff4022809311b61f745d9849501ae128c43489c30bbe10bc4a583c90712102c43783010a8a206c36384bd08c1024e00080310ffa238c2df883706a21eec03484c7117e1e4c4f281c8808b00c43dd835100d200d422e879506460cac197886910a20aa402280930906249c08e87dd0306035c2d5842f12960e241c5836d081621bc2b5823505e2155409a8589098a021c1fe857c812700d41958869006200043fe883711c6104444b8a430e8a24bc33487dd06022d62022c32b10d200c400087fd11c616fc41b88db13ca0ec201ac001006220dc022803511c6024c29b87fd036203ba049c0450a6a024c0188001106e1eec1a88069006a238c0ea867d04ba01142b884c7117e225c07f859b0b26044424185e90b9a173c2e8886f10d20ef417482e708f2154c3034111915623342cc86850c2a19f436f88bf0f26111c11b841906ee0df429188df0bc612f450a40ff8062000441b88cd006a238c20081db079d024e018803511c6022e19583ce806b011429a803480e31a94345874b13920d643998093049e05d201ac031006a011404585bf000200c441b804509f223341a887bb00d2131c45f8793112e06c43ee881b015212544e185df0792122403885470be61d4c3568695065204da054c32b026d00d60188001106e011427c88cd06a21eec03484c7117e1e4c44b80ff0152166c15b867111d61224248873f138615240388035011714dc3fe40358b360adc475873f138615241d4866f0d4e1a0c33986131766295438d826f188a0ccc5c88035011608240cb822a81ff16fc1978a0d0cfa23ac34489410d4e1ccc2fa85f304ae0532054c0a9006222ac2df8001106e233445f8793112e214402a8401088e0e3c09281db05de170c47d88690922044436f8941028e178c51d85f30982067407f41118002))) (q (ReplayFast.packedGroup 6 0x16fc2da8b7f11a205bc25b8c130e760c8c19583330662123c24388690552087c16e88d901da0e3c21f86e90dc21b7c356890b0de62d0c0dd809704ed006e04880350002006c09280c9108604d445240c98b7e113c0ab810f02d20322087c44f02ae16fc1978333066220fc3b4884b02de12dc39d848f090e043c0df81af02f9043e09b810f020104962638125113e220c0638842824b16fc09281bd029a05a40ac8ad3108a1d4c14887cc82d30da41b5883f05222fe20acc4c7099e01220a6c32f075607fc4014125898e16fc092844f02b2012414884cf141a2b4433e4125865e012629f87e48037024401a85bf000216d402481250fde227c4418779114a05bc22684b718261cec191832b06660cc424788690552087c16e88a901da139c00d890b15c22f345c281bf035e1cf45998628803705bc352863b0dea2d0c08c8115012e006a092c001024a06f40df81af02ea000422781570b6a0c8c1958869055205a40a641578b7e2b4c459875102de0fd20a6c2a906620ccc19185bf030605340b784b702ae1cec247848702fb05f45c285590e8a1d0c4a3892f0df6025c56141838b7e0e3c2b3816f096e0d04296873b0b06123c0ab817d8d8a2e4439e8603009e02e45124125800204940bacc130975049600085bf089e05642da8323065621a4154812502d31fac4468c510dca0b6c10f867703c2261c44a415995a60dbc3a9859d171904961548323089e04940a6816f096e055c09b8100829b1fdc10f88d2826f05ac2df8ae1096e0fcc4c44125826e1e1c25b8124826f139c015844f0ace043e1c785bf02de2b8425b852d06821bd41e084d30b060fcc5c8410186620ccc2df888500e62e64390867d11d6250439f89c3170a157c2c3821081b321345ff8c13099d032660984cf1095024601a85bf0002004c048878b112222dc453844f01b223440b78101096e2e3c39d83330662123c243810f00ce06d40d38ac301920fcc355410f896e16fc33e88eb12821cfc52f8c030a8e270a06cc8a7000222dc448878b08b603643ec84a3029a090c2278053071e04dc2df838f034e06d4227805306b2277435186a50d4e03d44a088e712161ae42f985f517622b0c4e1839f0b0612f41f7810e829b1f64251845b114e090c2278053116e22443c5838f025e04de0b184dd09c612c41f58a3714ba0e7a097c5bf06b211044a18b650d4a13042c2827511ce2e6430440d98002080c195833110d2036442083010fb1036602988b711221e2c3ec8301102e02ce13780a196ca084c20d866111ce2e62048c0350b7e000400981b701b2024444f88830ef2229457084b70d4a2e3c587871b16be04da048c1b70b7e0004029844f012202840b78af9171e277435186a507be00dc5e48ae0814300042088527014102460008053036e113c02285bf08220cac199833110d202cc286812f02de2d9413a84b70e76121c0488157029a01cc1b38369074a1c842c38a6e82af2b9453d8c4881230f6c1ee8090829b06dc0ab8b90825f16fc4f285668167113c2df80a102de12dc39d8487025e053405988ba825f0d9c1b2812f112905360db805302de2d9413a8331066601140a6878f12a2055e03385591839053625b8125020104de0d580668143113c3c3888d1166028446940d9806a06dc2df80130822131c0a6889f1106149c45489e509ce2e54406855f0f9e024c06c8136829b004c01a8527000206dc2df89e5008a116c2638411089e0534251815710d20a4c4438253138e19c40b2816b0b320dac27484eb09ce19f41b786c70f1e11e417641578822131c22785bf13ca06dc0ab83ff06020dbc4048761014220620abc4a31712139c1808818829b113c3ac87cb0fa202843ed4035806a05340a9c53f0ffd053601a8001029a214c15c88ac829b00d441c80130092235c000816f115a014c3ef80e30626277c40e81a3028f09bc5b240498b6a190c0094035809220cc0098035022314fc3fc4035914e0004029844f0b7e0444468816f096e00d45c7884d064624f40768a2904de101440b4111914e00045bf884d17c6090a06ac7c50f9e1f5c02980348123134c37c839e8093024406a80130092044209ac4b7033d044629f85128093000402480010222207c418832f01ee2db2088c00102222a040b7884b05fa2c3407b88690722263a088c1351826044209ac32f0c960eaa088c84b02ae2c32024c0490a7e1fba024c04902c6044429f87e2822314fc22d87bf089e0e3c07184a310ca10bc27184dd07fe0dd41f584b11465012629f84e7026a1d743f587e5089e03dc1c7832f12262cac4ee83590abe15640f681ef0092013c35186df097d02460098091105200045bf88a5096e2e3c3e7832b05fa21a2048c5b501aa004c000811116fe051c0a688310fc612dc0fd8091171d053629787f70f7e187c4c7850b151e1ce20a3c8350fb6234c17e831310d205a440c411381c62ef443241118b7e00045bf844f016604443b2882510620e3c25b852d02de0d0439d8083171e160c24786a30de62e4404b8b428223139c08884b716c20c8c5c7411182221f5c01580e310b9035608980d50226051c29388350fb6213c1978a570519051e0898013028e0d9441287cb0bee0c4c404414796ae16d4000810b0546051c0d189df01ca03440718a850de207f43ed414780022dfc0a687590fa2) (q (ReplayFast.packedGroup 6 0x4c17f8051060a2a043df830500a60d6435386630fb20c7c2a540518ba2042c22d84a1060a23bc42f840d081615dc2b683bb01ce002c00a865280370004001832b10d214cc29f801a80771fdc22d84a111de1a042bb856d108d006e2a5827905fe0c1400d816f006225cc3df8053028d00c63f1883300a6027200dc305003623443fb80531502027200dc0130ba2116c250830511de1f643df8053013a058c2c684e28027009420f4003800614dc01d84110026238c0188869065600043fe85bf117e1e4c44b805110361f741898837012e0a4c5558b0f0e36106c00d867d11d609744a0873f137228dc2f9898b138615441e48a4a80a30cac54986a30d4a25044858a8d146e12f44e18a430b820f24363403b802600c443480010ffa238c46687dd065622fc3c98897021611c401d881b062620dc2528ab08077004c00088e30b7e00c4434832b0ffa244446a88ab00a622fc3c9889704de2a4c35186a50d4e2504485863d0cc628dc4e18a43096212f4022848315fe00ec0b184dc807711544f184530176182a018c0130ffa238c01d8031106e1f7400088bf0f26225c5d6889d14aa118463386a5052a0a5c25e80bf1216182c4e180458aca1574365403b802600c419887dd175a0004009883711561ff40298793117e225c0d880b28063004c63140038026238c000800311aa00c409a88508063004c471803110d20cac000800318262352018c0310026000c46a88e318260002018c0310002004c45588e311b622fc3c9889700a21f7441b8083175900c600988ab00021ff400188d502de238c46d8031007621a2018c0130ffa004c00088e311b6000c46a85bf00620ec2001c01311b6238c45f88970002131c001886906560114049806310a20a644ff832b0b7e1a2c346869712161d341748b851386290c51b847b0d41018e02282030026238c00188690656236c2df88bf0f26225c0008063106e025c1498091013f2aac56e835702d609dc128824d028617ca031c01311b6000c434804501262334471832b0b7e1e5444b800102160d44151806310360c842b0898f184e128c07187390e7e2ef416289410e0610b40d181d3146e17cc1ba838d0a062a7425e83bd09d22c62031c2810546073c16280e501a21ca450081f70b4608740d08063045a01dc1a68a8312f9024e00988e31156000422a837b0b86080c19588bf0f26225c0498add06b20d5c0b580550b7e17ac1c782770b0a093c04f4093880216fc35186a504ba2504479890b164228dc2f9896f131e130405d80c10329011600988ab11c6131c00188690ffa011446d832b01e5011646d8001065616fc45f8793112e20dc4d880970526223c02289c701262b7438d8357118219f45d4855904ba13ac13f82e6807722fc3c98001089e014c19585bf06b2277435186a51282242c51b8b85148611d42198b2101e1000e263801311c622fc44b80010006214463180c7106d000e001801311b60004009803b106e238c45f8793112e02843ee8bad0123263c0de8c270e7209ac04889410a0d00ae0de802a8143000444b8793117e0ec4041c3310666263c0de874501221ab4497835f1732106a01dc08305520b1c101801311c616fc45588bf112e0004085839305f6206c2b0898f0e721cfc38589410e0628dc2f984bd0b0200ec46f817903f62a141f1403b89ce2ec44c38a9d0b0613f40d683790075020e00988e3115601461548323043e237c2738001089e0e3c17d881b131e1ce43858051010502760d981468007004c00087fd098e236c47188bf112e000c428832f018e20dc52b85948007004c455800100a6131c47188db117e1e4c44b82c7024a027405080f3106e26c400180ab0ea61ab449783590e360362055c045012616fc51b85f3097a2c74055855906fe1d02079ca5718c90286000805311b622fc3c98897066203cc41b89b1020209d405040f381e60004029835318ca263c2f3877681e703cc352890b131e1652079c35f04de165204ec0131156236c000844f00a6131c47188bf0f260e3c0a6809d0c721a8c35a839d073e0de4079816502d61c6c09b40f382320d7407a826d04ea04da04ec0131156238c46d84c7029a0e3c3c988970002113c02985bf117e25045d880f3106e26c404e812e81e7004c47188db0b7e2d8c63240f1889e014c1ac89dd0d5a03c45e080f2829b0e3c3c98001089e014c45f83330662053435186b5073a0e7c1bc8b0f026d05361c784e70dbe1c2c4c3851703ca17bc2c18439080e10245e0839d0d6e1c0427e85010abe06e459941378c421b341fb412591c60dec2fb83b0812f0a4c2df86a315a2025a087c44f089a229206cc01b083502760b5816500a6106c31086cd00361a1447586bb0e7e0e741cf89c3078e0fda033c96900cd025e149832b0b7e1a8c352825d1282239c48582e9146e245c4e1898b02a211ec05c809c806b2f8c40640138a66004a00dcb990c9a02e452940138036054c01a801b11ba22b40008013036e025c46b816f110e21a446b805311ba06dc0b787df16ca09bc180881c812f116c00080530fbe128c04b830108b606dc43485cb0a4e2384064c4e704a5025e0db881d04de1ddc33088e70e020afc15b80b70b3629d42174091931e09cc3a28bfd0c11006e01a80130002024400d8891116e03644538001089e1fe445b88910f16) (ReplayFast.packedGroup 6 0x1a1434187c90c82184c47b80cf022e024c107871f049e06343048b470cae01bc5ee409b816e026c41180c110ee02c607187c88137026c43e883d011e21e41cb80b700d21e9c08788f5071e03dc33e86df0169026e05b852f107a02c43f4408f816e14cc43d808f008e14fc41187e9013620f4058c0a11691026e023882308d22e740688876811f026c43b853310f602dc05882c3018216d4293808e8163026c43b87a70a6621ec411888f0fd2002407480b1016e0e1441e85b50a5e023e542815510f900264bb853f011e208c0728877008e14f44388009016e0324060408f811e21e429e887101a621dc06d809a81a7023c43c80d108d202663d3888f0131034629f87e9036e223c3d3852717e221f2065c9810579032629380248183011c3d3883d08aa0dec20080f7024e24b436980530dbe1fa44aa8324811f023c06f87c88103011c040408f9046131c3e480e1011d014629f853d0fd221c40db805308ae27ea018c48d0b7e12dc200803101ee1b8c474833f067a05b437486e10c461a4c4798a1301820142063c2e7047e270a05fc0bf131e097a05fc4b7008e1e9c22b85b505461ce439f86df12821c0c39883230f920b745b0831301da21f4403843b043e166454587e881772f8c41e409b8a7e027a023c0bb008e21da013c027013502ee299806908d216ec2d3887b0176068c16280b70b6a20f42d9887d0a7e14f43f4887103d603e205dc5b310fa11a45f88944816b12dc21f40b386760ba40a885f48157158412340a985262472012c2a30b6a009454240a1871e2a9204fc7e90f4e149c32185b50a7a21f4610883c813b0eb41dc857e812f15844ea4093836e084a048c6e90e2a296a045c561010706f454e408188de256a012c025040101ee4ec8b5114d101c60de81b111a214e43fb4067834a0794312405582963092028c857168a18a40cb82cc8037006c1e98501138213f200dc4891625000e00680050e55000600587dd000623540288001060a006a001c051001601542ec841109ca1f74001805508b2014400580cb027a258202ac0030a6a002c4668051000600041a8807b00ce015441b80d301860fec3ee84a70632138c40d816309e201c203dc4430016233402888bf112e000c000835100aa20dc06980c3098e019c03d89cd0fba19f434288eb094e250430a86a707420d642fa816309622bd2033c0510016022a02ac00b0f02014600588e30002014446a8c130102002c0018083065621a43ee830110360154000800b11c6014446a8837182605bc45f8793112e31140d880668103002c471805111aa00040408c1281070004005805111aa238c46d8c130016000444b8793117e238c049800b11c6014446a80011826002c048800b11c6014446a898f0e722504040873080ab14ec3fe4051800614d40058001112e1e4c45f88db11c6015441b8083103616fc05080510fba0c0443480970526027a028c0a10016000444b8793117e236c4718055106e020c40d800300a211644d887dd07f6128c1808869013a221c33e816312822c6c26d40a18016000444b8793117e236c4718055012720dc041809190360cac17088688107020c04840558016236c0058c650016238c001805108b21e540408a5700a90206005832b18c621a202ac7fd02261f72028c0510a6a000a028c00b11b623344718051106e002c00080c3051e206c44b88bf0f2604343ee80a9060221a45568097122e0a4c0b2816b06ae19f413b825d049a26e2028c00b119a236c00588e30016100400084490b7e22fc3c988970fba0bf4189886910360cac4c78c2704d61ce43a2873f04e609744a086ad0c2e1b5c51b835915ba12f40f8862b0c8a1c8c02881330542226405d8193096a124420a405188021124175829f044a215c580403181ee113425b8050804b16d41518a850102098c541893c80372b14434400b8a7a000e005800301de006c29b80248037006c434800b006220dc45580010ffa014c549826f036227d2012c003001600c400d88690b960cac01282cf1156236c41b8869052622fc3c9881b037a271c33e825d05ce08941118055037a271c34188f709ce2a745d48bdd0ac62cca028c3e913fe12b415a40318006002c3c040258006002c45580010ffa014c46d801b10d21e0441b8aaf0141006e001800b179d004e5a384be801714fc299801b0006000400988690b960144012800b0fde20a445388a3036e05cc452845b0942149c06488a88017009400587f500620f143fb4031898e116c250803b0b9a173c049899c80170144005803102de2a044188319166e2052018c03115561a8c352894111ce027454688d0806300c411c40a1836e199404e409387f22aa4298400b898e014c02880250b96004c049845b0942113c005816309ba12c42fa87530d5a24bc54982390a1e027418c8816813b06dc4e340938bb2042c41788c9036e2284165888680a308a4028810f01261fc43ae87eb0fee05bc25b8a8d0ea61d4435686bd0df60c5426983c10fc20fcc1ad826b0a4e1fec1c7852d096610fc2c185bc81270c5c029810f0b96035454085b5012609bc18a87c0812718fc1ae405180a20c5c5bf87bf0a4e018e3e28be30fb5002e2e583590942116c35186a7128218f42fa811b096202dc26c89cf016a1d7c1fc838d11de15b40054051804a3172009c3050f9e)))) (q (q (ReplayFast.packedGroup 6 0x287a001c0031435005e001882c801f000c3f9400d800609f2002c0870007010c002800f001a1e54001853d0901000e006800f000a005c3ca86c9000600c405f872a8063003c00680050f2a00f401f89990de1005e020800f000a003406484810066003c00680050062005c39540338006003c002800d05220a6438882f310d1005e0078005001a005c0c086f0802f003c002800d0182005c03a807f00fa258c22880330e220c2c1cc872c806701d403f807d12c6003c0068005007a00fc2008123016e030400b82b3145e03ac24680ce8063003c002800d000601d403f807d12c6000438f80c1002e1dd43bf803300621bc4067c3110e59032629e87948183010c0078005001a01043ca853d090200fc01e89830e561b2400180bf97c6026a046c50d01190096286802480c7143403140bb8a1a27e202bc5b300ad02c6286858a814314ac02b409f8a46015a04dc52700ad025e2928056808714fc3ca40038ed6025c0208003001e001400683110de10106007800d000a027a001c09b0f3200043b980a10ece17143b58043008200f40078005007e003405885ad0b5e0b641918795017602fc37e83990f12260c4ad800308861194061877b018217cc2c0852100ae0e0c299878c81831d4c4978ab0817f1dac01f804105b20c8c04d82930b8a00f43ba877f001e00140068b7f002e269c25b86f10ea61d2c3a889990d2a242c35e800305d217742ef844d08f20f2457d8483087e10a422f877b071e149c3c840bb8ee61dac01f804105b20c8c04d87670b8a01fc03e8075001e001400680b70176258c5bf8017134e1d4c4978916817702dc01e8005007e003420889af01d2260c3c440b1976e1daa050c76b000a0a945db409b8ed601fc03e80750082003c002803f001a1dbc154809b05c60d0c04fc0010e3d026e3b580978b6a1e52046c2650b1501ce046839e80df12344c540578fb6000443e80570622238202bc057106a01cc20787fb036e026c4338293056e23ac39f868311ee000443e806f00e6103c3fd8057106a06dc04b409b800221f417b87da80e7236429988de80df0c3440c4057800221f418487da80ab002443f401d81ee030c14886d30dba1a2436f892f0c2e30541668a3b0576045c08a805504aa2cb400e808d00ae01cc1c7865b00dd024e1498aba80f7024c2fc859914d900ee29f8015007614cc464403b8fea00ec41785271196026c4f088c70616233c398807b0e95026e29388cb0a7a228c2da884909a21c3403dc70100f5008e0118abe80f70c1c185881318be233a01dc7f50a7a228c01d88490522149c465838f00f500ee52c88cf0076204c04c85d7118d02665d5873080770c343ea401588c624245ce85a50a6614f404d802701ba1f1423189090b4a14cc29e809b0a4e1f6c48485a508c6149c2d085330a7a026c5ce80270176109c06680db016e169c2d1809f09ce00ec38888290fc60e3c268870d0e261c0435e8015016220e40c48811151620040c582850ade01941b1898305ea2fec1a74015831a20ac3b284a1061e12a424e88311002005422581b30a8a02d425980fb1782140201dc4e705220264058830f095212740c8875d0fe200ec4ce86c90fde1f841c7844b096e15140c680808133120c42f849f092e026445680a10ffd02662df829109ce06443ae87f10fd6267436487ef0a8a063404c81e10182032c1bc837f166602fa060c1a30c8e210205fc5bf1255027e3fc809f106502ee06d80b7071a10944c983cb13961f6c3ec80b1816222b43ff80a1107102c605887bf01421f3a058c83110521f8c268893f0e61009e5dc842b000e009a053c4b70d1e05c4348409f947a1d2447a409b81ae060431b40998522139c1c7898705a21c34389870f01f61c0431486bb0e9a2f742188407086617fc2fc861d0b062f045154093959a17e2040c1bd01960af41bc837f0cfa2ccc5e8406f840e0a2a023c8c10f62166c50c4013852203f2004c53f0a7a149c43e87e910e20024299887b0026256c3f48823036e20f45f181eb09a21e9c03787148027011c4ad80bb0f4d00264388013008e1e9c299887b0b72110c293887d0fd200241c78be3107a277c53c80ed0102116c28c88768103149c43885b900261fa443e80470f4e2f8c41e800913be29e4299887b10f2020425b8b60810321e43f4887d008e1e9c4388be3107a14cc43d815d020e240418a80bf1101004e299887b0b72110c293887d0fd21dc4439886d104606dc04087a7111e2f8c43b883d013e21e40098129036e014c04781e503d2004c5d0838f09ce1114049851701321bfc38386df03ea1aec259854f17820e7204cc38f036e139c5b78bdd0a02151c3018bc10c1212cc37b8c0a81271c3438987010d761af45ee8c0b168e10f2047c9871462083a040c38f036e110c3b8887310da118c234887710f210041bd8a271492126421c86b7014d01be148892f0d2619a450482cd17de083a009c4e700a60e3c33e86850d061b7c38586bb11ee299c28b8c0b073e2a745ee81e503d2151c1f6801280d30e3c0f58291056e19f434186890e16184c4ec82cd0a36274419f833d01f613bc5f0405189ce241c5b74009928a25dc047809b001201a40408823013221da004c09b173a1e9c29f87e900a6023c43c8457058e002405b877110e621b40588823036e014415f816702da) (q (ReplayFast.packedGroup 6 0x47a023c0350042113402981b700722074273838f15320de41bf88090ec2201c0b789fb0172011a02cc07b0b75007600e8874806b206c01a853f0fc100d640d80350a66205a01ac075006a200418487c0806b016440180211036026c29e803480b3206c010853d101a223c409807b12b5008601c8059102620743cf804f0fc2206c0108443018211ac246880d080214cc40b883b08321b4c36c870b0ca2026c1c789870932081c34e4021903600844ad88028043206c40e805910261e7c02787e1013607ac40487610a7a20342998447071e205c51380f9131a2fc42f18a3b004202942af8559035212f409240598f3e013c3f0881b08c62e74401809b0a7a14cc4068817121216940138087071e02dc5528800809f14fc40d4043818e1a0201cc7c1062201d2014c05100521fb4471402980721ff402880290086206c18687dc8087165c41b84e7005500e6028802d86121f72014c0a10ff9007e4c387130d7a1c343808715125e0e3c27381bd0526020c5ee82bd0ac6156c32a81070c16088c0cc4017868e010a002c3790ac6132a001c53f076e00140d180a10406000c0768103002e110c29f8511071e20dc0eb88db003e2334064802d0e52070c014881a805b14fc00281d11036005c05081a3000603b4221810303ae236c00f88cd0192080c2888837071e00a605a86e10e02022c471831117d1007e1c78a3b156629aa00bc53f003e005c0c087dc803f086c0024017802e003c0a34017802e04b429f80a1000a00b405b8003020603b40d182c70406225c3c9844b0a221ca41c78837031a070c0e384b7016a206c46d86e10dca139c4ac87010cee13fc5ee85170a8e161403882970071005e0968003020a005c081814705aa14fc06c805901ce0504014400392f2000c00f812b000a013c02d82d9042a04ca02dc04f001e0a1c00289790006007c091802d01be028c124813f00d5013e29f800512f2000c00f8123072e03cc211811d01ae03340e181c7130a25f440d88db0b420c8c1a38343013203c409c88e307ca01e200fc005042e017400782d8800b007c002804f024602dc095813503c2028402d8061018204f4455853701f2236a035c06b07ae04da09ec04f003e0014095805b0182050a027c135003e017410c804e80c301844b2812a80b71504002801f00b604f4007805d025614fc079413d800a04d400f81450c5e0d8c16e8327043216d40798b9a80b7016c09a4005826a07e40024135827a005c1b0804280b72e7400f81f903ee047409a805b0246001608282d50c5e001209ac01f0e52040c1448185009d007e09a801e828f0d8c5cd8016828b0514144821d003e0b4c1b1414580b614fc45e41438192233209ec21d003e01740274137875a034c0778161098904d613d8002826703841b14047836e011c2ac838f011e0d040f28124825f15840de804680bf026c097805e81bf036406f804e825f04bc3ea82f706220c3443088cf1026276c341853311ee022c464412f905e0c243ea41298b8a2462005c00b00110146000887e807b014401e406980a201a200ec0510039006e028801a808b0144022412580a223c208fc0511665046e0288b34822b01445a3411380a205da087c05112a1043602886ae820f0144365410180a218aa07dc0510c4503a60288a1481bb305c466407f80021fb443f407d806e053c0a240758002201a028c8bf0a7a227c02888af088e01444578075118616fc2d84051917e01441f0807d113e01fc296805680ff03743d7807f00a1037648488be810f0374231802702fe277a028c087117e01ec028882b12b6026c29f87f10a7a03ec48480dd01d103ee44f884517c61eba074c5a5004d034606980d101d102064b280e101cd01c603880808167172c059403980720902018c457006100ee085803a81e7131c23640f1898e130a009c4e1002503be26f801281d7137400940e989b2004a073c4e30025039624d801281c7125c00940e18312004a06fc4d7002503661fe801281ab0fec00940d387f2004a068c49f0025033e25180128193117400940c78942004a060c469002501ee22d801280e322fc028c09b117e014429f87f080a301ec1f083dd000221cc04388b700e201440db87150ac224bc40789c7012f0bd443440878a6622fa03fc07b07be0f841ee83db00fe1fc403e889f08ae014c1cf86b512822f1203fc53f117d01f629e88be80e3139c038407b918601d63e88311007d01c61ee83e10a2d00fe0008054803f000c0fc811f12f1004e3eb801300020c3443c4013802601ec418401391aa01d4009884b102a01c45ce88c7007e14cc46885610a7a229422387d708020dec45987870b7e007c17b8863052601f412287f716f62cec37f87090e0e12242488093125e185401e8bbe80fb139c5f58a9c80eb004c40a884b0f6a235403a80710b6a00fc299853f013614f446887f718be22942b086ff0f6226cc2ce81f480eb14f408740138026000443c833700fd004e01f881500ea01f400988d080fb235403e87f70522276404b407d8a72235203ac07500fa01fe43182f70fad01f601f881505221a2c47382b712161a5c2e280c680f7000443c83090fad01d60008878809f003c1b14043820a0b6201fc03f11ad010619b82f910d100fe000887906221f5a01ec205018a0f4a019c5cb0672161403d4031809e) (ReplayFast.packedGroup 6 0xc2400c4005800a004e0008533009d00160028013000214fc01c87be802700140a9400b815221a2002c003000a020c3de40058a7a000400288ad00721f3a002c0010012001404d80190132115c10184f900060bcc434800b0b6a0c2c151889b096e0e3c019801313be02ec04a80ed076a253a009c38f054616d4029845704060094542818d03c2261c4ac87130d760e746058060801700040048005013600641cb800306160272002c0010012223c02f809b000a002c008c00100420022005c001001201543ef400589ce06dc02984570406017401c87590f9612dc1c7800515320dfc009838f09ce0a4c2e589b30116156c00f40038a6614fc29e8002800f157c1c0849111ca140a001c01510d2004400580070006009c46e8337073200ea013c01510d2004400580070006009c00c80990136020445687ff014a0cdc01d4027802a21a4008800b000e000c01a802700420cdc01d806f0e8a24bc48d87be806b22b43ff80a10135009e14c80fc802b0044005800700060bdc02b801500be0bcc00c829112e6009c03a88dc804f0a4407e87de802b002c02b801100060b1c4848463013616940438027003202dc1488973057a19f434184f511ee005427384ff0ac222b405087fe802b229c3c580690ff1004600580030216004400a833700270be403640118006002c04d80070022229c3fc81eb014e004a011c30b0031004e09d87d905ee01b2008c00b00be026c001830b00320a4400980ab0802004403682f70f9d004619b85cb0021004e3f780a312e600843df40078016030400182c70216038404d804102660c8c00a800701b2291c00980e705ee0be423e83af095e02341e640078182010409980e10092000c16380230212001c032808e8007000c060853d001614fc04d804102660c8c01d8035001e016c42688430fca00640528098806b000c060853d0016038429f80410266012406c80350025016e007884d108602ac3f2404980ee0574011404181c200342c780410025000e04d805b0016012429e85b500062e7405c87f90fde30243ff80a3061601544b9801880b70244036800100120be40008009016a02e4048806d00ae14f402d8343017d016e02d884c817f2684082800d06c604844ad405b9086016c42940b5816a00640008009012201b402b85b5109a139c17c802b10a502d6000800901220bcc03640918a7a02d42d285b50b962134421876909ce0e3c22584b7017e21242318087004e006405b80db019a0a4c0db80cb057a1c94045837906fe24bc0c6811f0b06024205fc44b047902d605a800b0173242402f40b5816a11441c782c10172289c1a540b9871e114400082c10012289c56040b58a7a00040048ab9185102be2998110815706dc05140a58366028e53587070d761bfc36f837b071e2fc422384010bc603041cd84c9093102862688715125e246a00ec44f0802007204ec853013a1ef2031c7cf00c61e6a04ecbe3115902660008b0b0011025e11d809c812b08ec4804021861a0082026c04d04e1023e09580af025900161f680048117167c21c401f880e047c0f2801e810700043d383110f3501e603c847d0025020619b809880f30354040402d805a21fa03ac48d0ce101ce03f88e280e31b6c4e3405d80ba1ffc1728ab480bb08ec3ff80011102256c29987df0042118c3de845f115a014c221879711ba06cc05f88530b6a0c2400c809b05ee0e3c273808f00da2a640f285cb01520a4c1bf83790cfa26cc0fa855b023d00c604a8072803720dc00cc09b03be14fc3f1801b0f420064018882f00f6256c14d40318a7e1f8c299883300ba06cc018405d83be14cc419837b00361e8422a853f0fc6014c551403180022cbc411401980361e840ef84570a7e1f8c02985331066139c0008823104a1d9425b8be3071e207c2da805d07b212cc05a859d081203b407a80191342261c41087150e2600cc35d8031073a040407d837f06f2041c2ff82270352066202ec01b03be000441187a10a7e1f8c029853310661ba4334805d04ce0a143bb802080bb000441181df00361e8429f87e317c6207c29988330dca19dc4c381e117aa20842e585b50032014c22b89330e9a1ba430b811902c60d8c19189a6803714fc3f185331066077c02e801b08c6110c11e882e803303b441281e103ca07a416f82d9055a0aac00787110112006408a406b981603ea030c37f02290176060801a80af0bd4010401b92b6006a020c07702f6057c011401b903e026c00088230a7e1f8c00d88390082015a00dc8330002208c0ef84d10e1a1c0462f801b00420cdc04b40579066077c00088230b76015c29f830f00761f8c01081b317e1006e2dd80570b7e139c0ef88250eca14fc01d87e306f6111c2008bf109a200440dc870d053a23cc380801a80b716fc228848d036602aa02ac30f0041013e43d8ac111b9011e1c783d9087e101c07a810e80730c4402a401b8b92006a01acbf501cd008603a8b2f006a0084226881b1012013c3f08047101a014c01c80ed01ee200c03a85330136205c420838f011e139c54c81e103ca07a41bf82d9022a02240074039809e1f840238039102e14cc40d40478a7a206a01cc80d1036026c0db802100a600e440e8035089a206c3b0838f09ce2f8c0478a99100607840f2837f06f2011c5ea88050b8a0a4c4d98bc30ab2))) (q (q (ReplayFast.packedGroup 5 0xc0288021004a001446d80070035008629a801f0006238c002801b0aae120c02380e3012e00b406e81290041011e00188db0006120c2ab801f11c6001400d8035008706f430840078006038c00388cc804b00940174041840600a201ec38f089e0e7201dc0e312e100de01b89c4807302b403e4035800615ea017c0030ae500b64b280d501c201e2015c4910aca176a000c001000600b2013c01310d1008602b8868800b0c24002400b800601ca003c003000e19f4002805100420bdc00540078006001c455402581ca0012003c00710d200fc009c2f70009001e0018051000e02a40084007800e06f4008400791d61cfc34188f70d0a1854001801f11c60dec2398793000e100409384470025008e11182250249007e001807e80330c44002400d801a04ca00ac0d70009004601080048013033c002c7dd0007000c00880050a7e1e740008009013614cc3db84e7010a00843cd4013807a024a008c0050026004400f809b000200240118019004a139c015805710d212141498457036e26cc4e385590abe1d643e5867d0d0a12dc1c786df0d7600cc00a40258002002404d8005003e139c011801900560082011c00100120c24002801f013616fc2428b630131007e04d8013015e0004004853311221e2c00280110fb20bdc0108869061214b42c18585071e12dc22b801903620a4c48f86710cfa1a1424786df0d760056605804680230004004801100be004c1cb805900f614cc00a80cf0a7e16d404d800300c61efa00ac5a5144600bc1c683ad01a603440ad80e68023004c22a8001001214cc29f809b002a1fe43c580530022007c00c83090fb1007e061897313f6273434286830c82184c08b820f009a052400ec1e902250046299801500221f6200ac09b0a7e004c0028015111e007400887be803b030c273837b037a1584065859d11610056009837b013614fc22a80050002002400c80990ac2259c38386bb002a0c243df401580a62a82009c53d002614cc4534013800a000400487cf05ee21a40098019052603f401040138002002418487ce800b0004004853d000a2ae445640058a7a000c00a853f013600143ff895b013900160008009002a004c27c80050a7a000c04185bb12b616942d08043003a017a00ac0010012001403d805f003e0004004801300060054041888f0045005600187bd0fbe223c00a401f8136054c00f85b500020024002807b00be110c0098003010614fc17c87bf10d20c242e5801901860e0a00fc00100120014009801f000600140418001001201ec02f8013003b0c2c18880190f8a1d6400e401f80f6017c00187bd0f2e214c3ef801d002b) (ReplayFast.packedGroup 4 0x41498447080200440d8838f0b7e0b1c070810b016e031405e80150cbe1ad43698739001a0c8c1a2800f06c2022406c800707b200cc04586e90dc213bc34a85ff0c160ba407d813101d20114248837716d1001e000844708020e3c2df84b1098212f401280ef000e120c05884190bc215141bb811b021e008c34d826903d2096a006c0e10266005c006826703c20414520820c804b00042df85850b06290c0158417137a043a00ac001088e0e3c36f80670bc628ec26080368013032400a800900760094070802101d6039c26280d902c2057c4908c04803b1eec00d801900020084455802900a6225c3c98351071e113c00881b1004e27ec15f86850d06190435d8613022e00c410780f50039009e00081b1089e0e3c029801310d2276c33e86850d06019c35d861307ce00f41cf804d0da20efc1fb40198032008400d80110f26225c47188ab0052112c01380010a5a160c2c2838f06820a4c0d889db00e219f4342848f04ba250435d810d016601aa016c0410042006c45588510ffa004400088970f2606c4034400b86fa002a000c09f0001009607f8000804314d4000400b80960e72000c03f0022000400d800b025e000c46d400781de001c2c84017802e0032003c01f0006238c003802f11b600d42ab848300a20014021801a800f)) (q (ReplayFast.packedGroup 1 0xa4163810b112e1e4c0048011002623340d88869088e0a4c0038a390cfa1a1412e86df0e16019c35d85e31476002c01c82e9064617bc5c38016800f) (ReplayFast.packedGroup 0 0x3f000a000c00e802d0032006c000802111560e3c00f88e30b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h116 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,Z966,(R u57 (R u43 Z2067 43) 57),Z3321⟩,⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1221 120),Z2325,Z3566⟩,⟨Z520,(R u94 Z1534 94),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨Z796,Z1729,Z2806,Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1025,Z2147,Z3382⟩,⟨⟨(R u71 Z368 71),Z4104,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1254 57),Z2367,Z3613⟩,⟨Z579,(R u94 Z1550 94),Z2646,Z3824⟩,⟨Z859,(R Z1844 u52 52),(R u121 Z2935 121),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1097 u30 30),(R (R u43 Z2196 43) u59 59),Z3437⟩,⟨⟨Z455,(R Z4127 u60 60),Z455,Z455⟩,(R u94 Z1319 94),(R u63 (R u43 Z2401 43) 63),Z3661⟩,⟨(R u94 Z697 94),Z1574,(R u120 (R u116 Z2692 116) 120),Z3877⟩,⟨Z887,(R u37 Z1907 37),(R u57 Z3110 57),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,(R u71 Z1169 71),Z2264,Z3509⟩,⟨⟨Z484,Z4160,Z484,Z484⟩,(R Z1392 u92 92),(R Z2486 u128 128),Z3718⟩,⟨(R u71 Z751 71),(R u94 Z1634 94),Z2771,Z3901⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R (R Z3183 u30 30) u58 58),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),(R u57 (R u43 Z2080 43) 57),Z3325⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,(R u120 Z1226 120),Z2335,Z3572⟩,⟨(R Z545 u107 107),(R u94 Z1538 94),(R u116 Z2583 116),Z3783⟩,⟨Z803,Z1755,(R u120 Z2836 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1046 u5 5),(R Z2166 u122 122),Z3388⟩,⟨⟨(R u1 Z395 1),Z4109,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1274 121),Z2372,Z3617⟩,⟨(R Z596 u92 92),Z1556,(R u120 (R u116 Z2679 116) 120),Z3835⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3946⟩⟩,⟨⟨⟨Z156,Z4041,Z156,Z156⟩,(R u94 Z1119 94),(R u43 Z2227 43),Z3446⟩,⟨⟨Z467,Z4134,Z467,Z467⟩,(R (R Z1363 u28 28) u59 59),Z2437,Z3668⟩,⟨(R u7 Z710 7),Z1590,(R u37 Z2706 37),Z3881⟩,⟨Z895,(R u37 Z1913 37),(R u63 (R u57 Z3117 57) 63),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4062 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1183,Z2268,Z3515⟩,⟨Z490,(R Z1470 u30 30),(R u57 Z2493 57),Z3724⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R Z2777 u56 56),Z3905⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R (R Z3205 u122 122) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z995 u28 28) u52 52),Z2117,Z3333⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2346,Z3578⟩,⟨Z553,(R u94 Z1542 94),Z2607,Z3789⟩,⟨(R u1 Z817 1),Z1788,(R (R u120 Z2909 120) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,(R u43 Z2174 43),Z3424⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1280 121),Z2382,Z3635⟩,⟨Z615,(R u63 Z1562 63),(R u116 Z2683 116),Z3854⟩,⟨Z875,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z3950⟩⟩,⟨⟨⟨Z160,(R Z4047 u60 60),Z160,Z160⟩,(R u7 Z1139 7),Z2234,Z3486⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R Z1367 u59 59),(R Z2458 u64 64),Z3696⟩,⟨(R u7 Z720 7),Z1606,(R u37 Z2716 37),Z3885⟩,⟨Z902,(R u101 Z1937 101),(R u121 Z3138 121),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4067,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1194,(R Z2273 u107 107),Z3530⟩,⟨(R u43 Z497 43),Z1499,(R u121 Z2516 121),Z3756⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z3909⟩,⟨Z938,Z2026,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z1002,(R Z2138 u58 58),Z3341⟩,⟨⟨Z360,(R Z4098 u60 60),Z360,Z360⟩,(R u57 Z1248 57),Z2358,Z3593⟩,⟨(R Z571 u28 28),(R u94 Z1546 94),(R (R Z2616 u52 52) u59 59),Z3813⟩,⟨Z833,Z1819,(R u57 Z2926 57),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),(R (R u43 Z2191 43) u59 59),Z3432⟩,⟨⟨Z443,Z4121,Z443,Z443⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u43 Z2389 43),Z3654⟩,⟨(R Z646 u69 69),(R u63 Z1568 63),(R u116 Z2688 116),Z3873⟩,⟨Z880,(R u101 Z1901 101),(R u116 Z3086 116),Z3955⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,(R u7 Z1149 7),Z2260,Z3503⟩,⟨⟨Z480,Z4153,Z480,Z480⟩,(R Z1388 u92 92),(R Z2482 u128 128),Z3712⟩,⟨(R u71 Z739 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2758,(R Z3897 u14 14)⟩,⟨Z907,Z1958,Z3158,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1206 u56 56),(R u37 Z2285 37),Z3550⟩,⟨(R u43 Z506 43),(R u94 Z1530 94),Z2541,Z3761⟩,⟨Z785,Z1724,(R u120 Z2794 120),Z3915⟩,⟨Z948,(R u120 Z2051 120),(R u63 (R Z3237 u59 59) 63),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u57 Z2070 57),Z3322⟩,⟨⟨(R u71 Z331 71),Z4079,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2329,Z3568⟩,⟨Z522,(R u94 Z1535 94),(R Z2566 u58 58),Z3778⟩,⟨Z797,Z1732,(R u63 Z2817 63),Z3921⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4019,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,Z2156,Z3384⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,(R u121 Z1265 121),Z2368,Z3614⟩,⟨(R Z593 u92 92),Z1553,(R u120 (R u116 Z2674 116) 120),Z3825⟩,⟨Z864,Z1866,(R u121 Z2936 121),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4038,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1098 u30 30),Z2223,Z3439⟩,⟨⟨Z456,Z4128,Z456,Z456⟩,(R u94 Z1320 94),(R (R Z2433 u107 107) u127 127),Z3663⟩,⟨Z700,Z1580,(R u116 Z2693 116),Z3878⟩,⟨Z891,(R u37 Z1908 37),(R u57 Z3111 57),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,(R u71 Z1172 71),Z2265,Z3510⟩,⟨⟨Z485,(R Z4165 u60 60),Z485,Z485⟩,Z1393,(R Z2487 u128 128),Z3719⟩,⟨Z758,(R (R Z1657 u92 92) u128 128),Z2772,Z3902⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z992 u28 28) u52 52),(R u121 Z2096 121),Z3327⟩,⟨⟨(R u7 Z336 7),Z4086,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u120 Z1228 120),Z2340,Z3574⟩,⟨Z546,(R u94 Z1539 94),(R Z2592 u122 122),Z3784⟩,⟨Z804,Z1758,(R Z2858 u127 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1049 u5 5),(R Z2167 u122 122),Z3390⟩,⟨⟨(R u1 Z396 1),(R Z4111 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1276 121),Z2374,Z3618⟩,⟨(R Z597 u92 92),(R u63 Z1557 63),(R u120 (R u116 Z2680 116) 120),Z3837⟩,⟨Z869,(R u101 Z1889 101),(R u121 Z2942 121),Z3947⟩⟩,⟨⟨⟨Z157,Z4043,Z157,Z157⟩,Z1125,(R u43 Z2228 43),Z3449⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,(R (R Z1364 u28 28) u59 59),Z2439,Z3670⟩,⟨(R u7 Z713 7),Z1591,(R u37 Z2710 37),Z3882⟩,⟨Z897,(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4063,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1184,Z2269,Z3519⟩,⟨Z491,(R Z1471 u30 30),(R u57 Z2497 57),Z3745⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R u120 Z2780 120),Z3906⟩,⟨Z926,Z2011,(R u63 Z3225 63),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z996 u28 28) u52 52),Z2126,Z3335⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),(R Z2351 u14 14),Z3579⟩,⟨(R Z567 u28 28),(R u94 Z1543 94),Z2610,Z3791⟩,⟨(R u1 Z823 1),(R Z1813 u107 107),(R u57 Z2923 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1058,(R u43 Z2183 43),Z3425⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1288,(R u43 Z2383 43),Z3645⟩,⟨(R (R Z621 u5 5) u14 14),(R u63 Z1563 63),(R u120 (R u116 Z2684 116) 120),Z3861⟩,⟨Z877,(R u101 Z1896 101),(R u121 Z3027 121),Z3951⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u7 Z1145 7),Z2236,Z3488⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,Z1378,(R Z2460 u64 64),Z3707⟩,⟨(R u7 Z722 7),Z1614,(R u37 Z2719 37),Z3886⟩,⟨Z904,(R u101 Z1938 101),(R u121 Z3149 121),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,Z2276,Z3531⟩,⟨Z499,(R u94 Z1527 94),(R u121 Z2523 121),Z3758⟩,⟨(R Z779 u14 14),(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),Z3910⟩,⟨Z940,Z2029,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4014 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u116 Z1012 116),(R Z2140 u58 58),Z3351⟩,⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1250 57),Z2359,Z3594⟩,⟨(R Z572 u28 28),(R u94 Z1547 94),(R (R Z2618 u52 52) u59 59),Z3816⟩,⟨(R u65 Z840 65),(R Z1839 u52 52),(R u57 Z2927 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R (R u43 Z2193 43) u59 59),Z3433⟩,⟨⟨Z444,Z4122,Z444,Z444⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2392 63),Z3656⟩,⟨(R Z647 u69 69),(R u63 Z1569 63),(R u116 Z2689 116),Z3874⟩,⟨Z881,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,Z1151,Z2261,Z3505⟩,⟨⟨Z481,(R Z4155 u60 60),Z481,Z481⟩,(R Z1389 u92 92),Z2483,Z3713⟩,⟨(R u71 Z740 71),(R (R Z1630 u30 30) u64 64),Z2760,(R Z3898 u14 14)⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),(R (R Z3179 u58 58) u64 64),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1213,(R u37 Z2291 37),Z3551⟩,⟨(R u43 Z509 43),(R u94 Z1531 94),Z2548,Z3762⟩,⟨Z790,Z1726,(R u120 Z2795 120),Z3916⟩,⟨Z952,(R u120 Z2054 120),Z3317,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u57 Z2074 57),Z3323⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1223 120),Z2330,Z3569⟩,⟨Z525,(R u94 Z1536 94),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨Z801,Z1735,(R u63 Z2824 63),Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,Z2161,Z3385⟩,⟨⟨(R u1 Z389 1),Z4107,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1270 121),Z2369,Z3615⟩,⟨Z594,Z1554,(R u116 Z2675 116),Z3830⟩,⟨Z865,(R u37 Z1883 37),(R u121 Z2937 121),Z3944⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R Z1102 u30 30),(R u43 Z2224 43),Z3443⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2434 u107 107) u127 127),Z3665⟩,⟨Z705,Z1584,Z2700,Z3879⟩,⟨Z892,(R u37 Z1910 37),(R u57 Z3112 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z190,Z4059,Z190,Z190⟩,(R u71 Z1175 71),Z2266,Z3512⟩,⟨Z486,Z1447,Z2488,Z3721⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2773,Z3903⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),(R u94 Z3193 94),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z993 u52 52),(R u121 Z2100 121),Z3328⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1229,Z2341,Z3575⟩,⟨Z547,(R u94 Z1540 94),Z2594,Z3786⟩,⟨Z811,Z1761,(R u120 (R u116 Z2897 116) 120),Z3928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,(R Z2168 u122 122),Z3395⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1277 121),Z2379,Z3619⟩,⟨(R Z598 u92 92),Z1559,(R u116 Z2681 116),Z3840⟩,⟨Z871,(R u101 Z1891 101),(R u121 Z2943 121),Z3948⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,(R u7 Z1132 7),(R u43 Z2230 43),Z3469⟩,⟨⟨Z470,(R Z4137 u60 60),Z470,Z470⟩,(R (R Z1365 u28 28) u59 59),Z2444,Z3689⟩,⟨(R u7 Z714 7),(R Z1603 u127 127),(R u37 Z2712 37),Z3883⟩,⟨Z899,(R u101 Z1933 101),(R u121 Z3136 121),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4065,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1187,(R Z2270 u107 107),Z3521⟩,⟨Z493,(R Z1472 u30 30),(R u57 Z2499 57),Z3746⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u120 Z2781 120),Z3907⟩,⟨Z932,Z2022,(R u63 Z3226 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,Z2128,Z3337⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),(R Z2353 u14 14),Z3589⟩,⟨(R Z569 u28 28),(R u94 Z1544 94),Z2613,Z3792⟩,⟨(R u1 Z825 1),(R Z1817 u107 107),(R u57 Z2924 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,(R u43 Z2185 43),Z3427⟩,⟨⟨Z436,Z4119,Z436,Z436⟩,(R (R Z1309 u28 28) u30 30),(R u63 Z2385 63),Z3652⟩,⟨Z628,Z1564,(R u120 (R u116 Z2685 116) 120),Z3866⟩,⟨Z878,(R u101 Z1898 101),(R u121 Z3029 121),Z3953⟩⟩,⟨⟨⟨Z162,Z4050,Z162,Z162⟩,(R u7 Z1146 7),Z2238,Z3500⟩,⟨⟨Z478,(R Z4150 u60 60),Z478,Z478⟩,Z1384,Z2476,Z3708⟩,⟨(R u7 Z723 7),(R (R Z1627 u28 28) u30 30),Z2748,Z3895⟩,⟨Z905,(R u101 Z1939 101),(R u121 Z3150 121),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4069,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,(R u37 Z2278 37),Z3534⟩,⟨(R u43 Z500 43),(R u94 Z1528 94),(R u121 Z2529 121),Z3759⟩,⟨(R Z780 u14 14),Z1712,(R u120 Z2792 120),Z3913⟩,⟨Z943,(R Z2034 u56 56),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1017 u92 92),(R Z2141 u58 58),Z3352⟩,⟨⟨(R u71 Z365 71),Z4100,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),Z2361,Z3596⟩,⟨Z576,(R u94 Z1548 94),(R (R Z2619 u52 52) u59 59),Z3820⟩,⟨(R u65 Z849 65),(R Z1842 u52 52),(R u57 Z2928 57),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1080,(R (R u43 Z2194 43) u59 59),Z3434⟩,⟨⟨Z450,Z4123,Z450,Z450⟩,(R (R Z1313 u30 30) u58 58),(R u63 (R u43 Z2394 43) 63),Z3658⟩,⟨(R u94 Z690 94),(R u63 Z1571 63),(R u120 (R u116 Z2690 116) 120),Z3875⟩,⟨Z882,Z1905,Z3105,Z3958⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u71 Z1163 71),Z2262,Z3506⟩,⟨⟨Z482,Z4156,Z482,Z482⟩,(R Z1390 u92 92),(R Z2484 u128 128),Z3715⟩,⟨(R u71 Z748 71),(R (R Z1631 u28 28) u64 64),Z2762,Z3899⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z3977 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 Z1217 120),(R u101 Z2304 101),Z3563⟩,⟨(R u43 Z512 43),(R u94 Z1532 94),(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z791,Z1727,Z2798,Z3918⟩,⟨Z958,(R u120 Z2057 120),Z3318,(R Z3996 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z973,(R u57 (R u43 Z2076 43) 57),Z3324⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4082,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1225,Z2332,Z3570⟩,⟨(R Z541 u107 107),(R u94 Z1537 94),(R u116 Z2579 116),Z3782⟩,⟨Z802,Z1752,(R Z2829 u56 56),Z3925⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,(R Z2164 u122 122),Z3386⟩,⟨⟨(R u1 Z392 1),Z4108,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1271 121),Z2371,Z3616⟩,⟨(R Z595 u92 92),Z1555,(R u120 (R u116 Z2678 116) 120),Z3833⟩,⟨Z866,(R u37 Z1885 37),(R u121 Z2938 121),Z3945⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,(R u94 Z1111 94),(R u43 Z2225 43),Z3445⟩,⟨⟨(R Z462 u14 14),Z4133,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1341,Z2435,Z3666⟩,⟨(R u7 Z707 7),Z1585,(R u37 Z2703 37),Z3880⟩,⟨Z894,(R u37 Z1911 37),(R u63 (R u57 Z3116 57) 63),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4060,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1182,Z2267,Z3514⟩,⟨Z487,(R Z1469 u30 30),(R u57 Z2490 57),Z3722⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R Z2776 u56 56),Z3904⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R u94 Z3204 94),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z994 u28 28) u52 52),(R Z2112 u107 107),Z3331⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,Z2343,Z3577⟩,⟨Z548,(R u94 Z1541 94),Z2606,Z3787⟩,⟨(R u1 Z814 1),(R u43 Z1773 43),(R u120 (R u116 Z2904 116) 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,(R Z2169 u122 122),Z3412⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1279 121),Z2380,Z3620⟩,⟨Z599,(R u63 Z1560 63),(R u116 Z2682 116),Z3841⟩,⟨Z873,(R u101 Z1892 101),(R u121 Z2944 121),Z3949⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u7 Z1135 7),(R u43 Z2232 43),Z3477⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,(R (R Z1366 u28 28) u59 59),(R Z2456 u64 64),Z3690⟩,⟨(R u7 Z716 7),(R Z1605 u127 127),(R u37 Z2714 37),Z3884⟩,⟨Z901,(R u101 Z1936 101),(R u121 Z3137 121),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1193,(R Z2271 u107 107),Z3524⟩,⟨Z496,Z1473,(R u57 Z2503 57),Z3749⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u120 Z2783 120),Z3908⟩,⟨Z935,Z2024,(R u63 Z3231 63),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z2135,Z3339⟩,⟨⟨(R u7 Z344 7),(R Z4097 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),Z2356,Z3591⟩,⟨(R Z570 u28 28),(R u94 Z1545 94),(R (R Z2615 u52 52) u59 59),Z3810⟩,⟨(R u1 Z827 1),Z1818,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4031 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R u43 Z2188 43),Z3430⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 (R u43 Z2388 43) 63),Z3653⟩,⟨Z631,(R u63 Z1566 63),(R u120 (R u116 Z2686 116) 120),Z3868⟩,⟨Z879,(R u101 Z1899 101),(R u121 Z3040 121),Z3954⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,(R u7 Z1148 7),Z2241,Z3501⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,Z1387,Z2479,Z3710⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2753,Z3896⟩,⟨Z906,(R u101 Z1940 101),(R Z3155 u127 127),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u56 56),(R u37 Z2281 37),Z3540⟩,⟨(R u43 Z503 43),(R u94 Z1529 94),(R u121 Z2532 121),Z3760⟩,⟨(R Z782 u14 14),Z1723,(R u120 Z2793 120),Z3914⟩,⟨Z945,(R Z2035 u56 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4017,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,(R Z2143 u58 58),Z3375⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1253 57),Z2366,Z3610⟩,⟨Z577,(R u94 Z1549 94),(R Z2620 u59 59),Z3823⟩,⟨(R u65 Z853 65),(R Z1843 u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1083,(R (R u43 Z2195 43) u59 59),Z3436⟩,⟨⟨Z454,(R Z4126 u60 60),Z454,Z454⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u43 Z2395 43),Z3660⟩,⟨(R u94 Z695 94),(R u63 Z1572 63),(R u120 (R u116 Z2691 116) 120),Z3876⟩,⟨Z884,(R u37 Z1906 37),(R u63 (R u57 Z3106 57) 63),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,(R u71 Z1167 71),Z2263,Z3508⟩,⟨⟨Z483,(R Z4159 u60 60),Z483,Z483⟩,(R Z1391 u92 92),(R Z2485 u128 128),Z3716⟩,⟨(R u71 Z749 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2770,Z3900⟩,⟨Z913,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4076 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1220,(R u101 Z2311 101),Z3564⟩,⟨Z514,(R u94 Z1533 94),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨Z795,Z1728,Z2804,Z3919⟩,⟨Z961,Z2064,Z3319,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
