import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 468418346611163204) (lf 136905372803303)) (node (node (lf 3288604689) (lf 126455112319016) (lf 3288604689) (lf 3288604689)) (lf 26941055082509) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 136351925076026) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827497287824) (lf 136904298930377) (lf 17114734817)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 103916399599773) (lf 69825364418591) (lf 3227943))) (node (node (node (lf 4630814725) (lf 12215058456) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 745549) (lf 7449976939)) (node (node (lf 29138736029715) (lf 15302230060) (lf 29138736029715) (lf 29138736029715)) (lf 8707709974640019669132) (lf 5839151123) (lf 974899)) (node (node (lf 120409073885339) (lf 13422362691) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 1810525) (lf 1144052859925168320)) (node (node (lf 87046201075363972919820304) (lf 136354877866086) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8523358267) (lf 53332555735073) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 92369446043676) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372964) (lf 6241787981) (lf 13429734148749316948012)) (node (node (lf 99516339658901) (lf 15302295604) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 1761367) (lf 8523849851)) (node (node (lf 103914654638235) (lf 126457259802696) (lf 103914654638235) (lf 103914654638235)) (lf 106115288719513) (lf 68725718491165) (lf 3227913)) (node (lf 8265006124671624773784) (lf 565315) (lf 1925283) (lf 3342673))) (node (node (node (lf 647185) (lf 136349911810076) (lf 647185) (lf 647185)) (lf 10994736881380318601250) (lf 14832738445) (lf 8855504637150434525356)) (node (node (lf 118209782210711) (lf 15436529766) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849709) (lf 123709622509781) (lf 16980484317)) (node (node (lf 2214846487) (lf 16644694136) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 139103053717709) (lf 3227927)) (node (lf 1400995) (lf 56630687899719) (lf 15503777959) (lf 3211631)))) (node (node (node (node (lf 1161964990027153412) (lf 14362402902) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125906229502117) (lf 110514274869385) (lf 136905372803301)) (node (node (lf 9731940489) (lf 139649252048936) (lf 9731940489) (lf 9731940489)) (lf 486415151055323148) (lf 101553901350691461298487312) (lf 508967238281003088)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 9150593986187843240136) (lf 16980582625)) (node (node (lf 18143888220177) (lf 15302656096) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138589) (lf 123710025195735) (lf 3309867))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 745539) (lf 15906726059)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 51132995510293) (lf 67078128812082)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 68725718605909) (lf 3187075)) (node (node (lf 123705863954585) (lf 138554572243056) (lf 123705863954585) (lf 123705863954585)) (lf 8523309087) (lf 53332622835744) (lf 3227975))) (node (node (node (lf 900803498022609030) (lf 102265050841116) (lf 900803498022609030) (lf 900803498022609030)) (lf 6789194545579406164104) (lf 7315497029) (lf 139104127639781)) (node (node (lf 98966516727957) (lf 138550545711156) (lf 98966516727957) (lf 98966516727957)) (lf 26941055115281) (lf 65427317907479) (lf 8523833451)) (node (node (lf 121508719730843) (lf 139651399532616) (lf 121508719730843) (lf 121508719730843)) (lf 136901614297241) (lf 123709890978005) (lf 3244301)) (node (lf 1335331) (lf 46734412161093) (lf 128108474179749) (lf 3195229))) (node (node (node (lf 1187975) (lf 98967321215016) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 663631) (lf 62129856929839)) (node (node (lf 1253401) (lf 17047142526) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 123709622509769) (lf 2089087)) (node (node (lf 253975) (lf 17047347326) (lf 253975) (lf 253975)) (lf 12617998506) (lf 9298167940976811344076) (lf 3195163)) (node (lf 29140078338083) (lf 127008023060679) (lf 66528037642343) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 16107233392) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 119310502125705) (lf 136904835899561)) (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (lf 95119232770189) (lf 132506252353737) (lf 508966138500743216)) (node (node (lf 7969822190145161576584) (lf 117660629778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 6376104027) (lf 16980385985)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472861) (lf 140202699612375) (lf 3195187))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707295297670) (lf 1695949) (lf 68727060930667)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 909359) (lf 414377900465750036) (lf 8523800679)) (node (node (lf 51129505521685) (lf 16643981379) (lf 51129505521685) (lf 51129505521685)) (lf 101167352037526) (lf 68725987057749) (lf 3260675)) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 15101321425) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 10469629980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123400) (lf 7315496973) (lf 132507057823917)) (node (node (lf 1237015) (lf 1491011) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 531476438915268630) (lf 8255135803)) (node (node (lf 121506572181645) (lf 15033172047) (lf 121506572181645) (lf 121506572181645)) (lf 136901614280857) (lf 121510733455517) (lf 3244303)) (node (lf 2886000675) (lf 117111747322053) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 1433759) (lf 11274838056) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 1712335) (lf 69826438291503)) (node (node (lf 144128933447761928) (lf 12482895930) (lf 144128933447761928) (lf 144128933447761928)) (lf 132504104607917) (lf 119311441666201) (lf 17114710238)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (lf 12550750362) (lf 9298167940976408625308) (lf 3178785)) (node (lf 29140078338053) (lf 1646665) (lf 66527500754985) (lf 10470088732)))) (node (node (node (node (lf 2483134469) (lf 85772107743256) (lf 2483134469) (lf 2483134469)) (lf 1324083581899038754) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 5570207763) (lf 13892943916) (lf 5570207763) (lf 5570207763)) (lf 6936768500368374268044) (lf 5839167571) (lf 16175177905)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140413874196) (lf 14967087323) (lf 16175079617)) (node (node (lf 53330676293657) (lf 16644866168) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 9371950412022486253726) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241161) (lf 1925339) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 13893009460) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 990910679573102740) (lf 16712016089)) (node (node (lf 414348759850500108) (lf 116561655005256) (lf 414348759850500108) (lf 414348759850500108)) (lf 101717107974313) (lf 68725987057693) (lf 3326211)) (node (lf 123705863905425) (lf 12953526449) (lf 1925349) (lf 3342667))) (node (node (node (lf 112160656195725) (lf 123155772080156) (lf 112160656195725) (lf 112160656195725)) (lf 32438613270563) (lf 14832738501) (lf 139104127590605)) (node (node (lf 1252017190694215698) (lf 14228570196) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 91882494582086001678942224) (lf 122060287959190) (lf 8389607532)) (node (node (lf 8117414157133615939732) (lf 15435874383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 123709890928797) (lf 3178773)) (node (lf 11476967587) (lf 125358017413317) (lf 4353927054535982366758) (lf 3178861))) (node (node (node (lf 2214731789) (lf 116559507521576) (lf 2214731789) (lf 2214731789)) (lf 26941055131685) (lf 1712209) (lf 140203907735783)) (node (node (lf 17593863929864) (lf 123157785346106) (lf 17593863929864) (lf 17593863929864)) (lf 132503030800529) (lf 123709622493337) (lf 17114833089)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 69825498701911) (lf 3227941)) (node (lf 99517145063587) (lf 57729796874309) (lf 62129453998121) (lf 1491079))))) (node (node (node (node (node (lf 286725) (lf 1105999) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 468414498119122952) (lf 132506789404841)) (node (node (lf 5436088337) (lf 131952670539816) (lf 5436088337) (lf 5436088337)) (lf 59926672416805) (lf 62128917192721) (lf 1974385)) (node (node (lf 119309428007063) (lf 138550948364346) (lf 119309428007063) (lf 119309428007063)) (lf 8855301943827363070096) (lf 123709622395033) (lf 17114734785)) (node (node (lf 35736342749209) (lf 136353804124246) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3309863))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 876621) (lf 7315742763)) (node (node (lf 46730922074131) (lf 126455380754476) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 120409073901723) (lf 1695811) (lf 120409073901723) (lf 120409073901723)) (lf 103366442524836) (lf 53332555817045) (lf 1144050660901912768)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 8523358255) (lf 53332622934096) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 94568469331996) (lf 110512261177481) (lf 110512261177481)) (lf 468396903785332744) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 52232641470487) (lf 8389615723)) (node (node (lf 121506840682651) (lf 131954818023496) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184567) (lf 105180088500219139439820828) (lf 3326217)) (node (lf 8265006124671624773776) (lf 581699) (lf 128658297356450) (lf 3227987))) (node (node (node (lf 647199) (lf 138548935098396) (lf 647199) (lf 647199)) (lf 96218878664867) (lf 15906480269) (lf 1957999)) (node (node (lf 819742003801809030) (lf 16107618416) (lf 819742003801809030) (lf 819742003801809030)) (lf 106114751783081) (lf 119311441764553) (lf 16980484285)) (node (node (lf 270367) (lf 16912449615) (lf 270367) (lf 270367)) (lf 3959840811) (lf 121510330736797) (lf 3277079)) (node (lf 1351717) (lf 12027664488512367419458) (lf 131407143297191) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 1026915284316102818) (lf 128107132035271) (lf 132506789388489)) (node (node (lf 11879456909) (lf 98967589650476) (lf 11879456909) (lf 11879456909)) (lf 486413501586505740) (lf 123709085556937) (lf 508967238281003056)) (node (node (lf 7969714099905612644488) (lf 12885549120) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 9150593986187843240088) (lf 16980582593)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 140202833862871) (lf 3326251))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 876611) (lf 16040943787)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 385067) (lf 50583239802948) (lf 8523817079)) (node (node (lf 18143888236565) (lf 1867843) (lf 18143888236565) (lf 18143888236565)) (lf 101167352037526) (lf 51133398294557) (lf 3195139)) (node (node (lf 123708011454623) (lf 139654083887216) (lf 123708011454623) (lf 123708011454623)) (lf 1432179869768597534) (lf 53332488618016) (lf 3260743))) (node (node (node (lf 900812294652502150) (lf 105563585773596) (lf 900812294652502150) (lf 900812294652502150)) (lf 8560118009301034123428) (lf 5167947789) (lf 130307900350637)) (node (node (lf 116558702772373) (lf 139650057355316) (lf 116558702772373) (lf 116558702772373)) (lf 62125695672361) (lf 531476438915366982) (lf 8523833435)) (node (node (lf 88521223348365) (lf 14227767375) (lf 88521223348365) (lf 88521223348365)) (lf 106115288703129) (lf 139103322218715) (lf 3326221)) (node (lf 2617548835) (lf 46734143692805) (lf 1062977070777794724) (lf 3244381))) (node (node (node (lf 1302673) (lf 12215189544) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 647239) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 97318390276241) (lf 136904298930391) (lf 8523833439)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 12617998490) (lf 9298167940976811344028) (lf 3244315)) (node (lf 29140078370853) (lf 963883583378350214) (lf 62129454243913) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (lf 25841275035683) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 11543273516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125901) (lf 123709085524113) (lf 16175194345)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 6241869851) (lf 16712081633)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 103915996946589) (lf 8265145767599913156766) (lf 3309875))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 1794253) (lf 62129722712109)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 50583239688212) (lf 8523800663)) (node (node (lf 144131132739452940) (lf 16912449603) (lf 144131132739452940) (lf 144131132739452940)) (lf 101167352037526) (lf 53332555767837) (lf 3285391)) (node (lf 106113677893777) (lf 4362477601) (lf 15101305049) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 14027432133) (lf 139104396091597)) (node (node (lf 17044108140563) (lf 13423263816) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 119311441649815) (lf 2072701)) (node (node (lf 121508719730837) (lf 15034081376) (lf 121508719730837) (lf 121508719730837)) (lf 106115288604825) (lf 139103053766813) (lf 3260687)) (node (lf 3422871587) (lf 125908377215173) (lf 531485236149411910) (lf 3277151))) (node (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 17593863946260) (lf 13893058618) (lf 17593863946260) (lf 17593863946260)) (lf 132503030833297) (lf 136903762043033) (lf 17114833145)) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 1826911) (lf 3244321)) (node (lf 10773096719422698307588) (lf 44535120453701) (lf 57731273269289) (lf 11275395112)))) (node (node (node (node (lf 4630618117) (lf 92369177608216) (lf 4630618117) (lf 4630618117)) (lf 1324114368627277863) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 1812127763) (lf 116559775957036) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 10404369013426501148690) (lf 136352327729216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557064724) (lf 14832853147) (lf 1144052860462170336)) (node (node (lf 53330676293649) (lf 16913301628) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808193998979228) (lf 1843297) (lf 3309887))) (node (node (node (lf 9740205143287027277828) (lf 136349643374616) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786647049) (lf 128657491869900) (lf 62129722466349)) (node (node (lf 46732801122309) (lf 116560312827956) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 120960776315028) (lf 16712016057)) (node (node (lf 414347110381682700) (lf 117661166649416) (lf 414347110381682700) (lf 414347110381682700)) (lf 101717107974297) (lf 68725718556749) (lf 3350935)) (node (lf 123708011454617) (lf 12953526433) (lf 1876131) (lf 3178833))) (node (node (node (lf 112161729937549) (lf 15302098972) (lf 112161729937549) (lf 112161729937549)) (lf 58826892337187) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1252047977422446610) (lf 14362787926) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 91882494649641645491191824) (lf 118761685827734) (lf 8389607516)) (node (node (lf 8117414157133615939724) (lf 16107044943) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9150418326558640242840) (lf 139103322218701) (lf 3227925)) (node (lf 1351843) (lf 125358554284229) (lf 531485236082032678) (lf 3195245))) (node (node (node (lf 2214731785) (lf 117659019165736) (lf 2214731785) (lf 2214731785)) (lf 59926672416811) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 101715094462613) (lf 15302344762) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607889) (lf 136903762026697) (lf 17114800369)) (node (node (lf 999887088878043286) (lf 123159664394326) (lf 999887088878043286) (lf 999887088878043286)) (lf 103916399665325) (lf 53332690001951) (lf 3309861)) (node (lf 125905424130211) (lf 44535120437257) (lf 66527500509225) (lf 12483354682))))) (node (node (node (node (node (lf 286739) (lf 1695879) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 468418346611163144) (lf 136904835915977)) (node (node (lf 5436219409) (lf 136350717116456) (lf 5436219409) (lf 5436219409)) (lf 216197523944275980) (lf 101553310987325458780586000) (lf 62129856716849)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 3959857203) (lf 136904298930329) (lf 17114603713)) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3326247))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 127005875314855) (lf 745551) (lf 7449960491)) (node (node (lf 29139004465171) (lf 131952938975276) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 1744981) (lf 1007667)) (node (node (lf 119857371906203) (lf 14227767363) (lf 119857371906203) (lf 119857371906203)) (lf 103366442524820) (lf 68725987057755) (lf 1135043461647171776)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 8523358239) (lf 53332622934048) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 98966515908636) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372936) (lf 5436448781) (lf 139104396091627)) (node (node (lf 117110136316053) (lf 131953475846196) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446959) (lf 65427317907527) (lf 8389615707)) (node (node (lf 121506572230805) (lf 136352864600136) (lf 121506572230805) (lf 121506572230805)) (lf 101717107875993) (lf 105181121531399715726917660) (lf 3178765)) (node (lf 8265006124671624741008) (lf 680003) (lf 15638241477) (lf 3342675))) (node (node (node (lf 647215) (lf 139648446742556) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 8707854109071898083468) (lf 62129856929895)) (node (node (lf 963857191877664902) (lf 16644489336) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030849705) (lf 136903762043093) (lf 16980353213)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 549471593488007194) (lf 139103053717661) (lf 3293463)) (node (lf 24741763391523) (lf 12027736546106405347394) (lf 1071984270166769830) (lf 3285391)))) (node (node (node (node (lf 1327238) (lf 1867911) (lf 1327238) (lf 1327238)) (lf 1026919682362613922) (lf 114912455614601) (lf 132506789388457)) (node (node (lf 10805715081) (lf 12215222316) (lf 10805715081) (lf 10805715081)) (lf 486415151055273996) (lf 132506252353741) (lf 508967238280806448)) (node (node (lf 7969822190145161576596) (lf 13893107776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 9150593986187708924056) (lf 16980517089)) (node (node (lf 53328528777241) (lf 131956428636256) (lf 53328528777241) (lf 53328528777241)) (lf 106115557073053) (lf 123710025162911) (lf 3178801))) (node (node (node (lf 22541666164741) (lf 13892780056) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 876635) (lf 1925291)) (node (node (lf 46731190542357) (lf 12215287860) (lf 46731190542357) (lf 46731190542357)) (lf 385063) (lf 50583239802900) (lf 8121147495)) (node (node (lf 51129505521691) (lf 15435874371) (lf 51129505521691) (lf 51129505521691)) (lf 12349530278) (lf 68725718605853) (lf 3227907)) (node (node (lf 88521223381137) (lf 138555109113976) (lf 88521223381137) (lf 88521223381137)) (lf 1432213955031711774) (lf 15101321437) (lf 3342663))) (node (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 8560081976655523119240) (lf 7315628109) (lf 139104127639725)) (node (node (lf 116560313385109) (lf 12483739706) (lf 116560313385109) (lf 116560313385109)) (lf 35737416605713) (lf 531476438915366934) (lf 8523833403)) (node (node (lf 121506840682645) (lf 14228774996) (lf 121506840682645) (lf 121506840682645)) (lf 101716973658265) (lf 123709890977949) (lf 3162383)) (node (lf 2885984291) (lf 11953832472922519257092) (lf 1892455) (lf 3277149))) (node (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 778319) (lf 69826572574767)) (node (node (lf 18143619768329) (lf 12482797626) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833321) (lf 123709622509721) (lf 8523735135)) (node (node (lf 778271) (lf 123159530176596) (lf 778271) (lf 778271)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3277083)) (node (lf 24741763391493) (lf 1035941177416278150) (lf 62129454243881) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 16912539772) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 128106595131529) (lf 136905372803273)) (node (node (lf 1543675923) (lf 109962706092076) (lf 1543675923) (lf 1543675923)) (lf 97318390243469) (lf 132505178546321) (lf 16175194321)) (node (node (lf 1269787) (lf 15302393920) (lf 1269787) (lf 1269787)) (lf 3557179428) (lf 6107586587) (lf 16712081601)) (node (node (lf 35736342700049) (lf 15436906598) (lf 35736342700049) (lf 35736342700049)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 15302066200) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663461) (lf 1925325) (lf 68726792478765)) (node (node (lf 29139004465157) (lf 109963242962996) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 119311307415701) (lf 7986798679)) (node (node (lf 3394345040695296950284) (lf 17046683715) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 12282282134) (lf 68725987057741) (lf 3293443)) (node (lf 123708011454621) (lf 4362469408) (lf 8302034753247350751392) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 14832771277) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 1491023) (lf 47830433718291) (lf 47830433718291)) (lf 62125695639569) (lf 122060287959238) (lf 68727732019293)) (node (node (lf 6936696433977169445004) (lf 1867855) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184537) (lf 123709890928845) (lf 3293455)) (node (lf 225203073663139875) (lf 125908377247941) (lf 531485236149411878) (lf 3318163))) (node (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 13745371906056) (lf 116560715481146) (lf 13745371906056) (lf 13745371906056)) (lf 106114751733905) (lf 123709622493385) (lf 17114833137)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 53332690034775) (lf 3326241)) (node (lf 10773132750418740527108) (lf 40136939708425) (lf 66528037642313) (lf 11543830572)))) (node (node (node (node (lf 2483200005) (lf 94568200896536) (lf 2483200005) (lf 2483200005)) (lf 1324114368627269666) (lf 647245) (lf 8855486620552901755048)) (node (node (lf 3422740499) (lf 117659287601196) (lf 3422740499) (lf 3422740499)) (lf 8707655931444491223180) (lf 5704933395) (lf 1007735)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 14967070875) (lf 1144052860462170304)) (node (node (lf 87045020344130017658339344) (lf 17047519358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362559535) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 9740205152083120300036) (lf 138548666662936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 57727649128457) (lf 1679437) (lf 68726792233005)) (node (node (lf 83418980732527781374738436) (lf 117659824472116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 118761551593620) (lf 16711884985)) (node (node (lf 414348759850450956) (lf 123158724870216) (lf 414348759850450956) (lf 414348759850450956)) (lf 136901614297269) (lf 51132995575837) (lf 3178761)) (node (lf 123708011454609) (lf 12953460897) (lf 1925351) (lf 3211601))) (node (node (node (lf 253969) (lf 126454307012636) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 13758931085) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 15033876576) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 999917878962077846) (lf 68727664902236)) (node (node (lf 8117414157133615890572) (lf 16107823216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433495704) (lf 123709890863261) (lf 3326229)) (node (lf 11476983971) (lf 125358554316997) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 24741897609229) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 119307280507029) (lf 126456320278586) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320616) (lf 119311307448473) (lf 17114800353)) (node (node (lf 1318945) (lf 15302574166) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 69825498701855) (lf 3326245)) (node (lf 99517413499043) (lf 57729259970569) (lf 132506789404901) (lf 12886007872))))) (node (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (lf 125906229469349) (lf 468418346611146760) (lf 136904835915945)) (node (node (lf 2951695242168969035784) (lf 138549740404776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 486415151055323172) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 119309428007061) (lf 12885450816) (lf 119309428007061) (lf 119309428007061)) (lf 3557187619) (lf 136903761928345) (lf 16980582641)) (node (node (lf 53330676293663) (lf 139652339056726) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 100617059360931) (lf 876623) (lf 549499634927362090)) (node (node (lf 46731190509587) (lf 136350985551916) (lf 46731190509587) (lf 46731190509587)) (lf 401455) (lf 51132995624981) (lf 679987)) (node (node (lf 119859250970779) (lf 14362001475) (lf 119859250970779) (lf 119859250970779)) (lf 101167217803412) (lf 53332555816989) (lf 3162371)) (node (node (lf 106113677910169) (lf 136355548954736) (lf 106113677910169) (lf 106113677910169)) (lf 8523309103) (lf 436900847076114464) (lf 3211591))) (node (node (node (lf 756688309946753158) (lf 12215091228) (lf 756688309946753158) (lf 756688309946753158)) (lf 468400752277356552) (lf 6241755205) (lf 132507057873069)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 52232641372183) (lf 8389615675)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3195149)) (node (lf 8265006124671490523280) (lf 1613893) (lf 130307766132933) (lf 3178845))) (node (node (node (lf 1216014783430770704) (lf 94569274638376) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129204361732267) (lf 1695823) (lf 69826572574827)) (node (node (lf 963870386419851398) (lf 16912924796) (lf 963870386419851398) (lf 963870386419851398)) (lf 132504104607919) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 253979) (lf 17046683727) (lf 253979) (lf 253979)) (lf 103366643761306) (lf 139103053652125) (lf 3326231)) (node (lf 29139809902627) (lf 12027736550504854511682) (lf 1908841) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 15436144742) (lf 872488965) (lf 872488965)) (lf 1026919682631049378) (lf 128107668906183) (lf 136904835899593)) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 123709085556881) (lf 508967238012370992)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289668610479358230546) (lf 1794139) (lf 16980517057)) (node (node (lf 35736342732817) (lf 136354475212896) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472877) (lf 140202833862815) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 46734747664404) (lf 8121147479)) (node (node (lf 51129237069845) (lf 16107044931) (lf 51129237069845) (lf 51129237069845)) (lf 12349530262) (lf 53332555767885) (lf 3252619)) (node (node (lf 106113677893785) (lf 139654620758136) (lf 106113677893785) (lf 106113677893785)) (lf 1432213954629058590) (lf 15101321433) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118005452542083208) (lf 6241755149) (lf 139104396091621)) (node (node (lf 116560313417877) (lf 12886392896) (lf 116560313417877) (lf 116560313417877)) (lf 62126769446957) (lf 531472590289027094) (lf 8255266875)) (node (node (lf 121506840682637) (lf 14362001487) (lf 121506840682637) (lf 121506840682637)) (lf 136901614280873) (lf 139103053766869) (lf 3211535)) (node (lf 3422855203) (lf 11953868503918561476612) (lf 61029942616103) (lf 3342685))) (node (node (node (lf 1302663) (lf 105564391079976) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 909391) (lf 69826438324327)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766673) (lf 136903762043081) (lf 572024230805094494)) (node (node (lf 10805829787) (lf 15302557780) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3326235)) (node (lf 29139809902597) (lf 1035945575865442438) (lf 66527500755017) (lf 10201653272)))) (node (node (node (node (lf 1409392645) (lf 17046757502) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 8560262142083443769540) (lf 136905372803241)) (node (node (lf 1812111379) (lf 11543371820) (lf 1812111379) (lf 1812111379)) (lf 130303739076749) (lf 8855446076609906966672) (lf 16175177961)) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (lf 3557179412) (lf 4501428942933745877018) (lf 16711950529)) (node (node (lf 53328528744465) (lf 16107995248) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 9371954918370892693662) (lf 3244351))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 1794255) (lf 68727060930637)) (node (node (lf 46731190509573) (lf 12080242740) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 120960776315076) (lf 2039929)) (node (node (lf 414348759850500116) (lf 13422420040) (lf 414348759850500116) (lf 414348759850500116)) (lf 106115288719541) (lf 53332555702301) (lf 3318163)) (node (lf 106113677861009) (lf 12953559217) (lf 1892581) (lf 3293515))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 15906513101) (lf 132507057627309)) (node (node (lf 47830836387863) (lf 1695926) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446929) (lf 999917878962077846) (lf 68727664902236)) (node (node (lf 8117288054694580748428) (lf 1867983) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614182553) (lf 139103322218709) (lf 3326223)) (node (lf 11208532131) (lf 116561924391109) (lf 531481937547149350) (lf 3342687))) (node (node (node (lf 1140957193) (lf 13892911144) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 1958095) (lf 110621361574202983892762670)) (node (node (lf 17593863946248) (lf 117660227125306) (lf 17593863946248) (lf 17593863946248)) (lf 132504104607913) (lf 136904298930389) (lf 17114833121)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 69825498701915) (lf 3178789)) (node (lf 95119098552483) (lf 44535120453641) (lf 66528037642281) (lf 12080701492)))) (node (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 96218610196643) (lf 630851) (lf 1925227)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 6107619411) (lf 974931)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 122060556427418) (lf 1144052860462039232)) (node (node (lf 87046200935750735069642768) (lf 131956831289446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362559519) (lf 53332689952801) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 139648178307096) (lf 92919001391241) (lf 92919001391241)) (lf 216195324652584968) (lf 5436448837) (lf 13429788193594314408012)) (node (node (lf 83418980840616371454885892) (lf 123157382692916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622125) (lf 120960574849172) (lf 136904768684216)) (node (node (lf 88521223397525) (lf 15302459464) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719529) (lf 68725718556701) (lf 3211529)) (node (lf 7084274890716363292816) (lf 869298094524989600) (lf 1892515) (lf 3244369))) (node (node (node (lf 385041) (lf 131951865233436) (lf 385041) (lf 385041)) (lf 10994736881380318609451) (lf 15906611405) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 1867958) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 122060220711062) (lf 8389492828)) (node (node (lf 1302559) (lf 16643981391) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 139103322218653) (lf 3211543)) (node (lf 1368227) (lf 1630279) (lf 16040911047) (lf 3309933))) (node (node (node (lf 5435957257) (lf 15302197288) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 88520954929289) (lf 131953878499386) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497320592) (lf 136903762026649) (lf 17114800321)) (node (node (lf 35736342749213) (lf 126458199326806) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 69825364451415) (lf 3211559)) (node (lf 125905692565667) (lf 57729796874249) (lf 136904835916005) (lf 1105987))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12aa5e1c52117652f0624c84ce977f18e44cb4bbd865e2eee012800c943f0cbc1968025143d2ee62db88de976f11fc3484bb5807e29c25d9cad106292ec656889ec8ae316dc4c5456b8ae210cc2b54baf865a088c0398bad81ba0cba5d5c98b175316dc4c44ba78d420c5a5d2c6c10db52e8e29080b316b12e862db8916973f2b4418b4b9d81a22e6e2b984d8973318ac1394b97801a07dc1348298972b127c2ba84ca9727014c0d6815c97231fac39380088f471fa43d14b8f8a621a4423f843f15d51d063f4874080b3118402c4b8d81722d665ac831697171b1c5c4c5390db51ee63dc842e970f0dec1944b858d7e18543904b838c5e1b7a5c0c21106692dfe19e832e96fb26742db89a496f7205c4ed899c96f3138c25d4b7796820b1c4554b758a9e147a5b9c48108092dc6111832c96df1b1436189ce96db02ac07c4b6b87120c825b4c0b301f12d9e1be832296cb14c42564b6380562d525b0c6a309592d7e1c9832296bb11fc2034b5b86322d6635384ac96af08542eb4b55842209125a9c2ef05be01ca3a7c74f00cd2d4616383b4969f03141924b4d818e0c925a5c177024d2d2602b82a0968f183c4ce4b45890e2d0e03387bb0fd61d325a0c19307692cfe24c84ac967b08241944b27815a2c9a59dc0d1065d2ce63848992966f11fc2d54b358f6610ba599c0df09b52cc60cc80f2965f13cc35f4b2d85a60ed2595c2cf07692ca606f832e964f0634592c03901f12c8e35689a49643037c58fc345065d2c7605984ae963708841964b1983da091a3dac7cd0e6710bc39987b4962f08442eb4b1580ae0a8a589c175024d2c4601c80f483730c144f641a9835206e2587c5f9161b11fc2024b0b81be0cc2584c54f097d2c1e059831a960b146c09247298106090412382ad00ce1d3439487710f76067c01c84849607019c1d78b018ea61f943cc4759801202f439387eb0eb12bfe0ff800c8b13162426a4afd81ba01ca57dc7f113b50b96172807285f71fc417d4af98fe22bde2df800c95eb216c2db885c85f7276c42d42e785f60b9c0394af38c8a2bc6329843a95df037c26c4aed87d21352575c6d70d461b1436184ad095610bc05d87af879a1ebc3f5879e95d31ca43d7842e95cf037c53c4ae58fda1caa571c2d709061a420e3c6c10db107060e0806b038d2b860bb851d0b292b7e24c84cc95bb100c03f840095b702cc56cc31715af1a9c2574ad584d20da2569c66f0ddd2b4635286da959f2ab45574abd84ca2af2566c66b0d112b2e31786e69593032c1924ac786ce06941328072958b1ec42174ac3840e0ca2560c37b06d52afe1038326957b04740394abb897622ea55cc0c315312ade26d8808956b0da4137800c956727cc1b44ab193e60dba557c9f700e52ab613283689557184c4cc4aa9840221fa553c285051a188c1304aa584d20db24e1c61b13852a8e12881d704a52a8629885aa953f09a414d4a9d870a0daa54dc2ed040a094a54cc56509752a5e2e0843a83f707ec1274a958c1e21fa549c5e9152321fc547c5b711012a361ca8a8b83fa0ca2544c1fd14712a1e2f48a8594b220d2541c1df00192a06373865b106929fe176825294fb080c51c47ab8ec61f943d54a7b938e0c9a53cc3e909b5087e10f800c94ef14fc53ac6c70db529ce1288027138e094a538c251143e094a537c4fb0d7d087e0fb82dd043e0932536c7fd13b62452535c221001929a6013800c94cf1ff44ed4a65801a298e11083308feb1fd44ed88a085c70b8c0394a619182297e3fb89da841f094c12881d7041d1d960fc83228e6f186c35f44538e6e1d921eec41b0832114c1ee40cf894a033a52ec499095d098e03982630019296e2838a4494b316dc41b4a578b16136252ac5b71185294e3af87698fda1da2528c8110019293e409800c949b148425d4a4b8fee0032524c87f148f1fcc4ed4a458c1e1afa521c2050c260932520c7f5001928fe0fb800c947b14cc25947878fda1e1a51dc8350fde276a51cc395064528de32d86e6946b124420d4a338a0e13f44ba4a31900e25340394a2f8ffa00323fdc7fb001928b637b8912945722c4464870b118d28a64b689790dfa25d2513c50709e2260a512c613069a081c12749ff8c9227fa511c00d03b60ca2510c45907b1287e0eb800c943b019c217874f0fda1ec250dc4390ad928662ac84ba8b931ae42e484bc942f0d4450ac4ff0d7d284e1048322942314cc0c985a4941f27641934a0d83c20032505c17501c52826090851e940f0b1c502c18b0769280e2b286e69403089419649ff8cb210ea4fec55d0a9a10ea4fdc53f0db506e60dc807293f3019c01e874d0fd61cf24fbc11d06d527d61be832893e709a400649f180a60a8a3abc7ad0e77019c39d875693df14e42d249ed83d60c524f5c053012527a60ee823093cf18bc36e49e589321aa24f1c305062d27862a485550875277e0fe800c93bb24fc40089db8b7600324ecc2010019275e00480670e561fb43a749d580121cbe397872c93a70c1418a49d1813e0ca24e7c009085e1cb43f487b28adf10e42b749cd8d8e1b624e5c0090e761ce24e4c06705b21d343f5878c938f07e400649c58c06089412849c3869e1afa4e0c1d9001926fe2a98567087526f623e85370b5526ee29385750b4926e647085e911c526de1e984b6936b26544d9c5e9132d) (ReplayFast.packedGroup 6 0x5ee06e817b028a04324fec38d036a14841df87050e320cfc1a0843114ea27f2218c467124625744b4882d10ee02cc2188637171d27f6094881113fa02cc5508bef8a4223b4478890510da2fcc30f8431179b18dc2a649fd9542208a408caa111fd1b760a1890d13fa2acc5f744318d821b720a1c1051022050c5fd8430959f009c19a443185de0b7c36984a5086214840398acf179a2eb455e4acf85de1b4c2528431071a2b3a0a1c10502862fee01380250669050e408838d0da61294082852102862f341df8be515792f361a08abc972f02cc18b4abd8e722af25c7c6310a992af653a882288c30d041df420d81662d6a0a1c6d3094a0e345d1831102860efc19f838d0ad2118422f829f162a07645ff820c956f03741984ab38a4229d2558c381159d279e3fe858090231ff4290858114ea23aa407c6510b9516061c08ab2820b0bdc082888c86df04941b5414781722e7a082c36f020a1c142908a7517f614845c68375028e201455087f0828f14845c6814717d61c14432454d96b612b40f781e7093a126c4e7414d8b0215fc50e41478e0a051c2908ac705de0b7c1ba8ab0828f1c141ba8521029a25a436086d70c5e255c5ff814706d505361ba854d13fa09b40a6829e8a9b148431786d70d8227f4325899c86df0414290890d171a1534425414d87020dba082c2f7020a22320a1c1b3029a050a082c105180515ae5c7806687e7168c1f984ca820b041446789e705d20bc415e85210ad6202c4008811179a11fc40685a30d1e15cc33185b7101e19ac37888168ad71b4c25282ef05be15ac1c684311561279e08288cf094a1adc55e850d13ce0094014880b0fde02cc5b28499156d279e36984a50ad60e344f386b70622050c0d98053077e2e5c1ad4abd919e1fe436984a50ad60e345f28abd1746014c2b4845f001a09a414f4bf580ce06745c7c74d0fd61dc2575c66b174127ce1c084dd93e60a6a082c2f7119e13740824ab585de0b7c1c68073023a0db413689fc89bb148426e8bf5114222642dc89fc89bb13742908b8d108d137655a870509b92b1e5d28968956b0e3446b8aa0955f19ac2ea4aa196de27f226ec521181110de1f484dc85cf0b9c47e410585ee233c0828c05086e22323d7c7af085d1ce60598b9e886f1b4c25284310ad60fc42908ab5086e069439c82bd05d20b7c5c780728e731b4c252856b086e05340a7817d156a0fc429087390fde301c3f980b316d22e3c11d8b5a8e73148453a86d3094a15ac1c68143104623fc47c88ed11e202cc5508b5b08fa078c5638aea886f2ad42908a750da612942b5838d08620fc421b82bd05d20b7c5c78aaf104623fc47c88ed11e21ce44364b8f90061ffc40588110fde1fcc39cc0b30bee2d6c25684b30042079c24e8739171d10de55a86d3094a15ac1c686b706220efc1ad8437180f008c0138a4310192ad636984a50ad60e3435b831103660bbc0298ab5180d301617b8c051119302e015810a980b1b4c25288cf0ad60e346058c0505be3032558cab100e530363fc85210da61294218856b00e63004558c11d156130163fc88cf0da612945f2856b071a302c6024b019602019a3a9c7e50ea5115622a849698171b4c252856b071a2f94177804100a6301e04984550ad2146c4f3815485cf16dc47d41058d6e129436983110e3215ac082888d05e20e341738023156a1b4c252856b071a0bc429089e70286302a55ac1b300860d6c1df42e78e321b4c252856b05ce1fe455a4ac78c5e0a8a55ac2f1086f1b4c252856b071a148453a89e7119a050e2b5838d086210dc0a18ac693cf148404f815116b612b40f186a313ce0a8a173c2f1036627aa082c6d3094a1c64218856b0a42301c0118c0d14ea223c1bb810513ee0b9a082c6d3094a15ac2908a75111e0ddc0118ba30ad211840208be508620efc0828155023a2ad40394c0d8e32301c01180410da612945f2856b0a420bc41c68abd18171c0c604ca7517f5301e3fa87190ff21b4c2528be505e215ac1c689eb180b2af4601c521180329d44664bff95fe0a8a55ec56b086e05145584437974610dc22f8568886f10c42b58ba30ad211840aa8abd053d10c621884370ad12ff647c89050af223da4f5c49513d52fee36d86c112092fe62908b9e97ef02cc40c4bf5971a210a5f9c9fd10912fc624c84aa8a9b15742a6843b14ea2fbe4758bdf87022dba5d1c51b06d51ce600484490e720f343ce87a486df051c1b74b6f84da0da217bcba316de2f7c17b8521174a247a17bc521174a0bda5f6c5b710fd2fae2908ba497d3237c5f3c5b711c12ec6407800c85ef148441f88e917620d0444486d3094a2f9429082f70db629d43518905095a02e41df837710c92f960d781bb0ad52f7e5b7852117be2e944d54be3933e2f862db899697bf14845e14bdd8bd217d44a04bdb8b6e26725ecc5b710692c8e3558b2297af16dc48a4bd597361bba199c0d106652f4e1a08b2897a307ac43f4bcf979e17ec2f78880979f21cc2f88940979b1fcc2fd8800979702e459f42e385ea0b8a5e4c911178f13b45774bb394d60cb2577c58b15dd2e0e5d089148adf10d42b74b6f8a422ec45b78bc70e0621bc3068bb3178a078c1e38b830b952f1e5b7870312292f0e31c86de96df14845e181e903e21b6c36f8b9f0c7a18e4054895b125e2dba5e2c6db0d46)) (q (ReplayFast.packedGroup 6 0x30de19e8322986b1bcc1d088e8986702ec4e74c318a4630be29787b89827120423d8c12985b208c38586f3104a0e8441f4c2b864e30a61cb80ca984f199c3db4c25878e0f7c2004c2389de308630286be983f16dc4d14c1d8e6a1ea41f24c1b81660c6260cc9a1182f16dc4cc4c15809a0572609c5770afa2872608c033032e03e2607c0390bf2091a606c5b71341302644c8af11149301e24e84ac980b1c2c379891e980702ac18b4c0193462ffe2db899a97f32f944ea4bf38fe22fbe0fe832297cb07243f84bcd8cd62a125e4c1c914a12ece373865b13392e7623e8a1c973300243c4825c960b16fc3ce4ae595121fea570cb9d0b492b1e01c8b0e958b1c2c38489129537183c48a4a2585961a42505c46b0eae0f9a4f9c1c90e5527c60e487d493d321d443889d681cf05d40734953858a18c450e4923870227c22cac5950f86275a416c37506820efc5d68b5290130c1c18489d4900709a43f5472982c61ca23ffc80b00191fc640a800c8fdf1fbc00647ed8ff200323f5c80700191fa6404800c8fcb1fc400647e1901a00323edc81700191f563f9800c8f93200400647c5900a10ea3e1c80300191e76014800c8b2b1ffc0064473804e16521f7c47307dd0fae23983ea87db11cc1f643e788d60f9a1f2c46b07c90f8e23583e287cf0f0c1f343e587860f921f1c3c307c51e2e3ce878a8f0b1e743c2477d8f3a1df23bac79d0ee91dbe3ce876e8ecf1e743b3475d8f3a1d723a5c79d0e951d0e3ce8742885f1f5421740678faa019a004c7d500111cc63f2873089471fa425147818fd21e023bcc7e90ef11d863f487608eb71fa43ad47a98fd21ea23a8c7ed0ea11ede3f68ac48e571fb439547a18fda1f6a3c9c7ed0f911e463f687a08e8f1fb43a3474d8fd61d32251c7c309451d563e284a2885f1edc217430f8f260c3a3a8c791061d019e3aa80668e9b1d3403347358ea2019a004c73500111cc639880088e5311a439447b386722802159c46f05651ec62778a788cfb183454d4677808a2892251c3c5094519d62378674890f11a424343cd87820f32339c46f0ce5161e23786768b0b11b42c3458388da160a244c46d0b090f3e1e083ce890b11a4242447188d2122222ac47108a9011e01180468093008c024449788e2125a072c02501c9039e01280e681c700940714595856e27a2117c027045d11de23b867c845b009c1164231804e08c223ac4750b2919fe23b867e8b3311d42cc459388ea164a2cbc4750b2d1a0623b86808097008c025475385722e62396c1451609153623a8ae088cf0094505446196c21b6a08fc147023e0bea218c71910b10d9e31086ee86b71d8c149c75300cd0a460048ae50ebd098e29886da823f047c23b847504c623cc1b386f112d1098e131811f105a02cc491846708ea11dc14987b1071a0d841df833f10ee1bc44b486c10d560a444a9871912ba10c42fb854d0e5a18c4230429186b61f8208fc7b104c627cc382811f0d421aac5cb883e823f0a4c3d8838d00de098c14883bf067e27cc3828719158e1b043d9830513c61b6418a809f016618bc0f1883502ba056458a829b00a6047a3d9c6c111da23c441188ff10da02cc2fb854d0e5a18c45e6846188c20c5c18d87b316030c2418381ef13a91cb634582c31601153605986c10cce19b4335872d0fd21ecc23084b30dae11242a644618a521182396c0b30e5a1e045d986a706120c1c58e8009043a00b4010824297671cb418c81ef03ce00245d7c49d0d512c06377868b02da0b5457fcb0107552b1e482883f157b02cc4f149f38522098c4f94a3f81662e9a4f9c9f311f214c455e49f394ea278c29880b31065137619f83be8523098c03784a506220a421adc1e316ca1a8c4f3862f09b90a4e3d8835b052623341b3870511d127ae14d826b00191cae39580088527098c3d8838d00de0a4a1adc2630f6201bc4f9838d05271adc18883bf06b612941888a3f0525118629d842e84c71ec41c684610f6227ac382858111d20d9c466411f823e098a52bc5f7132d1a2634486910cce0b5450e49eb91ba16044f5411f823e10ec0068aff04d60a6a4f9c8dd13d714c460049e78a621b5a3f0c53116b51ec63f089e711d60c1446785691226295c5cb882486cf1aac4f58ba485230e045ef8293019a015c148843b02420d9a149c9f305261ec2393c00903e61c9c3f5877694af295c53a89eb860a0c5c25389ea94af1aac3578bc9123d27f62768a5693d71b1c18286a88fc3212c0a3c53f028d0a4e1c082928f630e04066c0cd02b90b8617982e100e51dae08c83648e5f129c354429385260da2325c04113d515a62988a7489271974325843a85ef0464004872f0ed50b7e24985b4856710bc33987b10fda1f82082c503092216d2037c2f7020a01bc44882b305be210a159c52105661c145d288aa856714844fe83b9076e12943698a75111e2e8c19683690ad20acc0ee843504e527f629089fd0a4212943698be506820efc1bb8a75111d27f639c881c80df01bc4fe4ab581c20cba4fec521171a0bea408c341065d1b762c586f085df0d145d742df81722fe20a1c7fd176501be08281430dba2acc03785210e0a2b1a0bdc0df09ad01be4fe83b9071a06d44fe82f105d20b7c177881102521c142d985ad171e01bc0bd8ab5104602cc5f74b8f80e62a8601280270655) (ReplayFast.packedGroup 6 0x29721d6cc83192a318c65f85f7075a0b0c66087af0f6e11f42978691089212ca3d7c5f719520b0c6418c95147a1a8c257878d19421eba661c79f079932a6161803908fe0914157868e947b1f443af82c30bee320c6548499093a16146618c2f005a28f2660c6690d1618bc31986e707160e544484a3d990632543dc8ae90f3e1dbc6418c951396084c122824100720f3451e8119195d32a61618c83192a12bc3c68c9919421aa418589d517222cd43cf86690d1e11fc1e64ca1805a00841234c99861a1aa2631c9670df2242a1d6c0670f360eb2617c47d0a5e168a08bc3a1022d1e362568447095d1dc639987cd0a89160e65a874d05261f1c3e985830932297425684470a89045e08b8c110ee21aac01980f90106020402f8c950bee1a44122868f048e188433581cb0f1a1a9c18684af043a2ebe0108aeb8e561dfa3c6c1cb192a1b345d782390f421cac01081ed0966113432142398efe087208bc11704721dc616d868992261c3448c42db8e221c3c4c642398d560ea411c80f301f200b41d382da86cf272c61742db992a1b34652874f0ee232941498763175e326211cc3a70d56320c64a83a90d9a32943a787350f5208e4353830b061a12b4257872b0a5e16741e587b7198a1bbc3378c6284731aac1d486cd194a0a4c3b1874f0ed21d343c6818d190632543548499093a046406d80f5005a1cac657836710960e5c16d8239122a075451b825911210b6e657836504b2074416d824086cf1c3c5e4872a822f1aac64a83a90d9a32941d3874f06ce045c0798b2501f200b4344877186160c34395468985261d8c3a6879f175e036c59f8ca914b9045e35583a90d9a32941d382930fa6019c3c1874d0ee21d3c2fb8c9503421a2408b8aeb0d4e0c2c18684ad095e1cac29e8021079600b43db8cc5048603d4333821d0dde131e26385d295d71b3408b891507522baa64cc9e501b5045e24d81170a5632d428b4aeb8d561aa424c858315d61bba344c38b0d12233a564ccb50b051a26094833715910d9e35583a70d060ea43668ca50dd21adc2cd86890e460e2c1b34c95878a0f04257468981f200b4592874d0f3e326459f8c9514b90d9e0c686ab07521b3465283a7190617dc3a78367078a1a9c3b4849d02320d9424c87350f520a4c3b180db162203d41f1802d194232bc0e88cbd0bae0cdc5f443679906329425684af0a5e16842ce83c10d120d9c3db4cbd800a04641b281d1077e0af41204b2794562c9c66080b3119632f437b86f5117e30ac4624cc18d6e33041d8835f13c6232c37b88bf033203cc068832f115933163a682930f3e1d8c1e68001005a330e06d80f49983278c65e4cbf997e247c37a8918997f1be438789aa997b232c37c88b097672ecc4554cbb8fa2160a467c8cf0e222372593c3a1164d32e60e48a4a996f060c0b580f2996b126c28884ac99670c345d74cad8af2036a593ca2b0d561b346528abd11621c4438788bf118a0ea42fb83a7164e027c0568845072205740268cad0e9e327e0cb8c9e995b1b3445f809f0722056408a8cb11166329464e888b195a2302658c49b0a4615dc28b4caf861607341b24b278d560e9c2fb88bf075222cc3668ca5190630443a788c1193a222c6568845164e06342998b3f193132b632d83910dcd0a4614880da99571d343a7879f0e56127425684af1953111c1e64ca78ad60682652c46f08da1bba651c3c50d513286641874f0e561274256852f0b3a1edc33386ee993f00cc16a8483010d326607980f9182200b43a782930f221d8c64c80da993b0b2c61386330c761eda613c6910d1611f46134c9b946e245264cc49d095a12bc64ac52f079928ae5158887192a221243bc8770875325e54687d48123106420b8091008d3256436870b10de1bcc649c3a1111128ae5158c919336323e2dd87f0991b14046104c8b83fa1fc2644c24518da03d2643c5f9176d28ae5158c7a990b19ac35886ee9907126c29184ac990319ac3454c7f8caa1b9a63ec1dd066931ee61a899898f31acc4c14c778c921b9a63ac255051130d62dd8a4e945728ac61a4c738156278a638c97118df16dc4b74c3591ea1c2c379890f185b0e844bc4a2b985a30d45154c6b9086227c635889c98db08440688334921b243421d4c6b893230ea624c1eb114130d638586f30e0e31243858c35157a23aa634c3990dcd310e62184da866708441994c67873228da570cae101e530d638480b313c630d2632ca3711f5318e1f284ca98c3223c62fc1eb063531762be80da98b70e8c1d2873498b3121c57487ba98af182448a4c558c1e2302629c8c118a3196432488b9917210ea627c247048a078c10883270662027c626c0d101e9312e0cc818b10b1235e46b843a94571c2c37987071456312647f8919074226aa623c211065928ae384870b185a28ac4758c3591f230ae1698ac583320ed251cc1d7045d28ae3858c2b119e2b146028a2b0d9a30d448b86b10cd628e44888c458af21bba51cc70b14722452621c0e108ea135251ccc050e16245c33585ed067a2b1461e890908fe310451c889105961a3a620c201145d30ee0568533095930d63858bd6985730d461d833d188230ac1698c3b067a1bcc1d0832d134a08442f6824098831bcc2db83a1133930fe19e86be9857078c6158c36987b183c27786be98771bcc61cc3a11195))) (q (q (ReplayFast.packedGroup 6 0x2ece0c58b2a8ccb19942f88c70950316dc4b8466591ea19945408979176622ec1d081b9121e0e3c44d4bb3950225e41c583a1121d199647a86650dcd2c9e1df833711b10b6e578894d00ae056c09387eb00e201ac18082da8ccb2a044bc894b124a18bc4b78c770cb6193c32c889b12e62bc4165850f0742243c388896d074e0ea43324af1929a10ea540c6f90dee1bd4487896d185625ca516ca5511811dc65168770831300cc0c480f892bb195432f895c945b193c32c895d92ba10ea3b8c99712ae2bc2334c655198908563578ade822f229432788a080b728ac08b882300b623ac10a809f016602b44578cc31766233210ac82300b623ac37c89050e1e23fc38888f9042a208c4578c1111e2333c33482c315fd19a64758669071e2c1c0f5888e8d13202459a46698bee23c447686690cda1a22334c5f7199e320c334468995961a2a10ac8eb07161c4447c8c830e1e23fc2fb8ccf042a1b9c165888f0cb623ea10ac8eb071608541568241119a078c1adc33706450856475838b0e1e23fc38888f90df2241447888ed0cd1016e411821500b622bc05983ad11e223b45cb8b07060e0c240f7877080b7208c02d8395072e223c503884880b7208c10a835b013e02b405180b1065221240ae868911fe027c194805b0dcd233e5c0824080b723c447686530caa193c02d820b00ea07243b8c9d518b51a260f188f111da17dc1698241048e0ab41d280330e9e1cac0e487fa86b70d6c47f86e70c9e23ea1adc6e907621adc34187230b3617dc1d688f115960e8c16986910d161f64335835a875b00cc1d6435b874a0b4c62d873b0f021f042428039181e09140e5821c842b208c48286f70dea23e461588fe822f28ac08b835b104a0854344881f037220741c78a808d13027c412838b1766208210ac2150d12278c40f4689904a1c44419870f107217dc641838b0d120b2c540881c8d130e2c1d483a71056209c334cacb0ccb1a4461384830e9d0ee60eb832c86b70e8410a42db83fa2c5421d42978f1a1dc210ac82b104e20fc37c86f70dea2094419883905a60e7c5a08819042a027c14b881f13a602a405d839d076a079c395819b0e9d0a5e1cb86e70652057431781e3009a0a5c146881c842b209416985f7168220641cf882b104e278c641881f042a0e5c373862f06b62b8c348868b08fa0b6c1b382af0e9e1cd43db87810cca08721b3c241002609121adc1c90fdd0b6e39589d50e9e19a459a421593c6207c24e8215095a18bc29986e7072e206210ac5f705a61a4424e84ad0b420ed208bca2b164e045c04f80ad014602c41ad821507720d9c16d83a10d11161e44f820913110d9e04f85f706ce00cc16a8cd087730e8466143678d560e9c3668ca5013e0e841b38bb3119d0d9e48383670e560ea43a74367839228ba10ac7c718c617dc51682d3073e0d9c1cb815d0dce0ca410a829708c601d402d436790b21bdc43242158dce0ca431781e30d221a2c607824108d20abc3a7874d00ce1eec3f38485083e108c39582150b0d0d6e05880a3015a027c2cd835b07420d9c04f80ad19860ee435b86e90f9b1c8c373864f12290ee63878bb311c50d9e66186ab0d9a3294374859b0d6e1a0c2fb8723176623441dc8033032e0b542418247048a16a434785ab039615dc333836687731b346618bb311a20e9c65283a9108e1d3c0ac87690e56045418588df196232bc64e888d06ca32f4104865b04aa0ee414d435b815a027c1ad8cbf19861b9c66982cb0f99334e6618cd30df2326664c88aa99a7212c1948891052e05723e6c0ad06b6330c04f87cc99a3091c663c1e30651330e1c5839710951f3637387cd0df2267437c832904021f6a64cca8d0fb52ece19b83248f9b18bc425832902ba078c0268297051a22421adc0ad013e066461583b5058e1f3419487cd0dce0d6c5d986f511490d6e104829702ba216a08bcb271456045c1ad80331822318c51683ad832a03e21adc3ad0f8e318c1ad8a2c98c71be43888992945b28b448f47c78e5226ac38689928e531bdc37a898c86b717dc169839f06b61086234846f0d1d0d6e2fb82d3192a1ca4210878d0d4e1a8c24c849d0f8e0d6a3ecc441087e12ca3e3c18b073a1d3c14987690ec6046406d836501ea00b439581cd03a209021adc0f3073a0d6c66347298e5217dc596818b0fb2126c3e384b3073a0b4c2fb8ca10e9a0a4c6618763198e2c423ecc18b192a12b425787c70da20b4c650839d0e9a1d3c6618039181e09140e58c990e551f361ca839710851f1e2a287cd073a0a4a394c5f70d421a7434f86ad095a1e34596818b05a60e743a680670f8e1f643f38545085a144c2c383650d161a3c394827f0c850eb66318ccf0759331632d899698c7318c586c19919910eb61d6869f0f1a12bc3578b0d03322c941ce8cc4998316142d44b0d875a1a7c3c684af0d5a1abc65f85f7161a32841e582c319892c362fb8cd1161a0b0c6604b0d8e9a282c3cf83cd00722c32668c5f7190632543db8ae90e9e1e7c65483cc875b0eb4667c185199b05a40794ccb9722330a51ec30b0d510eb61d6839d0332332407c802d164a2cc46158a3c999311a423685a8947b06646418c950e9a1d3c14987350f761f4c3b18cc70f1a28f436787b6998f126424e80da947b320c64a878d090e16a42c286a901aa0c2c4ea47af879a) (ReplayFast.packedGroup 6 0xf8a17cc2b705f133ce56a87f085f3077413942e585f20b92678c20306f60c8a677c343065d07d60f781f499db04dc09e816700a21d1c3a747578baa174c10b875707c533ae06184ba99d30f6425b4afd86820cb4197822b15f9275e19d833081af035c06a89d699cf0f4c25e4c458d663112671c4b319060f2450e4ce1815a062c5924cdb8c721b62660c60f0a0230fa65cc717131531f619e832698c70b4c502477d986e0b9e0fe8a50817f02fc2f8877d05cd30e629f8ba4985b1cec31e86350a521ee23bec0bf0be231c406980bf0efa17c42fb8be30e3215a45d5477d81a602fc2f885f70ef92c9e2db894d8b762ec23bec94d170505860b0816b0b49128e25186a88ef3237c3b5c5bb0fd91d563aa89548ebb213450e47558b761f0a218c6a7093a1daa05fc0bf047110b61638ac485e30e8c1d28a1c84bb0ac450e423991f616ec3fd40bf817e28ea0d0c531174902fe06980bf034224944a588bb04720c1436381b913c60c5453a86d9014202bc0f3844d001227543c48b350a260d94155825c85931ab45404239860a2494363842d0472243c16489730e321c0c4b689790d56071c4f183150c42028405781e70dde1aa44e585790ea908e64a58925047225b4178843112e50bc636382c98c621b6211cc30503320c5c1da80a1015e0b44160839f062a07d63a781ed83ce1caa0d0c6c703422af436d88c50a6222fc38c8701187222c20d0c6c719ba068455e86d90db622cc45b86310a6214a445f87b90e0a232c0fa80a3016207b20fac3a70f6e08e466041ed916632e44e541a1957a1de445840bf81a61b1c18881a103da24944a5897303ea1c64381896d12f21aac1d489cd0db6113429c852510aa0e243be87b90eba0bc444d83a70e7600cc6088197059203dc1238095003a02fa178c38905e22c9a3bec6c70c6a188444d86ef0af21df44b541f592962494363890f073a0e7c65086d90db61cec22681f50f7214944b684318e0230b20fac90f0d8e1b6431786db0c6a226c1d0896f041225e4380896d0a72066442a83b507260af4194829b11b2027c07987eb01a231f20f6c6c718c6273436d853f0a62113429481f503da0e24218885e83db338c66d87190e0625444948859132607b43dc4cdb925e256c42f898d0f721c144d581ed83da027c05180b102b2272c08a830b04b20d920fac63503ea336c38c8ce099b707d466d47df8c8210bc3ef47b58f6a2622671cce10e32336e4cb8cdb11c533864c48cdb11b9318e4a68a6c861b0d940b3811883db10bc3ef87b9198200cc07c80f5010232fc123864104fe07b44e5830d18c533061d483a71455253636386db0a622532650c2d116d706541da494d87422532554c85f07262292533c8590726227a4a6c2db0f6a25342dd87da929b1c04403c5bb14a11ed62dd87fe85b7265c4c487011339068606982db0342243c36386d90c72226c4b7838719b623623bec807129a236419b8775877e2ad45a942c38f6a150a0d0c6c719ba1b6436d86390c6214fc29885290342027c1618a6703ea336c55442c3922a216c45081f516d605720d0cce114ce33040fa8cdb11aa06820fac389070e210a0d0cc9515d21e7c3dc8767062233840fa82c3034200040168ca101ea29740b080da83431df43ba8c950342272a161ccdb03921fb20fac2d505850686002849d03ea12bc0d083cd05aa303a660cb2501e603e4671895119821c14672c5b71645338e0168c950f722ba43b3879f079a12bc52e849d02d2036a670cc95122a25544c487b70e0a26741d383a904ae08e601982d501f232fc12280830d1e19ac11c4b6b96d6337e19b88de96d72dac14a83be99bb14ec549c6370dad068616181a11526058458842c38586058c6534cdb866e0c8c66cc2090402290266bc46908da168a554c09f155133064a88ca50e0a259a649c3c5078212aa554c32904122232549cca107990b6e18887791296249416983b10d061b1c1cf8a05076a25bc42a8195073a1b643a7862f0c7218dc31887b71136143c1c985b905b51de616986c7073e0ed40ca839d0db21b6c31c86370c6214a42108a2b016203bc122824703961cd43bc81f49457325450e49f3912e224c50e425792aa24ac50e40d39456016c43680d3110e27cc437870f04ad27ce44382570dea324a12bca931105034e43c888701a61c3c37a8c9310dd034e40d80d310de221c12b8abd10d1095e1c5886b066e0c8c55487d481a7220c40d8887157a21a4069809f015a028c0588841072e325c0ae832910ce01340f182cf073e0ed4142819504ae09644f440d39106221c1d088890dee21f40cc80d315c60e7c1ce819901f22cc4641887110ea0a4c39d87d3198a27cc017847f0b52161424c80d5147b28f44f44ae385ae0ed24f9c73513f21d84000801514ba036a069c39d033203e46418abd10d221c443a87f30d3e1abc2578c3b002a21041cb86e70c5e2b8c6608cb701a616a423f803d0e7e27cc0064cc1802a27e414983fb0fa6330258cc02d163133560ca873498db31b407b4cd3850e33461428451009d331635186cf0da21e343dc4cc38be2300265fc2470396091265ec21d048932be02b8464993b078c1234c6d98da0912631c09b06c9034e05180d301e5309e19b832c80b7016c6484b43970209124b2cb43090919964b2843a80b728ac02d8665105d)) (q (ReplayFast.packedGroup 6 0x2a5e35988bc89270d0c196426986922c2a0ffc1db07022a941348a9703fe0a84688899a83ff07fc24982a09cef231416988689ceb21f4169898c9cdf1a0c737887e952f2a9454b4e739232242448f8e07122d344632f8d10952f015c54b4e5f90e621ec72f88809ce30e0456a4e6f932e17e449f4e6d87a2158c25b4e6b914e1bf44554e698d3a1b62733c91f0dfa244a732c8e90dfa2372731c8330dfa20fa730c9af131e1c044d34b738df6265a01bc03716e5397e4418e071111286e21a8a1a9cbb0ed418d831505a2316c72dc0b510112a961c081211549396627d89b69caf02cc2564e558146301a729cc770dce196446b427f860a0d9418a827f0db139460f888089c9f0fb426d4e479c8e0ca2726c34b0649392e15886ee9c93237c723c2010fd939160f087ec9c8707643f64e4182420daa71fc62906d138f6149876301b5283626d8cfb004a153450683709007200c1b44e3b867a38e65508af69c6f03046f54db98c2a29ba2b5c1ef03ce27520cfc56b033d191e32b86470cc933de1a3888688630f1467b4303893610c217ec2fd00da0c0a6a2c2d71a8932ae64a8caa973b11a45ce4ce39b72338a2c1c46d0b0536866648da088631a8c2184c1388da304a696c46d1a5919b6237866c9ab311b46ac414d88da0532654c5f9195138d635986ee9c671ad42e9457f8d9615fa718c38119e51d76428875c80b708cc02d4e2f868a2c6a6cac6571b291df61c9877c9c5b0d1c6b54e2b868e2802658c6cb196130263348c089c53031c3f5495d81821fba334c64d12b9045e33481169133226421d496192c210ea127c027049d0fbe01483ee87db00a41f64e27876a0e740cd87349c4b07741174e238bda0b4c12046d18da21aa2710c0110eb1387e18b8315016a07b24b4c969087502f600e80bc9c3b22d470388bc9c3724fc703897c973b1a1c5ce4e1996361f6a70bc7650fb538561f085d29c272c6c5274e118442293a707c2110ba934062e284b6984b0fc42728d01184a12da680c4e51886340425b4e0d804a00a426d429d96361f8213ac27505390fae01483ea9c172c6c5d84e099b1e1394308860707da34d667d8d351885381e2f5866b1b5d381624085a89c072c6c3f74e018d821bba6ffcd0b0fc137f62db83da9443288425e42ff8a721b7a047c24b011e0bfa6fdc6b50bad37e617589229bef0cb4535c02714d537d60f489d49be718e40e34df182e2039224bc457092d37be3b287fe9b8337041964ded83f229026f5c37d064937a6056853f0959379e1bf8de5874208e26f1c37f06d5378642383971bbf0c8c6eec1f90fd9376e68587f09b7b36f41964dd99322375e383898c9bab26a437989aa9ba725dc38389729ba32444167889c9b9f243c167889a9b9b245c16788a29b972a8c5174dc99b921c5438589a89b932464383891c9b8f245438a89969b8b07e43f84dc3921e1c544b94dc184421fa26dfc323064e0df40654dbb9b761afa6dec2210fe136ee28087209b730f141e084b09b6f010c1294b9d973a1a14313490186fe0e2c48083a1123505d60ba80e4805f02bc01780f8849f17741f6408f8496023c1274db5817202ac4174db38d822e226d8c02515ed214e429843a9b5f0f8435985d293ff25844ff4af392c22bca6d6c7c50019149e29385770b4936ae36486a89b53078c2ea82110491369e06f84e709b5369629c80ab173d359e2968d66971b14cc5c64da380fa2c0a6d0c2a70b561694042816d0e69367e3c087349b3b20246cc4d9b844a0d141964d99814a0c5a6cbc5670ca61b9a6c9c1b31b2523ce47989be9b2b0bb458a4d93834a01ca6c8c07f00f616a26c7c4e50d7d36360f48d508397072c18a4d8b89ca12ea6c4c6c30c6a1b62683cd070645361e3378a1c92a70b5c31b89529aab1a746aa4d8587c213426c1c7d10911360629285350f6d355618b8d550db535fe2ac89b69afb14c42d24d7b89ca038a6bcc51908e935de1f08bc09aeb028c058872a9433031c50c4d73818612e26b8c5250dbd35be1018b5e9adb184435f4d6b8c0e1afa6b4c5251acf1b1436d4d658c6e1b7a6b1c6db0db211346b0c5251669357e0cd8a1c9abb17fc35f4d5b85a2346a6acc57b0aea28726abc0ab0635355604f8a4c9aa70c6c18a80af101135463a787350e56202405083169a9f14c439c4d4d8422176a6a5c24519420ed415681831605352658b83308aff15fc359866b0ddd351e30d8a6e9a8718c46a14d45858a254c50e8d438d861b62336c66d0cce2872580c31b16020c5a6a0c0b316c92b3623f85eb159934fe0c689ee9a7b11ec50e4d3b89de1cda04ac09501b134e63b080d89a6f180435f4d35886614646744d33988e0912698cca118b534be2ce86da9a5b15e42bd8b029a5708a419a4d2988fe16a2071c4db01c61352693c65f0dcd038e0bc80e29a4b19ac2e94d238e9a1d140274d198d923462690c4990995347e1fa85d29a3b027406c4d1b83360ed268cc6cb1439345e36586ee973b120c5ce4d158d4e1332689c47f0bf21a3a572cae5111d3446326843a9a1f08041914d0d83322c92685c339163534260c680f2896b172c25a86be9a0f07e43fd4d05867a1b941924d0385a6303a510ca210975340621983d899ff233436388e699fb06645b44cfb89ca135267cc34f19e133de34f8499093a175c3958cf58f4e) (q (ReplayFast.packedGroup 6 0x3bc453784a516721b4c5a386ff0df61bf47848e66968f2ce436989930e2e1c4c5a38dba96733c8459c89b094df1adc2498a2914de183c7948f2b8dfa2622790c6f30dfa2642778c69f1e5602cc5b28f2b094a124c60286f30df6375437f8f2112393016249888913623bc46024f2b82d63cac79686b90c1e185479486ff122a3cbe369859b1aaa3c1a796c6d30b3605ac2498a6f12f21bfc37d8f07121d3cae2498f0f14de183c79486f313353ca6249899c9e1f25e4379897697d33c3c5f44f278b7a2bc25c0cb81047d3c960f582c7048d3c8e4b886b512d51926324865908753c86341859b1e0d3c7e26d802513b53c7648886b5122d09d649182749e373c3c5f34f19819212f278bc99f0d6a260278ac8810d6a21ea789c98b0d6a25ea788c97d0d6a2652786cf0d13093c3e35a88da9e1b1ad44d14f0592f61ad42b84f0197a23124433416b937e1bf40b5834711ba3c044df86f302d60d1c7828d4f11b13c163508f049e1739c43f64f019e0226fc379816b068e239a0b5c9bf0dfa1bec37f86f302d63c247864f079e0e3c2a786c4930d3e399c48e8d41121d3c26784887d1e17221c6a788789e131a847838b9712d93c1e07483110d423c146158e7e9e0b2e5c4bb416b8d7a26fc37f86f302d6355448e4f039ce21f520b5c9bf02d61bcc4438f018d7a35520b5c9bf0dfa05ac3da4d558d4235520b5c9bf0df605ac77fcc2b132d05ae4df86fb0d7a1bcc34e86a1062e0c5404f80af0142079c673816b158a0b4c2db899f0d6a26046c58efd8a421b6a0b5c199126626a44a3873100721d8c07b8eb1099205ac06d4b7d930e1ad45be4d8d83e2363277dc3990aca1b9c25b865f07b13bce2498ef3123d3be634e8b888b8b13ac2ac84b70b8a267277bc559136d26fe2498b7a900b20144df42e3900a0b8a688c8051a21278640289e083ff20140ff4d93900a364a57ec80515f90b9640282e48eeb20143ba4b53900a2d4a21dc805087520b6402882c85df20141774b8f900a2e3a170c80505c106a640281a8956320145584073900a01ca779cc6313553bc624987090e0e264c61589aa824f05540ae851b024d3b7e5fd800c98e32e8c6d64c4381662cc2249c4931dbd1ec62a7856112c1124e60686b109261ec4359897f09ca3bb2249ce2b09261ec4359887b09ca28fc43c467f857219fa3d8c7b1181b1ac45f447b18d62124c3d88493181a309630385ff10fd30362498ecd17d928361a38d468f6322044ca83471ad9124e3558ee1181a1ec46e38c0d0d62265460688df046603a46388c0d141a1ec448a8c431de20fc473786e90e2e0d0c6c78989092611fc11c8ab30dd23092778cef111a60fa46bd4ef18686308c49f4c438d6630344be4a0d9de23034779449389ca124c2ee8a0c981b1ac43558c43181932e605089ca936f138c4db4c438f621ac45d08c710d661ac43748cb90e2e0d0c2db897f09ca363c61e83ed19f6310c28c8d0099731ac43598c7101d2238446d871711ba35ec38a83df07d2238c56388d298e31ac476f8ef11dea25c465c8c710e16268a77aca3f18dd3bce385899a9de31ec43588b8298e314c46384eef9ce2293a529c09b0232294c06d4eeb8452293a3d8c6ab0f623b863588c189807311c11f47b198061acc35887b107e23b844bf898b07da13ac26d802513b61ac44ca4ee18b6e3bac35980e9174a14847704d7f8e26265a3d8cc030d661ac43d8897f131625046bf8eed947e25c26bfc4eb0e26267c63189951afe21723d8c6b31dd2300c5d486a10f621c4c4a18c63109e28fc49c85591b1636c604f83168f6336c43d84eeb8d62300460186b11dbe3bac384898a9dd7300c3848ba89dd316dc4be4ee78d623032772c0d101ed3b863508ee1062d3b8e5d285211cb1300e0cc8c0307693b7e35886ab183133f608b88a90ca226a2601ccfd18063b5435986b10d5603a411d8edf013e306477085b712fe362c4b84ee1813e3a046c5897c9dbf066407c4cfd9daa2b1411d8cfc98e31a7c72b4c038d3e14846018e5718e1300e3508c0298e3148476e86b1180231c42b28af49dbb1a7436d4edb8e0e217a76cc97510c215944d64ed78b4a11042d44ed58d420c52769c97710c6158c2a886649da315942a7856110a531fe4d688a718fe269a767c5bf09c62eec53c4ecd868e1afa765c3830dcd3ad61cb8eb49d9306645954ec7960e1a9c0e784af00423544762c2d716d53b0e0cd8ae29d830cfc1964ebf87c2132a75ec6c719b53aee1c98eb49d7318dc2a086de973307345cc4eb78af22b7a72dce5b0635367e6cf821c9d6b030474f4eb38d463212758c1991a513abe2b58b348b9303141a88a170b920c9a756c5791421082e0ed820a9d57181451c422d83ba08b2754c18d16d93a9e06884d092af19bc3ef4805900a276c4ab4ea59aea1d3a751c6ed0ba53a8619d83269d3f0cec1924e9d810a287274dc37f06493a6662d82cd1a3500c601882469d2f08245c34e9583361cea749c33b1c6d3a460ef822e99e30ce46784e8f859a2872746c2c703d60a1a745c5670dce196448a4e839d0e3a0a744c55314113a1e1c281e106d13a1627988349c37386c4ca4e838b76266a640c889110232044414e8192de02cc41a4e7f92e6231441c8d4f131939f618d8e7b8176202273cc0ed04892c2e01c8244954b08a469580fb0659) (ReplayFast.packedGroup 6 0x2f6226acdbb09aa2654358899c89ab36ec26a8e651c2636ec760c97d0d662672732c0491069384e27980df0d7e384c26d4e4f9b4e384e2ee82689bf32e4c5584dbb89aa01242db8a3f16fa367e27980df187a393a5becb7d0d621acc4bf4a3f907e1ac441b44d580920d2441f84938d622a12201c1ff0fdd061632f85670dcd012651f8d9f0d5a265451f8d9f0d5a0614249804908063b642c580e906221a8426a8b9712e1135627084d507da2e9e1e98dba94f3187c50e4a539bf22ac251fcef514f23b740c284e11cc9100e59189ae830b100c35681851dda28fc0c28c6e937f154c2b388d68daf059452944038092061420144d38dea269a13ac5530ace25820c2cec1030a1ab44ca81851d821ab426989bf0dae3b040c286ad137e134c4c586f91346012476c8ba71282256449684c10d3a1a845ee847f062e027c36d8d430a4209d46b141858092134c0c288e5067e384a76cced90d5a1abc4bf4ed993061ad44d04ec189a62ee40c282251d81134e6cf86ad1706367c35684d3129b25344ca4db18b720f525d3c4e307a636c2269cbb9137e3b6433c81850c063bdc1128ecf0bca16dc5d3809f1442134c19a4ed99b3e3b6477bcd9f1dbb1abc7744ed99752066435085b71d9e0c5c1da80af014206141198493132e0a9c0cc8cc90d5e0b5c76c816d05261f4c3b1858501b6144407b8b3713f13b66694893e99cb33944cb4e6d824210ea672c5f5127d32a63118364951f088c03942c989c639b20c2c18500922a3a13ac4bf0f520f1c1f38400830b09d40c2870505923ca25d0c5bd16451e4627083d5096d0b2613a81850e0a0b220c2ca3f03090b266728d9e830b367c0c282c912dd06160c28d9f0d5a26540c285718b7e1f820c2cd9f0d5a15c44df8d9f0d5a09d40c285b70daf1c0c4cf43d587aa10ea0c2cd9f0dae1abc35685b712fe06145d089408daf26fc36b899b0df209d236bc9bf1b3e09d435686f9183d061601c85fb0d5e1ab434e847f19522b1c20383e7078e1e9c3c88185013e02bc25f83cf0a42112436b418598222c940c28a0a9b3f01244cc8049186930161ea865d0b9509d660286ad152230143568b830d422e5c6028275137e367c76c87011db93bce2db83ec9dbb1abc4c0897309c2355276ccd9f04ea39fc4df4ea98d5e25f273fc6f71cd31c044d44d9f980a1ab435082d30bee10841da831719420c540b180ef03ce09141568d9e9b773bdc78c4a8184520cb213acdbb04ea1a845408b9712dd2a0635686a1172e2a02733c5670aa63c9a6ddc2750092100e51f897484eb01245478403122a100c60282751b762622732c5bf1c1338340064dbb8d4206646dd8ba7015e24fc01c83b505a20b0418a80f71992079c0b4892b1aa136ee357899b12fa2e862718d548807301435682750ae21ab45d086ad033236ec2db89a312823b7429086af0d5a1a842fd8039076a0c5c16882c1013e12fc07b83c702d2282c2014dbb8d5e1ab41e985b7134625fc2718db1936e12f4290809f173d30160248999009203a4188835f11ca2a844ed4ae19b6212f213ac04904ea2a3e442887f0d5a2a3a13acae104ea30143568994980b01244cc427595c209d44df84a5180a1ab448b898b18561bd44cf4c058da6012448d898f128a268401c85f31d523c944308ed918ce229a570c5b7131226fc2db89150dea3bfa53cc049182d09d613a8c050d5a29e448b898b132a066427183d3136e12f4290809f15c129e613a84e301d20c4453c80d11b7624544c4819901e6027c0558a9910b536ee27183d3136e12f46a0c5650191301613a8049133226dc2b0854f0b72258213ac27514df1ab435784c99dd225fa13ac04904a7260c35a8c1882d7181449f41439326157c43240498286124c0248e64828738246a7804911b2012446f816b099201246b684e51e350126264816b14de012437f814280931adc24986a1180a399c7048c051a9e25bc60284c901d229bc7048d4f02d61bec37e83111cfe31bc7918d3b0c2239a431786390b76226c1028ba7015616e442a8b71158a0af41298049011209d2602cc050d7235547044c05980a1ad40b584c91b1e3702602c16b09922d1e5008e0a94df3824264816b09261a7c537891f0e2e2d1c6028d4112f1301640b8d4718092df65be89a494df124c3508dbb092613240b58ef31356185c5374ef3892613240b58e0907621b4c341872109ee35b44ce4e098926382451f8f0e9c13124c70488e90de6239a704c49302d6132470486f31b793bc61538d509c13351c59c859b102e301670489870d6a28044d24b478e2e1bfc4c945c59aba2622264c6b709261a842648b470b8a1bf46028e67972e28a2602c98902d630146c78f048b8b2d1c0b584930d4222244c987170e263bcc432899d0b8a36ee5cb89788b8b13dc35f8d5d134a1ad42e28986968f13246a78b470dfe1bec2648dbb0d723cbc6aa890e9b772d1c37f816b1b76243c6c789150b6e3c726ddc4c9168e1bec6dd887f02d62d1c26486d30b361bec7838d8f0b6e3c526ddc16b0da6166c7838d8f18562f8478b4b478992124c5a38d4f12f12d1e5a38c058d7235525bec6b5130d2d1e249816b14df363c5be44c994de124c59c859b180a1bcc37f86fb123a221c4a38dd5033200e475885730992261478384e51dca1362264c039099203da537c16b0926))))) (q (q (q (ReplayFast.packedGroup 6 0x6844434e6f8b6e39ba742ce31115139964bb8579065e36ee0688ade9aab39c43f44c7f83d60b1c1d183b5074a066c39a8c7990120c52591cb2312e91ec645389ad076a0b4c5b787b118fd2f4e0c98b5095e728444ba4a098aca1c8c4fb86e70b2e28245794bc79646218405c8533074208e45d289ad07062cbe62f88a69647068477a89ac961f2b9c4fb807295cf08ac19a4a9783f2293a537cc3f0c021c82408c5510ac622e2350c765149d12a64bc86b312d50f263ed86b30fd107b663c89ae82d7012454b88ca809307b40b586ad0792262c5918049106e1adc76c8bc711c10f260b586b703da3b6435688e1009220dc06f881102d61ab40f686b71db2012441b88e107920d1406f8a6317610f260b586ad03da26540b586ad03da245c25489710792267c3508d7313451a860f6816b0dea2c8a1e4c1ed02d61ab41e48971095226521e4c1ed02d61ab444085f705a61adc76c88e1009220dc06f8959125a2d0442e83c911fa0cd45fd8211048207ac4518e71156201b411744a982d61ab40f68049106e1adc76c84e707cf38344ed41ed977236ec74280df1aaa07b2198c79d1b4d07b65f68bb91b7607b45e98e8483db05ac19886af0d5a012434e86a115ce29bc1f3859b09da1384274882b104e20bc41485fb0dee07b441e43e797ae29bc5738b0f0b6e262473284e71e3907b618b80a9062a07b436c86db0ad61e9c3de844d0a5212a459783e708022b742384df9965a3b0c78c8d43030e0972624cec314392c3e2db8a6f15ce1a8473284e7062e0c546248955125626244b780b9015207b417d856b073237e447d8ad50fc12bbe56a87ee95cf2b9c6dd85b711be0cc45778e8494df29bc0b54ae797ae2c3c57385b7131235cc4cd4b0f95ce16dc5874ca9823a01ca587c9890d420c5c05d80a9062a27b40f38955125627543958df90172216c36988a111f607fc3f04ae79d0a16dc6dd8ea911be262434e8ae712de2c3c17d8b8913352c3e09480df161e012434e86a10186383418b899b062a27b436c86db189207bc0f385210a4a14d44aa892b0eb217fc3ef8097195223ea587c16b0d5e1ab43508b0f127d3aa674285b71b76237c4c480df0d423aa417d8193062e027c4b78ed589b215cc760c4bb0a421692754cab912dd3a162db8ea902d52f6e0ff87e8961f0b4c18b83b5013e05f40c3819b1a26042c158802b14162c3a1e4c39f073a3b0c0f6874e866305ac3558bda824f014c09342698ad60f2459a416b809209a441d816b06623b645e988e49b6336c44534e118b221bc26d8ceef10c10cc61348c16836f037c26d85e10661069e0db81a700e509a60b580490dfe09a451f8b7d17a63c521a1c9b10d62268a134c04902d61bfc2db82691d0a3b02134c16b1b6216dc02483430d7e308c73288df01be136c12782689b631bfc2db8ec097d3264c359897a95c326c4359898486870d541a1882084a7139c55c416b84a605ac47244d59ada237a180c1ad00e5094e0b584d504a62fa4570830107da1bcc47388df0dfa237477c88471b6235cc46c4db189e633ec0618db096931bec37e898c860305ac5dc406996922c54132830100d20032570c4d502d6094c5f484f315c2237a6b9c69d04c52b8634e86fd0de623744738ae104c6236213ac5b70ae1094e024882082d701240b5883b04ea0d1412980df1c220cc24e2c2e5138935561128345066133761a28f1293fb15946b9427582d6246c024883b09aa337406f89fd04ea26b4024883b0d3a355436d4e639ce20cd41c08aad045d37e61ce839f0e9e367e1688e268c970bcc0d6864a84eb266444286f7131e1bd44d38ed503d6229c169865b168221841cc86e70b7209d24fec9fd131d3556298897509ce3b9a66ec16b04a52cbe34e8d4319ba2cd22ffc3811bf105ae26a816b0bfe3c1c37985ff0dd2012441e8e63165e184441a4b2f80921a741a38d8f1aa917fe71580490bfe0d1c59786b91e22367c789caa105dd367e01f81fb0fd21ad45d841fb844207ea597ce2b068e35b4788416b89aa1bf426a816b165e367c7328f0d81be0d241974d9f965e3c341a48d9e9e1b1bcc5978049106620f4024869d1e1a13946aa4f0d80921a743508f0d07da0c5c04f8d5519f636c625e85911b613c36024869d15c23556131882e95c31a841e98ae0965f1bcc7868f13009217fc1a48f230d723c4c34e8d55165d3c8e02485ff0d3a2854597c2631e4517fe41886b5106d13166ae891482d705ac26285ff1cca177627985dc898b05ac2db8e6506922cba0f6c6a1062e0c5400e80a903d905ae79385ff02d62452203c52119d505ae79385ff1e5239941a48f2112fa21fc35c86010bfe179c0b58989132e1a743508f2f03de266c4aa892b0db218dc3188317013e101c252869d079e1e8c6b1440788fe100420384c50056044c0be8d289e5f0b4c5a08247076a00ac0be81130186216a794c6f309a901060208f289e5b01040394f29835a044a793c4d50de616dc7328349142a3c864c48f1d93361a7478dc26312dd3c661698d1289ab135478bcbb91e2b23a435888e09e1f23a435988da9e1314147824f0789e63c1606f84db1d9a181e303861b07d93bde2d8869a9dcf148429c84bb0186218226ac4d513323b9c4d74ef5870a37922eec2690bba2cca776c3ed1665393e7278d8e9dbb0d245ec4dbb8092) (ReplayFast.packedGroup 6 0x37c068827504ba18a4465893512ce22244d2898710ca2e346cc8b4112f20b4416084fd12923d941f087350af61342314c25d00a6037c06882750c52220443d8f070af213f46c288728c53014c06f80d104ea18a413a805301be09742cb80dd004a03440748f851e960e0c556807300ea192a7c2c4a509fa3eb47d3464b9f2a15e42688215078611ac42a83a51ed9165e0748f97094a13f45e78f9884bb2dec02980dd01be034435b825d10f63cdc2bc8385042a165a12ec05301be034413a825d0c53230c45e857909a208541f088bb09fa22d212ec05301be0094068825d0c96014c06f86b70ff618a2325c6b70a12192c1d088f717fa085447a464b8d6e2ac4325872284bb03a47c9825d1f1a3cfa12ec129070a005c1d283a306d209547c28f771139014e13a8053117e264c4a8892910fa09747c8c8591efb36647b28f6787463d9a7a2c2c703d62d441d183a51b3f091c03dc07b033d09764c983a111f208be1c281079f0208ba029c27504ba232c49a896711122694029886503262e346cc8f65076a25e416882c109ce13f439a8987129215ec0b48d8480a709744658967111209d44d28f45115624d435b8f9112f2014c48289e313a60e7c1ce80a90ad6367c39a40538732205c5588a9d17be0cbc0d680530242041c0ae856712d13d162f882c7037207ac5a88241030e066c10b8b029e6b3dfc11746298d6e03a431484fd0aca3e3c79a46298d6e3e341d08f3f11ee23d41cc8f451f0509767be82750c523ec4440887510e2210443d8f07032615e427e8bcf10e63dac6d783a513763b5c337825c9f6318a47be827501d23e7c25284fd179e3e9c2bc83a507463eb445988b7118622d44228daf07c23dac0c9866f172a1cec7d7ced70f713eb62bc83a501d23eb40c98d99168233241688c5b1eda1d841e180d909a13eb62bc80e910ba21344278fab87c21d642654fa990ba0f844274fa7917a253c49388571b322d047b4cf651ed13e661d28fa31f323e9c16381eb13da2d0418d8247060e0c244268e209f4f15e44498843112a225c7d2cf6b1ed93e8e42b8bd311393e860c983b5074a0b447b64f9f9f2e3d2c7cec38315aa08ba7cbcf9710aa3e6e5e9889a9f2f3e542bc8f59042a11ac7cb8f9991162f4c4224f97971a3e244214f95917a215c5c6896a8c533df435b827501d218a427e8f911f262204434887510e621ec43383e10af23e242684f9389fa1adc3fd8f349f2315947c7c3991ccd3cd679a8f388ff715941c286e70c5e1c8c32a8d970c8a2a741b4812104aa226474688b88c5318a41d0833503be1fea7c6c3a1115e23c45fe88f711ea3e2410a46299f0218a27c5cd1905261e343b18094802f0e1400b88ba8c5318a43ea4f89874a02743b08e989f0f0b341da4f2d86560adc1b447c580463cb2314c2751efa1adc2848629070a27dc55686b7153a2f7c09087c50c5e195432d866914ae0b4c345866b17611f1637385670e461f1432580728c533df41c286b701d22a741b481211f0e22ec45e8f830a421b9c39186290ca622e27c3c3851f0e005e00b889a9f0f0e8c1d2838506d209540948a411f0b07ac1638b5113da3a3418d828503361a9405d8451194a348a7c1ccd7074a15e459f82150b4a02540cd876118b53df67be81df06693e061c28f7f866a07741b44f7d89ce3df47bf4f4b874222bc7a588f49eff1f945258b8d0fd53df613a8f7d07421fea7bec385045f0cd41b482b7045d3dee6b38d8916a21ee40bf818f0e753de61ca8b5111553dde2bc82149eeb261475b89769ee73d3442a4f478d6e14244a48b4d0bf60c9c1c981e31e8e22aa77acef5110d3dc619d8bbc9edf0cec71c4bcb8a662f2a7b6cd991eca387c72587349ed706447024e1f9b321a9435183171c3e13343af80948eb31a9c2508317062a07bc0f387589ecf3d9c1da8f6985a2316a7b3c17f031e1cd27b2c56b1cb536661848d989ec70e0c51b4c3383d627b46c4831b060e0c246194f61817627527afc89f1ebb39c43ff4f5b8b4a3b5c29187b69a3b1b241d28d1d0d5131265968ed70b520b445a247ab874a1eac4b5894b124a25dc2bc83a3174a071c70082b38a4a14d43108c4905651eae0d089850af23d6410a83e50f56027604a80d9013a0c5a73ec3a307e2061c0cd8c1d1eb2355473e4f598af2348273ec9271cf930762358c1c9cfb253c44e873503d639f44f64f579e76226a7aac8cb1ea723246d988449ea3221c6d988409bf3149429a86211bf20aca7a7cb8d1e9b06844314e5b9cb60c527a5cb8d10ca3d261d088489e8f0b1c1204f458a42399a7a1c3a112053d060618b9317f62ac279dce710fd53cd679d8f3f03720b1c0f588ef1e6a17ec0184f3f8742223a79ec64f1339045e341811696eb0e8447a459790f2139c2b285970dce1c8c322865310ee04845ba401782520e8c16381eb13da0ed418d86a5030e066c652836904aa3a341428451002e348a733c6e70caa1c8a518ca311136399c5c94f3b915606e44824f39874222ba79bc3a110d93cd647688f118fe223a799ca4b13c61fea798c3a111f53cbe0d087f0952f2a5c1934eeb81be3bac4eb4f29864e3c9e1008a4e9e4706844cd4f1d930a25dc75688629e2724ec756884e9e2325f4756885a9e0f21ec43c8ef99d5a210277ac1a110f13b9e03a80729db3392c15986ee9d53)) (q (ReplayFast.packedGroup 6 0x13cc7c9405380a6379279fc03104ea3ec47dc8fbd1e7e26b44ba86c1018a3a7c7df8b891f193efe1be8de49e7f15e42608f9707460e947df84fd018a2f3c74f8f3f1f82064c5a889ef11520dec7a14fc18af2218c42e8851109e38045d283e10cde14d47e04f3f87420df41c9890311e223f44778f3f0d822e9436c83e11b1218f47e0c525006e28727dfc97112ee252c7008ba50cde14d42928d5b14393ef60188fb11f723eec4c2894f124e25ac06283a31d3e2e941d285350a4a14e464d8857072622727ddcfab00613ee619d8fb51f363a7c1ca837f16820b1c79f4f9b818a1fac5448f9a9f6b3ad417d49d786760c9419180c501fa1fac0eb89d69f6300c47d88fb5020615e419d8fb7967608527dacfb1006206847d589849f6300c475a8fb110c23ab419d8b2913053ec675a8fb10af208547d9839506fe2f4e79f8bd31e913ece06885791d6a0cec1918a110fca075c1954fb180a63eac1d088f69f570cec594405386760dfc192832301fa275c0eb8f70806309d401880531236247c48989171b9313cc28384ff122224244878e0703423722029c03104ea014c4c7898b0a0e24f4279897b07c213fc4b683491f55014e018827500a6231c46588c309e6141c27f8e1d11762314383867183422322029c03104ea014c33889af134a0d24279850709fe261c4a489791f5b0f847d5c32f1ccb03445e046719cca28cc33884f309fe3d3c43c897112ee24e41f08db310aa3bbc44d8f3b1bc919c65198975135a25146d988610ce23792777c57903d6132c35383149a373a9c19746719342139c4c188850be636bc338866f1262257c77788a7058e2e941d285350a4a346c50e4e659cca040a7d2c1a1134539962798f93069212940d08e649f2706844c24103834226b2029c03104ea03a402989af134a0d24279850709fe261c4a48979020608e418283e10932259c38389ab073a3b0c1cf82930ec60c5c04a84ce820731fc5c6886480a700c413a8053110a13cc28387071cbd014e369803104ea014c0818a331f1a3e4c27984ff1e9e25c449c8e071ba53e4e0c9897517a6379436987b1914e0e0c3d84f8d90c213fc42a4103820613cc2838f131f1a15e4508885d1c0e3b6a7c6cb8d10ad3d561c18bc682072e344304053806209d402981031bca28cc1c28f5506922f1a7aac385141214227a7c98309fe25aa081c053006209d42528f4f0a0e2c8c6f28275020e040c5e34f4f9bca12942848e25869231fe1c28bc786d20cb42cbc2b71c49014e018827509e6139c4ba8bc71bca037c083403184ea03a402980311162241c48f886f1226245c48e8db30342243c27384fd12223e34484425d9c9616942d1816301062fd2018c27504ba014c13a80311eaa165c49a8889136221940c98539168236647b28da08b2f3d447a78d3909fa2f3c2738f9701d23e9c2cb82771f2611bc63f89589f2715e41d28f931b662e940e385350a4a3e1442e4f938af2218c7d289469a7321546d989768063014c13a80e9006222dc46588c310d223242f88f93117a15e41d28f99117613f445a83e1099600dc26884a11a72316a7ccc5311f053e4e46484e7034222ea018c05304ea03a40188889110221d44388887074a1b040d0887909ce13f443d88730af231141f0866f09a2357e6b182698ec20272018c053025209d407482691abe00c449a8967134a261c4bc85f10eb213f44a483e10996133c01b857b013a1d8c149821705621762018c27500a609a46af812901d23d5c27e8bcf006211bc4ac894f18ff36bc49b403181d209d40948d5f1eae13f47cb803118fe25044bf89a30af237e60e38ba5074637e47004c7f84ee3e5c09480e918fe071c5d28535074214947c285791aaa2ff27c2c6c11c0232144ab4c7f9f2e26147c6894680633e5c7c2894111460b1c0f5803118fd3e161d283a31f2e3e4c7c24f9787860f14493857909953e4e5d285250a6a326c44e88951f1b15e47d54f85930a24cc45485790eb23e242664f5792e225dc4b5894b124a1b045d285790eb20e9462285350a4a13343378eaf8f6e1d7c04e4d5f9abe24d44b389b1130e098c2988b9f0d4a1b0c3628bf10dbe02a418a84491d5d357e25280e90342258c7a18f751f123a12134c05309ce09a44bc8977129624945d28b7507460e9429a85251eae326e6c4864f9abe2d42134c4f100a6193c49a8967136225241318531173e1a9436186c5178a02a413483148c9f014c0d0827509e22f3c32788cf9c623d0a327c0df034222a416381eb119d014e13a80e900a622c4485891f10de244c48b85f10c9e212c64d89110af22f2c48784fd12120f846d78f6b09a2132c33884a102d234f6149876301b1326e425891309ce2e34487464f80a6244c48f886f116209d448b85f1120e242c35b80e90c9e24442bc819d121e13f4061856512120f846d784d1172a00dc3378671097e0f1c0b48d3d08010676489891f0af204a44378215033a3e1444883990a42326a7c2c5210d6e06e4486c8eb0ee70e143e6419d967e16942d18161012a020c3b087730339193e48a864f11220e6451b85530ace16e4486464f89e2037c43788b1037223ac1c289f70c52192c2a984748c970fb426f46298dce193c391405384ea014c12ec8bf13262544494887d1f2221f44c585f112a203a409483a11e8a3d7c47c405380a6) (ReplayFast.packedGroup 6 0x6744888b9b11220e64094890b04ba14843e64b2382020cec45885cd1646372e5c6884a964708bc4eb41078a66317c4538f9d174a26b2080c1010af2126408380d10999041e08085790676129407481070f5e2bcc43047af8af2130425285cd144e28447cf8840820f12942e68dcb16460e8411c81a1020e26b2134cf5908d615e410a84c11f2e12641d283a31f0609a429785230f5e36447c5875b14391ebe291852f0be20f842358579048e09140f785d10dde1b246188b350ece1e8c04a87ae9b97040419d81a1074217346e588af045e23226e5cf5908d606841d08579042a17340748f891b96219c443886d0732041a6e5c0e91eb211ac2bc8215006217c41348dcb021605f41da4dcb80562d0a134c3a505a209a462d4101820237064be85bb0fd134962dc843a962f05f45a883a1113a355447b4aa397362842080c10100620cec06f88c710d209d62f884db07be2c5c19a4101820209d2175c53316b109d65c680df0062136c42d82278b761e72080c1010b9a037c0388e910669040601885cd1dda089c06f803109b604043e242278062037c08581a3035a136c014807302031e74113833481fb16ec4cc403181fa040401841f783ee092416e82eb00e504061a28e1881fb03f40808031068a09d44c5812b09e625ec283893d07c213fc732896c930f17ac692414d829a3212284c09f0fd61f247038a51167e1c1c29887f0820303f428384f300620d1413a8987004a03740808509122239cc30b82e51b9514264c380fd09fe13cc01882750a1237d406884ff0a0e13cc6e08e9f154624e274fc1a11d0e1c1c78e4e878af23c4c5088e0710bd142607e84ff04ea14244b88fa5074208e47438bb08a13261c08080dd004a03f427f850700620d146e08e9f1272381c4b986170a113a7e2838345163606843e48e0714a21c1c3f84e9d8c2e34b26e0c4f3068a370270dce1d118937d64b8897f1d5a21726e4cf1112dd36a67038a509a5b386c4cb4cb18446092207ec0fd196200c2694c3a111f132c61a28a7b96361ffa325c72b0efe0862095ca630ffd03f60958031130e009407e864a946707e43f546779c6e240a325c34514f513c633b81fb14d1083e5088f4c825709d4095820f0ae615e448880df09e2192a107c12b04ea245c10780d101be2444519890f09fa36144844a339222085448d420f825600c41a28a63145d04ae13a812b041e26844ba8a3309ce25147a783e10af23a9c4c34aa387c215e426844cb832615e41f084d1172a132c35184a1074a311406c866f0ebe3b5c3db475b8cde3112107c20f0e3d1a5e03a82ee817b0b6409480bd118622d46c288bc817b3e5c05e895913460ace3608ba51c02071c1d28e4b056502f67cb8697099a134435386a3094211ac1f086ef128e19bc6b18315062e1d6c05e4697929e261449d8ba51c020e8c1d285350a4a19bc50e819b1c09083e0958031068a09d44c380d1004a037c06e8101041e13f44b589710af213343518c8512e61864284c2e515461faa107c2330a121a5c10782d908da15e44bf88bd1276215c2f78b41057a1bb43c78c5b00ea0b345c7889d07062ab23c7c9271b52396a16cccb1118624b44ac894112fe21740c98d99076a13341d28f6b1a521a9c1d18c5b00ce0c5c18a878f016a37d416c4cb19f2e1a6426684d10d46127c2358fa90dde0e8c0c983a50cde0ed42d48ed71d391a6649d885703263dac1d283a319611a5e6968053074223bc6c288f6841f15941c286290dce1c8c32a86990d2e083a697c3a3010a34645698a1c9a5b0e845fe4cb19dae332442b8d190e76149c377866f0f712dde0d18948944f3d345c686708603068c180412b8256261c0688b771d6e289a137c26f149d2dde018812b130e009406e827509e203444d289d99eee25fa4d2c9d90af211b41f8834516e201cc03a89a5130219ac2f48c5b065a1ea410883e30bb127661a289d9151f2dc403949d980ea3e5c10a894f134a26046428c2f0d921b2c17849a5808a18641728aa30fd1261e58f803092932a84547832a825704ac01842c191862e3442e412b894a2c842844053874223f2018c03100a604ac16080fd16fd0b0640b8c7d13b22672095c27500a62694444891f132600c419d89af0be204ac4bc84e709fa0314192898712920f8401b8b77136232c4432819317162d044f782c11a5932c6273898709fa25241f080c5064a17c44c9896701d238dc7a38393120a085c45586c7073e32c46978b5096ef3ad41ca8b7710c904ae13a80531112247c4c980311f76261c24c812b136214c46e4886503262e2c4f783b5054e0b446964dc993620cec36d86c7120a0df45e3412b86763ad443281930a6612b404f8f790649014e13a80531226245c0958dc9123504ae0298031067604ac48780c5188331041934d3d909636cc48e4c4198822452658c4cb09a200dc2508d3c8257014c48980310256275e0d0891c8257241c48580e91d6a212c2998fab122215e424c82150b4a168c25684ab02c202540c8812b087e1d7c3b18cb10f6e0a4c3648e4a80a71ed4029803113ae21e40628e9f074221b41bf837d1ea1275e02984a51dea014c0188eb510823eec756887a80a700c413a8f3f09fe014c4eb8de712ee1b047dc8b8910a9014e28380531f1a06844d1894707c23d627dcc33b1f6338dc6f24f8d80a6))) (q (q (ReplayFast.packedGroup 6 0x3e5c7d383ab18c209a643188511be907765948f9704d207741d5c8c9116e37d20eecb2904d215e47cb8129094a03a40ee827581a23672134cf97025217c425280e9117a07745cd80250b022c8a0cec031019e2ca4046819d10ea21c454c887b041f34bc420419d819e3a6c594808d094a03a43fd8fa71f2e15e41d183a5033a22dc42284cb032631245a0419d9d362ca47d38f97033a064c6648d2e833b3a6c5948fa70af23e5c074875916761332046cde5011a033c074819d041e25d459483ab1306231c2bc80c104e9083e0ce808d019e03a459483ab170203a450480c11f2615e4107419d819e2ca4134819d130509d65088860833b25d42bc8af310c236ec0ce4269819e2ca4046826910f209d445d8f9b1f6909d643c85f1081209d442a4269819e2ca41348eb506fe2a2477c887a95133ad454485791f662b7a544c8570fd2064c5448b51113909a60678b29011a09a445e857915be284406888451f02292a134c0e904d221d4783887b0af22b7c3ea8f891ce2219a134c09f01d209a47d387e91ce2317c44e410386fe0c8a046c0cf011a040c5ba8b1783423d0a081c0e916520eac0818b29162e2e064a5892512d637d44bb4b17965203a45048b291f2615e471b820e941322f47cc88c887570eac081c10312e90eae2e6840907563d5c43c43ab83423e4c1348886811b033c01883ab011a3ce475a8325072a2f4c79b408d9d3622ec59488bd0af22b7c50880d1108a043c08683850046068c04643ab9bca033c59483ab081304a41888b8d1f2a252c4928d2e87570c4436983ab10f2215400b81ff83fe1faa1d5c031019e2ca41d5881310c2260c1c289f70af236ec046c10f021a3cb4046807287572ca41d5884110f60e144fb85791eb208541f080d110e6043c79687c487572ca418886d301d217c41348f95162e044c0158bdb1e4a2272067c0cf14d905ce47581b911220ea418286cd120e242c2e6803101d205cc4888579188a321433789190caa097442589e31b320c547b680b503ce06444e585271f5d09762b28c68830324743608361120e242c2e6803101d205cc4888579188a392c642825d0cde14d42928ae90e661eec3cc83ab00ba058c0b485a909a20f8424340fb81f6058642585791b323d943cb81611c9631141d5866f0302149c5c041618af21a8c36486cb1c3e133459a853702c103ee1c285650f99033e6f280cf01f625d419d88850812030c3d8c861149e1ec46d989ac8f63231c04f8c5f114e14661c18ad48813146406f84088c9f1b042bc88851262257c7008c850cde193a28cc0cf01f625d401885190813102438f464f874a0e8c3608ba50db214d4292864f0fbd102607d80cf12ea2214204886103261b4c5a887b088130e1450440fb867603ec2048f39013e38864f18238881303ec06784091c4105ce06f81729c4300c45ba8e2101be1462710cf430d8232941d088ed1bea23da28cc5cd02e5102607d80cf0062146406f8b751572102228cc0fb019e17340188b75157205cc204c2fb074223c44768d2f11ed05ce26d83ed09b212ec25e8519081211d40b9810a81f70cec53080fb149134be0c98579076a0e942d48ed7137634ba6fac579174a14d429283a31c020e943378a1d03360ed4083c0850b5103ee06785f1020e027c07d8275093e0e8c1d28c61062e0c6c4268851060e0c240f7872b1ab61d3a24fc5cd0be209d404f831b03d6127c0c98f9d062e225c1da889306123da26e5c31b0be20c5c3528309194a2d0416882350bae0f0c2b58c5a893f215442d88430cb616e41c18ed10dcd09d60748129018624943f58e711736226a083c0cf067603a413a80df020e127a6cec7590999127e0688fa71f2e15e426884cd08d61a8c24f84a1188a19bc3ac8f6503262e0676b8b34820f041c5c04c0b913a0e047a04b81825217c42e680e91f2e3d5c5cd8b2317be2e025cdc2c703d627b4123831b060e0c2471042758be200c43d78b9b18163184426885110c61b0436c8ba5089a149413a88570af23e12630c193076a0b446d989631266397462d81ef1b3a3d92605cb9b006217c43d780cf01d2302c63085cd1f3931867d18843112e224c2bc8fa0981717347ce88431136225c449819309b639741f684bd07a63c025cdc0cf020e07762e680311cc607725c0c38117022fac7a04b81870204a44bb8ed31e8107762f887af03ba2c8a3d7c2c703d62d443d7824696473e5c4548897113a1b045d286d90af211342928f8483bb0774517c2c703d62d445c087af82fa302a0eec8a9112e224c3608ba50db211342928b9b1f09041e19d803115723cec00b40cf819e29b2080c09f145e39c462f8890819f379419d80cf118e221408080fb013e17340ce810710c1067652781a11f0226b2067c10101f6027c19d84a5019e3d2c7998f390392027c0d089e3120623c443685f1074a0e8c19a821103ae0774630819d11fe19ac71182d30d1e344c0f78483195506761cc86550542054437340cf8676040407d80cf10d206845c6888710823e043ea40cf8676040407d84a5006203a4067819d0f5e21145518f94833b0cec07d8a4b1f0219c2067c33b0202033c0d0810101f6067404f87f113af39c462f88a8833b173411741018202246c0ce80d101be3ddc488419d82020cec43788b1164623ac36681b913ae372c48d803101d2) (ReplayFast.packedGroup 6 0xe0c44540299bca0d2450a80290c1e1c1c63f899705a62d0442d40298e0e0d2450a861d041e3794074827500510eae23f81930b5100a60148943109e0b061698b4080530b04014885c8583381c497895b0996217a13ac38504e90ace42e885f1c0e213a13ac56513fa171c373420f8e0e25fc4c0893b0cd63c620c0c031002e0d2435f801703021c843048f2312dd060600b803103022fb41a487070d7e083c117ca951cbd083e1a486bf16662a541f641818062005c0c083491c7106de1a48031036d06061a48f0d030225c44bf83a10af208e45088c7f10b906061a487070d7e379471281730e0e060413a857914223a1c307885a8303215c4b580b918be3d5444e4173918a315470e4161913a225470388a4811b0e140b94017802e02345d5409d82d2133200bc017011a2e0a00bc017011a306200bc017011a2a4200bc017011a027406080c506763dbc42e8971165228442bc897e813b005c046809d02c2060458b8f4901862dd20b0c18102c2030c1178aa50fc905860c08f7302c219c445d4161841e24944a589770fd6071c5d28e7107460e94226852502c1083e04f81a113ae3cba080cfa512e102761078101002e027c0748f3913c6027447888ed01863df417d420f8202005c046820f018608bc1598aa514950ace061822f1f2e0acc0c98cc91ef90ace0618af8845f24b44ac88c31efa2172107c101002e0234107822f117609d60448854845f08bc2db8f10845f0b044b8420f841e31bc107822f070a027c24c84ad0a4218a42b8422f954a1fa2107c97113b22ec40688f808203023401880df09b61e74029c5bf0b76265200bc01710e221d4046810110f615e402982b3110d014e00b810110f615e40188053153221040c98ec080a7005c080887b1e6e15e44388875011a220401880e910f23c1c7ac849915be0e1406889f715ce083c43983e50f8a1e9c3d6810b0ece05f4029420f8af2083c290862910fd083e24c83f317e1040600b808d110200c4080409d96ea0e941d18d5b074223c45fe88f705262b7c3b1809c80a734747ad4017802e023402985b71e61005e00b833b16523a6c1078193045e15e44f78b51064a09a61bd88a8845f04a4204420f86763a6c1d283a3064a38dc1bd886310862e945a88d890a4a14d40cd875c82c3326c44d4017811a005c0c9803102c213042bc85a514223e5c66485211efa2aea0c0cc611b6623220b0c19302c222f406f8aa31daa22ea0b0c0290202253c4938f7c8203037c19a85e109b502264a589251ef900a649689591ef9005e0468af5005213047cb8579011a00c400b808911921b040d08e4b11760e94080838117be20447a04101919222dc44581c702022e92044c0e902c202241c081811e822fac5ff418189823e5c2bc80e90f5606044a58df912ed06060d08bfe811315e407483a5011228bc4f680d11a2902262608f970af222a444b86c10342071c0448e0082c313047cb857912b2230c7d289a30d82071c70083a501131d643108d5f0999005e2608579011a00c407483850ff60584107801703022b7c06887f7161e06b4085808902ba14847c1420f811a13043fd8161070a27dc2bc8277155a083c06882151461083e567858083031fec2bc80e9002e3d6456f846b074a0e8c04e87631ab60a4a0b0c8c312e227640688161114639c45d8416180622d443d78e7d179d00a6046802915e905565268ba480530234018802902aa253c4938f93130a25ac0e38ba5074a0e8c2908525089a326c6054155806205545ff81a1174a148425d8c6e82ab037c49689591346398c0e38ba5074a0e8c45181018a4a113464d402989920e144fb80df045e136c573802900e606b4085808902aa03ee2a684d8811b02344898d29011a244c4c78101013e21f407d88bf06760304062885912da058459f85210a7e26441bf81738c5226220b0cb2912f50406694887d1252254407d88bf06763a6c4c886c107463a4c42c86d9174a11347bd889f06f60c9207dc5f1125225440748f7d10b23d147af40cf9b323d92046c08d10de03ec04f80cf12220584458810113c623aa0b0c09f01820314425890f0a662cfa080c361120e242c07488b10202243c0618160820304045e5884a819f033c59440fb811a246c43789071216033c01880fb11d62ca448885790302243c620817283bb3b5c4dd8a1c82e723ac3668907121622c40b9891d14ea38040e38c85037214d42928956830315e436680e90752085462280d10cde32cc08680d902fa3d6c3af40fb811a033c07d8e9b1c6e34f207dc08d019e246c59489110af2077448780fb123a36cc0c040fb811a246c43780cf16522444458857903ba243c1b08907121603a407d41dd96523edc488408d811a37920cecf2713310236046819d018a030c0ee87b111090776046819d0186031406781dd165210241d5826883bb02340ce80c50186027c0678b2903ba09d443a8871041d09d60ce809f011a031406180cf165207742528f9704ea064c6e58b51093f292c28c888a84eb15e4074884504ea127a0eec87b117a1fa462f85191139067606781dd033a193c4d6460b87a6182c20b464f9652193c4c141dd819e2ca4046819d03ba21ec134c88710e221d46fa41dd965207741928e3706f63e5c204857904d2064c4f78b51115110264c28db310ad077659481dd0757)) (q (ReplayFast.packedGroup 6 0x335c1d08b590e6e02cc05d88231022100c0f489d51d3120460118b5901661fec66b80bb0742208c18a88091d32100e201881c8ffb1a9c1838309163a00543958b910ebe1e7c1e683fb07ea16a47ac8c5c88071b4c20147fb878a0f044928b1d104d185e30b88aa8f3b0264354461795aa1f6a23ac6530f3911161c18e668567185c6c742818566215a0e1c8e111c6236c70388d282f3070c69d8cfb09b635b40bc84750866153c67441398b5636840428e5b05261d343b68745023604dc09c80b5088a0a0402846178c2e1c820ffc6d303fd1ec62b385b911711ebe1ab8d6c8f570d341bf8dde8f4f20240f483148f3b191421d478f9b1612f41e983ed19f6136c0bc8d788ecf1814510476392661b04651475988b61982011c0230ef1030e06182fa8e6f02a4603469983ea0dfc1b48e4306451a166ae88de8c9f2294309ce7114a1181e38388c48b8f0e5c1cc888a8b8b39c452545199ce21f82284c0c106a237aa278c1fd153d134654f87ea899316e443b44c595aa1fb2235c0c11c8d0bbe17788cc8813061c74a43dd9cce22821eac3d5097d0eae2b8899486633c0c433425184a22282083c083033d0206040810685df3c2c446425183fa1f820fac3a1119906de10087d4821f36043a7403189361612014c39d03e9008e5bd80178062005c1a280290046270c6b68e2d187e0fb430b8b331a5901061a2810f008a031419382071441008e00b8041007e008c17740418052005c1a28031021e3dbc020410f818a043c1938025138d04ae1ee834509e101060208031002e0d1455084c907de0eac095834503f60d144cc8997136a19ac707832c82570eac30c83dc80830fb40188017068a2ccc020898b12da24f44bd83e11782034409540418062005c1a283ed16662a8401480411a5a16ec1284041868a01045398345175a0b92020c60d132a18341a28999036e25f2014c017068a00c40148d6d122a00c400b80291c5a0d146b6804113110b6630b8a7e8083005c1a28029006235b40208a151a8e02f474e42518fd21f246d48bb08083005c1a28029006235b40208f051b91070e30386be8083005c020803f19ba005a020c031002e0d140148041142a185c55c8720808300c400b834500521cdc018801700520d1455084c9008203746b68b7100e606b4089897d1c160d1428482211a5a185c1284041868a2992014c029175200a44c7898b1016005c1a28031099225ec08880411279060675984cc822306041f085ef0dda38ca05ec34501be298c198404187562622014c029017a246c5eb891d008236cc4254041922e1b043fe8017068a00c426489110af204440c080dd121201046428918820300fc17740bd802e366c0148017006213140808a27046603a420485790386011458f80d10179070e20485791ea60e8c1d2834504662c7c06880dd05b2133426883f10d4e1a8c2358317188a027c089817d03860ed42d48ed700ea1a145a241018052131400b834500622a840808b1f01ba146401f8a8e8a332c7c06e80c3068a044c0d68a8e820314642bc81011f2e17140688f7509a211ac6fa45c5868a298c79787ea8a333e4c4b544c5802e0d1401884c4805300a448d8bd7002e245c5908911068a15e40c089090ffa0eac48a4111868a15e40c08909008a04440d68b768053005c6cd80288083011402044cb87a6184c20c425185ca09420fdc9950c2607ec5d840418c320b945384029802e0d14550802900822c841d5899512aa24ac42d8d2f12f9010600b8345154200c41f68b3300820d14119857916760b62020c345130622f449d897f129e249c42b85ef16820af434c86ed05de01d401f878f18b500a600b8345154200c40148045075626644ca84c9074223ec5b8838513ee01cc02081ad018604444b780d1134913261a284c581be2ccc203ca630f390eae1a280450c2607ec0064029802e0d1401883ed166600a44be8999132a06de49f8579030317bc1f083aa8053005c3918de5070a00a20b9ce1b118505860b088a2805318341a28b71154227dc03982e51769005e0148173002e0d2401886bf0e4218244c441738052244c00b8173030234a20b9c029002e0d2401886bf02e6183c4c441738052244c45f801700620d240b9897b0b8a24f443e86d30692376435f8707131618741d088f9036e25b4203889f03d60cb41088e22880f0e0c51b83e58a9e158469241b79f5a262a0b9c01700622ccc0db83ec8053005c0188029187e05cc3908609122a09d41a48fb082e7005c0188029187e1c1c1f28a9b069213140b943f3818a341425d43e5802e00a40c08de4845f336461b41819ee20dfc0ed8c368053005c1a48029030208bc50a8c570e410eae7538d48845f00a40c0891d0342243a0c0c01700620d2401484c5069200c438386bf153605ce1f68e7316662442014c017069200c40c08a1500521c8430086091b7205cc4438db3174a101c420417382e623243608b89108a0556061815482e737940b9822f04eb266c6d9885a845f0d2455080c31336265449f83e11dde2e9445085210bfd05ce1f68da712f900a60c0802902e6005c1a48c25142905ce00b81810e0e00a47868349045e2852014c017069206040188f0d0052357438389970062005c55c8f0d0692357450a860512fa15e449f83ab10b500a63838349142a00a40b988c2841f) (q (ReplayFast.packedGroup 6 0x1ffa526c3391bdd0a5e14b8b608eef096c44f87771a51096e4f78de704b528c619c8b3a84b7096c4f783a104720da43e08e44945f390c19447c1867a30dc55089c08c5322341ffcf0b108d0f760eb87e086630cc4420425b934a27bc1ee825b0a5e14cc29083a3074a0e840cc8cc9158a0b34163874d0e8a1f0407c83f70c520ffa3e0c3a1013e02c4027862903ea21b43c4c339064918a61b486e704aa18bc14543ff83ea21b419c8d0687ef003c691425b87ba26940cc8f870332169437685790b56332472a8c9307460e9462d874f0ec21e0406d8b3101ee02c46ba8ac5058e27e41fd8c1307ee0ffc255825b0ba61a9c10d81d487bb1e24290862907b91e2612f89a4890f0ce453e425f833216ac12f80850769097e0cc85a50af216ac6648e5519260e8c1d283a118b6019c3a787610f12036c59880f7076a35d43e089c9090e08dc211843f04be12ac35381d48f8306645968a10890f1cec3e089c90072121a3d8c7b11181289e51b88c08f633a2462887b10dcd28461d28199074616942d58e55166e15e42418c5b0ec2036c07b80f3002227e2504c5b71e6927f63738a9d0242314a4f7c08d14c12696011808d103e0e84411880b86fe0da40f087ee8e870dfc1b4865983b21fba324c33d064902360468a6c819b1964373403d896616ac07c807f0fb20fec243803d0e861f02046c023011a033446c864912e6202c4d289d990f20d1c55089db12dd26960f188d9074208e4119808903d621544b7889b070219442db82f3004b009479a480b905e23644058879068e2dc419780d11349275e6c48e8e934b2364417896d129624946a9831518b61a9c03a8b8f156a25ac2bc84cc9017252c49282ea8947202425142eb9aa634c2078c1eb0fbd0336066808d0c92269405982eb12a224a44c8898d0742237411c8b0703c6202c43e80f1113e07c439c853b05b3362434440f1868e0cbc06880b305b200ac4eb8c4b01e1275e1c08bdf1b2a248e720843a9017078c405892912a207ac4c4889f0ca23e44179cab105e6248a175c08d019a26946a788e705d6221c4e3c3471b790bae6a780b3138e0bac43149c79a9e02cc62f88a91a9e233a4dac02d01f1269601188b11065255e1a38e0292772c1c0f781c7100702cc31b86310d132e7c18b85290d11192606686830e41033604686d3019a374c066896d004620bc4018de507061922401c0cd004637944b6882f10061926764889a819b023401180cd0c921b4c4198dd912760e0c694493b913e0b3c1d08239070a246a324c0cd011a375c01180cd10660e8411c836b06d2045412a864912222164625892912a207160598b5902662e5c58385210a5614f400c86a5060e0c2437389d50c5e0712324c89f059e192448dcc4b076919261d0823906d6048432449198c5a0da248bcb971ca22c1a324c0b316b2148437386491311244e30d8ecc8eef3d7442c40cd811a1ddc05983a1047203341c18385122602cc5ac85330ee33b2442140cd811a1ddc1d08239016603343b8891396b214cc76d477181662d6429086e70c4f2a7471f81210ee103363bb83a10472008c06680b316b22e5c58387fb19061484299852f0d4a1a9c373885106d22c743178255004220240e2c1c5166903363bb8ec90199118e38388e283ff244438388a4819b02343bb83a10472008c3fd81ff00ea120c48880cc838b199c31340cd911a27dc54e8369038a048406684630a421b9c71f889905f2196419683471e01118e0cc85aa819b2a7409080b306222d6c29086e71c7e226423180cc83ff0e8411c83a3074a07fc488c1851ce22f7c54e81211b5907fe1d0823901661b4c44b888d0e760da44fb8255122207fc4338e83068e2dc4197827301ca187c69d8c3119c622520ffc0b31a1a07bc0ff491199062d6c18c85210a5e30c435286e70cda18bc313486f8a5e11f42d54777811a008c41083a104721ddc1c18385103a20646da81931d5a14cc62f883110360d1c3838d3b10722cdc4144777874208e41b581150eee2dbc43781851cd91dde1d0823906d604543bb886f903236d40c987fd8a6604da3bbc81d10420e8411c83690da61c1c41c877710360d1c5b88e830c5a09ca3bbc82710561ddc05d8c5e8eef3b0c62d880913d9134668c8a1d0cda189a046c023011a1ddc417896d124a252c4bb8199076a34e41d082bd11ea0e940e3886f0c5e0a0c0f1889b070213423bbc08d00461ff441989511252264405983170e721a9c18383090a5214ec18d8b1d004220245c88b350eee362469881f28ffb22c46a780b312661ff42978b589163068441e4811802602cc019803903ff079c655408d804607fc4198951125225b40598abd11f20c5c18d8b590d4e2c740108809011a312c1da80f900fa316a046c521011907fe01187fb074a07fc2908811105e252c0cc83a1076a0e8c47a886f11622154055831701f20c1c487c07d00263542458c3850c5225ba437c199062a0c6c6a98307061202bc62d872b00fa02043af8cad01ed20460118b8d0a5e1ff440888188ffb06645b48b970ffa310a408c52100460e844118403870a18a441a41ff80460e943fd8cd7074207fc201882f10aa06646cc83b50a4e0e8c09c4403971a2fdc5ac41ff80461fec66b83a1074a100c41788f503320ed42d583a31b4202140ff889b1b1a354a201c0230ff6) (ReplayFast.packedGroup 6 0x1f9618f89410a120d243f24a458bda0b4c7118247042e2596019803912c91f963608ca50fca17b43358ab5038e1b0431b8631194229f417847e58bda19ac40f882710561f924a0c351067a20846f98c6307bb223442383a11e1608e218fc31f11ce0c7c435831f07ba238c284c8e111aa234445681c70a122354468866b0bda1f961698f7d007a166c1da880b01061a3a1eec8e31be6223458b88de863f00f418f83dd10e221d444388830fca21a443f8a2710e61ce429d8529065e03444a049a58e7214ec0598adb07961a224a0c1c70c620bc40ca803501ed0f7618f803d07ba256449689a3133e318c3be88c30166265451389411a061ce40f7853b0d13350c344477d90ba3efc350cc37176208044ca43dd863e00f41ee86a1118a265c5138943007202cc626832e8d43379407484a50efa229416389971982250c2f986a090070df46878a508efb1df44d243dd863e00f416985ed074208e41ee899b144e251c6238b0a8d4300e462743dd8bda0b4c01e8c631be608bc1ee8803144e1a840e3832d04222c2c49b89210a11289e2808a448d4337cc350888a9007318c4228851109a24ea284cb0703de200a1eecdf318c6216c35088a0845f29c4509884306fa08ba18fc31f07ba21a444388831be6219c1d08239028e3c0c42043dd87ba00f4284883d1346141435f860f128e2ca47d6898490170b4c1d183b5074a067a284c31f154214244ac892d1186267c7be885d1be629cc451450987ba0c7c01e85091072256c49788c50a0a3df435f885f0c1e06c44a1880b021a034406f8d771301202e497895b1efa217c04f8a5118be22947388de48a130f7418f803d074208e440585050d7e183c59481c70c720cbc06885090d420cbc0688a4f144e35dc49b89211efa213a527c8bd129e249c7be88569017209c415881f1efa20640e38639103a1a861c08bc68c3b355442b4509912a35dc44e43dd90fe266c18f8997074208e4460892b12aa071c31c88a11efa298a18fc31f18fa0f7410482010d4229443f883a1038e08e431c85091872210a1eec31f1336187432442e785ce229218fc03d063e0f74660894712860e8411c81c7142618e444a43dd865a266c30e83dd186d18764cb83a1038e08e431c837b11410c7e01e83f1063e18723f2cb23038d0c7e35080c1063e343c3f28c390fe10c7e01e86a1063e293c1d0880a949f03045278c39162e210a527cc391be6217a350c83d10720e844118a4f038d187630e850510690b9661486a0844718641728b3b0446092a59dc61905ca36dc0394a279676289a599c0d11aed2c8e441887f0c72219c58bca131bc92c3e1f78a3495f300fc089461d8d7e1c4c30e4af5928207ee02281fa95e714146ae4acf934233044a047c58a0606a4086811301ba1f12096c12d09592aee2828d6c836f06dc081440781be101c2768b3283f307e43f04a358c3228d255cc841018206dc193417b89da05ea55ac3c30ba52a7e24c8ebe92bb16ec4ae4a7d8a521b6a527ca130c7220724c3c3e1130d289e51388c286df10e41b74a279aee22d24ebc9d70fa927be52789d783b20da23a1c8230e8620f2458c37f1b7a221a405c23916fe30dc63e837f01a2037c4c287f1154a268c6bb89471982266a329c86d06fa21020dbc207036d145628a849d023509a61bf826885430a841018dec854329f4433426b857e275a0c4c1950e9d00f601e87b482a30cf461b832d03ae1ffa0a2c521144d00f601e86e9076212944f740cb82a2154c4028d1104d60a8201ec3a104720ec437480230312068406588b103c6202c0cc814513ea0dfc6f18329013e2a7c19c88d501f2004c01e85210a661b9c42387230ca638fc7364a9f8332062437483b110ea03e4009803d0a4214cc37388410e46194c71f8a11824221da01ec199142200f24fac8e70672221a0a2c6e90312068440581e313ea0dfc194809f028927d60f18145013e02b44fa8862828b06640a280f890170ec4011880b107922c61d081e3153e08e408188b1110d2a7e1d0823903c6040c41e8a9f1676239a54fc19901ee051611d83b481970e840f18239153e0cf4473837f0652032c0f1837f0652378c09081451547394c46f40cb894a032a54fc1e3064e0c8c04f837f107a239c5bf80d116612a6e19e8820953322a454ac39317e5277e1c989df06452a3e5508a0e95130c94687895c94270dec50941898dd20ec4252818894ff2c6c5204a7d83fa1f52539c3a10b0208e2538c85b14cb1464450464f8c9e217a531c51910b50a8e104814b967a052c15149b5816226d24d2c37b134919c673887ee84b717144224189811a0624338825b034222c66ed88e685e738c4431425b804602340c486711162096c2168ea884bf00e42fd824684b70e8412d888710da30e4198425b84b614cc12f425b834206641d0886312062cb44d488a9102a266c67e820905e506264f7825b031229361d088dd04721dde1bf8776934b032c32447778f820da2066c5670199062612d89ef03120dfc694418984b626944f787770316062444f8b5110fa293446e4189815a254473385211caa2cfc0c4887d090e23720c4c18b01e606241d28c5b0ec2036a3bbc25b134a27bc3bb88dd12a2293443e82c707420e941d188f906d2095453183ad050e0a1431784510dce348c290801b0965298e04f832903b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8645578a84816f09bc1d283a307421c7401e859b016e06dc41188f1115e0d1424384071402223c47b88fd059e17a41da818f06dd06de1d080e1068a2c84500812d117a230c5d485e9116e0e941d1803d0b360dbc1d981b686df1d343dd866b130e0d9e345868f088612120dbc3a5074622dc3a78747154200f41da82cf11160e0c556836b022a04c404f87c5022222d2098c49914ba1e34099801b00a104b61a2823306fe06dc085c7650fc1038640f833906dd02de13783a10e3a02dc4368823115e0cec070818f16a22b92070c5f70742208c19d8b2911ee0b4c47688f1074a0e8c62d80e1014e0ed2070c8ed11e20d9c57240a78ec21d0405340b784de1c7407084b31cee27bc07084b3116e0e941d18c5b0f021d843a084b310d217dc459803d0b360ed40be80b711160e0c08580a7028a2cfa085c36b022a21a42fb88b71166166c45e84ed01be3cd42e685090056042c04f813a816f1d843a085f7116e22cc0968367014f02dc0538131012a27545f88bc1197e0fd401d436789322cfc3c6852b0cda2874319868a825b17dc45b88b3117a037c19a821104820d9c0f289d5014e1274096813a89670dfc19d83691542270408140e181c2207a257c5210a561b9c3368b9a826b0a4c3e986eb15921bbc257866d0a7a1f6409a84510d21038640d85f706fe0da46f182d3105604a41d283a3007a166c7b383b50e821e040c780e10a12206c2fb8115104e12cc260849902ea0cd4108824106ce078c01d8329013e2cfc52e878d0a560fec336868e896720ac413813b013e1964194413b85261f4c3758ac90dde12bc336853d027612ca257c49b0a56145a1b7c6d30e86040a070c82b074a0e8c3a687bb05a600f42cd85cd0cd61a2c347862f08861b9c242855b0a9616cc2d683f1130e10ec1f6883109ae03841b7426f87421c7418f803d107608e413784af120321842af8a9d070a04844cc89ff0dcd12be18f88850e3a0c7c1d0823911ca24044638b21130612bc5d4c2d713df063c1da44af863e257c62d8499095d202e2908f62895f02e449884af0897396c527831684df0c7c1d0823912be204c01e859b13de218454e8385023a0da4137807300ea202a09dc44b027527be18f895f10760e8411c88e51202231c4988f7c8dd71a8c375490192020cec4f78322973718bc3454b8f81663b1c18b4b238166062c5b48317160e004c59146eb8f1a3462263c18b015a03ca199c18b015a131c079418196ee19ac37585d5066606025bbc5e90cd612641d283a3007a166c5bb80bb0172298c16b8c5b10121aa2531ca6307692b7e37686211d5e2b7a5c1c8271b3624b25c0c81d16422272591c30716452dde24c831706360c1c18485d504322ebc2574b75996e32d45154b61977226e25afc3b5032a0bc25a2c847115a11ae1be846a8d9723ec19c820716bd0a5e36486cb0d460a5a58bc86312c6166c7a28e8494c7041c347435786ae22324a7c66b0bda0b4c345868f088632141d183a512ca32fc6508c631d4a160a49bc3a1066221b238ec6e9063e0ec438e435787fe233218fc357063e2c5c5f384eb868e38ac7054357807a1c4c01e870906ae253c275831f007a24dc4a185011226238a49bc9370a02244c5ba4937928e24dc4908a6286af0c7c1ab894f007a0c7c58b8b8116762aec414494f863e2d844a7834711c62dd4275494f807a2c5c18f86110d7e2d844a788e31f5a26024a7c4eb129e2d145bac8e711aa2344531494f930a253c4938a6296c30c7c5b0835786ae0d1c4104b61807a2c5c18f86110d7e0c7c58b803d16ee2c5c5b0831e89d700f4389803d0e1200f418f8b1709d62dd25c0ca2711a52dd65ba88ad11a60d3c5134b77957620825bacb3b116a342c3e444eb863e2c5c308803d16ea13ac7668b7696eb0c7c5ba8b7783ea239c47188ad19f237cc4464b75863e2d1445e8985130237cc44e8cf91bc91afe27586be96c300f455d8b4510612c5e01e8709162d2d1618f83471f592c5e01e8713162d2cce44e8d6f10ad2c5e4cb8b171336230459989551256298a599c835063e00f428283571ad6265446f8f0916760cbc4be8b33127d2cee28089128313060c0c44b239012354449d8ae2962f0c7c1a7829d11bd0c7e01e8709063d25066ab885a87b7195c24683da8ea3253c237846d1c69090e65083a30e9e1d440e781d304850f6e02b83db08c90c7e18f8713007924ee0c18cd48a1332fc65e431f8a122ffc18f4509863e2f8418f8bed063e14242db89548a13142418f89410b6e24ac49d4941863e2ee42db88c1067a0cb411487e08a130c7c01e850910562554579834911a9142618f850917d9096e12d888a8a130c7c5dc831f0a1200f476e859b15420cbc196822b04521fbc57980dd00e601d4495894092b314ec6b249419efa202a284c509067a0d2440f4509863e0cb41148e3b14950c7e18f8509110e24cc4b188e7067a0d24464894110791f9672086648a130c7c284887110ea220c3f2886912b2298e36083a514c629f458b8d4494c7298c58bc53b0e71298e5b586c114fa350c1784a4f804220224acc81b069221aa3f2c33d10d5142618f850912b624bc3f288c511c60d2441c894187460e944ac82d1128125661d283a3076a06544a0cb0703de079c6a847e5867a238a284c31f128214241a487e512b224b4461893b106d) (ReplayFast.packedGroup 6 0x21ec24c8b3f0b7a1e34290852b04e61b9c32f862f10ee13440918ee680ff124c17286ab007a108403f86e9026a0dfc1b48659108e157c7208e530b8718b40f085c28cb30dfc199c3390eca2ef209ac37f0d062104257855f0dce0cc431782cf190101fe32c8333098202dc17286ab098e03440568c95031603e41d1803d0b36124c34183a51bc6045434f88d513722384335813b0d1e01fc09a413b874a1aac05b80ad192a0e8c01e859b05ae04ea34fc339065d196605b84c701a2124c1bf84211e6a21aa199c0b7098e03440c580ad01f20e8c249837f074a378c1b4811506661a7c16b82cf026604dc00785210a7a1b9c0288e3f0e8a196446a874c8d3f281405b4659890e0ce417c832a86670b9435580b7015a32541d1849306fe108434186e910ea21ec4408b3f0cd617a429086e7066618bc6428c8105ae1baa2adc3970dcd152e1018b8685cb0b944728421092602dc18f869f10d60d3c6f0870918762372172c0b70cb2124c2108885067203a425282e5152d108624980b701d20ec411984210a961adc1ae86988a971084374854b1e2e00f22a5c42109261c24472442188421aac32c8ee0887b2f0407b803900663072210c3a10472156c2e683a3074a00f432c80b705a6124c60b85f708421ad43a085b706fe166c3418a7110b609dc2af86e7159638fc3308691087a152a3a0cc6d0a121e0449d46b598c602da333c1751a5629a419a455b874208e401e8659016e08cc249837f1e6a034435a8667098e156c42e855f1c82033463b843a8d6b124c1bf8659133226542adc5f705a602dc21083a3074a00f42cd84930da619ac55a868b0d1e253c221855b1a32078c4e883ac8ccf124c05b82d30cce1a1650288608ccf157c72080cd18ee258232cc49309d71ddc6f244938d061c7402484930d6228b2249c4930d06303438e44938d061c7435586b11832124c27587b317d913ae24986830e3a1ac427588808927124c19e86e9016e1a0c38e865918460b4c119832d042208a43e48e6f1615196619e8a810791124e05b86830e3a1ac4631877c816f1ba405b80490d621aac2498659118e22b4461816b0692384a32cc493016e1aac37486591e2a3c3c47284f306a21a1232cc493016e1aac35886e90cb2199a336c8e5067619b232cc49306a202dc37486588927124c05b469795e61c82336c6590ccf07b477589a08cb338ec5948b7c816f1a0c05b46558c5e31d2323c3850706210a2d6c6711031156e2348a4482570114095454b88d2259213fc6c704fd145e1a48e4e82730a9c09c41dd9992077214bc6c1052d13c66648f5a8257010409544d7949a264a258caa10ee9041e2348106880f0cec203445d8d622aba0ffc38503fd05e6272817887ef01dc1fb40bf846602fa065c3990195112e19d832283ef0e14488400b801607da137c349157506161cc818484931ad454f422d86f613c2107c55318cd07ee32a8646836f11741ec4181856e08b2096ca3710fd03862f48a2c807f00fc12440b986fe083a05bc71d007a166c1d083a3074a09bc05b80e1119a2354423855f070a13144468b61059e02e2070c0b704de0e8438e81b701c2208c1a2812d0bd2280447e412d8742208c4248eb5115e0e84411834511da23c41198a01165223f40c088f681c306dc05b826f0e3a03842f48a85068a28040fd8bdc81c30e840708233074a0e8c01e859b025a0d145908a0109ae145c16784b10896225c2a5444b9c5e112a2a5c2cf076237446e688930301145e2cd812d068a2a8421083b50d2e067a26bc383070a2144421885d059e19ac531412d90320e140968aef103904b641582cf076a041c5e6868e81c300f4070812d096721142af838513f906de05b826f07421c7401e859b036e208c478884910da157c75a85f7115e3d14447839907423192258c55f0ab6152c4218b6f10a5112e51b87e0836f09bc01e871d016e12bc1d283a3036e0fd422544af8bee210443f855f153a0e140668c771421112e369859b089621042af8385095e0b3c4338ad50fa912be420838510ea02e2225c2d308420ed47a2810700f61a3c3488cbf048a091c3358667043a07bc3bf872b0f42107c32143f581520dbe1848316836f02dc13783a507461c7401e859b036e12cc73b884510d20ed42af85f7116e21141c2810715961a420dbc59b103e20ac40c881b06fe157c16985f701731b9c31783b5020e1a4205bc26f07421c7405b8821119a06dc3d588ad175202e418b86a70742233446888d518b6112c72d88df101212c40f885211ec622320dbc8d111aa0e84466886b1efa22b41b7888d16a2063c0db436f86fe13120dbc8d518b60e8446688d110d63df4456837f06d2378c08a82d3074a0e8c01e859b076a06dc09d809f145d06de2fb8499014e1e3425784ac816f09bc1d080b7017206dc1b788f111da3df44368345062e1a945008b2911fa2ddc47b436f84de02dc0db836f16422ea40db8345140202e418b86a5194a0c1c11983a318b61e0410c83f50bd22e0c4bf844b14b90fd605c83f508962974557897e87eb0f0c2eb8b8286df02e438e83170d4a32945d480b9062e0c2418386a706360e941d18c5b06de21c44f4844b03e221fc258880b10cd0dbe05c8f7d03d60f0420f84290856224c12b880b096106de5d4882710563df41d18c5b150e1e0405c8317060e)) (q (ReplayFast.packedGroup 6 0x8c1a48a151a021524273c5550b7219921ffc017006e04c4210826f0dd20ec40ce83ff10d6012437483b100460d2450a8d010a92155426443ff802e00dc098842104de139c02486e90762008c1ff85c98e26238a1ffc8d51be623440fa888d1efa0ffa273c6e9076206741a484e7142916b60f5824089cf1b0477e8d0084df295437483b104de008c43484e70a2f1c4c46244e78b9a1ba41d8826f004619ac2f688ad0692289c1f688b51b4e385445e449396362942210c03711be0d241f9c32d03be1f82137c6e90d6205ac4618517115904c601b813100920c7c13788d887cb01241a8c31f12dd09be024831f124a252c37483b100461c244bb896f04de1c4c43c8973074223d46f98f7d11363cec42a4131802e04c445d419d89e614140b58022806f005c01b881b12ae208201bc81f006e20f4024831f105e20d41f288350e0e20e4384883314b2012418f882f05a619ac68983f2806f067440f8bd906a220cc6d9881900920c7c4178835006e20a472c85630aa2349201bc04906a220d441b83f107da20cc4158827006e3c7c41843518e260d4441c43f39cb220a21a8c82b104e0e846f98823103a3df42d6419d8d7a067201bc5f3006e14d45d241ed87022f7c491403787c236bc5ca866f006e0bc20cec81f00920c7c4178835033a20f40f68707107107b62ee8a58833b207c41a8049063e20bc27b883309ca20846d9881909f620a41d08823033a0cb440e8211058e07ac52c85f3048106761c08e41065e2f7c0ba843b0ac6015c6f8815a802f005c1a8883b06762392020c69911cd005e020819d002e03147248326833b0c44098801711b101064108017862204c437483b1033a0fcc2108975110a010427384f903da005a210c31102620fcc0ce842109fe1724020887e88431ba41d888791b3625c4358802304de25ba1f9c19d1036342c3f7419d862204c4300819d0c02124c18881310dd20ec4329865f0e12008c21084ff07e510864b884210951197e18881310926180432989771346031450b84ff0b921d9a329c6e907621ac4011870912ee17244cd4601865a077c3f745dd89ca13ec4188e071051124e188813107621b4c30085dd033a1ba438980230d66124c3298a6e8bbb1b4c37483b10bba1c82329c4f31e9d177630085dd0da60c4409886e90762194c32f8975018a3ca232fc6970b9225c2329c6010bba0c4409889990a0a194c0628995191a2882329ce3b12e1180654285dd862204c437483b10d6228ec01185dd0e2606764ba80c5033a0c9a2eeca3b062204c455085dd141e0c440988a3b0bba18046f2899911420dec32446018a32265a2eec0c50a9b1fac2dd896e8a330b1c268c5ed096719ac31c868a886f0d84500865310822a2443f440790ba22040608abf1329063e57a888082cb30045428c3902ca0bec0608a8e82cb2a147988c390d5600f42cd895510b603041be832103c61464450812b858e2d441d183a500f6300a053c13102ca029c0c7812b1572081c19380c115f504ae05386ab007a1c742e6887f080e0fbc0958437089717bc49f44378d5624fc4be81c584920f84751412b8a061864095418f831e30e47a1418f9872221c4588dc50895029e2f881c5014e10dc355803d0b3632940c783a3074a0e8442480c11d760c9c44781e3058e367c5a8418f8d560e8c01e859b142638dc42182c716a20e9403d8d32814f071435583a30be212cc35286cd0d821d8c48189631ece284c45482c716a20e940c78b291a32261429e80a7167d12ce0e289fb191d10de36686c10cee218a0e2cf31038a38dc42d41c5838a1b044cd41c593f6266a0b2c83d0d8227ec40c83a110460df4544883482631ba40e286b10262231c336883a8263071435986b100fe1ba4098860706a20594383843682630714358807f0dd212cc40f88c5115a05ac4618349026112ce259835186a22a6a259c1c50d661ac403f86e902ca10dc24986010e2630fc25984f31dd112ce34e883d04c620ca249ca3f16fa13cc61f86151dd910de41c8981133e108627985dd187d071618f8c7a82cb20844728f151e1e238c098c4f31a6d02de4c280df107901fe6f28165074a0e8c05b807e8173089419a40b7816e1aac07484a50ff62e5c0988b8e80ff059403f84930d5600f405c84b282cb02e4249807f0dd2059402488c7108a0e141b587090a9a1ec20b2c0b9092600f418f89008277059404d8e3c817302dc05681c50d5632541d183a501722e3c18b81318d4a329205cc07f116e0e9405b81c503160e8c0568493076a0b5c167874f01721d1c1b58115026204ea0e2c42100fe071402486b1118e22b471588c2838b02dc0c583b5063e257c05b807f118e24c40c58493059e229c1c1836b022a0da412a81c4884302dc03f80ad03160e941d18c95165a21a443a8b2285cb231c597888480ff01fc249842105ca0e840fa884906720e5c683442180fe108479b42e580fe02dc210849303160e8443682e5090e07d2172cb2b111d048e0c189f113d101fe091807f09260dfc17286ab007a108421b87b3108e157c7208aa2886f0dfc420855f1c821b9c71f8877019a21fa09ac4e9086d048e24981230cb22ee403f41238926378c08a837f06d20e9405b82e5098e03440c583a300fe108443a886b15ce34ac09184c102760ed2091c7f310ea09540568c9506fe) (ReplayFast.packedGroup 6 0x21aa3a0c7410e8615e443f85c91d623b6a3a1c87b0b92215a3a0c7430b921d02336c1f70cd91d0e384887c8e831c2442c46bf8dd205ac327469791be03a413b84d70dd205ac327866d118219de5e889408cdb15941c28a9d0dce0da40ba8e3f05f20cd2327c31f0dd20ec445d86098e12023226bc6e909d621ac384870709ae30ac471460188ce147a2f9c52508e1179e103833916cd0f2e0598adb07960b622bfc1c7174a362422682c288e318f431a87b8804b009461a8025133101a63a687bb08e100960128069138e239a159c3e10af2346a034c0250566221c03485b70dd20d0c18f897709cf13941f34069806e009403482b31322307c4c285790dd22b844a381991266258c1f085f30afd131676688e680d30094034897709ee0acc2628ef30b12139c3a044c5928e261438989a90b6e381c4d1422f98c6218a034c07f0e2626a2012c2b3006e01a4012822f01d20a0428c82810dd23c3c35988dd074a0e8c46988d111b62f9c36081990af21b6c29285350eb61802140c3471bed08be0128069056600dc1178de501d20a0426285199de635ea262c66d05030f9c37485b70502397c3048c3f0bce21a2140c5e707460e9433b81990dd22df435985190d2e0a0445988b50c9e230a140cc3f098a18241404697917a131442b45198252146233bc8bf0d7e131428c422f804a01a415980371bca08bc272866d8dd23c3c35983a5074621ac46988d111b623740cc8be70c9f15e41f085f3172a16a46d7847b0902361a117c22f09ca16dc2f3c3a3074a012435986c10bce21c4439887d10f622040cc857907c21b6c5ca853515a618067028a1c8bcf012435985e700923e5c2fc45e780921acc49485f88b9300e433b422f8b6e13943748b7d0d6608bc09486bf0332131445988b510d222f446185f30af20f842bfcdaf172a16a4337847b0d2d131619e8600845f14644228841098a08ba28ccdb3117e21f419e8a13113e1316163891a804b0acc2db82b300d213dc01286111d9a00dc07483ed09a2131427b86111d9a1722262c03711aa23443fc88e111b637cc4468a73098a211a268c4f701c513160c583b5074a15fa012cde5098a01a415980250e26238c03484f705660ec401b80e9098a0c4401283591aba0fb443587f911c214642688a73111900962db8713006e0094441899f128600e42f986771e4a193a012c0370bce009433647418b1216e43c8402594e60e04012466d9be6219c44988970bf1179e1f684d11102318c42e44d1874a1b04268887510e221040c583b50afe21ec67d8573190915fe2bf8953038d134602486c118c6329442685f8898b01a415984c509a213dc3088ecd1159134627b834f1ad913166f282b309a222b438985b710d6238c28c888d06f6131228cc51911c1134603482b3006e1c4c2f38869118a39dc2db87f71186134444585810cbb318c42245e789ee1c4c19e8c3f1aba284c2f3865d188e19b232ec65d110519b619e8a13006e19b401c8acf1286146444a466d867a284c3a0866d140e22923a0c2d3048919764408867059e12ca034c6e9076201a432e86eb8092023232ec069056600dc32e86eb11763794074834f040e36fa375c31f0d6216dc6b9898a8cbb01a415980370cba379235fc8bf10b20cf41be8d0f0ffd197632e8939117625b443c88d900722dfc0cc8ee48cbb0c7c358865d17cd08be19e822e8cbb0c7c6b9893d117e21f4670815106fa2162034c2b3006e01a46f245eb80fe0c7c3588be280d317ac024831f127201a43088049063e23641a38e2b0e261afc4b889731c0e25aa034c049063e24e438980688bf3328462d80899aa615ac0508b0080d3012418f887900720ec44b982d30bf2091c6f981e31136022442a8bdf1ce20e047208af10cba01a2044c049063e022235ac8d900fe238a2f5c5eb0d43236432bc07f0b9117ae37483b10cae18441a38e2b0e261afc5be831f127222ec4b9897119f217ac44d8dcf0965195e32b887900fe1c4c44146578cae1c4c336807f1176215419e837d0b6e08bc28c86a08cdb231442f833d1005195e3898c6312e633844a14555917605ac18f42b38566266a0fdce410fca07ec58a42b38cae01242aa86e907621b0435a84e511be19b443f83471c5a0acc389899507da265c67d866b0ae61bba35ac6570cda237c49f897d10fe01241a386b5131215e4500832f132a03446c246b592fa24fc7158713132a381c4cb46b38d82329234bc48105e119b632b8037125625543368989074a0e8c17581ef03ce356c6a8466d927e00dc01c880d04660e8411c866d1e02160442d867783162db2336c80d1aae216c2c088a11be635fa32bc8c10aaa195c43f86659bfe237a32fcd0b0019195e49f80370072195c4c4819911be3b945bf4657806e195c42d84f71431195e3898c63132d187630e889c8ca713947388e088c030df45a645dd89ca34d2246c48d0cae32ba2aac3ff1e420d42210cd7311b90ffe38983510d622f8c03f896e806f00dc00b8c3485530e8c1d28f7d1b3e0ed2137c503068a01145908a01161d06761f08bc1049203443768d4d065504c602482a903a208743bf87870e5609841848daa806f266400bc0170dd20ec401b819d08421ebc00b80370262108413780490dd20ec40118709002e00dc098842104de1ba41d8819d07fe239c02486e90762))) (q (q (ReplayFast.packedGroup 6 0x1242ee418182d6009404884ef006e03a437483b1079206046bd8227004a02441d886e909de05ac1e488de83031ba4012809109de05ac1d883c9084223620b5c025012200dc074816b030208bc2778ba6845f05ac1ff418182d60acc024822e82d7009404884ef006e03a40b581810c0a0fa461f84d083030094048816b063a060446f431d936e16e44f04181867a011c1d0832d0472165c1b4416b86a2009446c8cc112dd02460b5831d030200dc0748025011a02444cd41dd8cde077218ec03701d200940c0816b011a0c74048c4fb01210c7643f81810d8200940b5808d09f623044c4880d04ea0e8411c86db0a4212ec006809f1ce2317c45040918c1e0f4c20c809082d705ac2db831c87ff145c460416b82d60094280803701d20fbc175831d806e060427388c082d71ba40c0816b056608be18f8037129624942fc88788303009437483b1030213ec11783c917720ec43748025030213ec11783c9006e03a418e43c9867a2e12117c22f0b6e15c4117c03701d20094023822f03020d0e27d831d87de237c175c60f07a60242117cc37067a323419680fb14710606374818103ff3c3c18f88d88303011c61b833d065a075c3f586e907920c7a0a9ce290a9103ee03880e516fd011e012803701d20ec40c0804702a613bc07d89c302c21b940b98d8b1bca0e1406440fb804a011c0c083b105d6058407d817282a7011c0c0802503fe0bac046815311bd07fe01281ff008e060448984fb1bce02320ffc047004a08bc07dc0fb02a71b9472c40fb808e03ec0a988ad10d600dc6f28383070a22340ff884682a7011c1bf81f481f7011c0a980fb10fe00dc6f2819907063c046ab8b510c8d03ee07d88c0845f0604175808d8dd20ec40b5808d045d0bae6f38046845f1ba42aa40fb89d6011a020c6e90081011e01280470c3603ec1a184fb098903ee01280fb1dc60094023861b07fe03ea0a9c181131103ee01280470c3606041d880fb09de270c2318172808f08bc012803701d20bac18e89a9068613ec1e98153004a13ec307803701d2011a1a1c181004a1ba41d889770b920c7c27780490686239c53785dc863b0094175803701d212a427d83d3092a054e61e89b7097a0c740a980c8892b12a41758181004a00dc07486e9076213ec3078721008f011c20cc5b707dd011e1e9860b0832125402344a9804a0bac3078181076203ec277846302e6009407d8c3d067a2362231c31f0842012461f85dc81f7060437483b108c612a44b680fb074208e41be85499b662152175c1810a9221fc01b89891256255413a83a104720e0478082ea8bc321341c088928a93230401286e903020ec439086150a9213ec61f88de8a93060437483b10dd606042ee80250dd20ec439086150a9230fc473896f0843108418f45dd917622fc4648d73063d152601284ef0a921726374897715c20c7a2a4c18112de118e374831f1ae62fa21ffc4fb1d9a237a117c1810d061ba41d8872083031c240c0802507fe118c1178b3b0c3617744468205180a16e472c854911ad118e012822f1676237a117c3ff004a1c4c2e4822f1dc626a2117c0250b920ffc2f0888708c608bc01b45e1804a0ffc77185c88bbb0c441d8827708c60e6a2e4c1810a2f00dc273c87f125625542fc43ff8302012418f802507fe21e426bcb3b11b10ffe492894b0bf200da0c0c18107fe145c0c083ff004a135c59d88ac89af00940c083ff1182118c434865d006d118e2ac8e5887ff00941ff850119ce0c7451343ff9bca0df442d837b006e062c45087131656265a0c0c1811bc90d4638985ea830306041bf8350830300940c083ff056633041bd865711350f960e188450702222a0e1c37d06f6210a0c0c02507fe06040e182b3917601fc28b41c399820df432b885483030ffc13b8025076204a41cd8cc10d4105e622d86e6804b05e40128c3482f300944cc416180fe058418f41739176012407d41618092181a07dc6e9011a22ea020cbe9063e25b2012c025006e0e8411c817901f601040c081610e0e16dc0e1416181d20d1c58d8b71065e05840ba827706e216e413940fb806e00941d0823902f203a40b980fb0303139c32780490d6229520b9c037004a0e8411c817311a6236c0c088dd0af23ac423141818e1200920b9c17903021ba40b5864f02e603a433687090e0e1ba42db8e5f0566250c2e4885e85671ba43168e5e82e71c1c2db817283ff02ac62f418186fe06020bcc0e90dd207fc02082b307ca13943848179068e038c58283ec87cb1ba41d88351009218221a8c8bb00fe181a159c93f03fe0d4436980e9056619b474187ec856707fc02086e902d61b4c384870707ca26046ec88e3068e38ac159899e87cb1c2462580e91656237c0b0c707068e38ac197817506d60e0c0b043518dd201040b5835080831b4c1a784eb008107fe07481ff01f60f9427286e90e0e135c46085e50bb9135e70685651df60e1400686e709ae12da2eec7090bba18b438389968bbb1c2443588670bba0e0c56a83ed0bc22eec19a462d85a6246a2f2c4e51c1a09dc33b8565070a003437384b70e0e135e2e0875887d7027c58043e587ca230207dc6e909d6378c34c84670e121af407d418187d61ba4275869906d21c1c35d818103861794316867e83ff135c34b893f01d2230435f874103fe1c2433688dd1856) (ReplayFast.packedGroup 6 0xed4294807b038e041c0c7816508d6211a0c7c8b5116617ec2388405048a32fc3c283e1043905860c781eb07460e9416386c1004a1aac03f8ba5076a14a429d8ca51b1201ec12385fb0be224840b0418f83d60e8c1d282c70d8200942608751174a0ed4294853b00f6091c61985fb124105ce43a887107420e941d1886d10d609d4434833b02e5041646d81651179029e61c812b014e063c07dc3a103ea03ec45740a798720e84053812b02d6054c01286ab0a061b04080807f174a1484294853b194a071c0828a47035207d447688f70fbe067606f819c8353140c360807f004a187431486ab194a037c2db8335042206743ef83c3125a17c42eb419d8c422f52082c0250d560e94080871d025605ac0d481050786213469081b10339041624c80250d5632941d2812b02d62b7c37786a90ae604140be83b505a2316c73d8b0083531aac652887110822b7c0d886ef033b15cc08240a782560e841d283a3014e07d407d88ed11e209d4457418f8256054c5a2812b02a60404523816514bd029e095816b02a604040ce876b004a1aac6c486c1194a2e9429d85290a4230e41d183a507e21c7403f859b014e21a445981a9058e2d440b088bd00f617c406f8b42814f059419d8437014e063a0d4c0250d5632941d183a500fe166c43488b3108a0b1c5a881b100f604142b98d210dde3b642e885f10489067601286ab0d8232945d2852118720e8c1d283a102021c7413a80250d5632941d183a50256054c0b5859b109a328c4388c9503620c4c1638b51020a01ec2b9823f048e1bbc2e785b7125904462e0843a82030094355871d02a604ac0b583a102220bac0ce88cd0202223a0cec02502d604ac355871d02220bac0a9860d0dd206743fc888d040a203c0d48c39108e0e046ca83d683530bb4328860d0a061244022869b146a290c15d85e3035208c434083ef08e639c421c856f06e204142c68124833b09bc1a28a010d5604040ce8b8082030d1455081010cf9067644a819d1145044635588e7068a2c841378a01130a251c08889a285d70e8401286ab0e3a04ac18e88cd01f623c417588ae863b1b0401286ab0e3a04ac0a9816b063a0bac3b5802504661aac38e8345164209bc500802518720c7c0b9c0a702e50c7e35588bd116a0674461431d91aa2c843a842eb825605ac1d183a507420094355827511a20d14590826f1706249c0ce8920825704ac03f8839044f1c340b5412b844e206441e882b104e054c1d083a50746208c4108671103a04ac40d85e704ea207a164c22f056702ec0f8831a84eb2e94294853b04d60fd40e38d89076a11c450e8b350f1601e4117800303e22a9a117c7a713a904ae4108227105600940b5859b0d6e0ec4119822f103e0d7c0f5812a845f0b1c1d0882307460e941138819105600940a9816b0b360df45a8807b045e17c452c422f848e078c4ae8328844f30e441e41ff9d0a218a0b9c33b02e5054e4b7816b02a601fc0f6c70d132d054e0b581530a4206065d2899a81f70e844818311067605940538c3901f6101a0b9c437080d05ae01286ab0dd20ec4011803d105d054e01283a10d56054c41a892b12aa266c4b788df11f61c74137887f02ca23047be885b14ca21fc4aa892b174a14a429d8c3282cb0094188833b014e05920a9c02507421aac49f899b12de23ec38e8c3910b605ac460815311421aac5d2853b0a52237c4aa892b106a30cc43f8345164228044be8111132905ae01288df106a0c4419d80a702ca10dc4ca4161994a1edc65d8ed882a70f6c0f640918622009441e897711ce0cec0538165012103ee3d9886c8123268c3d98886811b0b4c1678885090e229a023c37f0dcd010631087de804b01040128c34808300944cc403787c62d5a012c025006e03a43748091008213bc4e18047122603ec3848d7b07d202344db8d410f1d03ee0208047004a13bc046809112263b8c473408d804a024402084ef1226237a023c0910082009427789c30762011c0b0870902e5011e0488041004a13bc4e180470566012418f84d6808f0244020802509de270c1134041808216dc0464041804a024430d83ef008e13ec0208709011a0f4c38384cb082e010c22a8e5880830094023804111ce3b8c46f40c99ce208e2046c04111bd011e37481ff00830244715802501220d1c6a380470dd22df418f80410b921c240468a33186d01063748b7d063e009404883471a8e2c6c0238b3b008202340a9864881230244064802509f6011c76783e7074203ec11c40c9804a024427d803701d20ec4064816b06b230840128091006e03a41a1816b806e05ac07483a10472011c333836a82d7011c01b80e9074208e41b581751e690326012809109f6011c01b80e901922ee401b80e9004a02441f78181008e13ec064816a830313ec175416b808e07d407dc5c306d1032619e8c37187e0cb407d8eaa8123032404883b1030205ac0b081728303024438386b482d700940b58091067a1c1c61e8c2312de01fc18f86b1133d05ae04880c90dd2023427581fe81931c24048c0c9004a024413a899a81930094048816b0302089c7678181012205ac113822f019109d627783e6845f009427782c91c1a011c1d082391c8210ec2e0800c819308bc01b816b01d2060401280910dd2089c27780c90f1d08be0b582751311089e1d88173063e)) (q (ReplayFast.packedGroup 6 0x1d400180fb05a20ed2020c0db08a61e6a001c001076a0af4001801b8d8a29f2001c075003601045e28c930dbe1124001404180ea006c04f853b0006152c449401b813e070c36186d90c5e006c01b400386c21edc3ca83ae8003000401286ab0082000c1d083a311da240c61c8ba50a5214ec0338051115e02cc5cb8ad9012201e449d4067874a36241358b5e80a3010400083a1120600945d28521187221240fa86ab00061294074888f00a202440be80bf0d9621b2028c001074201044818c3910920e4c04f8b3d11f500061d283a30002019c61c83a5074600040288067804a1aac0208003119224cc0598b07172e2b64183802100f2354449d83b500fa2da2028c00107460e9401286ab0082000c5d285290a7601446c48067032a28ac05988b305e1019e0128ba50a7614a435581c70082000c1da828304d62c1c4594051804a1aac0e38ba50a7614a4360800107460e940208003007a166c033819500a23254515893b052618843e986ef1592126452e86a904b601e65278b0680cf009435580010082000c04880518166096a000c0250d560104001800104660144473805793ea36f2028c05706c2014401286ab0082000c00083a3074a2e946c485290a76019c0ca875d1456095c1be809f1585019e6c483b5059a09ac3ae82570bce234202bc36100a2009435580410006000438e81ff038e18bc01b82ed045a33c43f64037908622342f388a08037080c190829b06722b0413288470ff232a2001cca50d82258a000c00300ae0ecc0ca817d07460e941b0805100022e946c485210a5214ec3ae825714560df404f80a3016203bc194815d03c60804091804d047e0a140e885948003000c02b83b3032a0e8c1d2836100a200943558041007a166c03f8933110e24ec0c487a9000203bc6ba8cc3197d000603387e70f0e1e843a386ab052e160c377800108461e34339849d093217c471e8b19162200dc395400180f2013c1fb8001003603d452e8e3c80f301e4310863e80f30a3414481e50c4a098202bc3a3074a01041da8b51059a221c43a8871174a30b40e3400386c2014402080250d5607fc3608ca500820d84028807902fa07fc5d2853b0a42071c360831107ca01fc001809f014602c407784a700ae0ecc1d1893b03121e8408040579082219c7208bdf02ba015c43b4101804a1aac320842b13aa1aa40e981cf047d000e01286ab007a01041b0805100f207fc5d2853b0a52071c360810107460e94188859b14560a4c03386210fa61bbc564849914ba1aa419883a312761e8c0018b1101ea026e00a83cc80070e8c49d87a3074a009407680d504860c3c2fd8003079901e601286ab06c2014408080410e3a0ed415e80790d82329404d410180ea328407dc7f310822ac4433409b86c2014404d80b101460e8c1d2874f013e03ec449872b0392290207dce9714e1026e01286ab076a0af41b0805100821c7403c86b3012300945d2853b0d56071c1da80f900fa32541d183a5007a166c03f82971392316c4da8b25047608dc3d18a7d1456188c65583cd15ae075203cc31107ca218c4548bdf191607ea028c0411872131c06888e700a21a7c4434051831602b41d280411872258c1d183b501f201f4149876d00f2131c5a889b500a101e629e878d0a2a04da028c74d0e8a0a4c3b68ced00a214ac099809b0235010601286ab007a01fc03c804101220094355803d0e1a0e8c03f892f12b623144528917014f316c49d8f8680830104048c091004a1aac01e807f0cb21c344714091804a1aac01e807f012201e61d0807881230094355803d00fe0244053870d118a229444181eb160d029e0488041804a1aac01e807f008202cc5ac85211ec607b2048c0250d5600f403f80910e1a0dfc42f855f0c4e011a048c091004a1aac01e807f03161c344528b511105024601286ab007a01fc13b870d12b6184c441885f19420e8c0c580ad136a0e946f1874f022a1d1c0998137089e014203cc70d11fd01a609f832880831c34462402782a601fc40382270256040401389631266221c03488c91efa0102034c16511cd010601380411152233c43140418202009c443893312c601047be8091119101060808027110e0b1c4998963004a05ac2cd83b507420e8c48183a5012201ec0cf88c900f207ac4f68b17047e0a1418d86a70be202ec09840279872041c082812b004e03ec12d816507b9009e0838105014e1b0408080250d561c74095815302d62e9429085290a76071c03483dd004a1aac3608ca5074201fc01388ed11ee1f7c276819c804f009435586c1194a01fc30e80df066a009c2fe824f0b2e05ec1b485730bc20104377402781be0cd401384ed09b218bc65285730b1a1bbc33186211dee1f7c170889280d301a41d0816111dd01a601286ab194a0e8c1d2807f02d6166c2fd817307860f042008add00d105ce01285fb0d5612641fa8ca502d6166c35481c5060e05cc1688c5b1ec22c020b9c3f507460e941da82a900f607bc575850882c300943558ca5025622544908801109e0e04558807517260fac62d4107820a040449b4105987205ac0958101014e05cc16381530b360e941d1816101f6041c0828b4502ca22dc5a8807b004a059406f88b5066a17ec5aa4107825605ac2cd80a7020205cc0b080fb07460e9416386c1004a054c2608751174a) (q (ReplayFast.packedGroup 6 0x16d4205840d043d03ee0308683086610d42458477054a01c415c80fb073e08e41b48371024a05240a085b481f710cc030805f016603ec09283711c4103ee4af855d0b6a05f45718001157a2c0a075c05f01c3257c4d2406382c6333202fc0630d6e000c45988b70b3601d400083b101d21c04462805f0036350c4ac87b70f7a1f4404881611a8a12241ce8a05076a0854457884501a203ac1978b3f14ba0d7c08386d5026502460b4816d0429017e0018701118a018c45988b70b3622f42c586f10cc602441da801b1a8625643db81890006006c45b88b312b2350c3db87bd076a062c422800100be0ab41ce88af01c203ec43440e18266038434e85d5145904ce3fb86d9118218bc31c888b040a294a048c003118a0a9c167888b01222114099839f0b8a22ba099c003116622dc0b040bf86be0cba031c00300c501d60018075000622b446a88d101662e7c29d8b0715b20084344813280eb22b46a788dc80c71bf446340618e021bf44d34003800600040318061120a0e741cf88e900022414363893512ce03a400d86db0a7601d445589050d8e1b6c29084a502ca0ed40be80bf029622220b2c90514ee21941c986c70db218bc36d8521094a0af40a58889017e0a8c4ce414b86723862030c063000601840b2839d073e05cc36384a501d229dc00d86db0db21484298853b0c5e2544494807502960ed40be80bf02f621f20a5ca67113e216425282bd02f621f405f89890b0e052a0bdc33914f505ce0bd8195031605f438086c7094a03a40b9801b0db61b646a1895904ae148431c875d13e602fc0c74173894a1b6c29080bf02e6220a0bdc3b50e021b1c0748a7700361b6c36c85210a7618bc0bd82d7165a0b3c31882570eba27cc0c7c20907260c8c1948339013e21d4515417b80360af4252895b125e217c13588a5155205cc44180bf0546265a0b9c339092500de0cc8ac5054e00dc0b68d7c806f14c4000803682cb000c11c406182e601840b240759b1209ac03a41738e0205941ce839f11aa23440b088e28237350c4ac811a82cb000c466416192b2006c6a1811b9a8a01d65b58a1c80c7000c031800104721b1c03a8263132501d600088e9135e0cf440b82390d8e29dc43289df11561c4c66d89aa80c7000c11c8c7b0dfa018c08d80910df6058403a856910b101d61c9856900e9058636381610ad2336c44f4161931a10b4452411b98f608e437e86c70126098c43e4093867a37da031c6fd00c31b1c13188dc80970d3c6b740038006012c5868950809700044b38427084a1074032806300c211bc234870112b6012c4f980931582214408a818b015a14fc09b409386fa2b543e1404b859e18e434640198d5e3482001c0010006062c00c81c30c2e0004001818b0032070c1b5819503060d840748b03054a012c2608175012503b607580ed0bee3222049c1c3012622347bf8a40809705f40c5819900020ec4074804b05f503ee2fb8d4b00720d9a025c1c306d20dac720804b0386024e56a80679dbe1fb2025c11d113e019c44e888d0d06162c5fd86f100e6046c315832d11320ce42ae848f00aa0bf42da809309d2012a020c5fb161500660208003076606640ca818303160d8400080fb0036362402e8b03054a0aac00c837d109a211c3db87d109120854068885b065e0cd42db83391d210066260818b000203a41b58175003223a4432899d0bce282200cc199032a062c07484c106d605d400c88dd1efe1ffa00cc36b01d213040ba801902a32fec7bf800c803301746c4801b11a21ee43a580190c7204ce38088e281f7000c0c580fb02570df417d40fb80020da407d81e10fb503ee001819906d603a407d88db02ea3dfc3f440fb86d203ec0f087fe81f70da413b858b02561bc202ec53b00b9010600080030316066402081c30c2e070c07d8db115aa1bf43ff413183ae1f6a095c1e10ea5010600183b3033206540c1818b00020102091c2ab02450106020863906c2041458182ab003636244ac812395d21d1400cc289050e0064027411b8c560be2083c05f05621a3434583f90909000e0488002820b24c449486fd126904064c786dd13050106020836902022d24730410191d21f044d74075931e054446e405d8c7a1b7a020c37d10ca217c37d8860800701fc00183b48067000402e83ad00660ebc051804101ed000e0018001059e0b3416383610036362408086db0dbe1a7431e828304f62c0c5e28169078203dc0798e55085e2cd400880750f061f9c3d183cd043619d41fe8d1e82030d84581816901e614ec298801b013e02c46c48105020e040436c811b111223a443285e71339046e08d887d0e02220a08dc11b0e02216446e85e71311046e5df885f0bce238a080c6d50201041e49489350e0224ba080cae90e8a013c080410586fa219442f870110b104061b48255198e0a2a001c091000503ee735889e812327ec3518de8806f0ebc01b87988007000c03fc2a70769000e0018ccd00060d84000807f075a2c0a03fc003076a03e464a801b00fa27244ac8d4480eb006c56881d5139d014649889350df624ba01bc01b0db61b7c5e28c930d8611243994003800605b400083b51afa00dc04f81c300a20b4c43f8b3d10cd01460338b3d05b500de04f81c300a200da033c8ab113e1c044524051967a33c446f400380060d840008b028007) (ReplayFast.packedGroup 6 0x218c4998963019601b437840cb800600041ce874f0e76160c6ba87d706161b44244406d92060df40364075965a0ed44fa82cf153101a6068832f066a27d410882d3165a17dc73c405f800626a402a86af0d6e130425280e91cd226442858199076a017c10a8bc101ee15cc1ef802b0de21a4c34a86790836268c1f0894680bf0a9c0cc80031266258c068832f13ea356c4da8be501ad011e00188c900aa000c4d68b7f01a2011c00189ad067a000437d89a916722a5402f40558006239a023c4c710c500261d88047001222f446d86f51302015442b818b165a0ed443d84871ba1015637a898102521bdc4bd8199165a0ed443d82cf06722cca004c001008e00241cf839d0dee015445b88bf033201a45968ec31d921cec44587d7020221142e38145166e169472a85851c7a040c64140698dea231202ac6f7073e0e741b08003094a03a402a80eb01f62fec034817d031606641d98c4b125225441cb8189066621f406985f70a4201d444f8989072e082459e80cb001901d672a876916321cac12c8cbf060603bc256406981f61bdc0018b2d00ea21d402b806902022102034cb2d10ea01a429085670aa62cdc21d861f076a0b5c72a886f0b4a38f45ba810381ee02c44fc4069872e2cb425280e901a61b9c5958867030a193421d85910a3e0a8403440fb8dee129446e88d501f6211c080c0ad03322d0407982d702761ff207dc3970dee23740cc8b2d10d61fe407d89bf16560ed444682bd0c9a080c4f540fb872e1bdc46e8199165a21ac34186b701d203ec08088d70b22384428f84671bba136426f850d0bbe103c20887ed08ee077c15a824c820331dc46f40fb819a237a075c0eb03321ca2075c39d00e201d45fd86f706c2000c25283b101d203ac0e080d30a4201c403a86f512b6217c44180ad075a04dc09d84c681d70e5c37a80eb0aa61644069851f027e288a075c883076a0e5c16388a50cd21b9c452800d05ce032c546407597f6197a038c6f511c5015637b805500c21bcc0468065958a263a030c6f311c9015637984d2808f000c648403793221bf44d640098012000c01b88c9115e1bdc45f8ec9093d00de11c800900c2015400080371bc60dfc19986f300ca060c0ca81990766312c4a8898f10fa27dc58185f705620ab4120868b03c618bc194872d008d019601b837f0666378c08a805700ca2cb4595833080af2cb443e4037800626440388369006e015c61b406180120154030819911b90186004806106fe1bcc1d880e900ea0d740818b2d13ad01d600480611bc6045402a8075015a1ff446e407586fe378c4238e41023a3774194872d1545018602a806080e33b2413440618006264401b80611856221a030ccf900bf3b2445440378d0600da02ac00300c2162c02a86f70de2017c036c68306d218ac15c84770f66221c596818b05e616fc3a940618dee261202ac0030dee015402fc26906fa0b3c502886280ab000c37b858b01d20dac23386830de20da431582b908ee04d433186fd135a000c4a385f506d62054252805f03160ecc431868b0d1e04743f2862f08f201cc2ae80551bfa119202fc003165633cc4544009800639fc03080091352231447f837f0666378c08a898d0332017c42f8065815a1ff202fc37f06d2017c491827114a1017e441818516a22292004c2390006002404f80ad00be1bd4431837d06d20ca402bc1d90fe10026001805f0006002437a80010006019402b888680cb258c0cc83ad199e01fc581406191c6000c37a88e680bf1bd446440098dea2642001c001000600244658abd0002002400188cb120a00046a78993016624d44b38b9f172e1484294853b0a7e0c1c1848865160e2b6401083c70d120b644e789ab1156187c2468381008339044b4403787621c92004c009006e353c3da40378006002445f85690006002445f88b7006d002602f80b3000212940748061062e2e7c1828307061214ec58380630ff62b64010872b00122e443ca877b0f3e0ebc1e68065055a0a9c1e5804103e5018637e805f009201b424c80e10e7214fc29d85290982018403a8003076203a4498895f10c23b1408d82a7073a08e403880bf02ea0dac1c088a70c72350c09140bf817202fa038c05f0092018403684990e7214a429d853f01c224c44af8ec502360e7411c80eb054a1a0c23b807081d70a9c430895f1262187c5ef88a70c72048a038c07500be018403687390a5224c44af804901661264070811b073a08e429f8861000600041d880e900e222141af8c5f178e0e0473540e182da0272038c06d09820fbc02f893100c2257c40987390a52126402486f10ae6163c2d885af013a046c1528073134a25140218aab083501b637e80010b3604144c1810100da305c1d8800301d20d7c442858b12be018402f80b301c225142748071087219ec315812101d6057c1cf823905ca0dc45ef812481d7000455e8ca1160501c6341807508ee0aec196406d8b3604044c1858b1026257c000810500c203ac4a284e900da10e433d862b024201c40af839f04720da41b880fb0249048640982a7073a08e41b483710d0a03ee0a0811d02920b7c039407180be2af40008ec5160501b62c5806101d625142748c1701f6204c4af868300061b4c1d880e912c211dc2878589054a01b403882b902360e7c11c836906e2048428d81bf0736))))) (q (q (q (ReplayFast.packedGroup 6 0x21f202acc7b00aa019437d8bbf133501962dd86fb0dfa1ffc7648a5080ab31ec37d806500aa31ec049877880cb1de463d8f2b068e1bec37e80010762019458d87ff00ab01b476489a9125e256c02a406d9d922312034c6e90df628a4764897280cb0d1c37d8611040e2dc463e808f044238a2023c809008d015602a805f8d4a1b6202ac317015e015436c405788820b0a02ac6c51b121b6436f86a50a6a2cd4023c317014208ba01bc00111b100ce37e8b2b113d00563348c090c8a2292004c59109b1000e55083390fe5000602380370002000c00489b116721c1c6ea801500660e5476488aa802b14cc00a84990002002472b88ca806700cc023c0090002219401b80150982000c4d880e9008e1b8c02a88cb016623a402f89f703ee039419a83691c7e0be202ac07711d1011e0008003001226c402388cb0166019403440478002002401b881711d20cf4541832c806f00240008047119600dc004800100aa011e0048001000626c4023818b00ae0e544558b2b00da14cc3e3406d802a02b459f4057808e00ce056818b002a00240008499000626c402b806d006622242438c3b11562cac3e340578dce148459f4047801200044d78003136212940748865072e011c37088e900ae01c444480d302fa00ca038c3391c2d015e1cb8074808f0054004800110ca024400189b1072e24d44b380710dce066429085670aa60ed45f885a50b5625a41538575010a10fc53c40158012000400a88cb008e00de31780b30002002449a80031362259c18b8b5915b201e402b8037088e1efc49d87c70766041a00ac001002a000c00489b1008e1b8c0368077867a287c61b40158002000c00489b1008e1b8c00a818b00662224199806c802b002400089af000626c402386e10dc618bc4b384a501d223a41998889006605f40c1819503320ecc06989930f8e0d84257801480eb390471f8969019a2672023c0090002011c02ac055119501a6373852116b101560598001000600244d88967062e2d641828521006e2414373818b00d1011e0048001000626c41d880470e1201b419e832d00aa1b940988c3680ab0cf44d88777094a03a437383970382386406940478012000400189b112ce01d40cc805510ca02b429987fd022a378c482839d008d01561d8800900ea166c391819900da00044d7800313620e5c6cb83330dce22242a9896900aa027c5a88c9880ab0004004800313620e5c48c89051742015203ac06d0012000400189b10f8e01c463184c714622222038c8650286156a036c009000223a202bc0010012259c02b4069870a2192032c38500bf278c4824057833200da02ac39f073a06640048001126a259c1da8b3101f201f439d8e3d198a32ca023c0ad008e03e2019cb2d0065011e056818b098e04dc09e8077027500ce79e89aa801300cc37b80330002011c1d98199032a060c00480b3189624a44a8831716b21a9c1828521163a1e3447c8b0300f20e143df86f5131a2b2c0834047808e00246648036808f00cc37b8951001200de059800100bd00ce0018047000200cc0cc8b38806700240198003008e012424c80e10df626a455e803700fe000c4b180011d862c0a01bc0470006000459c40338006011c35b80370332002455e807f0006239c00089630166018c0798b0301a200cc67b832e808f000c4d6800900aa218c02380b300921264070818b0006258c0008317140a0c14153805680ab000c4d680550252011c00480b3000626b4024849901c224cc1888001076203a418b8b59060a0c1c1848b0715b21e34010807917221e5c3e5879f075e0a9c1da81990a8a144410a80d1017e268c12483cc808f000c4b180090166000402389910332017e18b83b5060a0a9c03180579b462da2023c003130a24cc4b180090166162c73f86f1062e198c353830706122c743c68b0700c600845c7872b17220a9c3af879f01b60f3407a85f507f61a3a00acb0305621a2a004c001001212640238015116e22cc02b88c700be22fc0cc8091076a0a9c61d88450dea23147628ec910de2c0c3a7888b00ca356430f81851172083c4604065854e024435784990b4a16a427885230d9e1aa41b18b9c80bf1bdc02340578de6011a00ac4990982005402f80650dee312c59683b5059e31ac243805718762102032c4990dea1ca461d885e80bf0054000805f0d5e126409483970dee1bd404880691d8a01b410a8bc10ae611b41e186f100ca01c40cc8ac510de2cc459682a71ab2027c05180b116061b3c3c48a3c80e311b406588f880db0344197833900da06647648b2d10ce01c404f8c9680e32cfc290812c80db21f402b8e7501d901a602f86af072e1bdc00a86f5012226340cc83b5054e01a410a8b3101ee15cc04f86f10f12198c4418237087a08f42ea40698dee1bd44c6819912b624bc068832f0672220c4da8d5b1792035a00ac6f7002a126446e8c3b108d005602f80711d8a024437b839711aa23740cc8ec9158a2cb444682a710d61d3c1018329002a027c06a8b30802b234419487ed013e072407c8a5d002a1caa032c39706d2390431582b903c209cc0c2843a80c318ac15c847680bf017c03086f3011a1bdc032405b8a42016a02fc00100061bd46ea89a6808f002424c80031192011c357805500be024403484c7042a218c036819900e901b676285730006) (ReplayFast.packedGroup 6 0x74448e80711216241c01e884b0aca1adc3e640a78092008c3da8015104a247c0e8891d00e2242c483803d1096159435b877280eb01040e88015123a01c43da80490046242c412891f120e00f442585650d6e0c4c03a87cc8083074400a891d00e21ed402480231216209448f8907007a212c2b286b7062e0c14486403d814601240a48c730156063418b80f906361a94183801300c60a442bc8d911c962bfa00ac7b5007a066466480150082219449a80ab01c1010600a87b5007a06640248cc9074a0ed405182a7008221347cb81490156130407c807d1c7901063da803d0dd607440cc8cc9002a01041d086b7015a212405388430c8e11145b78ed0814f06641da82a7074a3324053404190c624cc05640158f6a00f40cc8cc903a200544d8893300820e941da82a7014f038c053404183a200544d883a11d0a240a00ac03d00021adc00a89790aca01047c788aa808300f4000801512f2159449a87b5033233247648043135624141c286e71b2e191402040158f6a00f40cc8cc9074204e400a8ec9074a0ed415380a701c623b449783851b2e048449140158dd6159435b801482731bac2b287b5007a04a40e886b7027200567c7803d00021adc00a86830e4504e60cc8049199200045a883a5076a0a9c16680a70e9e1e043c980e30786001c20f84290432151c2ed86ed0b49038e0cc83b5059a332407080af0f4e354201ec1d10092008c35b883d107e05ac1d08823007a20642b28402807b012401187b5104e20ac41f83a11046074441e803d150a1adc0c985271b322d041d28139054e148429b8445103a0b3450e87351a3219bc72d8c4503e2038a0e9cba50a4a14d41d2826a83a31b4c35b871e839f2c042b580bb18f1071619c832683870ab411f41c1867e2d1a0dfc1db00cd06a60a28368834f16e417c419d8076013c3a3873e831f0b2c2d6416586a62adc0b24189877e0dac08e8164824f0ed40f5807a820f0d145b88cdd031201ac09340dd820e0372082c10702090626083830082f7041c1114173820e160209fc107027d05a608385fe827b041c09e4165820e0b8a0b0c1071b2504d6083813482bf041c5a9411f820e047a03bc10713b501ce08380728087010c03b414b8d8e1b6453a827f0a2611c203bc305062a07a418b839f073a01da0a4c0ab1a1101963608064828b17342e140618b9a018205cc0b91299050e576894c8283366c4a6413f95ee253209ec9c5129904ee552894c826f35744a6413595fa2532099c22b129904c6114894c825b08944a641238c062532090c5bd1299046e2e683ee822317341f6410f88b6117c25b410797f61fe2077c1970b5102fe36380be81530c5c05d80a901dd03761a083bf057a2d4c06e810916c60caa082c38f105a2ab40d34103873e0e740878a7482030e3c51b40fb81762b64010831a81df08bc04940ed85621a3a075c30506c9038e02484a280cb00dc03240299ab600a2044c9c901121cd2070c317060e0c6c0cc80f301f20ed40b4807d00263bc206dc5310dbd035631c8a2481a70b2c58c40278002009a01fc03f19b9032e19f8b1a817f278c18286db00921cba02bc6391a861b6436f86910d8a168402b40b18db617cc36c407b8482091c0b182ad00f502b60c580ab062e0ed41d283a3060e0c6c48780f880bf07ac02f40a381420dba02fc63900be0c52049cd8900ba006c59a40918a3a2d2a047c5391785023652885bb132d021e6a18d671d7228746a289ee80ff0e543fa4079896e0f440884077803a354203ac31506360c1405588eb070a212a038c6eb123d01b621984390cc101a637782a71a3101966c48d6280ab066429c8ba5158a0a9c5c58d3f0b5633240b680851605005644d85650742223c1c286e71c820052025c6db0d8e23ea023c44f0511010e0ca8f86806f011c0f88d52801b0f0c1e284ce801302bc4f1400398f61bcc5248c7b0502000c11c800d0012234446a88e711c6237467f8199073e29d436c852512a60ed2019c035010d003637e8c7a800700cc63d800d000613dc27d80091896211c47388e300862372004c6fb18f5000e006800918f600cc00186fb0dfa237c62582050c2216dc1f788dd006e211c47388e3008701d4469403787a6132c2e584170086125a006cf0b000500260068c7b0066000c07480370472237c0048c73108d002627282050c2230142dc843b0aa216443008008806f31ec07480330dfa1bec00680030ca62374025803700aa01944cd405589ca362c25e8a1b08b20152032c09f00ca216a01bc61b0ca61bf427286fb040a301472c856d1436038c28d8036809731ec07480330a32237a01bc0371c21003663d804b068e2c6c0068a4a8097239c63d803300061bf4456834f0406012c26a86b911ba211c46f82ff0c5e12d419340558ada1644708851b19f600de1b885df04ca11da019c03718f600044ec400398f61bf437d800310ce21f476488828007015463d86fd18961bcc0348033068e351c001807100da2cac454889f112a01d629c8b3680e31bec37989a91692217c6d288c4800700cc001865e801b000c006406d8ee22162034c001113601a463d40658a722e7a019c05518f601940198ec9111900ce036818b006501b637e885880cb31ec5b986fb100d015663d86f318f61de402a8867068e29fa02acc7b00aa1bec44186fd1d92)) (q (ReplayFast.packedGroup 6 0x25646a181cf0445096e5058ac704b50a7e0f383070629016602c829e845f1c0c5bd40339b1208bc0194097939a1b1c53a809713a500d61538b2501f2018c01a826a863b01dc37d86b70e2a0672188cf2313390c3e18280490d510c2e594897c86070bdc3f04301802225ba170c2e100cd0bf616f843a85e70bcc03341df80ce077c2dd82fd067a237a17ec32d11bd0046008891484ef04e4011ca6d0d6e008a036c27700d9014e13b8052829b05343fa42f99a4e1fd2083c1070fe90bde5f787f4820b04143fa40dd81ba1fd2179ca8b0fe90bc676587f4830b06143fa42ed890e1fd2005c00b0fe9097612e87f482d305a43fa42eb9ce21fd2174cad50fe90b9e25887f482bf057c3fa411f823e1fd2172cb6f0fe90b8e55687f485c32a343fa426784ce1fd214ac2950fe90a3e14787f484db09b43fa42df8c9a1fd216ec2770cc10b661cc87f485a30ba43fa429f853e1fd2164c65b0fe90a661c187f484cb0dec3fa41fd83fa1fd2130c2ed0fe9094e1c687f4849f0e043fa424d87261fd2105c3870fe9079613b820a828707940a1422d845a1fd20a5c305062a278c0a581e903e232e2113cbbf038d032606487f4842f0a643fa420f92de25f44cd825310b5032e1bc80ca83a73b0c1cf8259058a087a04bc535012d02c61d186c103a602c413083b4838328dc3fa40879a86090a00fc01b0db61b7c5e284610d86112400f8086834f17b4335847f090611f416481a708ba1bbc10b86a30d9209942e98237013a33d20d3c5ed0cd611fc24185790afa09320b9c1730fe906764ce8051804a2452027c20f0fe900460008834801f0b1c1da81871ab606e410e400783d6003c4e98006801f0b1c5628d5b16820ab415583a3056207ac1208285050e067468985fb001e114431a804f0e8a1d2c028823d0d8a02c2003c2c7076a061c6ad8b4103d6087c0088c79044e1e1c003841f049e2a9a008c011063506761428287001e11440ce409d8af602720b7c535152505161ba87f4820331cc47d40cb867e0da419681010196069a080c369028a0702065c10105d20cfc1b580cb17460efc0b78124859315dc68b42018fc6091433a4189830e066c11341618956127424d827281fb19ac3668c4480a7014c2a640cb867e05840c4405380a60e44536405394da1c2c0338a6d0df208043fa8a030c5e1c3c04680fd0bea11fc34882cb0ef2032c56680528197032c44442018aca01d41008c7712290806745816b140601dc33041778a3a05dc10041538002054a043c08707990ade36186c5044505c60b8807282c30da40b082b706590b0e75c8d67019e350c11142bb9942095a0e5c0a30c960c1c0e541b5836a0ae603884ba82cf18640b341f3846e360a0b3c04503e6059a15acb211b810abe35683e1001a133c35384a1062e02d435685d71c66133c157864b0d4e072a0a6c2dd1961020e33582cf07460e9434783b50d16110c041863304ca0532154c5ef13b900fe03381db007d0a8e2cc81fa82cb0f846fd403f94d60d140b2803e8543018c10e429b836a1b9a14bc1c900cd0a4e0e881d919d509ee6c481f104e5024e13d8092815314c4054429193a60e7c0f489d505160962146c4a5004d0a2e16682bf043d0a0e14185a48513011427e81128507020c2d142818af2020213fc6e70caa0da213ec1d1097506f631081bc84f70fd416441ed83e208ba054c01b0db62f1436f8ad10d861124054823e837b17bc70a41ab835606f4039416783da106a078c4c30dad025e00e81e701e2188c0758167012e0bda13cc04904462c04404879d04e5058e2268621047d021e3d1822280af0ed40b186390d16015c1588086807b1d5401e41d38eaa074a054c7550151049e3aa812681631d5405840898eaa0222056c755015901ee3aa807a82971d540a540658eaa0192021c7550085015e3aa805682071d5408140298eaa00a2070c75501c1024e3aa809280d31d5403442758eaa3162043c755010d09ce3aa89ce84e31d542bf426f8eaa24ea135c755139103c63aa80f084d31d5440842658eaa3462131c7551ef909863aa840884b71d545fa419f8eaa067a12cc7551c4d095e3aa8d50849f1d5469140d78eaa035a126c7550ead09263aa8ca6848b1d5462d42438eaa287211fc7550fbd08f63aa8ae8846f1d543db42318eaa1ee2115c7550e7508a63aa8292844f1d543a742258eaa1d32111c7551669087e3aa8734843b1d54581421b8eaa27e210cc2cb181d08261c5835a802b1c3c00a42078b361c82102c59b0e35080e2cd87228403166c2c941fb8b6a1ed20dec1bd0f6906ae0d587b4837706ec3da41f789c21ed20fac4ed0f6907ce28187b483db12443da41e58b161ed20f0c7010f6907662ac87b4836306c43da41d78e321ed20eac5b30f69074627c87b4836b155c3da41978a0a1ed20b5c70d0f69052637b87b482731c5c3da41218e0a1ed2071c1b50f69029e37e87b480eb1c443da407189ea1ed200ac6f50e1a0052020c6f30e161c2400a40339992368429a8d60802b00545368023804a2dea00ac04900461ed400a8825123e01c40e8891d120e242c051803d10961594020809f015e01d418a80a711d60ea436683a701c60e6444881e9122a354401985b907a900ce0cb89070a1e2c2417b83d306ca242413c827d090200ca071c04900461ed400a8825123e) (q (ReplayFast.packedGroup 6 0x1b9c087806d00f233a2010c92b0086001600982fb00020084495899b000a028c53288fb0d8e0c141cf89e30576274c53a89cd015e1c9c22681cd06ca144c2a181190ede1f3a002c01305f606840248021133624ac07080af014606641da82a71ad2004c17d86c7073e0c1415d89d3000a1c9c04481cd00fa02041b286a901e203da009c03b1256062c05583b500520a9c18d80f9006a018c11d801300fa086a01dc92b0076062c05583b500860b3415f82a0807724ac0564031925607840a18331132d0086000854d01d20082014c18b01560ed476280ad062e0b1418282a0804300c40a48a3b006200ec010854f0052045c04683b5058a0b24762892b01c202bc05582fb02e623ec1cf829704ad00ee0cc814880632dec010854f147600a4164803103420e845bd4031859224ac0b8402984ba0bc40184021804200a451d803185f600c40a48b7b074223b4056403181560c5c18288ed01c100a60108299004e10ec16f82f105360bec0c9826d05be0a641da82bd00b20db40358124804f158417c402184ba061417e401f82922dea00cc0b5014a09ca006ca61003e003400c88d10a9a0fd41598b8d05f60a4446f88cd070a03347208106803300342a68a61003e2e3402782fa801b1534530801f001a2e3417d80011476006416c80d90042274c01880290a42159c2a982830b461cdc5ad80bb02d202a4013800108fe17dc1698241048e00ec39f873d0e56084c11240a990da0b9443b40298a9a2e3417d80190151008600f854d14c22e3417d800d00320b6411b802103821bd406d808d01da0fd407d81d312562752010ca61001a007c06f80d90a9a2e3417d801905b214842d1880505ca00540468c2f0e6e324c010886d03a603b407d89d48043187c39b8c9303ce07bc0b0861f0092008421f85b904e6126c641831300521b444364029805223ea06fc54d000228ec15a821501a215340008b1f1475036600c854d171a0bec0c385a50a420e7c06d40a993a6036a00cc54d046e00640c38b2b05450066000823714761ba45c682fb01520f0c64a8c930032027c29082b510e22d4416381b903d6356c10e817d11da0aac1c28c15050902a61fa82b3000228ec5c682fb052202a40f481eb0e561d7c06c8215056a21ec43680df070a0542054c315060e2024395874905160ed40cd81890556334a00fc00d0a9a29845c6801f000220f449980a90566239c0b4888713da2d4416381eb1ab620240c38749043e0aac6688e8c8153007c499854d14c207fc481816d13a60fd407d80a883ff15345c681fe82db24cc48189d3073e0fd40144169868a3edc15a400d803e3244530800d004f0054046400d8a9a00045308237004e28ec374801f001a05a459582cf1d8605b410e82b10b3e1a3c2fb85e902822a420b4c54d14c22e3417d82d9003e003406d856702d20bac1728c7082d323ec2dc88f28063325464988ed013e14840b440278a9a298411b86e9003e00345c68027002a0234018835681b70b640e088fb05d6036a018cb2b05660b3c1fa8ec302da167c2ce8c93043a1cc44e582b10fa61e94347868d006217d431d83cc846f0a345bd40db83821f82013c3070a9a00345c682fb062a07a4177400d8a9a2e3417d83f501f6009c06d800d11a20a44027c2d911be013c06681078b72235a006c04901f60fd41cf89e3000228ec0768107056a074c3b089d5012a0032083c1d313aa324c438859d165903b60008a3b13c6027c4e98361171a0bec0f481e705b203b443f804f019a1322076c2d9020d036e013854d01f60fd44998bf903a5009e2a6802716f603ec1fa839f13a6023437a893300520a44054cbe50e4d00c65f880310955007e2a6853119261b6c6b480db178a1b0c224823714c2007c2988c93015217d459b847f076603b40c4424f849e0bea093c2c7024d08a616385f700ad002616985f503d60ed4681812704822ea40bf80cf001104a60f08b7a81130c7c0444009855a087a002c9d302521b1c495822900120012114c92b0085001600287270142278a002c39d073e0c1400281cd06ca04643b68ec50451042e1a9810a867b00fc46f4311867e37da029c0ab0166014c17d42dd83ae265a151c6f5011909de113899a840f0524151419d93321bcc0ce415d82ba0bea0d8c20b05ed06860b988fa832f154417d4171815a0bea099c32d065e04cc0b84153922a04de0a9896e822317c443f40c7818e0bea064c45705b9008e0538022816f1bfc011404183620bea011c1df026e2984011819700ee01041884023804604e45bd8137016e081c385899b067a0444103870b13361b043f0853113ce29d431c80c882230d5418e8a5b132d02de13b8137016e06845bd40b7816e1c2c01140b793362dec18e89a9164e04444a380e91c0e261426d80b711cd04de011870b19222dec35b831d026e141c27f84f3127225cc7a78e07027d04de01181370271081e1aa8a5a82ab0e2404782fa826f0554369831d040e0d544b7813714b605545bd86b7004a370c49c81111c0e25ac26d80df11b10cf66d982fa82ab05545bd433999d60bea0aacdb302aa0bea129c25305f50cd60ec82fa85270a4c17d4333859618e464340e381c60bea116c22d00cd0aee4e981ef03ce0e741cf82ba866317a4195c2cf00ad067e0cf831f806e087a0e7c6c30c62279a00dc3f50036) (ReplayFast.packedGroup 6 0x245446f833704120ee43f04011800224540118997005600440aa820a8023000448a8011106a00b41a58302805b077c4cc8023002220d40008915021621fc52b802b132e0d2c4958bbf06660b2c06a808f1ae211f403c811712de14c40e789e7047a1a8c3cf84ab0136011a015c02b002220d401680c512de14fc3f08023132e000448a834b178606c2016c001122a008c4cb802d04160dcc75e88fa805b004441a80011c9a2452015c001122a004441a81bb069601f41df81df1332008c00888350002245403e810b10fe295c03c8997057a00b40158047800224541a58c9d064100b602b82bd00f20d2c03e83210376042408981f503aa057406d82950116039c01681348047011c000891503ae008c00888350002245402e81d706960efc0548db3008d017602386c1000224540eb83b700022454008883506962d3c78d40118002245466f8010808f000411789148023000448a801100ae011c0eb82270415011e00089150022075c02b83230fc2089c0fe402d8bd212ca008c8df00022454008802d008e0d6a016c011064e237c0008915184e084419780d1045e265c0ef8999013e1f840e48b1b026221fc2f48b1101e6063407a80c7005a25bc2188b6480ab0dac0368072808f000448a80239b6601f2008c1db0fc1000602a80010022266418e899700462ecc41a402380aa00444cc80250002008c01e831d132e023c4cd401191be0ec4008830100ba011c43f405d800200442a6806b133614fc1d881530602015449582c711be0cec1978fab01a225f410a86db076a1b14361819302fe01740f9406b91be0ec4008815300020154035887f058e2d0400f406b87620044180804786760a72008c8df1bfe0154000887f058e004450288348023237c0628ea10676287a000c05500d620d403f887f002200045a8401181b2011c02a807f10fe0ec4163806b106a0c04008807b125610b411480f90256020c47d40f990fe20d419481e304be0ae449f404780aa01ac41a899b0012007c0238ec9132d03661d880d9033a266a06cc3b100f6036411c812b037e0ca206cc6c713320c7402a808d977e1b6203fc3b100f6237c0fc81c480d70ec403d806b069a07e4193406b80aa0ec403d88df03ca3a8202ac66511be0ec402a80d900f60bca02ac08d11f601fc41a806b00aa062c43f8c63076a265c15e80f90d8204a207cc1070db1023603f883500d601540c5887f165a020e1d082da80ff01fc06282511d4101fe46f807f11f60ec4180854d00d60cec3f081fd14ee036403d832080ff0994007406b8762266c03f806b06021f8417b833b11bd01ae0358083133600240238997018a023443f82ed11bd0236631883481070ec4035807b80f2031c180406b85c2266a007c2e90fc1001e16380070386003a000c0010a9a066407c403999ca2662009c039002501a61d383a904ad00264cd810f00d20024460406781f60182004c0250d6e0ec4004801500d500260b5808d004a05ac672893f0742237c47d80090232019a004c92b004a0024041887e80d3043c034816b011a3cc4460800300ce0464167892b023a0ed446f808310fe2f44131807a8107000c51d82b50106050208ec02502d6019c4d9811d036a04da08ec003147604ec46f411985320ba2034c10f00d228ec00188c080d30ec409b80250d6e13f47988119021e230408e806912f9046605380c301ca029408c86e680d300941d288df0af224ac355819304c62d0476b887f07460a0403481dd0281047608788c1026e1294260820f1256098c43f82b511bd046623a806a822f031c192410f9336043c09f83a1035223ea088c111027d043e1bf8f30820f18bc11640fb836e057207cc18b066903de091812d0495002e1108045156e002a078c17907b103b656b831881c30384147836c81cb065c25d406181860cd425c405980b201841b440e182b60bea06fc15705f5036e0ac82fa81b3093417d40cd85b20bea064c1a305f503060d282fa8177053c17d40b983660bea056c1ad05f502a60d782fa814f159417d40a5870a0bea044c37705f502061c882fa80fb0e2417d407981820bea038c56305f501b608e82fa80d71ba410140638dd2081202cc6f116f5015e0908b7a809f029c5bd40478dea2dea021c6f916f500f63798b7a8077096c12440378d62069a01ac003024d00c61cf82588053000c01e40218d9e0c3a00bc6af0379004e2fa8b5c800b1adc00b400380ee004c002802516f6000c4cc831d1dfd004e002802516f6029c63d800580ee0014495801303323b241da8997014603840578033002a266a009c02111f624ac002801305f600042a680e903b200a403881f7127e00c44cd816b070a1b9c4cb8ce5029218bc16780090d162dec43f88df0cd627dc07280b88063012401480010a9a01c44958005002600dc6c480310d0607845bd83a30d822e94138826f0a220ed437782cd040100c6495899719ca0caa014c0290d060b6c0028031059a24ac01b8244806300a44958005006e1a0c1da8195048a0b6a014c01305f600042a681d9004223ec4958005132e0b3c01484c116563b140be803113360e14373806d13ee38fc06482068063060c5df819f006e1b6436f82ab008e0ada014c005132e0b3c010892b00260bec000854d12fa00a44cd805719ca37cc0188b7a8053076447d838500ce)))) (q (q (ReplayFast.packedGroup 6 0x1b6c6b481e310fe14d4130828901ee273449f8017047d007e53888fb001e0044004899b12561b1c36d8d690a6a0e7c761839d010d005653888fb000223040078003106a0044004899b1256005446f834510fe007618283171ad2025a00ac009133629c447d86c7000223040078003106a004449588df068a21fc16986d9076a18c40cd810280270004460800f000620d4009801512de13fc00e80011182003c001833910690056004899b002623ec2b4801080270004460800f000620d400980ad019201cc12782e280270004460800f000620d400980c309fe03945388015142a04340898b13003a12e406f8415036d0076004801f1335005600088c1001e000c41a834911bd004e0088009133615342988a710095003e004899b00261b040078915002200044608049125629c447d8305004602a41dd83bd0172030441a8073054a0054014802b1332018c18a86830db60c5c6b481e3003a025c4e688df10fe072c0b180f702f6112c2ea402b922a0eec0158dc6805329c447d800100522302015cd8b12fa237c25d84fb127e381c0994015922a008c05c80c100e60ef4538801511f5008e004899b002224540098a7111f6008c015852500c61a0c00088c1060a094c49588df004e21fc04b8316805700240c040238002230453888fb004600a604f89e28047003c48a80b704a6008c06d8d8b02ea33bc46f40238012266c538801f956623ea00ac00f04a60004460819700e202ec4e9843b03c6099c10b4013922a08bc4cb8253002200044608009133624ac00980a90172030441a807305c623ec18286c713c6274c0b78d690146350c0578273046207343b7830c802700044608013002a278c47d4013922a08bc4cb8253002200044608009133624ac04f801511f60c143638013106a0c5405080af0db635a4290853501b604546a18365039a09ca009c0091336000446086c7060a265c495833d10fe1b6431b8631062a35a400e81e704f1003e4b78915002200244cd800f0ad223ea008c0011182004400188350526004a00dc34515f23372009c009133629c447d86c7000223041828011076224ac2a6815305b6237c00d801e80230004460891504a6038c02b81d7002225bc19a801511f60c140098835074e008c18b8115013e036a013c2d109b9008e00088c10012266c18289970d8224ac18b81c7014202bc318836517320c52009c015002225bc48a80e304a6004c1a088de802b2454007c253001d004e19a81d10186018400a811301b6104c04881fa802324540718253002200244cd8001118201bc009811f11f6057c03680e08043030c13e401f800223040018835009221fc4f282b4802b0cd40e880c300cd004e004899b000202fc46040119332013c09c8050801300044608015132e009c0098915001200044608015132e0b3c00f8023001a129400188350da60124495820f01862cac0be819b030e00a447d89d313c600c41ce88df17a207c40f4876113aa0d1404a80990512133401080110c763562014c0230002230400a89970012004c48a801f001a000c41a8b2b02fa030c05382cf014a0574026827e804f00240098915003e064c5954009800223040098915000620d44958027003e064c00a8997058221fc00488fb060a237c15a89d31b320ed418b82d7058a02d41cf89bb137a1c9c12181cd0d9e03ac5ce812f0b55002600088c100262454013801f002a265c160887f0da6002400188350532237c15a84c106d605040bb8058804f004c48a80011182000c41a80cd0046007c00680a70186009c37382df0876039458484fd01e1007e3698013122a002400f40238da6004c48a8009007a2662009c001118224ac387870b008601d44cc8013004600a441a802b11bd008e009800100ea010c460892b005220d4011833d10fd008e385899900260004387899700ea010c36988c11256295c01188fb07520e9c06787dd043e120c0c882d50d1e1a4431086ed0c8614dc2d34023820a237a009c0010e162664387899700ea010c1d888c11256237c009802b106a00b406588fb060a278c18a80af004607a44be80690af2120c077402d8e16266400088c100ea1c3c46f8013005620d40408997125621fc5e88a57059606e410c80d311f60da412a802d12de029c5658286805b02cc60d820d01da0c1c184852f199500ae0008997118200fc1a0887f14ae311c0c74013808e00b438589990002230403a804300561c3c4cb8a7111f60e9c02483a9060a0ec44958a5700a60c6460881ef03ce08ac3d68013027e03f4335803707c61a3c11a85d88027304411587a51622004c59280d7079e00ec2248acc80a700b44b780a714e223ec385899900ea00ac46f870f132e010c04f8053077602e425f84bb078e004c49f84e312fa03f409940538002230401580af0142027c387802d12de029c03a8043132e29c447d83a707520204495815d009a327c10f89d503921f82016c001118201d4021802b14e223ec1d383a9060a1b4c49580b3063200b4023c87f0622237a016c0b3094a03a460881ef03ce09a410f8b6913aa05f402d87368057237c040870b13321c3c4cb8075008620d401f810510fe23ec52b8835007e21fc1a080a901ba1f8409d82e701fa25f2011c0e90002230404f8e8100a6029c5bc893e8023265c49f8ce5176d0006008899b0002) (ReplayFast.packedGroup 5 0x3c0eb808c801f0cfc0a28013004d002e00380011182237c0088005007e040441a40058022001446f800d0002230448a8153000620d41a28045017a002c0b3811b025a2adc09e400b8016007c006400b800a237c00880011182002c48a400591be0034004899b00022304003892b127e00440028915007e20d40558ba51b320c5c2a0852d060a0c1c47d831b04f608cc0a28727004e05f40174005802224fc46f800d0012266c00088c1000e24ac0018025106a0ad41a28ba51b32150429681c7000a003c6c4822303da396a007c683047e005c5a3400591be0004460800d0022000c002800e802324ac00088c10012266c003800d10fe098c48a82c305b90036006801080272dc40d5400d8026013c4cc88df001a00044608003106a0ad426080150036265c0b3811b0755006e004899b000223040038003106a051c1a2892b06622d1a00ac01311be003400088c10017000c41a834500161f82009c011127e013c4cc88df001a00044608003106a0ad41a283ab0552006a007c9990002230449f8003106a0ad41a28233000e00e45a3832f01a20aba006c87f000e00044608009133624ac16182da800f237c0068001118200244cd892b000e003c0098021122a00fc00a40218026001c0068009133624ac05840138026075c004899b000e089c0064013800e0004460891502a6000c19a80211069003e003800d00022304004899b1256003c009801580ca20d2009c01311be0d041f94013801e001c004899b001a24ac0588914801f003400088c110fe00244cd800f00be0b72007c87f000e0004460800d122a00940888034800f237c006800913360004460892b000e003c01f833f106a052c47d8b710112015405c82f5077d003e009896f000e237c00088c1122a000c41a82b5068a030c007899907560054144893f0896006e196821102c9005600088c1122a001c46f8003106a0d1405680c916e201ca007c01312de00044608915000620d406188df001e001e0038915001a00244cd8001118221fc02f801c800f003400088c117a221fc00a8009000e266a00ac8df000223040118057122a005400188350082030c0e8801a8047015c43f800d0012266c49589150026013c4cc822905b5007e0048276803b08bc4cb401592de004e00088c10012266c006892b0125004602b8914801f13fc5068a20801b005400088c1001e000c41a800d015a0324039801114e223ec00f88df0012266c49589d3003a078c43f894901fe0532006c0011182003c0018835002a237c185800f002626640008011001a29c447d801f11be265c00a800913361b1c4608003106a030c49589d3003a)) (q (ReplayFast.packedGroup 2 0x1c004899b000a36cc005892b00022304004899b000e21fc161801c801724ac004899b000e001443f89150582002c1f881930a720bfc6ad8d690db616ac361844304e9002e4958001118200244cd8005000e064c29c893f171235a414f8b9f0b561b0c23d8018800b00244cd800d0d82237c00880050016) (q (ReplayFast.packedGroup 1 0x2c11980091336001c002853900022304024892b122a000c0c9883511be0ad417f8d990db62e7c2d583b50d4602d4042868700660a9c04e826a8017) (ReplayFast.packedGroup 0 0xee000c000800913362304003800b000a369419e88348007)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h3 h27 h28 h30 h31 h44 h50 h58 h64 h66 h73 h113 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,(R (R Z1839 u44 44) u164 164),Z2678⟩,⟨⟨(R u7 Z342 7),Z3994,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1088,Z2029,Z2858⟩,⟨⟨Z581,Z4062,Z581,Z581⟩,Z1233,Z2266,(R u128 Z3298 128)⟩,⟨⟨Z762,Z4143,Z762,Z762⟩,Z1534,Z2401,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3943 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨⟨Z443,(R Z4011 u50 50),Z443,Z443⟩,Z1127,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨Z635,Z4079,Z635,Z635⟩,(R Z1335 u89 89),Z2329,(R u128 Z3314 128)⟩,⟨⟨Z782,Z4159,Z782,Z782⟩,(R u31 Z1557 31),Z2450,Z3633⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),(R Z2776 u50 50)⟩,⟨⟨Z478,(R Z4028 u50 50),Z478,Z478⟩,Z1187,Z2170,(R u57 Z3106 57)⟩,⟨⟨Z681,Z4109,Z681,Z681⟩,Z1426,Z2349,Z3353⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2532 113) 121),Z3696⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3977,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1049 u5 5),(R u101 Z1940 101),Z2802⟩,⟨⟨Z538,(R Z4045 u27 27),Z538,Z538⟩,Z1212,Z2250,(R u128 Z3198 128)⟩,⟨⟨(R u7 Z710 7),Z4127,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2372,Z3425⟩,⟨(R u113 (R u65 Z856 65) 113),Z1773,(R u113 Z2636 113),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3924,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z908,Z1848,Z2684⟩,⟨⟨(R u71 Z361 71),Z3998,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1100 u30 30) u150 150),Z2035,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z593,Z4067,Z593,Z593⟩,(R u57 Z1245 57),Z2270,(R u128 Z3302 128)⟩,⟨⟨Z769,(R Z4147 u50 50),Z769,Z769⟩,Z1538,Z2409,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u37 Z1882 37),(R u101 Z2736 101)⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R u7 Z1141 7),Z2135,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z652,Z4089,Z652,Z652⟩,(R (R Z1339 u89 89) u122 122),Z2335,Z3318⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R u31 Z1569 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3964,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1017,(R u37 Z1911 37),Z2784⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4032,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1194,Z2189,(R u57 Z3116 57)⟩,⟨⟨Z688,Z4113,Z688,Z688⟩,Z1430,Z2356,Z3375⟩,⟨Z811,Z1723,Z2583,Z3743⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3981,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨Z546,(R Z4049 u27 27),Z546,Z546⟩,Z1219,Z2254,Z3211⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4131,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2376,Z3443⟩,⟨Z869,Z1799,Z2652,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3932,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1853,Z2688⟩,⟨⟨(R u71 Z367 71),Z4002,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1108,Z2054,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z597,Z4071,Z597,Z597⟩,Z1288,(R u37 Z2278 37),(R u128 Z3306 128)⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,Z1542,Z2420,Z3555⟩⟩,⟨⟨⟨Z157,Z3952,Z157,Z157⟩,Z969,(R u101 Z1889 101),Z2755⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R u31 (R u7 Z1149 7) 31),(R (R Z2142 u58 58) u170 170),(R u57 Z3010 57)⟩,⟨⟨Z665,Z4097,Z665,Z665⟩,(R (R Z1391 u89 89) u123 123),Z2341,Z3323⟩,⟨⟨Z797,Z4167,Z797,Z797⟩,Z1606,(R u128 Z2469 128),Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3969,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1021,(R u37 Z1915 37),Z2792⟩,⟨⟨Z493,(R Z4036 u27 27),Z493,Z493⟩,Z1199,(R (R Z2195 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨⟨Z696,Z4118,Z696,Z696⟩,Z1436,Z2362,Z3385⟩,⟨(R u1 Z823 1),Z1749,Z2613,Z3752⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3985,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4054,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1223,Z2258,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u71 Z736 71),Z4135,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2381,Z3469⟩,⟨Z881,Z1818,Z2656,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3939,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z938 u3 3) u27 27),Z1868,Z2692⟩,⟨⟨(R u1 Z396 1),Z4007,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1123,(R u57 Z2067 57),(R u128 Z2900 128)⟩,⟨⟨(R Z621 u5 5),Z4075,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u128 Z3310 128)⟩,⟨⟨Z777,(R Z4155 u50 50),Z777,Z777⟩,Z1546,Z2434,Z3610⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,Z980,(R u101 Z1901 101),Z2768⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u71 Z1171 71),(R Z2165 u105 105),(R u128 Z3095 128)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4105,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,Z1422,Z2345,Z3327⟩,⟨Z802,(R u128 Z1650 128),(R u121 (R u113 Z2519 113) 121),Z3670⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3973,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1028,(R u101 Z1936 101),Z2796⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4041 u27 27),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1205,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,Z1441,Z2368,Z3412⟩,⟨(R u65 Z843 65),(R (R Z1761 u66 66) u97 97),(R Z2619 u179 179),Z3810⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3990,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1077,Z2011,Z2837⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4058,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1227,Z2262,(R u128 Z3294 128)⟩,⟨⟨(R u71 Z749 71),Z4139,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1530,Z2388,Z3491⟩,⟨Z892,Z1830,Z2666,(R Z3906 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3919,(R u1 Z6 1),(R u1 Z6 1)⟩,Z901,(R (R Z1842 u44 44) u164 164),Z2680⟩,⟨⟨(R u7 Z343 7),Z3995,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1089,Z2031,Z2859⟩,⟨⟨Z582,Z4063,Z582,Z582⟩,Z1234,Z2267,(R u128 Z3299 128)⟩,⟨⟨Z764,Z4144,Z764,Z764⟩,Z1535,Z2404,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u37 Z1876 37),(R u37 Z2710 37)⟩,⟨⟨Z444,Z4012,Z444,Z444⟩,Z1128,Z2086,(R u57 Z2924 57)⟩,⟨⟨Z641,Z4082,Z641,Z641⟩,(R (R Z1336 u89 89) u122 122),Z2330,(R u128 Z3315 128)⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,(R u31 Z1562 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z186,Z3961,Z186,Z186⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1908 37),(R Z2778 u50 50)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,Z1189,Z2183,(R u57 Z3110 57)⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,Z1427,Z2351,Z3359⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R u113 (R Z2537 u97 97) 113),Z3701⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3978,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1050,(R u101 Z1941 101),Z2806⟩,⟨⟨(R Z540 u73 73),(R Z4046 u27 27),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1213,Z2251,(R u128 Z3199 128)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4128,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u31 Z1458 31),Z2373,Z3427⟩,⟨Z864,(R Z1787 u3 3),Z2639,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z913 u66 66),Z1850,Z2685⟩,⟨⟨(R u71 Z363 71),Z3999,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1101 u30 30) u150 150),Z2048,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z594,Z4068,Z594,Z594⟩,(R u57 Z1253 57),Z2272,(R u128 Z3303 128)⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,Z1539,Z2414,Z3525⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z961,(R u37 Z1883 37),(R u101 Z2742 101)⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R u31 (R u7 Z1143 7) 31),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3000 57)⟩,⟨⟨Z653,(R Z4091 u50 50),Z653,Z653⟩,(R (R Z1388 u89 89) u95 95),Z2336,Z3319⟩,⟨⟨Z794,Z4164,Z794,Z794⟩,(R u31 (R Z1574 u27 27) 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3965,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1018,(R u37 Z1912 37),Z2786⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4033,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1195,(R (R Z2191 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨⟨Z689,Z4114,Z689,Z689⟩,Z1432,Z2358,Z3380⟩,⟨(R u1 Z814 1),Z1727,(R Z2593 u122 122),Z3745⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3982 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,Z1220,Z2255,(R u31 Z3227 31)⟩,⟨⟨(R u7 Z723 7),Z4132,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2378,Z3445⟩,⟨Z875,(R Z1813 u97 97),Z2653,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,Z918,Z1857,Z2689⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,Z1112,Z2055,(R u128 Z2890 128)⟩,⟨⟨Z598,Z4072,Z598,Z598⟩,Z1296,(R u37 Z2285 37),(R u128 Z3307 128)⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,Z1543,Z2430,Z3560⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,Z970,(R u101 Z1891 101),Z2757⟩,⟨⟨Z456,Z4020,Z456,Z456⟩,(R u71 Z1161 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4099,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R (R Z1392 u95 95) u123 123),Z2342,Z3324⟩,⟨Z798,(R u31 Z1614 31),(R u128 Z2473 128),Z3665⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,Z1022,(R u101 Z1932 101),Z2793⟩,⟨⟨Z494,(R Z4038 u27 27),Z494,Z494⟩,Z1200,Z2205,Z3158⟩,⟨⟨Z697,Z4119,Z697,Z697⟩,Z1437,Z2365,Z3386⟩,⟨(R u1 Z825 1),Z1752,(R (R Z2615 u49 49) u179 179),Z3754⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4055,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1224,Z2259,(R u128 Z3291 128)⟩,⟨⟨(R u71 Z740 71),Z4136,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1527,Z2382,Z3471⟩,⟨(R Z887 u50 50),Z1819,Z2657,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z942 u3 3) u27 27),Z1869,Z2693⟩,⟨⟨(R u1 Z398 1),Z4008,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1124,(R u57 Z2070 57),Z2908⟩,⟨⟨(R Z625 u5 5),Z4076,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),(R u128 Z3311 128)⟩,⟨⟨Z778,(R Z4156 u50 50),Z778,Z778⟩,Z1552,Z2435,Z3611⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3957,(R Z163 u3 3),(R Z163 u3 3)⟩,Z982,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2769⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u71 Z1174 71),(R (R Z2166 u105 105) u122 122),(R u128 Z3096 128)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4106,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,Z1423,Z2346,Z3328⟩,⟨Z803,(R u128 Z1651 128),(R u121 (R u113 Z2523 113) 121),Z3689⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3974 u50 50),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1030,(R u101 Z1937 101),Z2797⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4042 u27 27),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1206,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z702,Z4124,Z702,Z702⟩,Z1444,Z2369,Z3415⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z1762 u66 66) u97 97),(R (R Z2620 u49 49) u179 179),Z3811⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3991,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1080,Z2022,Z2847⟩,⟨⟨Z575,(R Z4059 u50 50),Z575,Z575⟩,Z1228,Z2263,(R u128 Z3295 128)⟩,⟨⟨(R Z754 u95 95),Z4140,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1531,Z2389,Z3495⟩,⟨Z894,Z1831,Z2667,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3920,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R (R Z1843 u44 44) u164 164),Z2681⟩,⟨⟨(R u7 Z344 7),Z3996,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1097 u30 30) u150 150),Z2033,Z2869⟩,⟨⟨Z586,Z4064,Z586,Z586⟩,(R u57 Z1242 57),Z2268,(R u128 Z3300 128)⟩,⟨⟨Z765,Z4145,Z765,Z765⟩,Z1536,Z2406,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z952,(R u37 Z1879 37),(R u37 Z2716 37)⟩,⟨⟨Z446,Z4013,Z446,Z446⟩,Z1129,Z2117,(R u57 Z2925 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4085,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1337 u89 89) u122 122),Z2332,(R u128 Z3316 128)⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,(R u31 Z1563 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z187,Z3962,Z187,Z187⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1909 37),Z2781⟩,⟨⟨Z482,Z4030,Z482,Z482⟩,Z1191,Z2187,(R u57 Z3111 57)⟩,⟨⟨Z685,Z4111,Z685,Z685⟩,Z1428,Z2353,Z3372⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),(R u113 Z2570 113),Z3706⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3979,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,Z1957,Z2807⟩,⟨⟨(R Z541 u73 73),(R Z4047 u27 27),(R Z541 u73 73),(R Z541 u73 73)⟩,Z1215,Z2252,(R u128 Z3200 128)⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1472 u30 30) u157 157),Z2374,Z3428⟩,⟨Z865,(R Z1788 u3 3),(R Z2645 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z3928 u50 50),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z914 u66 66),Z1851,Z2686⟩,⟨⟨(R u71 Z365 71),(R Z4000 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1102 u30 30) u150 150),Z2051,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z595,Z4069,Z595,Z595⟩,(R u57 Z1254 57),Z2275,(R u128 Z3304 128)⟩,⟨⟨Z771,Z4149,Z771,Z771⟩,Z1540,Z2415,Z3545⟩⟩,⟨⟨⟨Z155,Z3950,Z155,Z155⟩,Z964,(R u37 Z1885 37),(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨Z453,(R Z4017 u27 27),Z453,Z453⟩,(R u31 (R u7 Z1146 7) 31),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3001 57)⟩,⟨⟨Z656,Z4093,Z656,Z656⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2339,Z3321⟩,⟨⟨Z795,Z4165,Z795,Z795⟩,(R u31 (R Z1578 u27 27) 31),(R u128 Z2464 128),Z3651⟩⟩,⟨⟨⟨Z247,Z3966,Z247,Z247⟩,Z1019,(R u37 Z1913 37),Z2788⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4034 u27 27),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1196,(R (R Z2193 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨⟨Z691,Z4115,Z691,Z691⟩,Z1434,Z2359,Z3382⟩,⟨(R u1 Z817 1),(R Z1735 u50 50),Z2594,Z3746⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1221,Z2256,(R u31 Z3231 31)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4133,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R (R Z1497 u95 95) u125 125),Z2379,Z3446⟩,⟨Z876,(R Z1814 u97 97),Z2654,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3936,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,Z1860,Z2690⟩,⟨⟨(R u1 Z389 1),Z4005,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1114,Z2056,(R u128 Z2893 128)⟩,⟨⟨Z599,(R Z4073 u50 50),Z599,Z599⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2294 37),(R u128 Z3308 128)⟩,⟨⟨Z775,(R Z4153 u50 50),Z775,Z775⟩,Z1544,Z2432,Z3608⟩⟩,⟨⟨⟨Z159,(R Z3954 u50 50),Z159,Z159⟩,Z971,(R u101 Z1892 101),Z2762⟩,⟨⟨Z457,Z4022,Z457,Z457⟩,(R u71 Z1165 71),Z2158,(R u57 Z3013 57)⟩,⟨⟨(R Z674 u142 142),Z4101,(R Z674 u142 142),(R Z674 u142 142)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2343,Z3325⟩,⟨Z800,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2483,Z3666⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,Z1023,(R u101 Z1933 101),Z2794⟩,⟨⟨Z497,(R Z4039 u27 27),Z497,Z497⟩,Z1201,(R (R Z2217 u105 105) u123 123),Z3166⟩,⟨⟨Z699,(R Z4120 u50 50),Z699,Z699⟩,Z1439,Z2366,Z3388⟩,⟨(R (R Z833 u49 49) u145 145),Z1755,(R (R Z2616 u49 49) u179 179),Z3756⟩⟩,⟨⟨⟨Z334,Z3988,Z334,Z334⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4056,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1225,Z2260,(R u128 Z3292 128)⟩,⟨⟨(R u71 Z742 71),Z4137,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1528,Z2383,Z3475⟩,⟨(R Z889 u50 50),Z1822,Z2664,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z943 u3 3) u27 27),(R u37 Z1873 37),Z2696⟩,⟨⟨(R u1 Z401 1),Z4009,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1125,(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z628,Z4077,Z628,Z628⟩,Z1326,(R u101 Z2317 101),(R u128 Z3312 128)⟩,⟨⟨Z779,(R Z4157 u50 50),Z779,Z779⟩,(R u31 Z1555 31),Z2439,Z3613⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3958,(R Z164 u3 3),(R Z164 u3 3)⟩,Z989,Z1905,Z2773⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,Z1182,(R (R Z2167 u105 105) u122 122),(R u128 Z3097 128)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4107,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1424,Z2347,Z3351⟩,⟨Z804,(R u128 Z1652 128),(R u121 (R u113 Z2525 113) 121),Z3690⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3975,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1046 u5 5),(R u101 Z1938 101),Z2798⟩,⟨⟨Z525,(R Z4043 u27 27),Z525,Z525⟩,Z1209,(R Z2221 u123 123),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z704,Z4125,Z704,Z704⟩,Z1445,Z2370,Z3420⟩,⟨(R u65 Z849 65),(R (R Z1763 u66 66) u97 97),Z2630,Z3813⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1082,Z2025,Z2855⟩,⟨⟨Z576,Z4060,Z576,Z576⟩,Z1230,Z2264,(R u128 Z3296 128)⟩,⟨⟨Z758,(R Z4141 u50 50),Z758,Z758⟩,Z1532,Z2392,Z3496⟩,⟨Z895,Z1834,Z2674,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3922,(R u1 Z17 1),(R u1 Z17 1)⟩,Z905,(R (R Z1844 u44 44) u164 164),Z2682⟩,⟨⟨(R Z360 u136 136),Z3997,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1098 u30 30) u150 150),Z2034,Z2875⟩,⟨⟨Z588,Z4065,Z588,Z588⟩,(R u57 Z1244 57),Z2269,(R u128 Z3301 128)⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,Z1537,Z2408,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z954,(R u37 Z1880 37),(R (R Z2722 u49 49) u181 181)⟩,⟨⟨Z447,Z4014,Z447,Z447⟩,(R u31 (R u7 Z1137 7) 31),Z2124,(R u57 Z2928 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4087,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1338 u89 89) u122 122),Z2333,Z3317⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,(R u31 Z1568 31),(R (R Z2459 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3963 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1910 37),Z2783⟩,⟨⟨Z485,Z4031,Z485,Z485⟩,Z1193,Z2188,(R u57 Z3112 57)⟩,⟨⟨Z687,Z4112,Z687,Z687⟩,Z1429,Z2354,Z3373⟩,⟨Z810,Z1712,Z2579,Z3742⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3980,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1053,Z1958,Z2808⟩,⟨⟨(R Z545 u73 73),(R Z4048 u27 27),(R Z545 u73 73),(R Z545 u73 73)⟩,Z1217,Z2253,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4130,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R (R Z1494 u89 89) u95 95),Z2375,Z3430⟩,⟨Z866,(R Z1791 u3 3),Z2647,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3930,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z915 u66 66),Z1852,Z2687⟩,⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,Z2052,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,(R Z1256 u27 27),Z2276,(R u128 Z3305 128)⟩,⟨⟨Z772,Z4150,Z772,Z772⟩,Z1541,Z2418,Z3550⟩⟩,⟨⟨⟨Z156,Z3951,Z156,Z156⟩,Z966,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u7 Z1148 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3002 57)⟩,⟨⟨Z659,Z4095,Z659,Z659⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2340,Z3322⟩,⟨⟨Z796,Z4166,Z796,Z796⟩,(R u31 (R Z1579 u27 27) 31),(R u128 Z2467 128),Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1020,(R u37 Z1914 37),Z2790⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4035 u27 27),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1197,(R (R Z2194 u44 44) u171 171),(R u57 Z3123 57)⟩,⟨⟨Z693,Z4116,Z693,Z693⟩,Z1435,Z2361,Z3384⟩,⟨(R u1 Z819 1),(R Z1737 u50 50),Z2601,Z3749⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3984,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1060,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,Z1222,Z2257,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u71 Z733 71),(R Z4134 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1498 u89 89) u125 125),Z2380,Z3449⟩,⟨Z878,(R Z1817 u97 97),Z2655,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3938,(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,Z1865,Z2691⟩,⟨⟨(R u1 Z392 1),Z4006,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1121,Z2061,(R u128 Z2896 128)⟩,⟨⟨Z609,Z4074,Z609,Z609⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),(R u128 Z3309 128)⟩,⟨⟨Z776,(R Z4154 u50 50),Z776,Z776⟩,Z1545,Z2433,Z3609⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,Z976,(R u101 Z1895 101),Z2767⟩,⟨⟨Z458,Z4023,Z458,Z458⟩,(R u71 Z1167 71),(R (R Z2164 u105 105) u122 122),Z3052⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4103,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1421,Z2344,Z3326⟩,⟨Z801,(R u128 Z1647 128),(R u121 (R u113 Z2516 113) 121),Z3668⟩⟩,⟨⟨⟨Z293,Z3972,Z293,Z293⟩,Z1025,(R u101 Z1934 101),Z2795⟩,⟨⟨Z500,(R Z4040 u27 27),Z500,Z500⟩,Z1202,(R Z2218 u105 105),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z700,(R Z4121 u50 50),Z700,Z700⟩,Z1440,Z2367,Z3390⟩,⟨(R u65 Z840 65),(R (R Z1760 u66 66) u97 97),(R (R Z2618 u49 49) u179 179),Z3757⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3989,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z2832⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4057,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1226,Z2261,(R u128 Z3293 128)⟩,⟨⟨(R u71 Z746 71),Z4138,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1529,Z2385,Z3488⟩,⟨Z891,Z1825,Z2665,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,(R u37 Z1874 37),Z2700⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,Z1126,(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨Z629,Z4078,Z629,Z629⟩,Z1331,(R (R Z2325 u105 105) u125 125),(R u128 Z3313 128)⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,(R u31 Z1556 31),Z2444,Z3632⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1906 37),(R Z2774 u50 50)⟩,⟨⟨Z465,Z4027,Z465,Z465⟩,Z1184,(R (R Z2168 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z679,(R Z4108 u50 50),Z679,Z679⟩,Z1425,Z2348,Z3352⟩,⟨Z805,(R Z1653 u95 95),(R u121 (R u113 Z2529 113) 121),Z3691⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1047 u5 5),(R u101 Z1939 101),Z2799⟩,⟨⟨Z529,(R (R Z4044 u27 27) u50 50),Z529,Z529⟩,Z1210,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z705,Z4126,Z705,Z705⟩,Z1446,Z2371,Z3424⟩,⟨(R u113 (R u65 Z853 65) 113),Z1765,(R u113 Z2632 113),Z3816⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z3993 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,Z2028,Z2856⟩,⟨⟨Z577,Z4061,Z577,Z577⟩,Z1232,Z2265,(R u128 Z3297 128)⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1533,Z2394,Z3500⟩,⟨Z897,Z1837,Z2675,Z3913⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
