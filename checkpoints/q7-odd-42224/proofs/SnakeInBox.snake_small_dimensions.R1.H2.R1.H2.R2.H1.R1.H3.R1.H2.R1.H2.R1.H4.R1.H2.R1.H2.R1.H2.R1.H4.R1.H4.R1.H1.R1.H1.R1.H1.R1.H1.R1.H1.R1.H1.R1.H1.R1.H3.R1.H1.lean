import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171975) (lf 57349) (lf 57349)) (lf 11476983971) (lf 56630687899719) (lf 679987)) (node (node (lf 5167751181) (lf 105565196386356) (lf 5167751181) (lf 5167751181)) (lf 92919941079177) (lf 6107603027) (lf 3211535)) (node (node (lf 99516071190675) (lf 14227767368) (lf 99516071190675) (lf 99516071190675)) (lf 26941055115281) (lf 15101305037) (lf 3440955)) (node (lf 6241394715) (lf 172627352502314) (lf 132506789404841) (lf 3506535))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 12175328519692063703106) (lf 2105533)) (node (node (lf 1695889) (lf 13087719478) (lf 1695889) (lf 1695889)) (lf 7181017131) (lf 120960776315076) (lf 3408153)) (node (node (lf 30238650343447) (lf 15435874383) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 122609909481630) (lf 3342663)) (node (lf 10805829787) (lf 106115557138605) (lf 13355938164705535475754) (lf 3506545))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 14832738501) (lf 17248952545)) (node (node (lf 82209907429036952849055752) (lf 13893107776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915728511117) (lf 999917878962077846) (lf 3326247)) (node (node (lf 7895918115861830975622) (lf 15302574166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 7181492323) (lf 3391829)) (node (lf 2214797329) (lf 106115691421873) (lf 1957999) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 100067101294636) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 1712209) (lf 3318163)) (node (node (lf 1677893651) (lf 14362001475) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 1117012018962530456) (lf 3178801)) (node (node (lf 119307280507017) (lf 15436071014) (lf 119307280507017) (lf 119307280507017)) (lf 12148048020) (lf 1612345298024710182) (lf 3293535)) (node (lf 123708011454617) (lf 680003) (lf 62129856716849) (lf 12214255623)))) (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 29139809902627) (lf 963883583311200390) (lf 3080313)) (node (node (lf 112159850864772) (lf 12080242740) (lf 112159850864772) (lf 112159850864772)) (lf 128104447402121) (lf 102157552558725185994768402) (lf 3326223)) (node (node (lf 117108257235077) (lf 15435874376) (lf 117108257235077) (lf 117108257235077)) (lf 62125695672337) (lf 53332690034775) (lf 3408193)) (node (lf 6241624097) (lf 172626681348122) (lf 136904835899561) (lf 3178861))) (node (node (node (lf 4630585349) (lf 10201194520) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 1679437) (lf 17248919741)) (node (node (lf 1695903) (lf 116560447045686) (lf 1695903) (lf 1695903)) (lf 11678343330) (lf 120960574849172) (lf 3522841)) (node (node (lf 47832447049751) (lf 16643981391) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 1585320401457348688) (lf 3457353)) (node (lf 12819095707) (lf 105565801316524) (lf 1639371844329750604) (lf 3424627))) (node (node (node (lf 73735) (lf 11274879016) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 14832738445) (lf 141303956250817)) (node (node (lf 11879456905) (lf 15302393920) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 123709622509781) (lf 3457321)) (node (node (lf 13745439023113) (lf 14362329174) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 130307766132901) (lf 3539285)) (node (lf 6509830161) (lf 141300197744801) (lf 62129856897071) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 11543314476) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707295297670) (lf 62128917192781) (lf 3416479)) (node (node (lf 5704425491) (lf 1867843) (lf 5704425491) (lf 5704425491)) (lf 12819226791) (lf 6376087579) (lf 3424565)) (node (lf 720660063086346376) (lf 170427993702438) (lf 131407277777063) (lf 3408225)) (node (lf 1008911880453079192) (lf 1613893) (lf 1657386792527724592) (lf 1597447)))) (node (node (node (node (lf 1335429) (lf 16643981319) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1477224663142154308) (lf 141303956185305)) (node (node (lf 647185) (lf 123157382692916) (lf 647185) (lf 647185)) (lf 1044931881915957412) (lf 1531274456545771540) (lf 3490067)) (node (node (lf 954846693886673028) (lf 14227767375) (lf 954846693886673028) (lf 954846693886673028)) (lf 62126769446929) (lf 69825498701855) (lf 3522881)) (node (lf 10478164998020239933460) (lf 532541) (lf 1117020816129425576) (lf 3260783))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 5436448781) (lf 210015244632158)) (node (node (lf 1140957193) (lf 126456051843126) (lf 1140957193) (lf 1140957193)) (lf 59926672416811) (lf 47834326425623) (lf 3490077)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 141302345490649) (lf 3195211)) (node (lf 14966841503) (lf 105015575691422) (lf 132507057823917) (lf 3408249))) (node (node (node (lf 1122439) (lf 117659019165736) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 663631) (lf 3187075)) (node (node (lf 1204243) (lf 12885934144) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 123709622509721) (lf 3244331)) (node (node (lf 1261021641035644936) (lf 136354475212896) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136125460) (lf 127558718357668) (lf 3473751)) (node (lf 53330676293657) (lf 869299194305052832) (lf 69826438291503) (lf 10200743943))) (node (node (node (lf 92918464454789) (lf 117659287601196) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 62127843385361) (lf 3490053)) (node (node (lf 5704458261) (lf 16107044931) (lf 5704458261) (lf 5704458261)) (lf 1450033) (lf 6510321755) (lf 3359031)) (node (lf 972865490711134344) (lf 1396146124410372118) (lf 1071984270166769830) (lf 3514795)) (node (lf 2617548835) (lf 11953832472922519257092) (lf 9445818464107210014928) (lf 1105992)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 647245) (lf 16712007896)) (node (node (lf 9961593105864873607174) (lf 136351522422836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 121510599237829) (lf 3277079)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 2214846487) (lf 35738221977645) (lf 7315742763) (lf 3408241))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 7315496973) (lf 210015244632158)) (node (node (lf 5435957257) (lf 12885450816) (lf 5435957257) (lf 5435957257)) (lf 90673421238057828838834188) (lf 1540278906820018198) (lf 3211559)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 434227) (lf 9445746397716005191840) (lf 3211601)) (node (lf 4362346527) (lf 175926223011872) (lf 15906676909) (lf 3506553))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 1712335) (lf 3252619)) (node (node (lf 82814444134824463330082835) (lf 1597519) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 136903762026649) (lf 3391789)) (node (node (lf 84122774184073) (lf 16644866168) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 61029808365607) (lf 3162463)) (node (lf 123705863954585) (lf 1153027620096835744) (lf 131957436039342) (lf 11543085063))) (node (node (node (lf 756683911430455428) (lf 131952938975276) (lf 756683911430455428) (lf 756683911430455428)) (lf 1333088032240467976) (lf 132506252353681) (lf 3383707)) (node (node (lf 3556941829) (lf 1032259) (lf 3556941829) (lf 3556941829)) (lf 35737416622121) (lf 6510321741) (lf 3506487)) (node (lf 221203) (lf 12752183446) (lf 132506789404901) (lf 3359079)) (node (lf 6644097059) (lf 125908377182341) (lf 9445818464106941382832) (lf 14227767303))))) (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (lf 93469629776035) (lf 98530627489893313900199942) (lf 203416228479026)) (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402149) (lf 5704933395) (lf 3244303)) (node (node (lf 117108257235091) (lf 14362001480) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 14832804045) (lf 3522875)) (node (lf 6241345549) (lf 172627352502298) (lf 136904835915945) (lf 3539303))) (node (node (node (lf 872488965) (lf 10201096216) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 1695949) (lf 1941725)) (node (node (lf 1302663) (lf 12214403126) (lf 1302663) (lf 1302663)) (lf 7181000739) (lf 990910679573102740) (lf 3424537)) (node (node (lf 47830836387863) (lf 15436734566) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 1843297) (lf 3375433)) (node (lf 10805829783) (lf 12953559221) (lf 1941613) (lf 3539313))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 15906480325) (lf 17248952513)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (lf 103915460010125) (lf 122060287959190) (lf 3375401)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 6913024035) (lf 3424597)) (node (lf 4362346521) (lf 106115691421857) (lf 62129856929895) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 105564659515436) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 53331750395977) (lf 3326211)) (node (node (lf 29138736029715) (lf 14362894422) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 1117015867454554264) (lf 3309873)) (node (node (lf 88520954912905) (lf 136355548954736) (lf 88520954912905) (lf 88520954912905)) (lf 103366241058964) (lf 1612349146650951718) (lf 3318163)) (node (lf 123708011454609) (lf 811075) (lf 1657386792662171728) (lf 12214919222)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436144742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 1035941177349128326) (lf 3080313)) (node (node (lf 112161729912964) (lf 13893009460) (lf 112161729912964) (lf 112161729912964)) (lf 128104984289445) (lf 1744981) (lf 3440913)) (node (node (lf 117110136316053) (lf 16107044936) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 69825498701915) (lf 3440961)) (node (lf 6241296397) (lf 1548349) (lf 136905372803241) (lf 3195245))) (node (node (node (lf 4630618117) (lf 13892780056) (lf 4630618117) (lf 4630618117)) (lf 125906229469349) (lf 5436448837) (lf 17248788669)) (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 990910679573102740) (lf 3391773)) (node (node (lf 84022336846697872777953286) (lf 16644694136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 1585320401457348640) (lf 3490121)) (node (lf 14966579355) (lf 106115691372719) (lf 1639370194860736556) (lf 3539315))) (node (node (node (lf 188423) (lf 11274936360) (lf 188423) (lf 188423)) (lf 30239724199971) (lf 15906480269) (lf 141303956119745)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486540) (lf 136903762043093) (lf 3506473)) (node (node (lf 18143619768329) (lf 15302656096) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 128108474179749) (lf 3359063)) (node (lf 6510092321) (lf 106115557105825) (lf 69826572574767) (lf 3473791))) (node (node (node (lf 40134926016521) (lf 11543371820) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 53331750395921) (lf 3449251)) (node (node (lf 46732801122323) (lf 1867971) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 12765570287955625000986) (lf 3473717)) (node (lf 7969714099905612644488) (lf 170427993702422) (lf 128108608413863) (lf 3440993)) (node (lf 1008911880453079184) (lf 46734412161093) (lf 132507057856689) (lf 1105987)))) (node (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 1477220814650114056) (lf 140754200363224)) (node (node (lf 385055) (lf 15302295604) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3522835)) (node (node (lf 954862087250813074) (lf 14228774996) (lf 954862087250813074) (lf 954862087250813074)) (lf 91882494582086001678942224) (lf 69825364451415) (lf 3547567)) (node (lf 10478164998020239884300) (lf 4094074925) (lf 1117024664621465768) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 15302066200) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565637) (lf 6241755205) (lf 25636626542)) (node (node (lf 5435957261) (lf 131953610063926) (lf 5435957261) (lf 5435957261)) (lf 24741897609229) (lf 52232641372183) (lf 3522845)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 141302345441489) (lf 3244363)) (node (lf 8191210140627843104918) (lf 1581121) (lf 16175177933) (lf 3424633))) (node (node (node (lf 1237127) (lf 123156577386536) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 647239) (lf 3195139)) (node (node (lf 1543675923) (lf 589891) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 136903762043033) (lf 3309867)) (node (node (lf 1261025489527685128) (lf 15033417824) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 129757741613220) (lf 3490135)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 110620845065368920025317422) (lf 10201653272))) (node (node (node (lf 92919001325701) (lf 123156845821996) (lf 92919001325701) (lf 92919001325701)) (lf 10920688686960707141640) (lf 62128917192721) (lf 3514795)) (node (node (lf 29138736029701) (lf 16107724912) (lf 29138736029701) (lf 29138736029701)) (lf 26941189365801) (lf 6241869909) (lf 3408183)) (node (lf 972865490711117960) (lf 105015642742935) (lf 127558852591782) (lf 3539297)) (node (lf 2885984291) (lf 125908377247941) (lf 9445818464107210014896) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 745551) (lf 140754200363224)) (node (node (lf 1187975) (lf 12080627764) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 121510599237781) (lf 3293463)) (node (node (lf 17044108140563) (lf 15034081376) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 6375612447) (lf 4362575925) (lf 7449960547) (lf 3441009))) (node (node (node (lf 10000375941) (lf 10201579544) (lf 10000375941) (lf 10000375941)) (lf 8412526037914533249156) (lf 14027432133) (lf 17249018097)) (node (node (lf 3288604689) (lf 13087801408) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 3227943)) (node (node (lf 118209782145171) (lf 136353669906516) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 9445746397716005126304) (lf 3342673)) (node (lf 6509830175) (lf 1441187618913386528) (lf 130307497500845) (lf 3539321))) (node (node (node (lf 13745036271621) (lf 136350717116456) (lf 13745036271621) (lf 13745036271621)) (lf 127004935774371) (lf 1695943) (lf 3260675)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 136904298930329) (lf 3440941)) (node (node (lf 119307280507029) (lf 1867902) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 56631493189671) (lf 3211615)) (node (lf 123708011454623) (lf 1597507) (lf 131407076245678) (lf 11543830572))) (node (node (node (lf 3020038157) (lf 136350985551916) (lf 3020038157) (lf 3020038157)) (lf 1333091880732508168) (lf 1080987069898670284) (lf 3326217)) (node (node (lf 5704425477) (lf 1597566) (lf 5704425477) (lf 5704425477)) (lf 62125695688745) (lf 6241820749) (lf 3522871)) (node (lf 745499) (lf 12282282134) (lf 136904835916005) (lf 3408231)) (node (lf 6644129827) (lf 954875284410613892) (lf 9445818463007429755056) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 1867783) (lf 286725) (lf 286725)) (lf 1351717) (lf 98531217785703672605851654) (lf 2039929)) (node (node (lf 112711552868493) (lf 13087703092) (lf 112711552868493) (lf 112711552868493)) (lf 97318121824393) (lf 6107619411) (lf 3260687)) (node (node (lf 117110136283283) (lf 15033172040) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 123160135106764) (lf 3350935)) (node (lf 4093911061) (lf 172627352436762) (lf 136905372803301) (lf 3441003))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 1679555) (lf 1941693)) (node (node (lf 1433735) (lf 12214460470) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 120960776315028) (lf 3473689)) (node (node (lf 47832447000599) (lf 16107044943) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 53332690051105) (lf 3408201)) (node (lf 12819112095) (lf 12953559213) (lf 62129722712109) (lf 3359091))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 13758931085) (lf 17248821441)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (lf 6936768500368374268044) (lf 118761685827734) (lf 3408169)) (node (node (lf 7896026205551422750854) (lf 131955757547606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 417827) (lf 7181459491) (lf 3473749)) (node (lf 6509830169) (lf 141300197744829) (lf 69826572574827) (lf 3383707))) (node (node (node (lf 40134925950981) (lf 11543273516) (lf 40134925950981) (lf 40134925950981)) (lf 6715398561535624495238) (lf 62127843418185) (lf 3350935)) (node (node (lf 46730922074131) (lf 15033172035) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 6376104027) (lf 3375413)) (node (node (lf 119307817394325) (lf 16107159664) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 13208364209366475784230) (lf 3342687)) (node (lf 864779649745617040) (lf 1614019) (lf 1657386792662171696) (lf 12885426183)))) (node (node (node (node (lf 1106053) (lf 16107044871) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 44535120453701) (lf 3080313)) (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (lf 128104984289417) (lf 51132995510293) (lf 3457297)) (node (node (lf 117110136283269) (lf 16643981384) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446953) (lf 69825498701911) (lf 3473729)) (node (lf 6241624085) (lf 4362575925) (lf 1117024664621465828) (lf 3211631))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 6241787981) (lf 15906611389)) (node (node (lf 927837191354318982) (lf 123157516910646) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 1761367) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 1032271) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030800529) (lf 1585320401457250336) (lf 3539273)) (node (lf 12819095703) (lf 106115691372703) (lf 16175177957) (lf 3252619))) (node (node (node (lf 319495) (lf 13892911144) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 8707854109071898083468) (lf 141303419248833)) (node (node (lf 14027071633) (lf 131954281152576) (lf 14027071633) (lf 14027071633)) (lf 8707709974640019669132) (lf 119311441764505) (lf 3522857)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 129757943210180) (lf 3408215)) (node (lf 35736342700049) (lf 141300197728433) (lf 69826438324327) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 13892943916) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 62128917192777) (lf 3457285)) (node (node (lf 1677893637) (lf 15435874371) (lf 1677893637) (lf 1677893637)) (lf 16040583343) (lf 1810525) (lf 3506485)) (node (lf 972865490711134356) (lf 1396146124410372118) (lf 130857454854342) (lf 3473761)) (node (lf 1008911880453030032) (lf 42336097181701) (lf 141303419314385) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 1032199) (lf 1204359) (lf 1204359)) (lf 10773096719422698307588) (lf 1477224663142154248) (lf 17181909224)) (node (node (lf 647199) (lf 126455917625396) (lf 647199) (lf 647199)) (lf 1044928033423917192) (lf 12544200348022960848916) (lf 3211543)) (node (node (lf 954862087049461892) (lf 14362001487) (lf 954862087049461892) (lf 954862087049461892)) (lf 106114751783085) (lf 69825364418591) (lf 3178821)) (node (lf 1302559) (lf 499765) (lf 1117024664621449384) (lf 3342703))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 7315497029) (lf 25636626526)) (node (node (lf 2214731785) (lf 136351656640566) (lf 2214731785) (lf 2214731785)) (lf 59926403915789) (lf 1540282755446358086) (lf 3178785)) (node (node (lf 100615985504407) (lf 15302557780) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497320592) (lf 123709622460577) (lf 3342667)) (node (lf 1318945) (lf 1441187618913386528) (lf 16175177901) (lf 3449251))) (node (node (node (lf 1368199) (lf 15302197288) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 778319) (lf 3219847)) (node (node (lf 1812111379) (lf 1597512) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 136904298930389) (lf 3326251)) (node (node (lf 1261025489527668744) (lf 15436906598) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363464594523139899412) (lf 1892455) (lf 3539287)) (node (lf 87046201075363972919787536) (lf 1153027620231151776) (lf 110621361578709332567638062) (lf 11274616839))) (node (node (node (lf 92919001391241) (lf 15302230060) (lf 92919001391241) (lf 92919001391241)) (lf 1333091880732508196) (lf 101553901283135817486237712) (lf 3522821)) (node (node (lf 46730922074117) (lf 16643981379) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622125) (lf 53332555767885) (lf 3424567)) (node (lf 1269787) (lf 104465886920854) (lf 1071984270166769830) (lf 3195235)) (node (lf 6644080675) (lf 117111747289221) (lf 8892402629997261095088) (lf 1105999)))) (node (node (node (node (lf 1597603) (lf 98966247473176) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 876623) (lf 140754200363224)) (node (node (lf 1302673) (lf 105565330604086) (lf 1302673) (lf 1302673)) (lf 3154485291) (lf 119311307415701) (lf 3326231)) (node (node (lf 30238247673875) (lf 1867855) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 123710025162911) (lf 3227975)) (node (lf 6375596059) (lf 4362575917) (lf 7449960491) (lf 3457393))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 14832771277) (lf 17249018081)) (node (node (lf 5436088337) (lf 12885491776) (lf 5436088337) (lf 5436088337)) (lf 103915728511141) (lf 119311441649815) (lf 3260711)) (node (node (lf 118209782210711) (lf 14228111444) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 9445746397715736690848) (lf 3195219)) (node (lf 53328528793625) (lf 175926222913568) (lf 15906480301) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 11275321384) (lf 22541129293829) (lf 22541129293829)) (lf 100617059377319) (lf 1827023) (lf 3285391)) (node (node (lf 84672462880915) (lf 14227767363) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 1117015867454570708) (lf 3457325)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (lf 12617949348) (lf 1612349146651181126) (lf 3244383)) (node (lf 106113677861009) (lf 565315) (lf 1974385) (lf 12080021511))) (node (node (node (lf 5167521805) (lf 11543756844) (lf 5167521805) (lf 5167521805)) (lf 1333091880732491784) (lf 1080978823360118928) (lf 3326221)) (node (node (lf 5704687637) (lf 647240) (lf 5704687637) (lf 5704687637)) (lf 62126769446959) (lf 123709890928845) (lf 3359035)) (node (lf 2214813717) (lf 104465886920854) (lf 128108608659625) (lf 3424615)) (node (lf 11208532131) (lf 1026932878448541828) (lf 811091) (lf 14362001415))))) (node (node (node (node (node (lf 548869) (lf 1867911) (lf 548869) (lf 548869)) (lf 24741763391523) (lf 98531217821735768159698950) (lf 3080313)) (node (node (lf 94567664820356) (lf 12080185396) (lf 94567664820356) (lf 94567664820356)) (lf 128104984289447) (lf 5839151123) (lf 3293455)) (node (node (lf 99516071190661) (lf 1867848) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446957) (lf 1826911) (lf 3375425)) (node (lf 6241394709) (lf 1414163271698956314) (lf 132506789388457) (lf 3539307))) (node (node (node (lf 2483101701) (lf 10201137176) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 13826097346) (lf 1810621)) (node (node (lf 1433759) (lf 13893025846) (lf 1433759) (lf 1433759)) (lf 11678351531) (lf 118761551593620) (lf 3490073)) (node (node (lf 47832446984211) (lf 16107823216) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 53332689952801) (lf 3424585)) (node (lf 14966595743) (lf 12685058221) (lf 62129722466349) (lf 3391859))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 15906611405) (lf 141303956250849)) (node (node (lf 10805715081) (lf 123158187999296) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486564) (lf 122060220711062) (lf 3424553)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 417811) (lf 13060772241828601151522) (lf 3490133)) (node (lf 4362346513) (lf 141300197744817) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 13087637548) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 44535388905489) (lf 3391749)) (node (node (lf 3556941843) (lf 15033983072) (lf 3556941843) (lf 3556941843)) (lf 16040452267) (lf 6241869851) (lf 3391797)) (node (node (lf 119307817394313) (lf 16644030584) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 131407277777095) (lf 3375457)) (node (lf 1008894837821472912) (lf 1630403) (lf 1657386792661942320) (lf 12886007872)))) (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 44535120437257) (lf 3080313)) (node (node (lf 385041) (lf 117659824472116) (lf 385041) (lf 385041)) (lf 792726454291169416) (lf 1531274456545771588) (lf 3490065)) (node (node (lf 810731505810817156) (lf 1032264) (lf 810731505810817156) (lf 810731505810817156)) (lf 62125695639569) (lf 53332690001951) (lf 3506497)) (node (lf 10478020867438598586380) (lf 4362575917) (lf 1080992019110461608) (lf 3244399))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 7315529805) (lf 140753327849660)) (node (node (lf 1187857) (lf 15302311990) (lf 1187857) (lf 1187857)) (lf 26941055131661) (lf 52232641470487) (lf 3473693)) (node (node (lf 84023517546408279781031942) (lf 1695870) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607889) (lf 1585320401323032608) (lf 3162443)) (node (lf 14966579351) (lf 105565935485086) (lf 132507057823949) (lf 3375481))) (node (node (node (lf 581639) (lf 116559507521576) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 1695823) (lf 1157561459784024256)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 136904298930391) (lf 3195179)) (node (node (lf 1261025489527685140) (lf 131956428636256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136125476) (lf 129757943210148) (lf 3424599)) (node (lf 53328528744465) (lf 141300197630113) (lf 69826438324271) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 53331750363153) (lf 3482023)) (node (node (lf 3556974613) (lf 15436636262) (lf 3556974613) (lf 3556974613)) (lf 8781505959783715651750) (lf 53332555817045) (lf 3522869)) (node (lf 972861642219094152) (lf 170427993604118) (lf 130857454854310) (lf 3490145)) (node (lf 1335331) (lf 46734143692805) (lf 132506789224625) (lf 589831)))) (node (node (node (node (lf 1335431) (lf 1106046) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 1477224663142137864) (lf 17181909208)) (node (node (lf 647215) (lf 131953475846196) (lf 647215) (lf 647215)) (lf 1044931881915957384) (lf 1531274456545656852) (lf 3227927)) (node (node (lf 954862087250813060) (lf 14362992726) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030849709) (lf 105784551419033653416149022) (lf 3195205)) (node (lf 2214846491) (lf 499757) (lf 7449976939) (lf 3375473))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 7315628109) (lf 210015244632158)) (node (node (lf 3288473609) (lf 12214845494) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 1540282755446358038) (lf 3260709)) (node (node (lf 118208171548823) (lf 126458065109076) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 9445746397716005191888) (lf 3178833)) (node (lf 2214846489) (lf 175926223011888) (lf 15906676941) (lf 3473785))) (node (node (node (lf 1630343) (lf 126455112319016) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 909391) (lf 3227907)) (node (node (lf 1812127763) (lf 1695811) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 123709622493337) (lf 3375405)) (node (node (lf 88520954929301) (lf 16107995248) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136010772) (lf 61029808365639) (lf 3359067)) (node (lf 106113677910169) (lf 1153027620231053472) (lf 132507192058031) (lf 11275395112))) (node (node (node (lf 684626317392527492) (lf 126455380754476) (lf 684626317392527492) (lf 684626317392527492)) (lf 10920688686960707141640) (lf 132506252353741) (lf 3547567)) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688749) (lf 6510321749) (lf 3473719)) (node (lf 253979) (lf 12752183462) (lf 130857387475110) (lf 3228003)) (node (lf 2886000675) (lf 125907840311429) (lf 9445818464107209818288) (lf 1695879)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 876635) (lf 2105581)) (node (node (lf 1433745) (lf 12214362166) (lf 1433745) (lf 1433745)) (lf 3020251171) (lf 121510330671253) (lf 3375385)) (node (node (lf 47830433718291) (lf 1867983) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 123160269275294) (lf 3260743)) (node (lf 6375596055) (lf 4094074925) (lf 7181459499) (lf 3482023))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 15906513101) (lf 17249018049)) (node (node (lf 5436219409) (lf 12885549120) (lf 5436219409) (lf 5436219409)) (lf 130304007577765) (lf 122060287959238) (lf 3309863)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 450611) (lf 9445746396616225063072) (lf 3375445)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 1080994217999302828) (lf 3219847))) (node (node (node (lf 40133315338245) (lf 98967589650476) (lf 40133315338245) (lf 40133315338245)) (lf 127005875314855) (lf 1958095) (lf 3293443)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1008925627905638552) (lf 3522861)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 12617949332) (lf 1612349146651181094) (lf 3277151)) (node (lf 123705863905425) (lf 581699) (lf 62129856946257) (lf 12080701492))) (node (node (node (lf 3020005381) (lf 100067638165556) (lf 3020005381) (lf 3020005381)) (lf 97318121824421) (lf 5839167571) (lf 3162383)) (node (node (lf 46732801122309) (lf 1695816) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 15101305045) (lf 3391803)) (node (lf 2214813709) (lf 104465886920854) (lf 136905372803303) (lf 3457383)) (node (lf 11476967587) (lf 1630279) (lf 811059) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2002ca4d11bd000600280b7016a016c0468027004a008c0018001073e0d5c37286e90cf219ac37886ad0db6064c15d82b7086e122432a869514a604aa11ec299052e07f411e497792ee295610c835c94a70cfc1b4469b87460d72002c05d00be001442446618cc21a6a528c52f0cd61daa520c98f0c5d286623f8492936713dc50c88de86cf0d741af810113cd00160028025004e02d405b808d011e016c02e8a4106ce26cc11f805f00b2241c20182950b1226ec4864a4f8cd6290e3d9860893770ef4388c9bb0e211976304895e800b01640118025004e016c02f805d016a08fc046808f148202dc1b380050cba290a36cc2270f491976527865d073a0ed415b87090f821b62527c39f069a0adc37487b50db528662978a190e8129363ae860c949704041af4a49863e088c1474a458cd21ec4306400580ba017c002884893670e6c4d9834d0e7b260438440058e7a0014046808f00b601745208367047e02dc05a805f004e009402c83530dce19a438489b3148722f44838869063e089c14749b387360ed246fc4f7092d1b3e3df86ce8f4b16e42a74799844e154239ec05d00be1cf4424478987420d7239ec00500be1cf23bcc4930ebb262c3d8473d910e100c434871f874e0d72357c9b30d5518761118874800b0e5c002448982f62912002c23f011a023c02d805d14820d9c05b80b500be009c0128059000a0ed4384870b0cd219ac37387b3069a12222d4c63b0c39166646f801e8913182c4248a49052a100e443822b120d001e31e861c800b08fc046808f00b6017452083670002000c201812d091202e405b80b500be024401380250046001c00286af069a290c37286e70dd21cbc39886790cd219ac32886550f4a1e643d886db0f121ae415d82530b3216a44138609109222f44808907121a13642c486d78c7e187235ec7fb122602b22d4c47f0b52180c2ac85e68d5f017402f865d910e212445e89070cb30e8c2eac22b06b9146646481e11295122605b80b500ba017c02d80af004e00940118059072e17543348709076a12241a686e90cd61ab436d85188bab1aac36c8519832610dc15d44898852146415d86dd0cde1abc0c984ed09f213ec24485dd104e23fc45e8905120211f426b81e10ab7191429f4403811a023c02d805d14820d9c05b80b50122009c0128023000e001400086950d2e1a6432a86590cba1cc439e875d0f1e1af438f8253148605ec52282a1072e017411f80b7016a017c01380250046016420181930d561abc334866f0e121b741da82bb0a33169c244c489095f212448385871215122624484ae89630e8c31744af910220fc44b832b052d1226424855b120d100e046808f00b601745208367017202dc02f8091004e008c02c8007000610dc27c84fb05761b5c36c86790cd21d2c3bc87a50f861e643d88403096217f424484af0c6a14642ae44b1847e12c428b86030ab218e430685d51092292648385891219291e440863f113117564ad8849110e156e11582948a3317a42ea44b1896a146430185590c65100e046808f00b60174520836700be024400380010ab6100c2588602948b1cc4048800705421082521c39f069a1ba433586ad0db6064c15d843709ce16642104a41800a000c000812b04a21a643c986bc941f283c1db4a3f8af6184a51ec9d3077528ee3188a3993f61d9a51bc54906b928d62db8553088218ba519c9a70d8528c62658616945f1bc43e2869e945b026421086810f7e1cc2515c37706f606b40a04a2987d2129a513c3b913520daa512c5850c25288e27f84a4944315ec30a49ab93560eda50fc70f0edf1dc43b74a1d8c22152c2534a1b89b2186250cc7c10ed1285e2f28631142b27ec3cb4a13820a0d7a508c38b06b9283e31989d393a61f0a4f1c71113c618d23bec7b50ef928360858a0b87460d7a504c4ff09ae129237dc6770df5281e1cd8a0583960ee2501c5b9044e16242a74a0189ee27fe0e5852a93fb18ac1af49fb8f8a1f0a4fcc30d077927de1ae835f020a25f24fac63313e71df43da87c893e31ed43d949ef8afa15ba4f6c50d0a5527ae17f89e983860efa4f3c221046a007a4f2c5070c61278e33b87ce93c31f2437ac7b50de926364c6849693bf187c2a689dd87e6109a4edc4b713b31f243a7c7b50e9d275e2db842693ab07441de49d38f8a1c1a4e8c6770ddd273e0a889cd8dce1f0435049cb936a1bb24e4c1030949271e0ef80ac938b1e9430149c38e421a2604c86650d112706106834e937f076c0f180ac937b1bbc4ddc60d0cee1eea2d8c5b10462153a4dcc0df06bd26de0e883b8936b19cc3a341ff859e0b2c0ff82a893671f0438449b189b2185a4d7c9a70f5d26b63e2877893570da44d4c707134f1f1437849a5803e099c06d837a9347003c00c82389343162c30a499f8c1a26761dc899b8f6626663da870a932f064c0c8807f02f205dc4cac00b0132194c3df86808caf002c32c865693270cdc1a849918cee1c424c7c503084d2636384898b8f821d024c4c501084d261e00584210cae1eb439949858cd61ba24c1c7b113031f0437346e18cfe1ef4370497f84460d724bec2190452007a4bdc58104be0a5a4bcc2490abe17fc1b4497786ba0d7c11489758202007a4b9c46909f214ba4b8c4f10a1214aa4b7c87b12c625b61c7896b860e0eda4b4c607119d) (ReplayFast.packedGroup 6 0x28cc13d4b2f8c762682596c63d12a52cae13e8b29877a26664cc86c6964f1854310835e964b11b40e88417077a2c8e4cc8726964311b42974b1f840a0d7258ec39116351cce39984209637070c1dc4b1983a22c5e1868b1580da09f40aa86c90f3e1a92554c6150ada15cc31d8aa895ef04e4262474795ee1d1a589c525029d1d1e44d83950e8e256a587c0f7161307440a74af385620e02572c63f11a126262c4861492fb0744586474791360ce4584834f0dda19cc3a386e70cd21b145798967125e23ec07e897d11a218fc589895313122c14487887d15ca16142c4896510ba0c0c5874b138dda19cc3a386e70cd21a8427b8b130b12243c42e849108fe2524583883b1623134c30b4b07838a2c324bec89b01fa0ce4584834f0dce19a43848af312ce2c4431d863d160e25944a9830d060e072c42e887d12fa089c2a74b1181fa1bb433987471622254c27b81cb12fa2c4e2a683e9092d25f62c2858912ca2174186897c96231bb433987470dce19a4362890f15ca16142c4896510ba0c34587c27d00da2c2c41d4ae58c262b94267849308fe2522584caf312ce226c19c88fb125e109c102854f0aa616142c4843b0882259442e820d10fa2c14468838d061a03f41a886e70cd21c245838b09077d2c3603681549617136c30b4b09836a070c0e5883b12a6136c29f4b078c7a0efc0e58952960b0e9431f862e960704e41bc4b01840a0d4a572c3e915c92bfe2be854e95fb04ec1bd4afb81ee124a57cc9bd15392bde47d892f084e2bd62db895a95e72bbc44d4af184be2b0a577c0fd15db0e545734aeb872a2ba607e8abc95cf0ce455e415d82ba0a3a572c54d12b52b8e2de862e95c316dc2a74adf87262af256ec25906ed2af655e860e95b70fcc2a94ad9841e09f256bc38f076d195619f811d0242002c32986550d020264171c24506d10806171820105512b56036860f15a20542569c60f029e2b463dc8acf8ee21a9a566c37b0232053c565c3b5159326643514ac787260ce44e04aa38afa2a8a4e3c1d9138d2b162368414958704e41bd49d78746275c560c9890c5d2afe1248368957b260c1a84abb809601341b64ab9849209d24d5c337073226aa55bc24904f107b60f68441084d2ad62c286490c292ace3058983069d12ae27f84d509552ac607b83568e971f143a54aaf83ba0ca41eb4aad8b1208b414a49dd93ba1282555c22d07f21542554c2eb0bb12a9e09a80ac954b06d41dc4aa38436153a3e1c7c30f8a1b9218dc31b01591cbe08484a6865f0cbc18e80ac8ca3194439784209543171c54fc50d0c6d2a7619c838d069d2a6e3df865283db18bc2d9842683d307a404e81ec953306ac28f4a7f88fe12da3a1c41301721042374c0f706a21b7630084928bc724e4320893280bb1ed43a1400180ba000402f884880b7171c2f1400180b6000402f88268d631cc421040258ce61ac2000c05f0002009436e418f84560d8205ac6690e82124a012c39114fe063a000c001016a017c013802500461ba444349698f6225a2534c3391491299e46485ad1199295e10b828e949326f41aa49778d3a1084332c6650e691ba619c839515311abe2868634831f000405b80b500be0094011818f0d5e1b7652b88bc8d5f23543f8897707161aba12bc6790f8618d20c7c001023202d402f80af004e0094014802300b223fc3f88887121a095c45e8a49120a0e540c786ad0cd61ba436e890109b229a4451833706a9095e53382569533063c1a689850d591abe357818e952f0a5c0fe8298952b0ce41a94a9384ba02b2548c9cb06a9000602e805f00022122547c3a7043a0d8a546c21d0e3d1aae3e086aa95171cf41ab400180be016c000882695130e9c541c5b50c5d2a0612f8294936716e440d42578736095c50d890084af1b74482800789b6001a000c00104ae0e6c05b80b5004e00944bec35712eb2a0437346af8d5e0efa12bc05f110e017c3f88175023202e405a805f015e009401480590042235447f8975120226cc4828257150621a41d3897684af05c40b781d9020202b400f897d04ad2a1e3048a858cde1eda12bc257051e0b6c10149f7949a124a4bac10b13ee25d41b04a8380020e7402f80b9016e02d4012802913662414268890308fe124c54087408ef3182c23f8778950319a438483be94ff02dc05a8a7d8e220efa53dc2230e3d29e631d861494ef16b42a7400180be016c000882692eb25f41ac80dc858b18fc30a400180be000445e41b3844e2322000c00102ea046405c80b500be02bc013802500520164010831f11aa23fc3f882c5110e25d448681b3120229d44518a5d015a075c0b48103003e085c298c259051d06ce3f888ff063e29d44518a5d136602b448281d7075a05c41eb8531036529d619b8a73937a0d4a538c33706a525d602f8a6712e929be26c8a6d8c7e185a524c1e109b605c24bac05f00b20c7c14c8227120d0b1618f8a4904460e84162835b040225d2535c33706d10b1616282c708960222534c17103ae02b452ec25d14b9299e2c4890694af0d2452b4a6585be298e0d280ac94c318f44634a5f84b20dea52ec3ab06e9296e18c825d052d296633786ea8dbb13dc0c986ad0cd61ba43a183550c021252359c6770d651b6e3cf86dc8003017c46a87f1117a21a400086da94af23543f886db910e0e8c4bb44898632)) (q (ReplayFast.packedGroup 6 0x4b21fdc3e507f501e6028807880ef014403b447d88b211f223dc45908f505060298140828b014c0a2413f80a604fa0a1c0530285099e02a826684cb0154132426980aa09a228fc45d0a3d0ff61f283fc8bb3117c2ec452188ba1482204c3e70811176e22f85da88170f9c205416380a2058a54cc45d15312f362638916979711fc09284b697931a64342c68501312f1e0968a9b80162a6c34a46538ca6002a5e2c071051d2f0e37f87c10f8d2f0608c84c48e071c4c3814bbf87061b9437ec7c50df929960658a64938b04ec1bc478d8f8a2712398c23f06d9108621085d30e621efc3c646d593f61eba332c2a50842199436a4bbd80ea2e740b984490076022a5ddc507097d1d0609e83788ddf1eec3d887130f821bbc3a08b5f96be0d42165c44708920b2a522c139098110f621e84470bed1b9e07b8a450dcd2ee628a851314591036294840d09692ede2e08576976b027c04e83b0976704dc28e84c09763117422c853c8d0b1e4c3424baf88e60c3c2f34bad866e2afa5d5c13309852ea609c84c2974f11fc2484a9386f20ddc09a8a92974b010408a49e58b8227925d1c3ad075602b25d0c20d10a92e7e19785f689130ca42444b9d80ea033a5cdc47f09712e6601b8168972f04645cac50709852e4e116854e9723121428484b48e331eb438c47b38f661ed43cd4163818e00d40b18076971f28bc0a94b8d899e130a5c5c9ad0d852e261a889cb09212e1e2c585a8970b0aac1d44b838c161ec43e0874101fa2d7c55e4b8187460d6a39ac73508412dfe07b8b7a96fb2b2c0a94b7b82aa27341a84b7986720e341a84b7786ce24f25bac39506a12dce54382ff10f92dc6237841494c70dec1bc82e914c52dbe12e837694a311b43078a510f652db63b5852e96d703dc0aa4b698a82150c4c34b67867e0ed44d48b5896cb048408e899496c701b423684168dcf1b9c3a08b6186a62d7e300849094b3141c26346c994b21b225aec64b16b7133c30b4b59824a0daa5abc4010ac12d56192831501592d3e25984148dc31b8404c4b47838a14ba4f3c4d513bf192c30b46a38f6a1a8a4eec95b131f1bc430f892f11f60d9c49e898f084e205c4ef83f313ba154c254861112ce279c44d8b458672290606f83951579279e08289e68de324bc47d8367127a263c21386f112a6256c2db83f313ba154c52084a909aa08141c5835912ce226c354c339156519de33b86a895eb135430b46f1969e259c57a885d0de216244ad46818d02026257ac92f11f6109c57a8367127a23ec4978427168a23ec4978367127a29041c58b4f12ce2d1c41d898f094212a426580df121e2524036861512b628842a9858512c208141ac89650802226c5628339069a26043924b53939a0552378cb4f0c2a259a33cc6f10cf21c1c1dc4b51887617ea5a7c95b125e23ec1b3893d131e109c2db83f3148212a42a9838b01be0d64573889a968f24bc47d8367127a263c2138b4711360e544d8896712b60fcc25480df15cd2d362548b4b81be2af25a3c367127a24bc47d898f02162d1c2134b4982160d7a5a3c4a9168b0fcc4ad4b4387d2104a5a0c53f0876128259fc70b0dea2afa542ca850d9119be33786c8967b18f430b4b3b860e29f259cc7af0c192c6616d82a6959b097c5664ac184be0dda543c1cb14f9269600c80db134a0dec17483788cab05540a780670ca9290e21f843d0c5d1d7623f860d0eba12421b3c367121d27a613a8747950e1b22335c37b01b60d7a334c8d10c7e259a1b3c6690c42256c3a3866b12ce18fc31d863d11a225944a9835d0456217410283668d8f1ed43634367902e23ec1af836701be2c6441d466b8cd2188447d895b0e8e205c33588d10c86259430787b70cde1b242ea885d06ba0814118887d060609f40368367107519ae334862112b61d1c33585d510b919ae334862112b61d1c30787b70cde1b2433549d784620d8a3bcc4450aa519ae40b88fb06ba0d9c1028231107621f403682ff04f919a647d892f084e256c2db874713ae259c560838b0746189c1d388d110fa19a442e82ff148619ac385877913d220ea3bcc74715820e9c43e83a311a223ec497842712b616dc4eb89670716189c334885d05fe205c59c81b50ef208144f383590c1e1ebc3db86790cde1bc4364827d00b205a408c8131116e2cc619f836a8ef3072c4a9855306c20fa421d80df16621de44a44b398e8e2b041d3887d0746234447d892f084e256c2db89d712ce0e2c313866910ba2cde17f8a7c966b15e42a746698456153c2a983610b0e0fa421d80df12ca0c1c30387b10cd21d0446f8a1912a6252453e8b31836a070c29f84d110752b064eb896711f624bc213895b0b6e1d1c3178ac10882254c2a9822b16622172599c0f1160d2cc640b88fb06be0d9c06f883b0d4f2c1c339c6a70ce61ee430549d792b61d1c24588fb125e205c30a85890af616142058617166223441d189d706ba0d7c1b384df13ce08c406d84c70a3e027405381b106660f4a598c95b11f61d1c30a858512ca162442e830d0c2e205c598883b09b6254c23683670716072c27b83bf143e14ba598c95b11f624bc21387470c2a16144b2858910ba0c342bd89610b6e01b459888b716660e2c0e180f1159a055411f86a704f619cc3654b33925e23ec1ae835f1582081406f8b1912a52cc619f8249157e) (ReplayFast.packedGroup 6 0xbfc1db8707134e2afc41a86fd0fe21c3c3b789fb104e235441884cf08120da411f8bb706cd197e07d807f07de0194107865e976f27ec5db863291ab0e5c41184f7039614bc295846308da20ec19f83810c66142c15084208dff1b5c5b685eb119e23d4408892911320cfc078839707462f84322895109ee07145ef8155029e01840338bd906d21bcc37f88d497b309145ec4be18c5e2f9c479c5b712b11fb61cb833f0dfa27ec3f883830c6a1a140bd875f0a2d17ae1cb8bcf01e21fb447985eb024a23ea479c125117a01b447d47ed97c2133c5f18be50fda17ae03685eb110d1fb60e284f701e2055434f86a10d4a1a8c37e86ab131619bc3b58193092e14ac03d807f07ba115447987ed11f52f960e284f701e21f9445c88bf117a01b4583869f0d421a9437e86ab0cde064c03d88f30fe2265a5f1c8c70bd622425f0c8c5111e17ae1d185ea96db0e4444248a18dae22845f08be317ca2db445a8a6d11392f9e00e801b0f3d298631f8a6097cb210c536885a97c721ec536886296db0e5c5b64be1904229b441c4bdf867e1a7c35089a70dfa1aac1b487f10326090403d899697bb0a744ca4bdb80ce018419f89a70dfa0da43f88bd984822d925ebc5a30c5e23245eac3a311252db65e888cf121a03c45ea86450c8625445b6896297ab03c4486806d125223d437888fb024a251c078833f00da046426185070c6a1f3c3e386fb0e0619dc4c583690fe20e0c0aa8241030207045b28bd387de125a5e8c617179f03c431f863d0c7622f446388cd16db13dc0e289c3960e269623686a316d923ee0a8869f11ef269c59848f38482081c13c48ef88a6270c1ef48a18dae0e4445088611082207c475c2ff11cf070c1df870b0d4603c40aa806d1145238e07884f70a5e125c22883dd16c9236e2bd88d98aa2153c22183fa91430e44450883d109621144248819067e2c7407881c30e0e1c2c37e86a3029e0554031806911ab1fb445dc29f07011fb619f87ed16c9228644288671071221607881c307721c1c38589a70dfa1a8c0a7815500c201b403388d311fa21a43f8833f16ca09041b448679036209c17f833f076e1c1c38789a70ede2afc41a8825106213dc42381cb0a5e11b441b48478c7615fc30948258c7a28fc41946d7911a20b4427893b115221bc36b87f71186205e1d1863f0bd718bc16283d507b217ac16f83b10ff7027419947f7872e244446e8b1d03860bfc383870b0e1e2d9c37e86a30d8e24c43f884cf120224cc0368b0702a603b43f587fb16c91fae03d846f0cfd1b5e437884f105a1fdc00c87eb11860e8c36b863f06ba18bc2a482388fd70e5c58e81c305fe1c1c385870f0dfa1a8c36387f1120201b43f587fb8482081c13947f7872e20b4088859903de282c4618b1d03860bfc383870b0e1e1bf435187f10feb24043f5c91111ba01b40aa81530fd603b45b247f1867e1fb614e83808fd701ec33f846108e211bc49985e30a7d1fa64728919100226523e2c3370f7e0d444c086f28f830cec19e8656819f111c22184a880e301c406747bf866e0daa3dec01b0b311ed61f284a8811300fc04447ad80361e4a3d5c0151349007e407801e8f53200c3d647a78fa61eaa3cfc8130f511e763f187a68f271f9c3cf47918fbe1e722ccc7fb0b311e2e3ff87928f0f202c3c84785900e1e2a3bfc8170f0d1dde3eb87848eeb1f6c3bf47638fe21dda213c7f7084d1c163fa8762808f011c38243e780ae0f9a1edc7eb07b5102622d84088817116c20544078fee1dd21efc45307bd1016229840487bf0f7c203440587be1012213c7ed084d007600e84268027004c213401b8036109a00fc8f3003d1eb6473801e8f57209400f47a991ee007a3d3c8a1003d1e7e45d801e8f3b221400f479391c6007a3c8c8ef003d1e2e475801e8f0f23ec00f4785908e007a3bfc867003d1dde46a801e8eeb236c00f476391b2007a382c7e9003d0f9e1f3801e87b70f6c00f4425884a007a1f2c3e5003d198e38286628d831c14360469d8e0a1a7233ec7050cf919ee382867a81331d8c04c400b8ec6002a3b0c7630ec1196e3c9865a8ee31e4c3c846b78f261ada2a3c7ad0a8d1aee3d686ba8d2f1eb434b471d8f5a1c72345c7bf0d151ac63df86b08ca71efc32947598f7e1e2a38bc7bf0e2d19d63de86748e271ef43ac40d98e260362019c71300651b3638986cc8dbf1c4c36f46918f6a1a42393c7b50e4d1a3e3e0868e8cbf1f0432f46ff8f821bfa343c7710d0d19fe3b8867e8ccf1dc433347538ee21d4a395c7710e551a0e3cf86828cdb1e7c33647578f3e1e72394c79f0efd1a4e3cf872889d71f1427546038f56180a348c7a90c051a3e3d386028b431e142d0468d8f0e16822a3c7770a8d1a2e3ba854689d71d5c27540d98d260362343c69101b1030634580c08d071a34060467f8d1e030204cc687013119d633f80988ce31a0c04c40338cea00ca336c66d0065199e33880328cbf199c019400b8cbe002a32dc65b0015198e331800a932f0e5c4cb49a5803626925b2c04b16c9108622b842096d30f8c5b441ed87ca07b25a0c4fd16810956026825484a30134128412b809604aa129c04d04a5151e1f1854688eb114423a43f187ba0fc22e9c4570ba5146e22a851a8a2f115428b406f809201ba203c04f080d10160278404825f012c097412d8096))) (q (q (ReplayFast.packedGroup 6 0x2f6c3378abf119618542bf88cd060609f2246c0f7067e1eb41c58c070f8a1b9409289a7118a2afc46586150c2e15fc26788cd117a123446341bd8c7e298431d81bd15ca230c466848d117923ee2418490891b0cfc5f480f700da23ec0908125091a2afc53588cb047e23242dc857b0a9e15bc10285c106a61f0c319448d80da1f9437b86f5091a1a4c3e481cf158a18cc2e388ee8bd72b9437842b597ee0ad41b2881710be22342f58bd09807222c31785b317af007400d80130f210ad65fb88d1056a231c46181bd067e2f5c4668c0f16b22afc4628c0311952f5e43188c30606303c5ac8abf118a232c2678a3f0a7e14e45eb84610a0e17a450a8634981f218c1b286f50f9218d428385eb0a710ad646888631186071419f8365056a23346078abf119617ac4234c0f91861be45678b3311790ad645f88b90fca0cfc1818be905692f3600e801b00261e4a0dec33f0c7e298431d88c30fca22e445f8863119a23441818be9037a0ad62468b59157e2cc41b4811d048222f4036846d179a303c33787570d0609f415a85e8981f11b43b686a50f9614bc586863309de13d407a85c5130d123637b86f90d262b3c3b7848d117906f619f8be9060622fc45c87e5037a073c3448c0f16b22afc5988be311de052c10788bd158a09f4366872c981f0c0c45f88b90dee1bd43ab87c90c6a18cc28585270b8a1cd42d385e897ef2fdc606c881148e222c1d28b0518171fdc2de801d00361e425fbc2bf0c7e2f3c46142bf874e18bc3d683d9057e1c7a3d6c62f0b7a23043fb801d0f592f360368b3102422f8c47780f502aa2f345624be9848a172c1b48bb793c218ca412c365104218fc0158817103a18fc015881b07260cfc41689c10dd619bc37689b50dca1bf44d388290fa2208c3e98abf0fe220d407e8be9180a13dc4188bb7041a20a43e8882306062094267882f104e11fc3e28a6b092609f40948bf6980b1bb401286e50dfa064c03d88bb132d2fa631f802b10360e4c19f89c10dca269c3758abf106a03f437e87f10cde1bb44da87d317d220c46028bb7906e211c267840914d608fc5db883a980b083441487d110460c0c41284cf105e209c23f87c514d6124c13e819917ef049c12083ef00d626525f4c6e5134e1bf431f802b10361fc44fd88290fa207240dd86850d3220ec19f8b310c6a0e0c28688d582f204b2015c82b074a2352010c021127620e4015888581ee30145bc402b804220e449d802b10f60e3c442402b804222644958be9005500860108337071a2fdc6048c0b180e21bc106834d81de0d32605c6e51302269c3848b59157e1bfc1dc83b710e221dc0e8830d10e6300c43c4c09871a206c600c6ff0e1226044e04bf7871a0cdc1558c01180a301c077834d04222fda603c0f706a130164c087091639300e267884698030e3419b882d01fa0d443728981134e1c2455f83b9076e20d40e5830d106220dc31e8bfc964b01b41868b2497db08741ae4bcd8d261a9246ac7f717d9219e2348a2c8daf04645e640218dae0cfc433881d10461f4441583a700560e4401087f70c7a18ec418883b106e0c341db8707134e1bf44fd8b3106d20e0c31a819f01ae09042868bc690cf1b5c46a886697d30e9c117835c91ab0aac46a802b00422fa45fbc33f0ff22374488893d07222c7438389a70dfa27ec5988be306d20e04319811d011e09045b6c59d0da7002c36982a491ab2fa448948678dae219c01587f7074e223407881c3163a1c2c3518b0d110d219e22e8459122614ec5fb47f78c5e16f400947f58542261a36bc3910dae00343fa881b105a235443347f587221fd4442886e8feb1bfc38386fd067e0e441c0829f0fea2db43fb47f583861bfc38386fd07221fc438586a30e1e221417f87f497ff18ec5fec57f0c292fee0e8848c97f3006c00e877497eb21e42bf856e891b01b42368b0d082e123429749f98dfe21cc43c81d113f12b5e4d38abe8dff0bfc56b46d786ca1b5c5fa86ff16da20aa5fac391110a1f4a4d2c1c509ee26945994bf38c5e16f45f34be3867e19965f18b30805700ac5f9893a8057199440e882d10461f44414833f074e0e445f6863d0c762a3441888370f4e13dc0e5830d076e034438387090e1e0d7c4d386fd0d56262c3b780df06d20e0c0c984970a5e09141208177016600ac4ca46658cca2fa45fa4bf7867e070c58e87070e121c2c38789a713161a8c3b78be497eb03c40e18b1d0e161a8c5868bf5074e221a5fac0f1161a18bc2de801d00361d8a332c2ab111a2374488833f074e0e440e18b1d11421c1c387863d0c76269c37e89fb0ede24cc49e893912e60e041b483830c660b5c2ce824102f619925f9c83917e303c40e18b1d0e161a8c5f7cb0d12192fb631785bd17d7007400d87a697d3070c58e870b0d460cfc38389a70e1e1dbc384898b0c7a2f960788155029e01840338be509ee14bc24b845107ba2f8a5f2c8e512322f8e5ec836897c301b456248a18c5e16f43dec01d0f791bfe36b88a10dfe20fc420885b17be205c4214bdf903203c419f81c3163a1c1c384870b0e1e269c4c586a30ede2d640aa8851099e212442984f70a5e103c24b46ff8dae1bfc43d885f103621845b6881710c51bfe36b86ff10fe22d440f8bdf102e22725efc39711d51bfe45086d70dfe207441c88d5102e208246ac33f072e) (ReplayFast.packedGroup 6 0xd7c102854917ee1c2c3638275047e315e1bb837b035a050606d814097ef18bc37f8875164f16f45fb4b0996120e2c1868617099e070c1df870b0d46315c5938c3506cd315e48280f116192c9e5938c55921228844834b09861a18bc2d18b091816217c37f870d0eae221c62885e911221184267853e9817222c605862e96130d7430b835f040a133c06f8b1d0e161a8c363827d04ea01b411f890506f6046458448e7861a31541c588e698ab18bc62985b7115d314e453801d0026006c3ce4c51861a074459383bc93f300ac31f863d0c7627e4466890b129e0744628838b07721c2c3518b3298a3253c0e8889706be037c5868c4f959e1c3c58e4c2b89ee1dbc2954999877a266413a4c2186f20dec17481fd04cd27e631f8021005627e444e8a6115ca291c61088cb0b8e313c462850d0c621f343a98a7f02320de41bd82e904ce006400881fd1855313e31f8c4f119104f609e851f097d313e572863f1196171c53088bd08da313438f88630606071427b8c2f985e179a3d0c76f0f41313611082350f2604ec6224c2194c22b9431f8c21118a1abc530847f0f8e262c625c0f1184713dc2484c21984618fc610806d1179308e31f820506ba18a460d88c8984318fc4648a610c7e22f423688c10af6308c30c84bd18420dec396823f0c421b341ae827704620c0c43149f993f200aa622c37906f60ba41334c1b8af6153a4fcc9f9188a306a624c01900220442622c63d163a1c1c59389fb12a62f2c4a64c1b9212243c5fdc5c70c66274c58e49f98c7a27e44a58b1d120e2c9e387876f0e161c9c3518bfa93f30c3431e857b164e27e410285510a9e0fa4314835d164a2242593c57b0c7a221c48281d1077a1c2430f8b271316153406f83e911bd27e62bd830d0c7618f4036827d0d9619bc363872b0e1a1e6c60d846d112227e460bc2310e3d302635788aa946f15b42b982eb0bb100ae51b8c17181220cc01588371367161430a402b905e26cc410802b1036185c5108393041a0c0c41a882709be100441d847f0b8e3114623c4610a7630fe2838c3b8c62276425a49b3871a0c3461d830d0af630fc102820d1366153a61fc38d187d302660b8c091042185c2678831104e20cc30a802b103608341c98585144220dc41a830308da20ec622c3390b8e179c616c7a313a203f41aa4c09982e30b441b8c091065310e2778c4189ea1cd2604c3390b5a1614317854f0a9a011460483fb057a2d42616cc17185a20ca61fca9d187b260438483b69873168c61c4c2d861a0e346168c3b906a30d441d4c398b82179261ac3b71863274c5e54c2d861a0e3451f857b099e20c4413846d183a1c341db4c17867218fc31d8821107620dc1c6830d076e3024383870913f626045e58a9d106a081441987a58af61e9251bc81d182e28dc30a8c31186a20c4413882f08fe30b44198a21106a100441d85c717961f343e587530eae12d42f38c378a0e118429d4c358c2e30ce29184de946f207430a8a37186320dc2c28832985311bc2318c12946f18544198c2910420e8c51b862e9853185c2678833144230a441a4c2f8f421dbc2974c2d86060c3415f881a985704441b04c29861a20ec41885c717961f2c3ab8c278bce11b44134c258b8a1ac2611c57b155130861ff841107d2307e30f854c983b1a4c3ab8c1b8bd2179c2d185c10a9a15b41f483ff0821305e31f88210c7620dc1868b130e1e1dbc31d88370c7a20c431f8821104e11b427b8bdb839614ba5e5c5c70c652c4e1c883b68db7049423f86e50dda1d2c56789b50db51dc6393879a8db72f2c5898490837b11842f44021804206f446786db12ce20e449d8bdb12c62a0c43d8bf30746226456386e50dda269c37e89fb159e26d43b786350ee218ca5f9c92b0c5e16cc5f34a83874a2a0a5edc839125224ec47a8bf310f60c0c60b889901ee0e4c1068ac70f8a1b943758bdb183319bc13e4c1792560e8c479c62f11e62f9e0098be697e70e944958bf2982b24ac43d83a517e71fdc5f946db92761b6c41c4c138a1614445164c0f80ce073c0aa4ac5921a2096036827c8db7233c3218963091b19144a889a512190ad60aa814f00ce2d920dec021104a0ad40de848d0de20cfc36d8bf510de083460786f30e4a1f1c5ac8abf166229ac31a8633126224dc08c823f0a0e1704480806d12022e34263856f12660ffc2bf8ac51271303e5fa886f07260d364c0834c97eb244c1d288a18fee228236dc33f181e304437286ed134e1bf44fd8acf136a1dbc55f8a6b0c6a18cc11f85c10db61dc45fa88768ee329ac1228b3102420cfc55f8b5907260e041c182a10ba61dc4274875f17ca145a3f6c86d10f216cc5fc46db867e303c60886e513f618d422a89a714d6090459881210c662aec5ac86eb0cde1bb43b789b5159e1bf45f485c50db60e2c1c0838309d21fb428b875b0ebe1b3c34282a50602019c106827c8fdb0cfc5f246db867e304437289fb0c6a115428389a71662048408c8b5915761bac36d86ed0ede26d43958acf0c5e168c6098393041a0c0c15d807b0fda2f9629181c517c9304e43884c7171a0ffc4348be110e530466038ac7071621b431788750b6e2fe60098bf8981f0e9458285bd0b722fde48f87f7003a2f4600d8784891b06f446186f101ee22fc45c833f091a218c1c9820d158e1f1437286eb134e)) (q (ReplayFast.packedGroup 6 0xce441c893b01ee203c1788bf307160d444c087090eda2c74467476d81ee0ce41c583510dca27ec4b1892b150621ec3b6895112b216b45f384770a7627942fb480f837a258c2468899067220e449d80f717e60e2c1a889810e12203c1db88ce901f20e449d80f706720e2c1a886eb0cde258c541887b041a2b123b6c0f707160d44376876f136a00945678c15181e2ccc62581c509ee14342888483029e064c407852e837b20e449d889901ee06f43b688ce982b03dc1c583510dda07146154bf58eae1baa0dec48d107224ec5fa8899067203dc0de838b074a0d4443d86eb041a19bc5624c118b8e18c25fac3031829123641c893b113203dc24689630c8619044678bcf12a12fbe0e88a0e891b24ec41c889901ee1db424688ce961314b42f08636942f1204277849091e724ac2db8be6810b20e449d808507462fc44674085810a06f649588f2810b22d441c893b037a233c1d186450c860d7c1ae895112c60814020808510f60c0c08881c509ee036c1bd823f121a01b423682770a5e1dbc36548e78b8e285a042c3a306be0d74020881312562a343cf80db0c3e1eac1bd837917ce098c1e38ba3010a07fa407c08108ea04bc34e873a837b06f44ac46878a0e18d21a6c5c717960b6e50a85e4837b20e449d81bd10f61bfc38586a3038603c45f742a985da17620dec92b074e08c42dc83630aa62f9c0218445059a0b3c16d88e7055100ae010802b105a22a40de888d06721a1c40788c317ea21bc1c9834d12ef24e4450cab512690d364468bf510de0c0c1068901104a0d34362480f905a203c49c88a1126925d639e834e8f7b004c3de48a1876616142d6862f0a9e15341d4804512260af410f85fb0b3210ec00d480f911a0c3407781c312e91a1e31f863d0c76230c499893d12720e3418681d1186a0efc49b870913021a1c102820d10de1e9449a4687953a230a0dec82d0d0e18540de89390b0a24d215fc3a3057d06f64168687101e21bc584838b07460c0c46181c3037a0efa407c913074e2282343c63f0c7a18ec46189331272074418683bd037b1c2c35186c7120201b45fb402b804200ac0de8977110a1a1c40786151822083461e858510f1304619c8c110dda2b3c375866f18b603dc483806d04f2054447588ae98b703dc2c288b3121601b413c815111d708fc08c837a901f316c47588c915060e94459880f124e317e1ec83d5164f0eb45aa48eb8b0a16e458288cc8d0f00ac4428b270d0e23ac181887491d700ac07b8885164e1a1c61e8a950dd619bc61e88ea987f253461f89428d0f25dc59386150af61a1c1818c5e8d0f18542bd8687041a317e43b833918221b944fd8bcb10f91a1e30a857b0672304437286eb13f619bc412890917961bc208dc0f706720a7c14e82a10e661cd432b8689090605e408d8686979b23045e64b2792ee316c62f8c61164e18ba62fc0f70af616e43178b0507161bc43f288bf0fce22f4465840b067201b44d28c07118e1bb44e88acf18aa05444628119099e131262dcc5b18be31861d288c898bf0b143d64c5b81ee16e43178b0507161534309833907d2301c37689b5092e2bec27b847f118e133c46249cd956227345864c5983862dea623c39b01ee283e5078b78987f11fc6254c198dd601b460c4c3d841a21d2606c04b009205424bacb79071a25d24bbc0f70c7e18f431d8977119a253c5e7cb79071a0744507c73d077125de4bb8bce827b04f426249f98b8215b24bbc0f70edb0c343b6479b93f62f2a3b6cb79071a30f20dec02113f206f43b688970f36220455a88928f37225c4bb879b112d25de2c288928f37224c601838b0b5a1bc42a68bd7087617c42fd85c105e2283a3b6c76d0c2a0afc1d188cd0b0a232215fc2bf16111db6015876d0c2a1e6c30a862f06ba0d7c102854900820e444bb82ff0fda16d42de8927003604424bbc3b70e161b1c475c27d00da241a3cdc38b074e070c3cd82ff10f2161443a479b877e1c2c35186c717ee01b44858585120d1db6459876d07160e9c47588608edb18bc2d98c52837b27e4010802b037a25dc606885f0c2e18541818c4707161db444784df110e01b43cd8c5911291e6e23f84010f36316c2f384610a7630fc3784c5b8b8e226a3b6c0f11112220c25684cf11221db44434c478c5e31744494977837a00ac15f861716120e2c1d18863060625dc1d182bf10c60c0c30b88c508fe137c45e806d11920e8c45e88c51442232c20086f10b8e1e6c62385e68f3710043cb879b0e961c9c25a8c37082931562e3840108fe1cb43aa8783082a104c25a84b90aba11941f78513023e2da2605c6cd0cee2fda4bbc0f1117e22e425684cf118e22f43b6c1c509ee01b4236852f0ee61db435986770eae06440c9814d0bd2179c06b817702f610e4097859712ed2c2630a862f06ba0d7c2a480410472239e00c8110902f0afc40b41bd80560c344738b09037a0e2c60587df18aa1c1c38589fb0d8e221c204806d04f6316c44d4c5d8b6e2f5a62dc23f186a225431985c10aea31662bd889298ab0e2c18683b697af222c5eb4c0b961206f41c5830d076e1c2c35186c717ee01b41b3830d186a31525fbc27d04f6081411f836106f6037c08c8150837b0c3431785a30de22fdc4478c0b10be1bfc383870d13f61d5c35786351122141c0de853a97ef18bc186835d0c2a) (ReplayFast.packedGroup 6 0x12c024815280132e54010800906cd16ae22884570bcd155e216842b092d10ce2dc8956880b0c344dd425588a21154296411d817a1ac2004c60b0f76264458e8008817b124421984928013182c3dd86770012303c202808f8c161eec33b806702aa02f405d8151181e023c3d8898b057e1ebc4fd8c2b181a1edc3ab86cd0bd209ec2f3827d0b2e171c0f8811d0c020cfc1a3849304aa00c421bc6530d7104760f882bf13f6269c08e85570eb2194c018820f092e10dc2d545578d721d6c6338254823b07c4241811d0f1a09540bfc68b0d7100260bf8009080b0e24463864111990e263228643129d002630587b113160afc3d789fb0f7619dc6158c0d182a1ee43b786fd134e285c0e28b0d029e05540308be3001218cc35782d70b9e10141c48601068a0d1c24886631881101650b82bf01ae04bc34a86b109ea237c215852e80130afc4fd8c150d0230944fd8c150ce21c7434286990e960024097847f0a1a12d43c686310aae10120bfc60b0f62262c15f87af13f61eec33b8c2b181a30544d38bdf18ca05fc5698b0d02aa01845f1875e984b0d141a386528ebf1a1434c86750e2a0024097875d184a2862004c2bf0011151608c84b383fa0dea0bfc60b0f5e27ec3dd8677185630546068bdf0d0a1a643af80990d7e1a043d8898b057e1b3436f89ad02fe13ac2a285ff0c020cfc1a283470922124c32984fb00620fbc03086b118c609e40a885c504aa18c4259855c8a8b182c3d787b113161eec33b8c0d057e27ec60a84eb18561bf44d38c6718c21514329806102a204bc23f875d0f1a13ec0c081890d62167c1c34c61890631840c4849089d712040bd84f309ca13aa2a2c60b0f5e27ec60a87b11316151423f812f15aa22f22a2c2bf09221e3427d85450d61318615f86fd090605e4248878d070e13cc27d859f0d6105fe15f8645074605fc3008345068e124c329803100c20d7413e894b060608c4439417f874619144fd89a718ce31840bf835d072e31a643982311295319e5ac82b78c6a139428b417f93f62f7c15f836506be0d741028041022203440bf865300c209e45e5825482ff081437e894b046221cc181829f070e05fc15b4c658c161ebc4fd8bdf0f62262c15f87bb0cee30ac60a80b3838a02ca15fc3e107ba124a059c15500c22c3460686750e2a269c5f182bf0eba02cc50c4b95972a0d9a631cc0d0cea1a1438a869907e2000c030812f02a12f963218964972b00845ca80f117c9318644e864511592f9630587bb13222c745f24c2b833630bc0a74be58c161eec33b87af0f721dbc3d8898b13a2269c40b887f11020cfc3228be511212e56010860b0f76264458e8b9489cb12042728490801300246154c4b81ee2de25cac36500422e5444086450c86225c0788c4a98b71204277850b09d5312e30587af13f62f7c4488c050fba30543d8898b0f7619dc59981c509ee1d7415f4c3788fe120c54dca9b025d30be0cf8634985719d434087150ca6120c2488493184b10cc1f8419b833618d260ac45708aa18c238bc3e107c61e3215fc14f02aa303c03086810d0a1c5c34c82bf025d3016288863497df17a42f2846918492f7e2e58632972b182c3dd89d111c703dc40bc33916e90afe2418491092602ce27a83f080430084427885b057e02cc42e8841067e20645ef8b1d0e0e269c4fd8b3116b218d408c8b9510a1203e426880e8167213c15f88410166210c40b885d109e02cc19f8819107e03dc1ca83510f8a1b9408c8125134e1bf44fd885106d20e0431a863305b207dc2838bef0986049442880f706a21bb43b789b5099e2dec429884900c601a44714bef838a2fbc29c885297df0e540e287c510a6049426788508167206442287d5109618fc31e863b1086214c42e80b310b12f3e2e0856e8167074419f839101e213dc58e87070e121c3c4d386fd13f61aac3b78369070218d4319819312e614bc16c859d0166304a593c22f06b5283e1c68a0e857f0afc42c898d8c7618542c28854891b124c24b847f10a2133c27b8852857f123441f884f1032263415f81c3091a20fc1c88615164e217215fc2bf1085263631f88430c7a214c42e81d1072203c44c68619164f21542bd885717961f3c4c883bb060e305c41e498d8c7e210c1c8863d10a6074442a86110c7a214c31f88430c42187c1ae854d04620fa441e8307077613dc4c6448d909e123440c4ac58b5a1532407c013003a006c3bb448d891a210c07b880f16f21bb44da86e50e960ce43ea884b0c2e21244f28853099e214423f849109260fac1f788551442215c20084b50972139408f8b690f19279607b8bce901f0e3431e8bef10a512362468859156a2152246c7d7109a18fc3b6883d091a185c19c80f71092279442984cf10a22154510885710ba171c40786330f9e1c0c4e88381055a0d52407c47f10aa288442b8401180e1b94375874b0eae12d461b880e93cb0ce431f848d0fae21343b6883d109203dc42287d5109611b44f282f709ee07142978c050ece0d5437e82ad0701279619c863f091a1f5c426876d107a212423680f7101e1e8c4e883551742288442b885d0b8e0212407c5e710aa1bc451085c710ad1db61d28c5e891b21343eb838b07260f541ec8b27107906f61d6832e810b071427b846d185d00ae3d085e680430084015808512ce06f44b1848d1132)))) (q (q (q (ReplayFast.packedGroup 6 0x324266ac4d50c252bd631e8af499a71b344124cd18a6e333e0d38520999b1e343724ccb8b0a332631e8614998f18f458547a189ee11b40e587a0998b08841ae4cc383a20c34036815519831a8c38583bc997f07140a74cbd8ece32ee4fd86ae991b10046464cb98b5a07b42a647818ea61e0265bc5010c5d1e8629787a10bd132d61af862b0c2d32ce18688249963132c25f84c5195f06bc28f4a778b0e29da656c1bf0771272e4e583509957037c0da817299531d5c3864ca7899612fa652c0fd19490c6e196831a994b0e6c3e24ca380820442650c1a3027d03b639486f680c30184076815496eb03bc5ba4aa797460ddc1bc8263154d048e091811f1329327e1a083430ca5323664f85ff0bfa2afc64684b4993f09242b087830f021bec3a98abf193b180425a4c9b8802104c1f4854c9933192464a427382a6055408c80df06f60d8411f820504e5325e24b8a1707d628b264ac32707420f62649c5730ada0bac1324c91899e184a647c0f103862c32646c7530df1322e50a85e6947728ec2944c89929a2d744a14c8790e22d744394c85867e1abc4f08b5899070cfc55f8c8193c22f2a62dc17b18b531fe2e085f08dab1b543054c619232318263ec3df082931ee36a863498f306640cf852a98eb31d41dc4c7785b20b5413a4c75832e0e0a171c33f05c531ce19f812106d531c62fe856098df2f7c5164c6d85f20eda635c2310f11173e2e7863298cf20344788a2c98c320044728a2c988317143194b3b88a211542944ad987c20f742474abb95761f82471cb0d02aa125c03083f08f7b247447488051459008601080090f7a213c40c860f0f7626444e888e310b22c744218a83107a290c41f8393175d290e1d1862f0b66203a471c84f1032183c3dd89d10f7a2b64421885d1486238c41f4a438f5e27ec5ef87b70eae21143ea884b074618bc2d1880f0852290c2de883d0c6a18cc28385c50a76214c2858c13180a0c245f74ad98c1e1eec4e88991189620fc56c862f101e16f44b6883c95b30e2c1d3883d03862cea3dec84f1032183c3dd89910f7a190c58e88428f7b206442c87bd108619144298849038a13dc52849eb9796094a3decc0d103106f61ec81bd07a9178e0308ad8840f081c120827489c331842b740098042002441684e1105a178c1c5860f0f7626444e887bd111a0ce407783508f7b0e2c1d183a7118627ac43745e38f7a18ba270c4e10716310449c85e30c86230c4cec60f03a22672620cc41111a18243dd899113a230ac56388c3074a21ba620c3a3074e2f464618b638ebe21ba270cbd1111a18243dd899109c224e42f1864311860e344db44e1911a18243dd89d10f721cac4c8833909c230ac4618645126603bc1a98205126a2d8c2a94c2b861a0e341db44e18c121eec4e88ac709c221ba5e8c7bd17a224e432188c3181b183c5f5c7bb13222c725e8cbd110de0c0c3af88c30c8a24cc30789350f761ee4366872b16c6154c102882512012d8e1f48b6312012f4649a823106b91ef649a85b7011d1d7e38886fe89c316f4047c9130f7900260108009011e13841c586090f7626444e8875f103a0ce45cfc0fd06a11d7e1d183a710421bfc40d44e18c5e0ae42db8832857320ac0098bea811f00240478020823b0bfc0e18a7c811f023c1b380f10239060e180827c823b182c3dd89d10cee26443d789fb0c0a060c3af838b175e225c3ef888b163a220408e8bd7110e2ccc44884770a7614fc28384e10c6214742e08b9e8307182c3d8898b057e1eec33b8c0d0f5e27ec6158c150d9a26443af83a3074e13ac58e88cd10c62f4463288c918ce31043408bcd08521ac40c188bd0b2e2ccc31888c70a0e11dc29d41838c161eec33b8c0d0f5e27ec60a8c2b18ca1b3462086710e321a044c88b1d0f62262c275838b057e1b7c37e89a70d620a8415c807f17c622746358493092e18040c1838698d70fc40368ad511d609e2633c60b0f62262c15f87bb0cee30343d789fb185630544d38205041e081c2a98be307d2124c45e8c3715a9319603381c102a93106179863305b209d25e8c60b0f76264458e8a668ebf18bc219c4330b5a16dc272c927003a004c3af443392ae247c2d9801d00262f4208ec8970b5a224a059c5b50865023e1b380f10c1e1ebc4fd8c150f7619dc6158c0d17be023c34487650d021ec44c580b3057e305431a863309ca145c2e2847f023902ce30787af13f62f7c3dd86771856305404787b113160afc05947ad8f5a218a5d7c339180d10d6181830d10c5073603381cd02a900260108009188210d45d780fd10392fae4158bea975f037c5058820886b20ec41086451062190c41b86070f5e27ec6028bdf0f6e1d5c3d8898b0f76274441487d11046285c21a881d06722b1c1a9881b040a20cc10482110b72154c1f48493092e120c27a86530cc61cd434085c5175d10d641086451062190c41b86070f62262c50b87af13f61edc3ab87b90ede237c27b83e9086a0c0c40d88330462177e2dc8552886b30145ef88290fa2208c5f784350c6a18cc2e285df1826318e0e4852e98c308fc102827497df17a45f784730d01310658988370c8220c4612c60b0f7626445cac39114092c4e18689bb8c121eec4c88b12804f09d4013827a801303c4004475f8036007a3acc2d50c651c7638b833f113d13be277852a8d17) (ReplayFast.packedGroup 6 0x38a626784088f671ecc2f24e27926a03dc4194e258e7a264a55cca331571388e4d389fb0f7e38865cb863485c30b842ec4e1f95b203ac3294adb912e0c3441f45bb843e16ec56d4e1d90a60c344a74e1b866e2d6270cc8c7119a22f44688ddb1195385e2de801c9c23214c42488511c22215a70ac89717962252604cc09115925d619b8975076d384e269840896e301ac5b84e1190b2376c42e4e0f8a06314a706c0f90f812a163078a851049382e10987c09c130a7c32b4c77840a31da703c98b16c138162a98c7d88820fea594c6850d3204ba172cdd106ee080c17283ae8e370844104865681cb0c3403683bd16521c2c124824504821a8c393815502a603d4072812516ca1c6c2388c7c9b4f1f2431a4b29965209ea68ac4bf1a2a06bc67d800f027d2f3e11f8bce9b1b13dc07e847f171133de03a81688ee30c3c3b845af8b5e33da626c22b189930de1f08c3698df30546374c979b4e325a614c455185134be22b8d2e90cf1144433450988aa14226a7c04d1a9d048e0258122977311545dc4c1388aa304a6b1c01111b130de0258c3698cf2494633400984d600223f5c1c90fd5298e6e48a629a6315f46c642fb85f634c25bac33916e9290e3218a428f57003c3d5422586420892477c04f11dd1fb62d68d62816702cc3f64a838c862a0a5fcc86d17f12f9e4958be69b3301546cc4089888a0222205c0570815380e1d18cb89c030c3413a4dff8d12310a6fec073155a0a6416e82689bf7041c11483609bf3162c30d4a2981be28a26fbc46d082137d6200890e8cf319e45354ac99592053a076c24901d937ce0b6816f018e01e26f8c8871bb6223a6f7c9071bdb376c4a04deb880233f63a589ad19fa12e25e2c25f1bc908961128bc49bd3140c5eb4de787f2154a6f2c57d0ae5378e0298057098937864fd86329bbf16241624a2b9b9228aa204c05708111d065d18741015937762868d169bb7171c08b4dd983520eba6ebc13b098d00d61148361006a0a626eac46f03a614ba6e9c46f0a5937461bd81ad06ed373e0d884c69b9b01dc54b4dcb8bb617e22d0c5c3054216826e4c05300aa0dea6cbc2911b2e0cd2638cc710971371e16288c29b8b17443194ce1839613dc6704dc3843208a43bf4dc198620eea6dfc38b147b28f43574dbd8c7624e26ddc63b129d36e6461830710dd36de464830710e936d631f863b119936ce31f87929b6318fc4614daf980a1a02670cce10a5534f669e873e9b5b14346d5c4f71a8936a619f83709b4f0f841ee84949b4b074c1c081f305a226526d1c5ad03da154a079c0f300c605526d0c4c91445367e130837a9b3b01e40b84d9b82da00d40b84d998ad6102a11dc00f003208ea6cbc29101920a526cac0fd01de20b26c9c58304be15bc12f8ce90c76364615483769b1f097c2c1856e9b1b08b410d83e70ae5362e12f8c7b8b0615ca61dc5830c31045e200850d022e17f461d477998f61822225c44b0ef136261cb83829b0f2afc5ac88349b0b006c009810e9b07218410688409b030cdc5594d7f81fa1d726bec23f051d35ee098837a9af311b42944d7786520c645d180ad06fb04d41be4d75827213342624d738b4613b4317418d830a06342974d7189e2142c2944d6f873635b627b8b829ad704d40b84d6985aa0b4c2af4d678dba2af26b2c0e706a1358e2bc854c8b6315e42d84d61845629da6afcc710969357619b834e9ab7132c30c4d59899612926abc73303e2195a4e7c125066e03dc4e78c069aab132c30c8583081632c26a9c9d3136d3546325861a9a9f091412089949a9b0ffc2624d4b87de124a076c1250802352c25c86010bfa0db407685609a971d543a886fb0e520db42ff85609a93074435781530cee1f3a6a3c6010971351631a8a390a55350e0928d4188022e6a648c64719210b6e16d863281cb039407a865284db0cdc4c889d10df609b41db4bb78ae615b411f85c1176e29aa69fc5c71a7b27ec54f4d3b8b16192430d4d398b121862136c36904da0d3a69bc57b0c3134d61f783eb16d1143e3238a248a13143c2848a2c96a72d4c1ab4d338d0219c432987c101c60d42242c4850a26171c2008c3a9a6317242f34d2f8b9617145164d2d87722b240a94d2b88da348202dc46d00b515d62c185749a5308fc2b14ce199c21da2693c3eb08211dc603584711a421dc42f34d258b8e091c4f9cbcb13e6158a691c0d3025534862008414881b1dbc206848e9a3f130c1bd8d1d85d206c41d74d1b85d20eba68cc0df0949345e236852c9a2b131425f81af01b604fa689c637142a338a688c23f060e26aa657c4c5195e329a2f0c5e10c65343e37a8d0d8f921aba685ca1f0a593426200856293b70dec08c89db0c6d341e12f837a99d733ac2a64d0582161292680c5b91a01322e2e582fd191618da681c47f096934061138c1a99ff12d467ec5fd0ab933ee25384a50a060ff267cc109094e00e40b7486788e6219a4e6c0f7139933de2c2854d087633d62fd85f105c2176a679c0ef160d33c665d870699df274c4ea4ced8ae607f46494ceb808a0fea36dc33701ee1b6c6034ce98b061852673c3bd13521efa672ca1f0779338e23685e699c3262c2484cdf81fe265266ec0ef06ad1df64fd8630822f15743be87c9153d044e089800f022d336e27b847f092212d44c5874c99b31d4c3764cd78af6)) (q (ReplayFast.packedGroup 6 0x59e46b88a70f5e269c22d845d067e059c4158b590dae0daa0b3c8d7114e26543dc872b0f7627443d789a7096238b444587bf02320a341c5899301be03f43c4891f122601640b3884d11fe05b449184d7099a246c6958916851b0464716888b01ca1eec4e887af13f61ee4258845b08be38bc4c980df0f12059c1e8828d125e15c45e5892282cf12c447f805902321dbc395845b08ba06d40f08167123613042368d17169e245a717ce2d072a222a3c4ce2d11161eec4e887af13f605a40b781e112360e544c980fd122613343c44e2d9c5a03924cac8d70f5e269c4ca4e2d87462954525840718ab08a40a64995847e294c45348d78f7627443d789ad096224bc46b89230b8e0ddc11f8563123e265441580e516ea1964445499591ae248c5818917080223fa46bcac101c92136072845b08be15f42b640e581ca21323f9c4010969113e01688d70fe6113c1dc87bf14d6034c0cc845983e22652072c0e51256116471e4789922e1abc49744598f122304072892b08b20e8c1d2888b10da2ec64de8ac688b324bc5d88c55122e1164716891a88b311645d84e2d81ca24ac706c6d50d5d315622d845d1c612ec6072892b0962183c3dd86cd0f1223045d889231c7608fc62a888b06ba081413a830310da31ac48f4c5581ca24ac4158c0b8c1e1eec4e88b749763039449584b1125e2c4e30789bb8f361eba22cc78911820394495845908ba191471a81e109ae134429d8913122e13b423f86070f62262c24880df01fa0d7c44547a19c1a0d5a3c4c0e512562c4c258442383960ef2072c7a101ca302c0728bb113761e24415845b08ba329c489842313ca222a4ddc9bb122d31464fd8c10981718f448d4bb18c7e23024ddc92f01ca18f44dd891a962f376c47f478988b611742698a4488470394258842311820c343c4838b1c96248c31e891b125e28760e58dc0924f042c50d8a1d06c11e2613580ab123e38bc3d0835d198a0d7c11a87888f4312c448f8e2f124624bc64188a68f13099c71644238c7e03920a6c10706b5039649780e5124e246a072c14d1182108c45384b111ae1fcc22780a901422c2c41581e503862ec426a88ff01ca244a211c14d118238e444584b1061a108c41581c30f120e2c1df870b0d461b1c5fb806d11fd1e260a688c11c72222c258830d084620ac0e1878911fd108e21184b1161626c448d89130a0a23fc0e584f708da1e8429785a30ee6264472183be924f249c48b89bb9cae12c2493c4b1029a230422d845d194e244c4dd84d311fe3144415478986ba0d7c10280df162d05363c4882b124e2d6c48b814d114e396447f49278f1220ac0a688a7123624bc4938c85122d249e25888ff0f1220ac22d845d194e2694489414d829a20ac3c4c9271c8e246a0a6c14d1236071471c888b0c2e24bc258814d1236116c22e88ff00da26944898ca7122e1e24286886d1a2e0c0c6058772829b24bc71c888b04d623fc0368e4b13ce244c30a88ff16b6245c25885dd0fe6113c05580a11246163c62a8c6b0cee0ccc72a81b5029939561d183d8829b279c48980ab01e2053408c837906f60f0c66282669c8f23fc5888917125e3954258478987421e241af8e471496041426f4e5981da3932728c50d1af138e622d845d1ca2329c4898b11105603dc49788ff00da247c71789231cb238e40a84e5989621e6c34f4e51925e12c448b8e511236395e47f8e559bb63932728ce511182249c19c882b122e09ac4f3891301ee11fc1ca88ff171201b4729c4ed16f606d40104e51925e39341c684b11c9f0c3461a4ca99952179a717c57b1c5d39364918e4b9c5e15ec48f49bb88b6117425f492789b638d2258c91f124e12c422f84590866161431d85f08beb08341ab44b1925612c4219892708b2117c2fa85f10c8626ec4604e498e220eda258c92b0962392422c843308be249c32085f713770bc44dd4e49925612c430387af134e27ec7248e4b114e246c22d845d125e1abc48b8e391661392e30387bb13a226443d789fb0dfa246c4978e4b1116235c3f9844f0672301454e8b79071a0e0c01683b7077203546d24e4b925e246c22d845d0d5e245c6eb8e470e3d392649586070f76249c258886d1322247c2c386ff10993906124836e896310cc493845908be2304258884d06563902258c92b096238f64538b61047e09244918e3b88b6117c2bb4b618c121ebc4d38a52896323044938e3b16c2246c71e86431056245c258888b0c1a1eec4e88433124e116422f85f7064e2b1c43644b1925e143430687b90ede071421989270a5613b432184b09c7b230471d882b16c238f448d4e47843a08bc2034e4586ae13b4721c38b0c5d390632185f69c7b116c22e84c7023223fc036860d0f7619dc0e2815296c3249c22c843308be19342fb832710da38ec415845b08ba18343dd87b113a2262c71e84ed09fe244c078875d122e375c71f888b041a2d8271fc3a306ba328c1af4e3d88b2117431783cb0a7538ee493860f0f762744321892708b210cc22f85f7064e21b471d8ac7111538ee21989270846190c1d1862f06ba292c1af8041080e042c0fe850506f6056c71a4e398232131a71bc23f13d138d60f08bb09c67274454e4e318272131a717c45b08be15b25b3c1c316cd38b61bd80db080d38ae10d82170b7d37be4aa8def1295365e10d85891b2d) (ReplayFast.packedGroup 6 0x1ebc4fd825f15e210246f286af12813a664ec8e99110223444638e9d1ada230c2668e9f9c1a23126e9c1c91ba53a7674c8e9b872a220263bcbdf119a18cc63b8b349d3327647438e9791222464472880110a63a5630587bb132227441c68c6d01ce3a3c749c3b91d2306e40e386709d1f1c6c3d040e7867a039c55e4e8d8a1a340a745c9fb0d5e2382744c04b009e2e6c3fe47a18f420d3a743cc2513b10be633882f907793a1635788709d070e341c7885e9d0306fc2954c8b871a20fa63dc7ed0b5a0fec0228b3493b3322c4ec825f18f60dec098815b1cff39741b04cbd997a14aa4eccc8b13b2254446781cb12ce216c73f893b099a042c1af8947147b0e2c1d3887b05fe28f273fc48b09ba04e41bd837904c6098473d8e7d86c20ebc01bc09d034a05a401b80789cf70404083879e9cf3254427b88cf0396258c1868ce5164127665ff8e131bfe23247098dff13b2252a73bc101020e056c6cf87a893b3384c6ff895b09b2134c4ec890312022124485850d08fe072c1868ce101be36fc1af49d989b2134c4ec89311272143473ac1cb173332f468b49d99c2637fc2698e75173204644a0850d0d5e276453f4b9986be0e9c1b0837b06f2098c13083af047206945cc4e7589a60404083815b06f609843c58e6989ee143420686ae9917322c12f8c7b1cd213342048de512b139ce12f85810ae539a612f8ac318f61372731c4b51a1b1d3c6864c7b84be384c63d4c8b9cc6322c7344e71944218ec6ff4e6f9282337e2868cde9917384c6458bff1bfe256a645ce1319162ffc6ff894a9cdb30ac39ec73d1539322e7098c8b1cd72ffc6ff88929917384c6458e6a881b11fc3e387cd13161d4c2064e6b97fe23246ffc57b146d322e26c8e6b032f2144427847f0a1a21243ea884510962ffc42c846d19160ce41c686af0f9e1f1c3e687030d1e1dbc1c083830b3e345c294819703a637fa735c4d906ca051c5ff8d239a46240c4a2830d08da30ac384870d13021d5c54e85e9040a168c60d89409a470e3419c850d0d5e1f3c3e6899113a21c0c3a98c6d01ca30ac63a81d3124a203449c868514fe1a646918b789cd325444b38e63128e233c72bccf11729337e23f8e5683eb11fc19c838d0d5e1f3c3e3899113a21c0c3478c6d01ca2de41a78c7503ea074c0758cde9ccf26441db4e65841a2a7439e86fe9cc7134c44c88cf12a2133449d8e61839603f45074e5f87360d5a54cc13b01ba2a646eb4e5d843208a43cf4e5b86c208a467d4e3d94aa0d7c71e835c9cb30fcc3f64aa780322a9a67cc139099a35d467c83e69caf03f4670478981aa1e22726c5030571392e2d185b9086a17a2723c64f0de1390e12f83748e5f0fe4397492384be248a71ec0410f3d38ee28f84c69c73037c0b44e3583ba075c0564e31845a086c3cf4e2f82da05cc09b8075015938b617e83b69c2f004c00d801d0f093696186866f0eae09d45e78da49c0715ec2b94a57863625ea112c2250642295c3cf4dcd84c215ca0f5c09f03d536961868ce29b4701cc6cd816f111601041474d85827213146bbc6191a57160c2054d1589fe342e1f984a099cf072c5074cc9871a231265cc9c50f3d32a6102829185e20a42648c4090aed318e1c688d098bf0e344614c478a062d3a5d1c20515392d56009801b003a1e2a5a7c01b002600743d44b17802608da1f9c3f907e6109c00d801d07c92c0600d801d00261e1a554c0db021d2a9e1308a2a952700743b14a6587e612a2531c40b097d271e029805506e909960fe8264937f140c5e6499580da2dea4b5c1d11a160ee2244cd15098900d601a8488925f00d4701492b806a385a491c0351aed247e01a8da2923700d46c24741806a1d0248bc03518bd244e01a8cb891ff00d4553431b806a0c6a0dec03503791db601a876c802700d4009401b806a006a3fbc0350fed230601a8b54803b00d400e48a7806a2e8a445c03514c921b601a8a92905700d455446d7806a298a197c035065d07b601a81ec896300d44e343df806a26fa056c03501590a3614683de88bf2744580445d8942010c252445b8a062f9a227c63f119510b62c1857b10a9101e2c18848866b0f241bc42958a022f9a134c5851921059e2dc8bf8827f250c6ac8936827b14ac216852c81cb0e341dc4035806a24ac0b3860e806b00d448d8cc901ca162448f403581ca116c22f8035089d02ae2c18a1a806b00d44978b17096100d622d845d122e00d4050c4d3097d01de31e8b5a806b245c36b892f096221b44608e4d0aaa171c03b84b10c7a246c47f846d1056074401a82f1015100d622e845b1bae0394415863d123607446538913014204f430880351b9a101a01ac0e5006a248a054cca9077901de43688a701ca20ac460863d1236074425885dd08b602ac05480a108ba131c25f8119027e1844007801900ee09a414b829505e20cd41118ce71115248e623888a8daf1b5c072486d923e377c07246d79312247a227c9230b0615b20b3c44f111612c43dd899102ce23044b6886d14f60392227c16711820e3425887af13f6039422788a70dae24ba46bc0fd16f1113e258816711821eec4c883b705fa0c444e887af134e35742278992909b0e644b54789837e36920b3c167125d1c862398c6282cf059c3d789fb01ca12c405580a907621b5e5e5892304be38ea146c6630e41))) (q (q (ReplayFast.packedGroup 6 0x2544448860b0f7627443d789ad0e96200c4828401097233f42fe85c70ac2253c11f831b17460a3a2b2c9510c161eec4e8894d0aca27fc49f89510c161ee439587bb13221ebc4d6880111ca24641358365120a10041cd80e704ae144c28a8a9907720edc0da81c702d2016420a8413085600c45b485611ad207c43f44a998736039c30587bb13a21ebc4fd89ad06ae2acc07c85ff067637142b086530d7209422b2c60b0f7627444c8840b0aca27fe06f8b788acb297c54c87a900e63a9a278c4b309e227fc2b2813102b60d8410c82290f2527fe27884b30aca014c09c813102b627fc73f4ecb9d8e0d82764c21904521662763c21904521e2a4ffc4dd06c20864114878b0a1a181c4ff8c9d8ede1ee22b2c4f109660aa42b2895f08162434763894709ba1434200810b06c2088c72e887b01ba05d435787cf0f9a1c0c3a98c9d1b113b1e52f8e7b153239fa75fc6af147228022b2c4f10aca12cc26e810b06c208ac686c7790a1a25022b2c2a9081639f2278c2a909e21594283850d118a04e45b9c40b098d15962788779119d13c65b98c2509e2226225dc4010a1a343425d44f19276133475d82a912be243440888f512520d940a3839b0396143420086af067235143e787cd0f9613e427889910e061d4c3b7872907760e0c25d84b51ba605dc06b85fd02561a5434c86b10d0a173416985649d7b1de422a850d111e3ade3fe88e11d670ce41c68abd1566182c3c4c02d071a0ce43d787bb0dfa26441c180e50f120eda4ffc7b509da27fa755c60b0f7626440724ea782d206d40724b7389160aa426e813908162dca73ec6070f5e27ec75c4b7394b236aa4e9c6331b8a173460944b389663afc259885d11a2254c4e989671cfa24f4085835f07160e9c5b94e7d896621744b388d112a6183c3d8898b0f7626444e98e7d129211fc0e584f70922037c7534e7d855212cc468895313a63b24630c38b1d8912ce15484b3118e232c63088cf09a6231445e8e191bb633864648db51365045e46288bd022e174428684010daa1f9445f8365028e301430387af0f721d2c39584b509762dc42438eb698c30aa425989d9918e181c3d789fb1d6604e41bd837908160ba44ec44b399c2214c4e98eab09660e9c43982ff05522534269893f120a100426c89331cfa13cc27d8ebd06c20404083815b0f520de41bd82e9075e252c0ca8d630b0a253c2e38d25069a16943b88c609d7b25342008ebd0f9a1d4c5cd8119184139f675589d319c2134c49f84d9126611fc154894d1cfa037c248873f13f63af65e5894b129e36ec4d94e7d86c2252c11a82210f5204c41bc837b05d239f2259c35d06be0404083815b09661ea2755cce110a6274c4a88ea98c1e1eec4c88eab0202041c3d48e85951a3aa2670c2a919c2215c7428ebd10b53a166708e85109e133452b4e8599c2072c27b8e851d33214465ec50d19793a1667089d303961f54422884b0552215c09c8ec906f60de442483a705d2181c41e8267075e1ebc3dd87b903de3a644fd86b30ede037c7634ce193a60aa4670860509a613647428ebb1da20e9c43781cb05fe36fa742ce851d2f14346d5c1cb1b553a162698e970ffa23844a18903039613dc6a28e85074e21c417f83bb0e0e1c3c4fd876f1b8a18cc29785cd18513a16269835f06ba0404083815b09661e2a670c9d319c23b342568e85127628f608581cb147a0d7a742cecf1d960d7c1d38a878c1e2a1c3d782ff13f63a12765c101020e042c2cc8a8d1d953b461af835d0202041c085815b09661662767c38b06be0404083810b0b322a341ce886e9d9b30944a384cd12753b2e54382ff10dd3b2609c837b06f20ba413381fd06b933864e982a9184a072c27b8ec90a1a11fc51e8ce09d93072c4af881111ea24a44a38e97027224341bd837905d20ebc1338e9903de2a3406f887b05fe0eec38387090e1e27ec355876f1d8f37146ea899699c30d7c06f8ce09d8b072c4cf4e9787160d7c1ae815b1841274e1548e9713a6233c26988c51c323ad446449d39d2e0aa44e9889112a625444a6838d1d8a18ec4d9894a999b333454e4ec5929e387461a4ec39366253a4e9ce970552274c44c889b112a134c6f888971d6a224a760c4630a51274e74b89d312ce3afe26c8b769d7b134c26c88511092213c731c50d08fe100473149d39d2e39840e58ebd09a6274c75d4ebd839624ec266894713a71abc4e980e496bf26044c58b5e9d77251c26c89309d73296431a4eb58c7626ca74bce9711022344463860b0f5e27ec75a8eb29d6f1a1434c812a9d6b231c2668eb191860e546b64e97984a3a5a6e7c60b0f7626445034a579c1a21424eccdcf075d0aa66e489d904be0dec1bb8dd10272058452b82a9192139de12f837b027237441bb83af15e30bb464849d993b2181c3d789fb1cee231c4688af11d623ace35788c49d6304e41bd8d9f04c639f4743c101020e1e4a73bc9d91d0e214c3048af11cee3abe3dd89911d553ab611787a89d570d7c1d38ea98dfe21ca753c35f07160e9c753887c94ff143453f4ea785fe0efa73ece7d06f13a6601b83609c8f13dc07e8ba695e3276472388c711a23a645788e9e9c8f276472388911d4b182c751c7af0f761bf44c889d1072a0ce40728b791d4305f41c14e9d949e1daa723c9d91d32181474e8af1081239cc7234e9d8c16) (ReplayFast.packedGroup 6 0x2004472890508162bdc49f847f080212d4692855d0a822ee2211c197118e224408b802b08462ab669b894a8847214c30b8dbb129a0e3472741f59716158a0cbc1170056065c30b863b14f2108c4f181f494f3042c65a84a48847045c01581970c2e18ec2118d371d0a29e44a0442388162bdc708842314f3143435787cd0ede072c500852d1b7a11b4480442392862514203cbcb061a108a0cbc1170056065c20389e39a6e2322203c02b0c2e18ec0fac40b1c322bdc4624197822e065c50d89b1005618ec53c81f510a2216428689e31cea101a4f1c117032e26c431d81f5005629e470841f58056045c0cb8a79136218ec0fa888f110e225c2868cdf0f9a1dbc0e58d1683eb00ac08b819714f207d469b89b10c76278c4a041f5936218ec0fa8adb19be108e3e789910845278e35787cf132230ac4ab44ef93c60ee20face57136218ec4a189451992393a0cbc117005618640fa883f09de2ab40cb44ef8c2e18ec2778e1083eb00ac08b81f51a6e186430b863b06ca051c63b8d23112531de0158aad82722bdc6cc837a83eb13bc556880911da248444a893703ea250a556c6170c7639fc1c68e4f1b7a251440688f1124a07d251ec87110d2376c43c4117822e214c46389511d52045c4a886091122231c429880111ca24645564117822e00ac51e88cb119e31dc74bce851d3d3a4e0858e8f937e1292742c139018e13146cf8e6f8202041c1f34c77947a045c46588431102233c30587bb13a22b1c43187af13f6301419c87b90e561b343f288b9117e0e544fa834f040a23242dc8553117a2cd41f488cd18ee11b4338806b082d35964408aef118528f608b802b184a257c42d8ba91aca251c51e8d979aca251c2868ebf1275359609c80c71b3e39ea5d4cc25005622640e580e50e0e27ec3578635128e141c5d44d1f8b8218da3c4c7bb13a21e2266fc6af111d1e265bc87891539045e08b8c6d923223944008853118e25446368e951122040408387a90c121eec4c88e8498db214c40088e512323a544488eaf0c112ab63dd8a57932227444b8c39b12e227d6747833d1ac925c66368e92822f27d4467811701be25c44628a57150f2bb44404a5781be042c46184f70eb925c60158a78822f27d446788430056031c08b413d827a25c451649f5805627d453c8e57128d27d64fa802b14ae037c0858a7903963834507888e94f304e468f837894b31bfc4384a5793ea122c2aa802b09de3af41af8ecf074e2a1c52b49f5984a24ec4fa8e97128d27d62aa873d805613ba063c13902de05b406386d689e318243dd89d116f113be09c840b098912ce28584ee85531a4438041eb8e7a0392015c2a9096600ac4a988d103d625242788a59113627d4080810702b629e24faca5913ea226a52cc8d1121e136452c893c94f3297c3bf4a5988fe072c07e84f7092201743b58b21165e2592278c02b055212cc46881eb09e2226c26e810b13eb0d84115895a89e300ac190c8d112a6373c4b341eb92a604e426984cd12ce24f420586070f721dbc52c8a00805713c401584b30552253419084d3127e241420081eb14f2253c2e3837b047e27d42b1432189a624fc482840109b224cc401880111ca0464098813502c22e6c3a8874f0e521d5c3e481eb06420bc418d894f0b8e15742f3854108e211946e28bb918210c8654b82990f5208b44a541eb8b12252a015c4f109660aa401581eb0642232c45e8e191bb636d44d043218a1a0c8426c8101020e056c52f8dab0b310c861b0822b09a62cbc2b241eb89a607ac080810702b6297c3c541eb89a60d84763813106f20dec14081eb02d100ae27884d909a612cc154802b0642220446588c5117a230c25dc50d08022e8a190c4d909a63a9c26c84d309763b5c1908cdf1202376c53c89388977037c26986051d76223c48183951b2e072c27b8a79128a2c840d4cb5f0ed100ae27884d309660aa40d48053026204d40b0802b118a38642c5831b152e0a643c9822d119100ae0d484f109b2134c25982a91d4e046426c84d31dae00ac66f84bb12010c862c58cdf1da500ae0b081350262014c26986051d76240c0e584f71b2e0c8456e878b155a0a64178831b128a11b42e3802b1641365e26984d91da92ab611689408643014c1b9829705be0c6c05683211282365c556878a835313c426984b3055206a446588c5117a376c66dc8c91b6a26225d1c0fd19b506a627884d909a612cc1548e6f035224dc74b89428353134c26c8ed706f200540e581a902d21b5c44580af174506a61bc837b04ba005403a80ad0352037276bc88f110e398c4464ba389b2134c5d182991dab16246b44ed392023b466ed8938974713642698605040a2e8c74b89011bb63b3649c8dbd13412e8e75d87fd11c2240c5d18dab01fa13dc766849709220fac30083550f86274a766c73f0e9201744fd86b30ed6064c297843113a539fe6f888969cdf12cc2788a5f09b2134c73f80731cdd3a9e44a893719be250a73fc7910f16337c2cc4e6f82d20de40f5c1a503d60eba6b4c8931cde24d25d1c39b111d27fe6ed801e8acb37bc4ab44f1896613c42b289ff0262056c5d1836093ff159427884b313fe040467ec10714be1ea24ffc4f1096627fc2b24ba3843208a43d449ff86c208ac4a5456589e2231c154894d096622442b28119027204d40b0893f118e)) (q (ReplayFast.packedGroup 6 0x1bf438b8b3716620e0c1c080d70da529462048af08eb3120c5c446638c762942237c66308de210a331c1cb0cc6212c3ea884f10b613dc30587af0f761ee44fd89910ede0ef41dc8a010a5e0e74371c5110eb2178605f80990bc21b8c1894da38a1a28026cbc93b113236161cd80fd1c4a0ee26b7c6f51b4d35a61248a529aaf088411a879e9a63269c4fd8e21166133f6117878699cb08bc3c24cbd844208d43c34971817214ba013c02709b232f448c88e51002214c46389510c1e1eec4c889d112e2224408588c711ca246440089510c1e1eec4c889d112e2224437f8873129634342dc82310932154a65ec027099a1364691802709b213344bcce5712f1275e1868ce51a2d25e66128946804f142401388c712f222b470989d71122214c67e82491a6232f44a54d31874e21cc37f89a99352294a65ecc8318fb253c6dd8a518b0a244a4ebc853115a24cc1cd80fd13261b944a589a715e22eb44a64979804e31b23cec30b038e0ef2013c0271086230c23784d3118a39a445e446f919e1424461860b0f5e13dc44e88bd0f3a220465e846f039206ec12b85271192142444e88cf0c161ebc4d389ad13f622f412b850b0f6e1d5c3d8898b12f2193c4668e4b14a20e9c11889d70c5e154c0838c7c94a31f9445c8863086a338c2f485a71a5d11be46188bd197a182c3dc876f0f62262c3d789fb135a269c27b852b0a5e294423788cd12f2232265ec0fb07de00124bcc5ad0a22230c3f387e5117222fc4bc88cb0fda2cd463d83e9046a0884212848f01a218046a7836892f32afc4bc8c9f0ba236ba3ceceb1119d009e013884f09ee072c3ce84d31d311e76612885a804f142433184d30f3a009c72b8930804f072c0a384f7172a1c1c385870f134e3a2c363876f166e2804286890304aa2c844a28bff004e250a46cc0fd13251e760e588a91b5a22aa331cc25127613dc0e58663197a251a331cc25127623643ce890d1cf22434256893b09ee051c5ca87070e121c2c38786c70ede28046ea85111aae21ec1d38d310cc625626abc90d12760bfc32f89590b5a204c40888f51252009c4af8b3518f608141108235084a09d40688d4e9a632a3473d4b37809601341b748d9984a24ec73088988f3b142445a88a9039635bc43f88af166e21841d388d90202041c662879c91b3142446c8860966f0e7459b4d23918a38344674973844225ca686c3f3095100fe01f83fc99fb25344a58af18af62bc267dc93717fe37fc49a4cf99cd62252600c399180132ae45a8c938fc2227c4528eb2979f294c5e78632804f26b44d38249157e095c720897906820d0c0cf85d1025a1a5434c80270ca52ea600d80130ec52bc66498573002207f446d4aa59796251254cc5c1047e15c2540c7b113162b643d789a70ca6327c241836b01a612424ecc23504421dda4b9c2350f3923661d389d68daf183c4ac40278d0a0c2c013466393ae21ea2cbc07319f5159667d8045094d142601589dc85f710040e5830d08da0efc385870d0e1e1c9c3ab876f16e2338c2f482fb1a2e25cc2cb8508851300ac49e802b06cd045e10f85de805700ac08b82891a7230ec30c840b0b162bdc2b2432d90061b5c4e342898512231c467866300563a5c14489d9119d0a26331811700560cb4028807510060a24742825f10da3744578480380e6042c1b0822b19f50a2608b832d00ea198c0158289020204c440142898056045c196840b15ee198c144894b11b23834691895e91b301cc3c58a5f02b23b2a144c07304560d840ac837b05122362196c663022e00ac36b89c7065a1b5c540894b1d0a1b5c54089c71a1a365a4e3c10b02de0d846fd805304320f94253432d881600ac08b86630dae2bdc1968951129a24cc482893f0802181c3d7874b1736046467e816e865b00ac08b840b15ee271c33186d7065a15941158361020e2a9450dc25905c90cb636b8a1b065a0a647638e0d1cb91b5e080813102dd0cb618d832d026a1b5c6b54a1b8b0e34344ac4663822e00ac3318d39119200ac08b8663187634e44a581170cc600ac69c8a9914362ea42c58564954b1e2c3b189ff0f0d2a6608b8663005634e46c28d6890071b5c0b6473d8b163a9a331c11700561cf433188031b46097c2048de51295198e39e8891129a2544463880111ca246408b826b00560d943318933175224fc48286090f721cac3d789ad0736039c1b284010ef22a642898aa500b2104c20a842b00622da42ae85610b9a355a552c4010c121eec4c887af0e962a9408c84b90c022af465583b8954b1eec4c88aa502e12ea609c80c714be040c67c46638c121ec44c587bb13a21ebc4fd89ad0736039c07e8b83157a0d5c27d84f30bfe180419d8dc5092600c4331800b0e6a1afc128c5cd04a2157a39ec11700562ea446787e70e7a368c74f473d8e7a3a7a540c25f0afa34c45404af195e202b26d1c25f02722bdc57e8e4314be368c1f34ea786360a5a73ac1090f3d36f648e880511d23aca4e3c0a3014a0ebc4e34d23921a398c49d4ccd928e245475b4cc99cfe225265acddb0ec52ab651e88768847154c1a6c01307f5065e19c8ccc822f065c4638853022e00ac30b8dbb084629e44998aad069931de1d38a8d0e3e0d7c02081010f510d361c8830d129a171c5e5834d0f9e1f343e589910ea61ca43ab83bb0bce071c217894d0b8e) (q (ReplayFast.packedGroup 6 0xe6634c868505b218ca1a5c609052723dc3d740ff81fe230c3fc88dd12223acc49d40ff81fe024e57788ce811b196c3298699025a024c0468dae849703f41a940ff8aca0d240df80ff042b383466640ff8aca0d2407f81bf8396365a07fc4ad0aca06fc01381471b7a18243d789a714d61efc3dd899105560cdc13585b9044e092c0f88293157a32b407f80eb025a085435b869885271ebc4d38b370f721dbc3d8898b07160d2c14984ed11f631e424b812d00622a0434a424b8f5e269c53587bf166e1ee43b787b113161eec4e8899113f60cdc1358d5d06a60e2c07f80eb052613b459d8c79025a1a5434c8e1f04961a140e983bd0bc214ba149c54f0c5e161c32741bf837e230c49d886f052318243dd89910fc106fe2b280270b5206fc26e88cf0c161ebc4d383370f7e12b4467860b0f7627443d789fb0fca22e40a38393157a0d3c07f80eb0416196c34c8c05025906fe26e84ad028e0a444ac8399066e18244cf8abd0f5e1eec0df80ff01d6269c4e88b370f7e3574096820b0d2a23a43294291895a0e64135814705220a4c47a881112c6213418387070e1226ac4d389fb13021efc4c98d5d01fe03ac105800b0cb61afc34c812d012627aa149c3990c1227f43dd8b9705250a462568399028e16b42c382910526182449488111026257c3f68b3515462e4c1f2820501a235743728985134e1c2c3df8a6b195a0edc096830505a62f22149c7af0f76269c4c889d114d60edc6ae823f19510a462c3839905220a4c6ae820514ed0a4e40889290b0e16b42568399028e1b944c28293134e1c2c03987bf14d632b41db824f060a19c42a786970fb10a4630487af0f7636044d38991040a29ac1db823f05212e5e4c8857d109a257252cc7570bcd27f61cc83370c12267c55e87af0f7606fc0e980eb134e264459b87bf14d62134096824f124a2f22149c81107321b944c289a70e161efc5358cad076e08fc12782f1060a19c41498697045a1f6610d812d01a21e7a2d4c86310f621ac3ec88651d6515962b280270a1216a42698e13115622bc45188a91ce2398c45845a99a7222ba2b2c509116a009c2d488610aca27d653d887e8b53142445a889d004e16a443f88af073a072c53e822b060e29dc45947e183961cbe1ce83b88b5322d42b2cc93113900e61d38a8f06b6284c75640278072009c4a544a78d2e04b2013c4a70072214c28488ad004e159469b8c83129915964a78dbb1449129e01c8c6c88df2e5c3bc426d84da182221cc7530e5227d201cc46f0e5e00e40138439118a1f84440810b094a129c69b86170c5615941ad44a78216129c46483610a9616a470c47e188721cbc01c8509004e210c44e89fd108e1f8446449fd918a14344658249175a1bdc37c87290ea622f44fac4011abd10e601c88430a12009c237872f0872220444e89fd01be0e5471186e506ae2324102820d10c616e44fa49fd807211bc39789bf1ab127d660d854f1196161464188cc8e5f11bc01c80270e5e3a4c440472f88de00e401388cf0a12227419b8a411d1d09b64d78bac8073142401c884108de1cbc013826d1cae21423d1ccf1140d09b621c8c81107d00e601c872f08de009c284826d0f4627d472b888f02160e9c547835b142608bc3c549f593ea395c4a18d37128127d619f8249157e30044d3850d0e0e29623d1ce57115509b601c872f004e1e8c1c6826d0f9e1abc31981cb17d219e44a28249108e250a3f0c4091bfd1e8e01c85090f4516fe22185be8f47281c38389fb181100e6397846f004e00e421cc10b0c2e27f46ac4039804e142401c887f172a34c438340398a12009c237872f007210e2277c7cf0c6500e60e5839b07721c1c38489a713021efc4c9811901be130c253851f013a069c0b5803900f110e63f088a5113e295c3d1839b03960ee4384870f130227d465388b1108e22cc18684ef0a1614444518ce308da17142e58bef0e6619c421c806b0cfd329e44f87e1114a295c3e785550c6a141c2058ca6940b219c2e984210f2a11ac344472f88de009c3978c251132042c22d84a493c70e344a386af0f9e2644502472f8e5e373c42d472f8e5e14244f1839b04da1eec36b4c81871a072c1dc8e230e0d1cbe013846f0e5e14244f1833703960e6c1dc87070e12269c4c087bf06a2046406f8df293c722d43f0889f114a3a524d4c3ff16e111be23789a91186210c284889d004e349c687850d118a32044f188ca9903141c12485c719022f2c6d487cb02321ca426083ff0ac5349e6da86169a1f13dc31a87cd0ede35e445e4c6f9a1e1efa4d4c46f004e14244d48841109e13dc0e587d5108a369c42c8e430a161444286839110920cfc2368b210ece1dcc3b586fd13f626443938381179618cc5ef83bb0b3a0c4463788ef1a4d392e6188b949c8736ac4274e419a5e18ca712c1b5077536b623f8483025923ee07588fa935311bc0138dad1c4a26a449b8d37126938966d389a91c4a257469b89569c4b072c27b830d077a1c3c3b78b21121234dc4834cfd951a33f438f49a9849226a45ca4e21820e007a6d6c46f004e14244548dab0a16144427b81cb0c2e18ec459830d0722227c3f083bb0e0e1c3c4fd876f0c662f7c2e288670a5d369e31d8616964f041c5934d6f8c762892600cd6f14a52fa61c68337180230ac7368be90b8a1c1c1048211134e) (ReplayFast.packedGroup 6 0x3694487416f8492380209ec06b1a9d03e655c8abe817700bc19040ab876e0ee453580bb05a61162046c02f16ed00ce5e18380805f00bc013808d01562244019895109b2074a019c509005e22b401380ab11220cfc463808d02160e44019880302e605bc0da8119144d00ce0858039072221cc266893f08122414019894d01f2253c388896c81f3160430587af134e27ec5298a990c6500ce19f880111ca246430787af0f76269c37e89fb1322294c59883811b1231d46e28633076e0ee41268119024e167415782ad02f605f418281b502d21fa4516805907da00ca055c08d005e009c05584d91a72252a055c02f12a2142445688c7071a0cdc3058d810f5e1eec4d3899113a21efc53583b707720d4406981f105a606e405d80f90fd102360178509004e02ac0468d7708de224409e894a88df142401380ab011a2e1c61d802f129a253c49988c7115a0cdc0bfc38d17961f3c4e88b9e811b00bc49988c70a12009c4a888ad067e09ac30587af0f62269c4fd808d14a618cc23f82d90d1e15640fc859b02fe094a055c02f118e009c0558e13094e22442b2838b074e11bc439413d8b1208ac7388d63027a1ea431bc10106c1159652a8c550983292c3d444a78a1200bc46380ab115a0cdc49984d3127e11fc1c680fd1b0a2e241a88181177d11be4a58e71129a26246dd8343860e30d209ec5891bf902ae0178951015612b426e40ab805e231c284808d915a182c3dd89910f5e27ec37e89a7100224640a3833f14a62cc43198c2f05b20e441dc83831d2205e4253402f804e00bc055808d0fb20e2c0858509113a0e9c431833f1d1e1f9445c88bf099a231445e850d0d5e1f3c3e687030ede36241c08dd302ee05ec14e82a1027a28b40c08ec081570234440808d005e009c1a188c508de13640558b871c3111be04683431a4511ae2be8550868700bc01384cd01421424046889d119e0cdc520808d005e133474740ff880215f44af408d805e009c04680ff09b202ac5c380a11992074e0858342837f2e5472b870712861e6c4a240ff837e00bc01380ff12f2074c1cc8bab1006271a1ccc1a70a3d0d0e1b0822b1cb5074e085880302e506fe04683911d8a226207fc08d005e122c2668e571d76223c0e58ecf133d02360178027011a136405580a1140e1c1c4fd86af140e1c1c4fd8b87154a250a050cd77195d0236050808d1902373c4f140a1805e122c2668dcf0f463aea046c509195500be2b2808d1186009c01780a1071603fc5c38939187624dc6bb81bf111a0e9c6dc8a1c837f171c4618a070e0e269c4fd87bf0c6e2a8408c8507098224c207fc38b122223743fc84d3126214343d1888d074e21bc0e5833f0d5e36fc3e787cd060a0bd4381876f07020e0c1508177027902862b2808d118600bc01380ff111a02845c38939187624dc2e38a070e0e269c4fd87bf0c6e2a8408c8507126235dc26040a19202134c4988e131d9a376c67d408d811a0284013802f1a722322046c0a1004e00bc2698e13118a2cbc0468e18814302841c58565004e00bc0e58d85037e2e1c61d81d3068636ac1d3850d10e225144a183071b810d0e4478897068622520e9c40b177636aa0dfc1cb1b0a13dc1c584d3037e36ac1d3850d10e2240c3278b2f12890286017802703a629545258c5507ce36ac283850d01421e2a0e9c565005e009c0e584f71b0a06fc5c38c3b03a50d0e5508a391b45074e44b888716421d9c4fd8e14837f134c7098ed719f102362c1882a805f1b8c2b28027005e233c04688810fb20e9c4318b39067e0e2c37e89fb1b120e0414e82a11d3a301431a87e5117222fc45e84f7185214bc0e4817d149a325a046c02f0aca233c30587af13f61abc467860b0f5e269c3df8a6b0f62262c3dd89d113f61f9445c88bf028e06fc27b80fd11f629c446f8031011906fe19b81f1049500be2b2802f004e051c0df838b074e074c49488f5102221ec0e5833f1cae2e54383870d134e1bf44fd8c5b166236241c08c0502f20a7414f82a1025a1a5434c86b10ca61a14040846b00020c1434141d3804e31840dfc1470d6e18243d8898b068613dc30487af13f6269c59b87b90ede1ec44c587bb132238340e9402f8aca00bc0df88991c1a0cfc44786090f5e269c237836a83a702fc10a836907320daa0dfc56503a606fa10ac5111d0103ae075875883a708542b286090f5e00bc71140bf83a60ef405f852e805f00bc371c8c3184a24ea07fca5514961664764814c805f03fc013802f119e1b8c44047d994aa292c62a87928dc72324115818f0202041c3c98d6314ee15f446686071376232a017c0ff004e00bc3718899074e1ada371c5650c121ebc4fd8c15134e2cdc3dc876f0f76264401782ab004e09ac0e584f714020ef4371852e8d6f295432dce7b06bd193e18385e19642287c1dd402f89ba159407f8027005e21ec4868899039613dc3f0870f0ede2c844b1834b9ac22562017c4ad004e051c30487bb132216a41a5802f14aa0d74114835f02021f843ba43438c020d7c06f8c22805f0e2c4cf8343005d16a63f0885e868714943bc434186ba3172017c6090f5e27ec60a89a7166e1ee43b787b113162b6463c85a907320da430083410686123c248802f011916a63dc876f0f7626440e98dd5077a0c144344399982a16a424883991b5916a660a80d3025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8541b681cd05f20a7c1838b2f129d0a7e17388ad165e253c1ce81c307721c1c4fd86fd134e09ac19f8a5318e60e045b38bcb17be0e0c31a829f02f6094c1dfc5170ec21afa17cca7b10e50b9e53d8d93165e21cc4a6894f073a0d0a0e6c85303860fb445682e710e60e7417f83b5038603c438586a30e12262c38389fb134e20044728919039a01841df82f9024204943ad82b685cf214c07881c3074e11a41788e1d0c7616d431782cb8a0a07fe1658449087a0b9c0ff446988d20ef21f6c85301e2070c1f6839d05fe0ed4234c70b0d4611ba1f6c85310e60e9c38f8a8d06be010408880db06f20dec174823f04ce2ffc70e8998877f2b241de436d842a25446068008842b002427b80f103a2085458e432189c6298a17dc3610452086472e8cb902762bf406e82e91bb10856190870f0ede074417d821486431c2c38786a30ede25c40aa42158a5e12cc38387090e1627ec4c586a304290bee2888d44842b1a2c60a8155092e155c1ee821485f3327c3324215881e0c8423a87390e6e1ac42e7867483d3024c448800903d220fc10a8b2f112e03c427b82f90ee61da44c8898b0b52125c1f488930b121e6217cc4f703a22c8444342158126224400481d1113218243dc876f09661eec4c887af13f6220c3ee8215112e0efc1de831106d9085604988910012226430487b90ede1ec44c587bb0cee07a40e885dd01e213dc46f8155005201ba0f4c009012622440f4838b03a208546478886842b1a8c38583b883d307a40048093112213dc17c8093042a224217cc6631125085644b826b15b6074444187dd13aa1c1c38789fb0ede12cc297846908e60c820f4c0090126224444c860b0f721dbc3d8898b0f7619dc4c881d111121f7407884f718ca125c10a852f05f210ac38c88e2817f2bf40884009805e024c40e82fb106e02fc0048b2f1031002641884f703961f44411800901be07a41c583a707da206c5ff8dab0e0e1c2441a89fb0d5618cc6e281930b9a020403d8c1283d3198c41940098c7620c43e8882306be0fb40f480090e0e1c3c0e5862d13f61dbc6a286330a5e170423088270be23754231857f13a620d222cc5b30c5d02fe01782fb106e024c418883908b213dc30587b90ede1ec44c587bb13221ebc4fd80be88b300bc4188c6106be207205fc0bf1066037c31a849707d21f4441187ed106a274c2ab8bda87db0e2c1d383b705fe206a17dc02f106213dc17d433d990620d217dc02f10621f4441182fb01be072c6d5850b0a22209c59087670ee61da44fd899113160ef424b831107d6390217dc093005e20c440e835f07160e9c40d81cb0c9e209a0e7cd2f0c6102ae30587bb13a22a52049c0ab067a073c04988cd040a232453385850a9d024e0558093118501be24b852f02aa02e42ab840f08ea01bc33d873a839f00bc05588c7067a208446181cf072a13dc07b87e5117222fc5af86a10ed21f1c284874913a2301c4c9833b0c6a2274319851108b2172c421821105f5073e05588c7118600bc41088cf0c16073c27a80f70f62262c50b87bb0cee1ebc4fd8524839f03dc3d8898b142e1ee43b787af13f6073a19ec0ab005e208446388c3067a0fb455886ed094e23346da85651342210a2b2c0f7159e2c1c45e44a7918e00bc41080f715621bb43b786e513f626d428484f5142e2b3c29243ed815600bc41088c711860cf41f6884319b6129c37286ed13f62b3c4da876f005e208446380f70a1213d450b85258fca22e431a83210a4a055403488bc8a13285c0e7c7e5117222fc31a86330a22172c2e28867117a14bc0e78c96894f00bc41080f7152911663198bcb0b82363c46543ed871602ac0178821118e230c19e83ed119a198c46443ed81560fb446143218c660c8431a43ed805e208446380f706720d4c37286ed13f62b3c3958c0517be2f2c3578c0f11de2f8445e433d81ee1f9445c88cf0c161b9c3d787bb0f6227ec4e8867713160d4c538860106760cf431a86af15f614442928b6b029e00a454d42fb981e34ca055c0ab05f624ca1f0c12518dd02ae055802f05f620c41f683e1129e36ec0e184591062312c3768acf01ee11be586890487c30e2c1f043ed85f602ac1f68c7d129511664d0885287db177401782fb106202ac1c68c4b0dca26144fd870b17960edc426894d1c3a21cc680894a87c3070c6c283b9115a1c1c38489fb13022ac41028bcb129a364c429820d10e61e944a543138dc20c4a1dfc4f508d214ba1b6c3bd1c82144458443218a2234ba17dc02f1b2a339a0b7c9811c0d02ae01780ab107225444f2893a81d70cf407540ab805e02ac41889330c161eec4e88c4a815700bc30587bb0f6219dc4c580ab02de0e344ce860b005e20a43c4416f87c20f7446e8afb104502ae02587f9161e1f42046c02d0f7e034c055402f805e023444d816f06ce24f4157c4d914f10ab611a835a83a7042c0c7414d94aa292c6e1814d0efd05be01788d112a6259c762839111a102ee08081070efd0236284802f12a602ec04684d902de34e44ad416f89b205bc4b2863b144a256a0b7c85d09b2318c45b88d1066e074c43e895b0b72243c18681cb077e1c2c3638707134e1c3447c881502de081460d89610816092417d836d178225220b7c16f12c215ec6d241d390ba0c3445b820d12b6072c1df870b0e1a1b1c0b789610af6) (ReplayFast.packedGroup 6 0x235c44c417f862207341c883b702fe18243dd89d111ae199233dc57d0db1199630487af13f60c1c2ee866514f618cc70a85c104be27bc449466587662f2c73b887682ff0e441db8307039a09a443d8a7b11320ce407e817f06a2257c372825f13f618cc2e089ef12b1073618883910cca39244de85dd061a0c1c41e81cd11ae2b6a0e6c3a7039a1c7a332c26910b60e4418683b70e12260446b83911c9e0c44134803711310c461c882691072182418887bb061a399a32dc21b143516862d285a088e7190c49743dd87ba11ca327c4571409157e320855e8143132c05044698c8211a2318c1dd19ed18b62688bb28aff13fc62345578746295201fc445007d0c4640c8269107218243dd899110521f441db83b9060e0c4417e81b9103619c42ab8a7b1039155e3e8882301fa18243dd87b113a2262c1a886dd08e71e84239835085cb070c755408d8f5e1eec4d3899113a21efc1dc8993011a3572134c26905ca121400444b38aae2f2a242c63d13110b9613480090c7a12144aa82e51342255a242c0090c7a33a413442e5801212cc449838d09162474402863d16162d6c48388331c4e2504242847f08021e6c372873f15621ba405e803105c912ce13483b314f621d46db838f18690af619b8c0684d3002415e8ccb057a09a4004848b096620fc442848b096620fc42c863d1032136c51f817f10ad12ce31e8859072212cc42b8c35060e20f4211c3a708450af61348854856718bc5eb85bd1d0509a6004863d09160af41a4838d056618b413484b30afd18b648382b385660af4036838d01ee179619c8c58857b0acc00482bd0b5718f41c88ccb09660db42bfc9091c9e242a211c5b90462142421142bd85660af42bf89068b53006c0098a928aff002444983910c7a17742bf8433196e385a2bfc3a710ea070c64782ff15950af615e89068acb21a44958ba8857b0acc15e80090c7a255c2b2838b071e21d42bac5091c2d15961868009076e1c1c4d389fb166218d408c81250a0e2e344a045098a022b8a1b6cc4f191d0af60368957112622bc18685090e16070c1de42698c7a198c2c285ad04d210242a7854d008a0fec23b85af0bf6294415e8dcd046d0ace2ba82b306da00222afc3a70b6a0b9e173862e896712cc51f42b3801218f424582b30abe159419e8575998e0022233c70713f618cc2e2870908ce197c2d38986867b20dc19e881e8acb335c528455f801218f458588328567002431e8b0b0c2e0acc71488351bfe20ca2abc9e11661149607688ae8a3b1c2c284c6a30d8e2fda27acc1b187215ba270c38103ee094a259ce291bfd129e2bd84e1183511d6036827a88e700c43e041f5892217f42af404f982a28542d5404d809e012402681f504f502360cc808c82ff0ce40bf446f95ba32e2234c29517e5119e16d87070e1a1bf44fd87571b1218d42f4817b033a11c42328d2e839b292c0e643bb80ea05ca182c58715890b962e38bcb0f9e1f343e587030ea61ca45cd855d0bfe2da406b8382816b02d43924037801200dc1d98cc71cee257a01bc00907660c14663895f05ca0d846ab813106f600dc1bc42e5820239ec6ab826105c90c160048cc712b100de01b8263075d031e2688139018e0c1452f8e6e84af0e740e38256860b134457b40c18c0e1ebc3a583651d1225043bc85150a26100423f86070f5e1d2c25c89fb182a1ee439587b113161eec4c886331b8a17342008dfb01820c141b040c1843223a43c280d1018204aa182c47f01be040405e87850f7a2a3452a81c710ea0e2c12bc3050775030634a86990d621a141f5874280fb002423789630b5a190424583b3128e01f4083810108e6355c2a98e0507f611dc29b853f03b2148203ec46910f60e7442d82ff1252204447a8361040a355c11a80d1026201f41d986c30e0e0eec0da816900b201e413b809f013a08fc1d7837480fb100423f83650e9627ec12b84b90c66371428985150256173434a86990d2e1ac43428e9100fa119c1f5806b0e861c9c06044738b5a1904083810102b605946ab85531c0a0fec23b837b06f2347429d446f88d221ec42d8555081600241d9847308de251c09c8a4506f60de428e8d1a88df171c1ce82ff1252204447a846e88e7171c1ce82ff1252204447a84d1128e11be2008771090a1e6c3838797077617940dc85a70b4a34945164469874e2a3432d443d844208d400f442f88fe1fca1f6cd910ae90b9e28082b885670024159836d106d0ace004863d16b620bc413840108fe206441488230fa20c342e3879b0f2e0fb41bd89db023214541598b9b048e1d4439482e687db171c200823f13e50db632382f9936620ca173c4010b8e12142f385e50aba10bc238854114590ace2e3840117361e042b14215845627620e6c1cd044608641148774839b20f4117821d0eed002610a81cd0766122c0498891005e20c40e1800905f2214c1d388730716239448c836d0e0e1c2438589a70dfa27ec35589f10c6a0acc45682e70c162542159c0f1067e31cc6c48b59070205ec28b82a105661d6c0c984fb0d610db60e1872e85f308541d9802f1062122c0498891039a0e9c43982ff0716070c1da870b0d46323c482429f934e27ec5e741cd842a0ecc2458093039a224210ac3b3091608520f4ca391a2d073658f83b309160022025c04b16510026017800903d2)) (q (ReplayFast.packedGroup 6 0xbc27f84d713920aa4108879f10b639b44b182af88d20ea42dd8be684230fe410842959aea04e4683840a8423042425141fb8af22cd42a68dcd032f01141f2412b804e00ac44c83b3107200bc4948811127602244b182a90b5a0e34095820514ee154c59a885b07d2257c108833901fa2de437286ed13a2269c37e89fb136a2eb41c188b502f605e40cb8603092a13ec5b44197927611fc159412b80560aa449d808912c60ecc41c802f0c8216b4095858714ee0c145c983fb08ee17ec2f88cf504fe0a540cb8de4825700ac013889910720ecc017893b0112258c54e86e5134e0aa432085ad10b604ac45a8bad12be15e463d8b3508ee17c46768295032f1344204412b80562434013889910720ecc017893b0112258c1c68a9d0dca27ec3a586fd055224a447a8365032e17fc19e82af17ce251c21483830702139c2cf81fb0e661a5c2a3842f080214545cd817902550cf648686e513f624ec15985fd0dda26d4372874b12522044075848f07d20fac1f787ed12be10bc2898b68832f00ac013889910720ecc017893b0112258c54e86e513f60aa40cb82b3928e0abe26881390c8216b457b84c30816141c2bc8c7b0c7211dc63f4197805624ec23f802b004e065c44c42958c82204c2eb84b1052a14fa154c02b12b10a261f98552827b019409e41bf87160aca015c3bf005500de26d802e8057009c01b802b103209a4416861918762cf4413858b106a20c405082d9106d00de0158819103a09a441684cb081200dc40f88330b1206fc41b863b05722edc2d741bf84d220b401b881f09aa20c42658409055220d433d8de51a22206a01bc4cb081213544188b2f106e0aa441a825f07d900ae40e802b10660e346b78837061a00dc4188e4f106a28fc615870d0eae1c2c3638c270b82187c2534037871a18f430988330a1e15ec41b8e4f106900ae13482891059009e1a480370766009c015893b02161012015c3bf004f009c1a48037105a20e40158819051230ec5c382af106202840df42af890a20ca144c4d5099620c472b882e805700ac41a834b005620d45ff883709aa132c418882f104e14340e589d68057207c2aa833d0c76185c26a8831099620bc413850d1919009e1a480370766009c20382891276216c19684d700550a2620383b3055e331c1444407804e0d2401b882d107220644138b2f15ea20dc6c98831014220d416ccddb105d009e1a4803705b2009c49d810b07661016504802e804f0b6413583b3198e009a1dfc3b30623331c01742d9869200dc416883905b220d45ff8837061a0c44265834b9a6e20ca188caf5106220bc55382f906be072c6df42f9821a04143d342d985b220dc31d82f885b32bd420388308553132c4178ddb104d0206083823506c101f66d6878c806f09a444c8037116a01f413480090112258c234833f074e21ec1c5892911ea20442918081013307e4383825707720edc0dc82f50d1202643b287950d7e0aa43e786fb0e060612154c6330c6a174c20f859d0b36145c1c0847f055107e619f89a70dfa27ec52983810c660b642ce81850ba61b043ca4081867e022437f87070e12269c37e89fb0d562cc452987f107020e0c3198635033e09042ce817902f6174c210878f0f2a13ec04086570d1203ec0e3819280fb09a4004808912c611a41d3887b00fa0d2c42d407d867e2cfc37f403784d220e444c8009076600dc03e813916060dec17483af081618b203ec26912be02244b1807d1ac209a44ac407d84d22434134883900fa256201bc555006d02260fc8885011107e60448c0d03ee09a444c41f783ee303404441f78622155417e84ad03f209a445a80090a4602240fb833f163a0e4438389a70dfa27ec639838317be18d40bd83bf03090c46134895f17f6022217ec1f904d222d404481f710b617744a3812505fa2cc44d3870712de19ec4ac42fd83f209a445a8089128e0494259895e856f2f2c4af41f9811209a40fb885b14f621ec18381c301e20e741de870713f62f2c566895e83ef02240fb81c3080907de1348bf10111031627b81cb0bc1022604483910e2203120bfc33f16622f7c0c28c2f0d7e198446a8382818b0ee4716817f018a022459c81cd934e1bf44fd8b37182a3a4435d8bcb030b0cfc2708a5282ff031404480090a460c3430487af0f761ec44d389fb062226444c58b37182a0edc3ce83bd030a06240dc82b6818b02240bf860b0f760e444c883b7061a0c1c420886105fa27d2044c17f04d222d440888f512520cfc1c88089018a1c1c38489a70dfa27ec3558a5316620e041c18bdf179618cc0fb80d70b3a05ec12986b90d761b3c32986b11d220a9403f84fb01f6064a062c089072209a42ee896f076e0ee40fc8899074e0732044c26902fe22d41c8830d076e1c1c4fd8633018a0cfc37e838302f60e0414d89a71662035c0448a52818b09a45f4889881132564233887b074e08c42dc8553059a0b1c062808888cf090419f892911ea2044233890c862327ec5ef419d833a18d217ec39b01fa05fc58986090f7627444c98861108222c433d88ae83f306e417e839b01fa05fc13488b5102224a419b8ca513263a4437289d10d2e1aec4d38dad14d627ec5e5825303f2180a15bc6890eca1d7415b41cd90b620e435b889882ff0c44134817f0e0e1c2438589fb130227c43058bcb006e) (ReplayFast.packedGroup 6 0x24fc45581e903a219e411f8de4839b0e342048bc503d2073450182c883d324fc4a18c31136d073642687070e1e27ec3b781cd03a214345508d17121107363cd894c837f00cc0158589015218f466a4185910e22440e88cdf14720efa0bfc8a3110e240c1f08904825702a40198af5014200cc05482af005700cc59780a915ea101c01980a9004e2bd4204812b1bde00ac72b89408057160c49f88ad00561c1c58e412b8812362c6f740a9815200cc1d98269111a0dbc1fd40a980660fec2428989045618ec13489331272392c49b846b1836236c314804306b500ce019817f015209a4095884e815305fc01980a9025704ac265834a8257132c68a40a982fe3ad4013803302fe01dc072836d127224cc186846d0256074405483ff0b8e37fc49b417f90aa05fc0c2803307f6132c423833c830b009c019817f030a241c26581c300da06fc4a78391172a34b438581191a9a07320dfc94b02560ffc6584185880a022449a417f80ee00ca072c9010112242a019c02701ca00cc4288269109e05fc331838b051a107a0bfc03304d2213c104885303a206fa019c409076600cc13481e908420614331838b1cb209cc4db817f0e0e32ec48142738c7616bc5a7417f8cc60e2c0bf83bd00da16b42c28b1d0e0e1c2c4fd8727193618cc4fc894c82ff223c49f89b70e161a8c0bf4185842206144438903120a33c46154211912e25144a7838d077906161f6838d1856061472787070e161c344fd86c70eae1abc108894c83d300cc66581e90413135468a41e984d210241d9888d080a37fc62f820880673ad413983eb080e00cc0f48902880f251472b894e806709cc01943eb87d6101a139cccb04e50a3626a850e84e716ac57a8409080a37fc1c882099c9e24da0dfc85110a61434424840910b2384468b857b0ada1d9c4fd8d1e830b0c3403688e10ffa24fc0e8846d02562c946618b2b015200c407182090b8e0a32072c027120e0614134827301ca21444278c8b037e107e42983bd9aa61aba0dfc63b09aa13fc20f880e81cb06140df81c31126039438389fb077a2502210c0931119107e23b8cd1168106fe0368273030a09a449a81c309fe18ec21080e5037e0ee2139c18504e6255c20f885110a6322c21bc46d0a1a25aa20fc94107da30ac38389fb077b1abc4a54273830a09a431e8273107e213c26a84ff083e06d429c85070c6a1f3c4e883bd16f1107e26a8a0f077b037c5114273830a01b41fd895709fe135431e830d083e06d429c85070c6a1f3c4c88c2b037e0eda0c2c3fb030a240c57a8e57120907a61868af5120a33bc357418587f610dc0c2863b03d2214442981d10a1a1abc6a287cf09da2644544872f107907a603681c303d225041c88e571a5a049445641e9838611f417f81e910e6395c43841e98c76185c1d38a890317126c1af4185886e0614428885910a6143435781d103d1061621b803380da070c24a8b2b077a0614383870b0e1e27ec35186c70ede30540aa827304f600b4019846718122f6409284710cfe24fc0c5852e892b0c3470e8e57128911f628e83bc88cf21644a288b300da04940e18b8f166110de57a83fa884313fc26a870b0d4634640aa441f89fe135431e83bd0e0e1c2c4fd86a30c6a055428380df0a7214dc255843b019a11f21f5c40504d2213c49883eb1265101e1348900880b09a449c43fb84d224d21fcc0ef16a50fb6447889107d714340e889d6877f223c6ee889086df1214049434b9a6e0cf62058cb085932ab4439417f81de25f207fc17f01fe05fc015840112bd0ace5098e3c855f162430c822b06c212742a842a9821a04143d442958a8215720bfc12502fd0846186857b00da32cc13d8205047e13d20bfc9a70e9605fa0f5c1c301de2a2c1dc41cd80da1a8c393897d1452104a0c2ccc102a505fe6a38b5882570c345f08b2313a900ce470889f11ca04946a4402b824a269c6f08a9906dd009e1d98027005620e4017812b0066258c1578958807f040c73a4033805620e40138899076600bc09584d7055213fc1c6818503d6216c0e68339116a00cc33d895f17961f3c4c889d10e060ee41c1817d132500ce015802702562264154838d03d6216c41c83b3005e135c27f8185039a22d40f785dd0066204447a887b12de084c1838707186a269c37e89fb02fe2cc45ef803e83d700ac41c812b004e22641d9802f09ae0aa427f818503de0e34019881111ea083419c8c2b0e0e1bf44fd838107062f7c319859d054a05e438d86d0839b00cc10283b31435061610889c90f3d00fe0c28127086d00ce01f82b3004e00ac44c8033116a0cdc41c812b076600bc27f84d713920e34108879f043629dc4b181cd10f619ec4af8bcb0f9e26444e8870307723a841ab41cd80560acc0138899076620e4017812b09fe135c4e482110f3e086c53b8963071a00cc45a830712e900fe01582b3004e226401988b5066e20e409583b3005e13fc26b89c9039a258c511838d08d204246ae86250f3e1b9425083a9042e1bf401f832307020a6c16441cd804e00ac44c82b304d600cc45a838d153a07ac37289fb17be0732019c2b3005620e4095802711320ecc01784ff09ae272414a840905520e341088bc50f3e257c12c821b14ee080c4b1829b067200cc5e542af89fe135c4e48211055e1e7a159c02b107204ac01388990766))) (q (q (ReplayFast.packedGroup 6 0xa52139c291004d095e04986f083672f344df85b7095206cc2a9424d8c7a024c572407780ee315a104c027127a02cc41d41b381be08ec1c5824d110208140d98357130225a20d9c8c90366210c11d838b049a220406f8205062220841ab88bd0dda2b3c5838209118d06ce0d9823b049a0ea2128c38105ae18ca127c92b0c5d08ee10280df049a2204127823b119229a44678589131234e424e8c1e849f093474d423b8476093444080df040a0fcc5e683390a0616dc685854d0c5e184453988ce84770934020823b01be043c5438311119d093602081050f260884464421189961282019c2ff006507b60fe8a2a83d7042c26b817283d3077c71a802e839b11942388e40838f0cfc5ac41bf8eaa1e0c67f417f8996356c69c8d2b0911028630689af16b101a619b8abc80c701a403180a080ef01dc133417d861a3922059c0b306cd03ce19c8b8881cf23d4408892917ce10a451640e588a6340c48a40b38722009c30587bb13222c6a005c3ef0825002601380890372002c00488f1101a249430487af0f761ec437e899114ae262c44b83b707721bfc17880b310f20e9c11882c705360e041c28601030205f42484009804e182c00481b90c82039421185ad00161ebc3dd89fb13220edc37f82f10c6617042fb847717f1039601381b90b5a002432080e50c161ebc3dd89fb132218cc1db85c105e217dc23b8bd681cb009c07e84f0818f33ac2a7407d86722ba2005c1b901c6009c0448009037e23c4406892510b2039430587af0f761ec44fd89911316002c44b822b02fe21e41db86350c66095c17882f50c6e039c2be895d00fa173445980c7128a0d8423f8bb901be02f2073cd63053201cc00f400b804e182c3d8898b0f7627443d789fb135a022442c8925101a23c407e8b8301ce236407981c71ace2af427d84f3040a1ccc1f483ef0bfe0cec235800b12ba1afc6e28250837f009c0dc8009076616b432081bf0c161ebc3dd89fb132218cc1db85c105e217dc23b880e837f19040df41c781fa0f746b340e3811206e4004883701c60e2c2d6864105cd038e0448837004e00240e388190c121eec4c880e3076e207417f855f1035071e0dc8089106e002432083b3037f3584182858703da1b641d441b9811a24d2060c02701330c1c724408d818222bc004809910ea02244ab891d11d220140dc88930736023401341b98c820e9c2ba40998012009c06088af037e0e7448e88050a460264304807d867e0e743d787bb134e27ec4c883b707720bd40dc8e910d2e2cc452986330ab201f20dfc75f004d06161c68896811b0234305409981120cfc04c417f84460e9c5468141949638841ad40c1804e20cc04481410c161eec4e889910f5e27ec48e88e9100a030444980fd073603cc1a883b70772071c0dc863305aa3a44705831281830ecc01380091066050442a80c71cee255406089068283009c30587bb123a23a4402899114ae1bfc449812b90ea0e9c546871f14963392079c0fd1cbd038e41488230fa2295a06bc015001a1e9a004c3b3005e002441640a186d20dac127824d16c901de62b80a705d205041bc4033860e2162013c027005623d44088929121a00cc44c838d067201dc4a881d1136e1c1c384870b0e1e1bf44fd89810d461dbc1c183810c6618d407980d70b3a0b5c2858c290a5e02840f98a9c8143195c27c873280ef0284095807681430284015803311320ecc49d8093011211a44b140a1804e00ac0198899121a204447a83b307160ce4050895103a226dc383870b0dfa27ec3518383070218cc079859d05ae035c5c286d303e607aa06bc0e301ae053a050c07702560e2c013802b00662264486892910220ecc49d808901ee028419c8c4b0dca261437e870b07060e045c281c302ee2dec1da806905a20c4a050c02b00662264013893b01ee24341c5806d0bc900ce01580a100660acc0c240a1804e00ac03b80a1006625440e8885b121a01b4256892911ea0e4458e8d2d0e0e1c2c4d389fb0d461b1c586806101be03841b1820504f22cac169830b17c630140254033804e00ac48680a112a2074403b84ad1252204447a83b307160e9c43d8033030a1f84383870b134e27ec35181bf10b605fc45a8a53166218d4319823f0232141c2e089ef16e506fe3f087070dfa27ec602870b0d46269c38781d100da0bfc58680610fd62df40708be3009604bc14e869507020d14329418580560284004893a82ff0bec06f810d020a053c3cf811914bd04ae27f84c91a1600ca07fc34511750286015807700660284019802b121a009c044836d12c6358442d40a1927613fc2648d0a80ef00ac03b8899128e243449488f5004e03bc0e18339071a07ac58e87070e161bf44fd86a3070218cc0798155029e0b5c0f98069024501de015894700ee395c4a84077806600ac050846912c60bf449d84ff00ee21ec2dc823106c6154c054c49d1a1501de01580a108d2258c1c782fd127601dc159885a8143009c01581c3071600cc2048947121a0ee438389fb00ee216c07f8d61116a258c5e282b680ef00ac01381c307721c2c3518033121a01b464781551276037c27f8d0c80672564015c033015200ac03b80a0805704ac0198027005606fc5978409042206141c681cd02fe07a421b8339115a2d644d386f50e0e1f244268bcb10e634044a641e9871a) (ReplayFast.packedGroup 6 0x2254203883501ee0fe44af83ed175e1bb45678909081e2c1c42b440f93122552203c3f912be0db4203893709b21292203c08d112a0fe44af8523077a081c723805d0ed613dc0f6895d121239444b043f987f225520e7c46d1ae2394428684f90a5a374c0dd81ce880b089c2ef43fb843614c20afce3502be29721fcc36d070a24dc5328b0087e3023444a860b0f7627445d743df873e2e0a1c2c08d15de22521b6c38506da257a1dfc33915bd0e16046838502260efc1f683df040d0fb60468895071618bc58085bd072621da1efc3df10ae0efc0f68523005e0fb43178b01058a16dc2c743ed811a0e1449b80df112a0e9443b83391c8e0fae1068a9087bf0f7c2c4895487bf148c162802e877f148c1de8385126e20d4059844e877b18fc0174385866a0db44af8385011a225419c80df077a0d4437286ed0dfa27ec567872b106a250c04688950672148c405896104a230141df8d5510ad0efe0f6895d181e23bc5f08908877b0db41a583bd11950e161c28908877b29bc4af438586da257c04688950672037c1cd83138c7e0c4c4d88834862707b44ae808d112a07141a886ed0ede0c4c68b436d811a2d1444a41ed83da0cd6046839511290b8e26684a4856b0ce41c341ed92aa24240f688cb156a0b8c15a88570b0e07b4465832b12be16b42f985c112c2182c6f087ae85c707b432188ca856b07b4465808d112a0ad449b80fd09ee1bbc3068ab512bd0ad60f688cb011a225415a895f0c1a1eec4e882e315662704102887706430e9414842e3811a0ce444a42b58b0a0b8c41a81c505690b8e26c861a856b07b4465808d112a07dc1068877074a244a0f6c1ed069507de03683f883db023444a892111da202475940d381a62f1a05cc9271361023605c88cb011a0d2a050c5031601023605c88cb056a25340508937016607b4046896083db0ad44a680a112c202e4465893701660cb40fb838b12ba190417140a183da22c427f833f0142042c41a860b0f5e269c5ac894309920db2050c1ed11620cfc6d089431412028441a42b5877e02e61d180b880bf017c33642079622250a05cc2070bba255415a8937064207b445888ed10120cd44a681c509ee0a4433186430462257c43b86f1072e02e219ac20712aa1934171c5ad06de18ba103c95d0642255415a893701e2081c4a681c506ba0814118822b10ee215c1818b1512110ad66628a13197a0cd2103c52312aa0c840a381ed116224dc07882e310ae081c4af8c891212049403681510d3e269c19f8d86840f03c430687bb0cee1b341ae81ed1162319449088ed040a32f411880d110ee0c0c10385e304ea09146a781b705690b8e2ea895483f3142458040b9867e18243d780b9134e0b8c0fc436f8a022c0219ac38506b50c86190883481733514288850b0f5e1ee437e89fb0ede0e04319852f0542193a014c4f701e2182c3d787bb0f621ee44fd867713161dbc0aa814f11be285c295821d081e02e4090802908560fc438a87130cea19442e7851a862714344b042c7821a0d6a10ec4f7168d05960b2861683db08741d1835d06be01041898335058e284c0f68786858f0cd441a821d07460d741af804110162584189893706de155c3c380db14ba0ef4163864507bb0f641ea83ad00690b1e4a1894d187e071416343bd9286202c0da83df129a30fc163c4f700ba0b1a1b7c335043a0e8c1af87ab1c7e087219ac21d07460c861ae8a4b197a2552189c21d1416087434d83dd01be0dbc4af8313077a24dc10e880b06b201043c389c502762bf41d688a70756099c01a828312fe21dc19a83d906420f86322894c8643258441a89370a4613dc0e28d450a0e0c8219ac0af036a0cd40f180cd129a13dc1cb8961124223b440486070f5e1eec37e89fb0d66372c07f8633132e172c4ae43dd862631241dec313106a08741b7895f12120e8c509835f06ba037c086878714aa07f442b837b02322b521c2c10d0f0d0c4e10e813906f60e8c1af8a4b06ba041c67e8385197a0c4a10ec8cb07c208744b083dd129a232c41a83bd0372135c27f89c8877b087441a8101031e0ea2196c009126d08764b088cb043a24dc059808d001232f4508421d91960dbc4af821d02160ef210ec36f12be232c1ee894d07d620d426b8361065a087442b875f10ed0fae46583e197d60dbc32e43dd86de257c1dfc8cb0a4600bc1decc0d10690ea600c813118890dbe302839b0c7e0ef41d4835d06be010430a861706de044406d837b050630821dec3a906ba0d7c02086051426042c3c381fd145628c41dac961004e113a1d4c60507460e6e1a588ca870b37ec10c878686df0d741af8a4b0082056c3c38a5518410876117821d0f0d0db668589548697009c4b0433d838a0fe219dc8ef0492012a189c1fd04710c2e39f89a71c350c1622d8bf285ff0e0c1c0817702f22f7217ecd9b1b390bee28681f38dee10e437c40d584a200b41c083830c6616740f980d50da507c6128802d1662294c1c0863301a607c45b642f582ae036c65042e7884e0074009801b07ca1282123c5c9048e158a16bc20d04e90b563e18a9e85a3338446640f581ea2f4a164c337069e2b5c37242c78ed627b215bcdb50c290ace66c8d428127024c46840e381c620b20cec19d07050abe40c838b074a0e8c40d881d06720a561068ab28523190c48f428d8b86)) (q (ReplayFast.packedGroup 6 0x5c00a800d01661e4c29c82f104f61b0c4d38a6a8a730f640da8b0d145e0da2298c00d002e00543bb808d01da1d8c03682e50142092406b89b3003e026c05280a30d7a02cc3c987a918d61dd4181827b0d962b3c599452d956e05bc36240ed802e003400a878481af023400b800d002a14b426784d509b61e2c3b187a701ae1ddc07687848a5b02344ef81ea811b01444094055900e015404641818aaa06021d4c555075114765fe808c8a2f1554610451595fe023203bc55500ed143e2aa8b72853f0a7c04641fb83f60232284cbc5011913fe33d808c89f339cc04644f599da0232278ca510119139e6ff808c89c32ffc04644c39b3e0232259c923011912c6553808c895727bc04644a79582023224fcdcd01191266648808c885b10b404644958aaa3852244c5b1011912162aa8cf488fb28dc046446b8fda0232234cce90119119e69b808c88cb15542d7444f91fe023221cc555189910de60d808c8857307404644278aaa1eaa211ca3f0119098e131808c884315ac046425b84b60232130c2610119107e2eb808c881f15a4046425f84be0232205c5670119101e2bd808c87f3160404643f18afa02321f6c58301190f862aa859084cf155413343bd8aee02321dac57101190e6e2b7808c871b15cc04643858aaa176a1b7c5550b190d2e2aa840a866b25ec046432d8af20232185c5550b250b96510808c840f376c3bf405580a2204c02b80551c0503b6028881301420d9402b826b01da2bc440540d780a2005c006801501ae07e402889e71025035e0288813002e003400a8599040e136c06b80b30fce192c4c48806840f0144409816b0fce35442c4880682d7005c006801502d507ae00b8015001a1e4c0b5c1ed00a302840f587df0c161eec4e88017001a00540288599072a2362028c0a103d61f7c30587bb13a2264419b820700a2005c0068053002a2dd41ca87d3157a135c06f816b036a07841dc879283d7081c05280a30136014402982e50d7a07ac30587bb13220c2c3e984d7021605ac0da839107710c2e050860b0f5e269c18581c70ffd07ae18587ff0136029405182e50d7a081c0508051002e1f9c30587af134e07ac0e380d683d707840f5430b8136029405182e50d7a081c2648de285cb0c2c3ff860b0f5e27ec172811a86170c2c19683a30fcd0cb618580b30fa6182c3dd8991071601540288053074e1f6c1db83b90dfe0bc40da87d7051e0d640b4430b8916005c006801506161e4c08d831387220022185c30b0fa6081c0f080a106ca0294051864507620f52185c0a10527182c0928292840f028c30589f10f920c2c10340b793d202dc13c430b802e003400a87a9002e003400a86af0efd0b9631a850700ae014c2634207840e1ffa15ac06d156d081e02b80531c7507e63c981ed804e1dfa08dc017001a00543bf40a19b921f8a004c0b300110236050894d03da232c322808d0236185c4af411b82360e1449b411b823602844a6808d03da232c0f084ff0ab60ad4050894d09fe1284046c11b01422534046889509a2136c26b894312be24dc0fc820707da13b46bf4207814225340f68645119507e6046811b0142253426b893709b6257c03e889483db023444a838d0236051c050894d12c22554580832d0a02135c68541c1836214820c0c2ed0bb5046e08d895f0c1a20d40e089370166232c050894d0c8a06020e0c1c110ae07b44c087b1062507b6050894d09fe07e44ae864107da20d40468895040e232c0f68877041a3372103c08d112a046c4af82e5106907e6046889506261eec4c889d103f230ac46541f9811a22541da81ed8142253432283a503f107060e088cb03da023444a80a1129a23b440482070c820c4c4b0895d0f5e1eec37e89fb1322274419c838d16f22a7442680d4840f081c18987bb13a20c2a189c11b0cb90c2e0468895153a081453b8954840f023444a811b12be257430587af0f761bf44fd899113a22134050894d09fe0fb4046889511da202419c8b79153a035437841c183da02844a681c1040e13fc1f642b588762c02103c08d112a20d4077808d112a046c573895e83db20d4050894d126e02cc465864503da24da0c0c30b030107b6185883502360fc44af41c181420f820c0c7bb13a220d40468baf1129046e302839b0142253408d8af5126d046e41a8909011a225407b80a1129a18f449088ed101620240f6885700da0c2c10388b116ba250c23f833901e62ebc5bd86e50dda06d437e89b50eda286405e887709e607040c083ef02360ad2103c0a1129a18f4484808d112a20d40f68857061601b420580f7040e250c26789930dda2b3c5e08150861702844a6836f07d9081e41a808d112a03dc18589cf174e13b41f641ed8142253431e840e814302844af81ed106a023444a8523077a081c19c83350626363449b40a1811a225405088570c121eec4e887af13f61bf419a834b076b2b1c43b434b811a225447688090556258419c813f869e03541a840a192aa04fc050834a86db126424f817286970cd409f84ed011a225449b834b1706257a1a5c1ed106a148c1de89888627028409f41ed827e07b4050893683db0714046889501de0cd409f84ed03da25745af87691642242209fc3f912be0ed40468895080e20d41b683f912be107c49b834b119603bc19c8909027e0fb4189441f811a) (q (ReplayFast.packedGroup 6 0x18f401741879252192c45f80e5804e24b2003c1871222039442584a71252247400388290166377c45f4007894e24a40c3891101ca212c2c4800709be129c4c4892881cb115422b845308a206fc07287550ea22744349872911fa10542b1839904de17fc12541bf894e24a422b845308a223f40df863f162220a407b806d082a1c8c39689ad13a219dc2b18399161a17fc0da83530492301c10688a50716081c43541bf894e24a445f82691259062622a845308a201b420a87230e9626b425a85fd0731061e2538187007224b449484d5004e277c45f4187830e1d9c4fd8c151259061e0c48339030d062622a84510a5213b425389290a46137c22b84530dda274439581bf122a24742658211144a23f41f48df71249061e22a84510a5209540c4818706a1137e31f802e894f24b4233c6d5182911663be87ae87771154608892c8733114c22b855c812736e449c402f812600bc0e8c02713b906ce01386f08127024c46480a987e606ca017c02f012626fc01780931192343405481b2805f00e401781d11d5500be01c802f10461f444148eb287130064008810e866b0e841af42ef89ce384c233415d863609740ae8a5c85af129c19a42cb8dfa269c19f8369070208fc14d82ee855b07741dd426585ba0992144c63101da0de2123c6c906ad070e0988516807300e40e188c7004e254a0e1c2ad0072254431f8617048e22441d1835d038600e44a882471122137c14480410222036c4a5863f07460b9428783990a3e06c41ea41c38afe091c448803912a20e8c31f862f058a070c1ae42a987460d7450580410c7e268c11c8e3f03fa28c451541c38a92252a01cc2a90072231c22c8389129e070c123889107460b5c1658559115a0d7c0de85710ae615d62138e3e8ae714b40eb80a48ae30e8c1ae835f008213044d182391c7e055c26142cb874616d419382ca8ab30b5c42985590adf09245b0455988b2253c12388910072231c4a584c1865a11ca154c039118e1164123889107460aa45a742ad9296091c44883a3149633143d484c1055911664a58247112200e446383a305ae214c1ae820506be331463484c1060620c454289048553253c1c48458838700e4463824711220e8c1af8039118e091c44883a3055233144a5403985ae214c482856f106201b401c80df0386313c0aa40398ade20c40598933048e22442ac803910e515be2ac8873048e31dc448455985ae1d7c42942d78ab20b5c017455985ae231c60688308983091c448810709810b5e1238891074617544a54289848e282c448424785120b5c123855907e6252a2acc8730ab225422b6c0ff014115ae03a81708ad30f4431583d68acf03b4056455f8bb20ef22adc31b02e115662bf84a906720e4c5a5428985ae091c1444539869635d2144c9510a7218243dd89d10511155619c855485130ce41448555872a0d3a144c2050512252a2a3c0ef132914e62de8b4e82df1eec4e887b11c8a05ba296c1bd07a60eac18d44a7894e01d4076451381da0f5a16bc2d7126511c61ff8b4285af091c5778950851b0c0c16b4257878e0df401a424f826a028a123c5471266091c53082691659091e2a382470766095a123c54712a6252c499824f118e0e5414689051062091c1d2853910e5091e463839501ee241419c824f09da188c4c48b4f10a610a4220806d0a9a154c5bd8247080e08140da88730a5a081c456428d926603f4588893f05ca0ce42768801123224142388355040a0a3443985b90aa611045a7447188fe0ce437286ed0e961e344da842f091e23ec2898d34851b08344c48852849f231c5a7824f085221cc123c33907262624429820d01fa0d54376872b0dca26b43a5880111ca24142aa883116220b944d9893f0802253c217828d048e2ee403584711a41155629c89048a8f18144a98027118e29842bf824f10e626c441885471209093e1d2824f0fee2c143d485bd0035151e4a5853981de2624429820d011a01b4375866f04fa0c0c761453191022d7444842e382160b8a15bc2b70b12255a15bc3b3056d14463a589ad18e112ce0838a4b003d113e1948b9c87bb140c272400d801a0f720afc00d02bd07a600681e8832f00340cb41fb801a07ea212c00d0e790f9600687b4865f0034259431b801a38d217fc00d1c5d00d6006803484f700343a04207801a245a0fcc00d089d07b6006831a837b00340de41eb801a1db20cdc00d118105ae00683e48237003421240ed801a229a06bc00d111502b6006886c814b003419740a3801a02b2050c39705fd026e2038550811b0e7c2fa40578a22066c295405581de32fa029c0170d361e4a00bc00d076601443d3802f084a005c189859880a300342128051181a2f9a028c60503d9005e29184d70afe0b9a00acaf70272134471d400d80a2023400b8015001a014c2c4878480a707ac162808c80a3026c0508017002a003402880530f16023406b87a9023626c464287a680a7023402b805309961312028c00d002e0054028805503f218fc046409b802e003400a808d02d636ca02ac017001a005404d87a70ec602343c2805516221e2c00b800d002a035c3d4808d01461614103801e81471854046409b8136029405186bd001a005c00a877701ae1ea404680a101da0b943b1824900da14c43c8833704f60e2c0e28b7e84f703dc050833700da) (ReplayFast.packedGroup 6 0x28345fc82b9083a18bc2bf845108b6282c24d861688a3183c3dd867713722c1a20ec63f0c862f9c272840586062a12201c10f00c60fcc2a68551083a16dc21985b90c46187c102880f17f20c0c254810b0c2a0ae454288f2821f018c1f984030a9a154420e85b705b20884087440387e6263c2288553040a0b6420187630036140c2548105110e0ce42298395117a2acc013440388a20fcc2a9898f0442007408b88870a0621a419c839308a612a445e80df157a009a16cc0410026140c254406387e6263c03182d90806221c2a986590b6e0d0e5e6801b003a004c00b42d987e6101403182d910d209ac25783f1131e0e4c229834311790b6603183f30a9a154455585b70b5a38ac087c01b0ec5018e1f980630a9a154455585b70b5a188c715822b003612a41f3847d05b2043a031c3f307e2161c03185530b6e1894311801b003a004c25482d90baa043a031c58707e216241f98405131e08b410d82830456018c0a382d90a06116c5eb801b08ce005c4df406380c6140c22d8e4d18162f5a031c20507e6263c25480630912129e58988968913081406f80aa80c7001c1f984a901be342c47a889910721e7c43d833901b60e5c1bd88b506ae1b944d38e1b00c6251c19e84c888cf07cc2c383f1131e119c16c8b13106d119e58983dc85b30fcc4c78d0b09521354266810313fe1e2a0f9c3f30692107422981f305b2119a22fc45f0f75119e1a48467077f15fc1df84d51a15119e23383f3131e0e54244845b11e6342c2548553099a037c102894706ae32ec3724489872a0ce41f98aed1566037c10284a90c46154a233c3f31c9a20e45a284a885b30d240a383bf05b2302c42d43bf87e615fc1f684a912360e242db85530c5e01041d2823685b303bc1f981c5077e154c102839503ed07ce22983f30916263c1a485850b12101c1dd81f305b221644078ddb0a060844428445387e6263c2288553040a114c2c2863f080e0eec48583951362209c2e380ef06ae1b944fd8a31153e240a229c3f308a2154c1028245121911462db85a8877f16dc2dc88f3077e2fe216cc3bb07e6263c03682d900da0e54679833d0d4a081410687570aa621e42d1805a877715fc22b8d0a85b30fcc2dc8b050aa615fc102839506790abe1578147011e213c2db82d90b0a24e4480806d1b2a0e54046886f160a110426f8553040a0cf2046c303041a306404642af869207cc41682af05b3213c49d833906160e545598205041a0c8443742af931e161431f8b111272240430b893104db376c26741f3931e0fcc20e81f30b0a18fc4d888371c9a209c685821105b2115a0f9c3f3083a114401785ad0aa60abc0f983bb060a0bdc2818e0f04da203a0f9c20507e6263c1c583a50c4e342c25484cd02b61354020823703fa0dec19c8ab31d7622d442d890d0a1a09240f98a6a855f0fcc20e88391c9a0abc1dd445187e60c2c20ec54d0aa216dc2dc841b803a2c5a1ddc3bb0b6e16b430f808f057226c418543bb8c5e18fc1dd441997ae22342818d0b0c5e18441ddc64306150e6607886a6870f15d41af430d907e0d7c213821485ef15cc0de426997ce091619c83951565000e00182450676002c4344255903602cc43141c9845618720ddc007039206ec29382550d1219c43b2851b142e13a41c380fb01d2382212ac5c905ee179a0c4c22b0c6d061e0f0816c81cb07840b8409188ee13f429a4007800e061c45f4007800e02441f6892d012e119c4944097896a185a027c4df0c5d001e04b80e5117e001c494863f13122472003c1891052013c0038889012e039445f85570746114412a87051426244474e821c84ab013c003888901ca22fc1d1809704520d6c086891109ee0e620c4c04f000e222404b80e5117e155c1d18a4b18aa1c12072c0e50c121ee43b781cb04a9025e253884b0122114c4948097124a039445f863f162220a447e8be10e4627ec1dd804e812306244928091122a013c47e8ddb125906262538097925224742c284a7125218ec027800711121bc42398027117d02461348915030e22fc1f68091105202562678616812322fc1f6804f083a106c20c8097012a024447e8189109626243de426f87da185a0c3c4a701c9013e496841d0122025c20c841b012a1ef40c38889009e212c1f8822b0aa21454221826e809f107404880970832106c04a87bd061a013c45f430d883a024404b8419083602543de818711120c342448924809f061c44484c1124a013c1818c6b10d513fe31f82e4861b013c1868307109613fc435448988d6122443583f3122214ee1c780088a470e5c2b64029838a00a219dc4530675113e0ee844e83d3027c0f4402f8c8600ba26ec52309b9138e29184e283cf148c0f345058a46141223dc52308f5147e291851e807314f401c45378a7600e229ac537007114ce29f803883bf077c01c41e383c600e20ecc1d90071076e0ed803883c3078401c44c9899200e2268c4d10071145e29a803888f311e401c45018a6600e223bc477007113f627e803889bf140401c44db8c9a00e226bc6470071135626b8038899f136c01c44cb8c8200e225ac4cf0071115e26a803888ab18f401c43ed8c8a00e2017c641005d0e663058c9d167509be00e801b00261c120c3c18704d3129c49441878c0a09a40c384de84d3001c172891c84970fb40dfc2c50c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x72a05ac007004e233c40888f506720e9443d80fd041a0d5437286eb0dfa36241c080ff02f605e4150898700fe01943364059805a00ac00b898f14ee01646ef893b11e62f9c47a881112c6154c28a8429089611042e380b50c5e0e2c1d280fd10f613bc003833913a21c0c1aa8d89070203fc109817b02f21fd2069c0fd08da13dc0d4821c816b243431083ed08da171c19c86330f9e1f2c38187570bce016c17882cf10f60e4c5794059931e00ac0138058805b263c0158027005a014c32c8059919e2f342c48ae080a7291c4c48898805b00ac4c78027002e014c02c8a47111a31745eb8881113220fc2a9854f086e0fa422083f70b0a221c582862f112e217c1c58303016a2c4430b8df1005902d643f883f04920cfc40e811308ea032436140598d3600ac4c78027119e2f34421889d05a216dc641843680a7263c015802700a61a6c467835d00b218841724059931e00ac013801706ba0d8431283a3084e154c1888bcd07ee0442029c98f0056009c00b8a47111a31745eb8881113220fc2a9854f0b0a101c30b83e90882225c4438b050b8e217c181802d1cfe0214269881c805b133c298881d111e01b4078847f080202d4209402b802e00ac0168bd718ba154c443854f07ee0fa4029898f0c0e1ebc3dc89a713f61cac0ba832d07e2225c41f805910fe294c319823f0b820ef41ff84090822104c698846d00da07a202cc887111a181c3d789fb107e1ee439583e901a6223c0e5819b03e2104c02c806d103a134407241f187fe3ae20f4c4d11039072e5ef8c0508da104420b806b11dd034e44686070f721dbc3d8898b0f5e27ec1f486051432037c4438bd7088210ec44687dd1106073c07883ed103a18bc0f083a501a505d6015802d17ae31742a98887002e22344c7854f0c0e1ec44c587af0e96269c220843b07d2014c0ba86430b0e20fc6b4887f0396223c23f8a190fe614340788507103a078429b41cb8c0e1ebc4fd819b0d0e143a0cdc119027220740788ad482eb27ec24a402d872a00b20b3c01b003a004c0b5839302ce154a016c017005a01f40474063889e159a016cae7067216dc2a983f70876112c0298017005a037c6ca844f0ace05d2016c0630b6e154c1fb854f00a6005c01686211b2a037c21d8605033607a41e183cb063618243d780c9026e07e41bb830b05d617da0cdc0df088210ec30280d302eb04dc0648b38826f03f445440d381a604d409c81310a4205ac29b84dd02e604dc03c8203013e0a9a09bc26106e60c2c05283d681a70de41bd816d075a366400a852109ba14da064c6fd134e2cc4529811907060e0411f81750536080c06e811a805b037c03185b70a9e154c1fb844100a6005c4c786050c5e0a441f6830b0c121ebc3dd89a70dfa27ec38b89d1069e00b40648137033600840a381f91576360c0ce81f1166203fc35780d2833727ec1e48d95063607e46c186330b820b2a0c2c5c10c6504de09b81e91b2904de010809d07a22ed4357811710a22b1c43841179586108400a40c9879e0f1c1708021022e03240b9816909ba046425e8b03077a1cc46c1411780f20ccc0b9816905ba137425e83bc8127029c3fd40638b6e153c2a983f70882112c02980170c0a0c841d2862f059e0b3418f819b064a0f3c1708201061601e401083bd08120ce409b8e391579014e00b802b1aca014c00b802b131e18243d787bb0dfa27ec4e88313111a1fe446e884f0672317c54e8b791cca0352029c05314ee263c5e685b700c5014e53b80170056263c029808f127216dc589851480a70024044818480570d84029802b0b6e005c4c7835d0e3e0e2c1d18117109e230c53b85151272024c61a411786ba0e8c1c58053005616dc00b898f0012210c53b80638a2a2c4c4664053800e037c01585b70aa60fa44c7801700a604041ae871f07160e8c0318255001222f43f288b91042181c4fb87af0f761ec430086fd0cee043e32f80a998ca148a031c8c3105a04744374053931e005c01585b70aa6010c1f4842902d607bc1ae871f07462f4400383a30716037c00488bd10c61f9445c860d13ee1ebc3d886010902120c37e865f130e0a841c0402b931e006c00e801300a5005e4c783f300c600ac2a985b70c4a006c00e8013002e2f340f983408057018c1f9820505b2107428184a9005608ec10880a9107e0ce40f9884319162aca054c4030a92107428180a90c5e0fcc16c84a90476037c0878063039607cc1f681170236040c353881c822f0fcc16c841d0a0612a411d8063039607cc2018549015218bc3218897091610641f68d0b040a043c4c7811703fa217c1818a85103a1334204888f077a14342e08d1284770884082811a8397107428180a907e612a411d860f0f7627444c88205153a107428183f309520b6437f885f022e046c0818b1d103902a601583f3083a140c25480df08061524102898f071618841ac8211071202a430787af0f7627ec4c889d106ae05f41dc8633076e225c2e082f10bee072c23b438980560fcc20e850309520d641088d0b05b2018c4c781f3074a0efc11b8389099a3834447421180c6263c44c802703e6233a015c41d0a06342c201854900c60fcc4c7860500561614203861107760844054862f03e60e8c73f441d87e60b642018549040a043c031898f0036007440780170f2607cc5eb82310746) (ReplayFast.packedGroup 6 0x1edc37e89fb011221fc05a849507e102264fd8495011102d644b87dd11060cfc31a8633033a12541c184e91a5e0734184842a813700b42c3832b16a21532044c50904be2bf42044063871600ac10286a8809f05bc303402f805a00ac4c7801b003a2f9c40781970a9a0fc42c38b1309c90086001802d0056263c0248021044e013c43d889906720e4c01783f10b0e24344b1846d0b8e18cc3e787cb0e061d5c1c0805b0562179a017c003113200ac113887b07260ce447a8017127608b410d811b01a200b40248429040a263c2a68445088210ec317802f12c6018c45a808901fa0d5437289fb0d5e001c4d386fd13f60e0c1c08c050c6a18cc5e584e9054217042558735047e1a7409683708113226449d8147180e1b6c27186e51c46251a031c90d00c6034c41c404f8056089c1028017009e2234437805986720e4c559404f931e013c02c83f10b0e129a02cc02d0092263c2a683e9088218bc4438643112e11b430387af0f7227ec395841107fe125423e404f8c1603f419c845f0055008600b80030056081441f885b109e0ce4005c0fd14e5001601582050489000e016802b04560e8c002802100b20224001880f042a292c40c800b10b2181c3dc876f009211b410e404987da013a005c007005608ac1d182151496206442287d5101e0d241968a43061a13b426f884101e21d740144003800e008402c8089000a0e8c0158231044208d4102800b10ca1dd40688a4b103601b430387af0f761ee44d386cd0e56209413c823f0cd6218419f856f06d631cc5ac832d10f20c3c0018d4e8017008402c8089131e00141d1802b040a002c024809b01a2292c05a8a85103e20dc2b7832c816b001c2028607103e208c3d787bb067e269c4fd86cd13d218d41b5827d033e04f204dc221046a08141f389730ade27a4306823f0f5e0ef44fd81848093008402c8089131e00141d1802b044208d4115835f01be043c024806d00d6026c18580e50c0e1ebc3d887b913f6262c3b78bdf057e02d41318d9902420de406d87a706362c0c1ea878b039e0fb2090c35f01be0dcc31986350b8a141c26381210f16292c4174121857e11fc05e8bb8821f0e8c04480050056088411a822b040a026c18586070f761b3413b823f016b19ac1bb83e70756157a005c303016a1d1c00540f983c603b205ac3a30056088403682710c1a1ebc4d38a53016a0d7c04d80e5896620da04dc02b0456005c04d832c816b207c52589728137190c1d182f7070d002e18082f306060bc41d1802b0016026c525843d12e6190c296409b874600ac1158017013620dc40f83870659026e015802d040a005c13c823f1c7e0e8c00d866b1166190c1cc804e8017001c102833f0ade183413c832d0f5e1ee421e88f1134e1cac0688a4b06d620dc092812117b20cec005408980b2008400283a3005608c41158205131e355c5f3885b10f6292c214883900da022445a809b056a09f4196830312c5026e1d18a4b10720cfc1af80070d962b3c36186fd0d8a204447a80df021d0226003885b149620e403680d1102223d41af80df01b6109c1bc837b065a0e5c076823f12c602bc18182770d861b1436686fd1316197c07f85230bfe13ac4c382a10b8a16943464059800a0164486407d867e03e202cc02b045621241d1802b044208d4115801700b20cb43b18a4b070e15bc4514059844208d402c8a4b0ec501661188221046a081448588270c1e1ebc02c871d000e183c3dd86cd0cee1ebc4d387ef10d2228c18185e3067e0dac529824104fa052c0a4865480b30d7c3b1886901b60c0c71b837a8043001400b893b120200ac1158017109e0e8c11a82210b32292c416823110de08142028939065a0e1c4548d6914660ad2002c3a3005608c4110822b005a081400b854d08e60fa40cb801b1496110431783ed004206d41af80df000a213c49c893b10de20b42028900800b0164002885b10f6258c41c830316290166002890c805b10cc4c7802b0a9216b42db801b002600741f3847d0b8e005c04780890f2616e45fc85a3005a317410a830300b20b146ab40598f66181a016c02b0b6e004c00e8017011e16e45fc861f06920e4c11b898900fa23ca015c017131e00ac013802d0672016405a8175039603942db84330b72006c00e801302ce203c5fc816b041a0c0c04d876303d20ae4588861704da2d520f4c0f718320d52072c017131e00ac013802d016a072c07285530c5e11041a641cb8c7e09320bac0e5016a263c0158027002e023c6d88a3481cb02d402c802d131e00ac01380170c4a153c21b80e5055e230a072c007016a18942a785850aa60fa421b862107160164015802d0672263c01381750fde234c45e884912160e9443480fd01ca0834181882706aa1b9437586fd0cde09f42f180670a4505d601680b50c4a154c1f486210716016419c81750c2e03f44e5848c83532c4430b826d10a105d601680b50c4a153c2c28553086e1884015898f004e05d20cdc0370c2d05d61f4838b067203f40728617139603f424b849309ee11fc25a8945118a20bc1d2808d190d039619c861701fa0e2c01b84cf09a603941d283eb1479039646f84ce816b00b41ca802b17ce23cc2a9890d0a9e11041f48429005a005c02c885b131e009c467893b016a0a44317896306160fb407e88df0e7e1d144fd86930d5e)) (q (ReplayFast.packedGroup 6 0x2a035c837103e0c0c2e380fd14560d5425a86eb08da296202cc017000618144c78027039600ac0fe81ef040a13fc026cac70dd619bc3768acf06721b9438b89fb0dfa269c1c984651ad2002c02688b3106e33cc04b8a2a809b0ce418185c7009a09f403580650141002e5888617099e36345524009802e000c302898f004e072c19c802b040a0b4421a88bd03d200160cd8820800700ac00b898f0006002c00282210436087c00488cf10c622045d8884280133a0c004888d109e3994437400b931e000c0158205002e08cc11a800b004e3a0c30480090f7638cc446400b80b2233a002c0050006263c1a1800b117a233c08d8137108622e4068802b040a18343d787bb134e27ec4e886cd027a08c44318149104204cc466843513d209f411f81251af62272092cb31185e0492099c02b0462218c0a48821020200b44c783430c1a1ee439587af13f6269c102832d08d60fa421d8133047e27a4178835f0c4217ea099c8bd117203441c6839b07fe10242e0841302660dec44e8b3114a604940cf8638829322f430687b90e561eec366802b040a01b42028279119a08fc196846b08e20e3209ec2050aaa220209bc003119e00ac10281368017000c00288cf005608140058843026f089c115805990c60164440400b80060014467898f0686046c015820500160914440400b8006233c4c7834300560814118800b10c504be04f83850bed002e13584290c121ebc4d38d69113a0ea441086090f5e269c6b4889d0f761b344fd834b117a2094179830111721f9431a86330a0e17346eb8bb9118900164c78005002e00ac0978137111a002c41f4137845608c4427853b107904be097802b0462263c013801706262d8a097c98f002e0c4c4464007800e148a014c0070051028600380a0825b001c4c34125800e04f2025c0070095048e0038c428243001c5f74117800e28b2087c0070d6103ee003873481cf001c34440b5800e1a02054c0070ce9026e0038bd880bf001c5b44021800e265a002c98f004e0014015400b8012089c7414005840a2be2001c02b040a000c05a805f0042005c016802b040a012404d80051b2a02ac49d8839072a07144e6890c800b026c0058021002e00ac1028005067202a430487af0f76269c4e883531ad204da054c8b51ad21bcc4c08554800b026c016805f0092263c005802104d600ac00b80a9023204e4002893b128e11fc28684b70e9a262c7234005800a026e016805f0092263c005802104d6005c001802b11322234303856f0f5e21fc3a5809b0152046409c8a7f111d02a61bd83790756022204dc02d00be01240018899002e2234010881d0732221a005c05f0042000c016800b01ce10a4024809b1132221c003898f002e223430387af13f630143dc876f0f62262c37e87dd110600b427b839918b620740fc80af013a077405480e901f6045c0878601068a123c32983e90d0211ac5ef8896822f06341cb846d10be225c32181ea821f001c3ee888304a21a04516865305460e02054c4f711be2e9c1f480a9111d026e01680e700be01240058021002e00ac10282451276243419c80fd072a13dc1aa86ed159e26d46798e47092e20e44a383e91586026c6cc854c81cf000c0158205016b09a45eb400b802e000c01582050016023c5f38bd718a603f453a400b80be0084001802d131e10a4024800b1132220c3ee887f110e181c3d787b9134e27ec14f872b166230143578635065a046444785070a16225c26389a91c81002e016805f0042005c0158205016a002c45483951b01002e19c8205001502de5298b310d5e09045e340b58672012449d88f5102222d44868063872a155407e84f71b1a1b9437687c501d6269c37e8acf136a294c1c18cf3092e09040bb83ef178d017e010826b002e000c015820507160e9420d842900c624ec43d8899067203f41aa86e50dd61bf41c1890d02f2017a054c1170a99018e00180630041026e5818015875a0052044c1fd04cd018e003802b04d60e940318887002e223442f87dd1106263c00c82050c1a1ebc3d887b90dfa197c3958089016a026c43f856f065a11ac27a852307d20ffc3a1409b800e00ac13583a500c6263c1028017111a217c443860d0f761ebc37e87b10cbe006405a80a9103a0224366874b0fba220c016809b047e02dc29140e588023a32054c0070cee1f7444180f1015102d6003898f0056081400b888d110e18343d8865f01121eec36686770fba220c2ff833f068a0d1c43f86530d2a02d440e806d01e23194412815502a20bcc0db8123025d02d60038887002e223430687bb0d9a1ebc4d6874b0fba00b40158205013608fc0fe80b704ea065c179854d08d61a046cc8b57032a0054447409b910e0dec56181190812026c4474089800e221c30687bb0d9a1ebc4fd86fd0fba220c44b84050606207413e89e900d608fc24a86330a46170419f83bd10fe2b0c204402f88ee14ca010c003005e0084044885b005620fc19c82050716005c42780fd1491026e6a081fa8033003c00c82368113000c0178021074a0e2c214801700560814116821b02360344044893b10f62264486833901fa0d5437286eb0dfa017e003881111ea0e0c1c080ff02ee05ec14e82a101ce261c03d83ef00bd02264c78621013600ac116821b02360e941c5842900c6217c44386070f5e) (ReplayFast.packedGroup 6 0x2b20c2c64302de0614302815f07a203b403a8299000a0dba0cac043007601c423d843f0aa506261a58d75020606220c7c3290acd063644d8e47127906161e6816f0c0a06140c681610532190c1b7418d878a0de20c4c78b1c1a1dfa0c2c3c506f218a41e28b03079a18140af813102c2056c1fd814d09ba0fb20a6c14d06da154a0a6c14d07c905fe01f893a82eb03dc1b7416f84be2b0c0fc809f065e0b5c2ec849882cf081406f804106aa1e420a8c28f02ba01d4289414d845a379a0a5c1df03b2028a015c0b3091600ac1b341498a4214da09ec477038214da09dc57f094504de26a857f139104ce18c831a824b001444941138006224a07bc4db03c20f5a072c105021a046a05cc3ed001a02e40ed803507a5034e19580d309b60f4a069c4db0171034630881be818b192428e409994962c9c5f6877e8103020441d80c501320ecc059893d12b6063c08681050cb6014204cc8d101322dda063c0ed16de09ea026c4db00990316040883b06ce24f404c88d1116e0cfc58e8707134e2d644a4817f181a259a04cc3a3142629546e182c70efd02064ad80810b12259c2c38965029a0e2c1d383a310fa02644684081831208ac0e980811ac61dfa061c10102620a22060c3a305ed02fe28281e08043075401040b981da078c006409382f205ec096408d87a60f540ed803481130e3c0604083883e0eba03ec1db03c6028a031c479007101660028934809b11e428b851280670eac076835d06be185c0f18041011202fc619402d896a1022015c0050371008e26f8342802f03bc046400b8016005c04082210456070c3bf4017982e21f41c88081002e02e449e890f076618dc3bf8d630cb6161401980c512c9005e2678b2d0c2d002e172863b05dd00260118431010500164c7802b000618140138005045616240df8052800b000c302898f004e00b40158017000a08d411082310016210c407863f14160e8c30b82e5156a18bc1a58008801700ac0028231000618144c78027005a081400582d1062222f42ee8435104201b4026840709ce15341ff83e90826334c396404d800618144c7802700560014110800b117a0c44410806d05a208c421a82350f260d0c01682050b8e01f444e842708720d7c46286210c4e376c30a854b00321b0c39182771a4208fc2308dd1089a148404380c30a6d006620089ad1bd623ac2b1400b805600141108231046a000c01680170c7e282c1d182e5156a185c317834b0012006c28284cf022100261d1811b0092292c06d8c33098e147c0d88093034e15a2002c0030c0a263c0138017000a22344618009055e101a004c017000618144c780271b8d00160018605131e009c00b80090016210c44081cb0c2a00ac11980030c0a263c013821f0f26034416888bd002e072c19c8343005a0814203854b000a18bc1c582c3089a118407e819b102e208437686eb00da07a44e68acf0e5619bc0a8827905a60c3c0cc8d2106761052002c3430c0a009c16884df072a034c002400b8012000c016898f0c7e2c141d2866300160064407884910b2110426f854d072a101c06981a910310066004802d00062c1400b80190a9a110406340198016000c19c8009074a198c0168b050c7e00ac119821f040a005c4c784070696006402c80e500d62c443d387d11046044c0268063103d039631f84df012a0ae2035c339072a03f41aa86e50dda27ec4da8e471549016631f87631216209c00d85c71622137c4818d3d1c8d00661a5833909da03dc1a986e50dda1bac4d38acf136a19bc6b48ba700321d8c451801b09be109c481804d8276375c06e81ab0a3d00660368b0d02a209e424880f50332090c61b400b800600241d28663005a2c1431f898f17ae20fc44b844109be221c2a684071cfe2c444d2881c8013000c302898f004e00ac10280190012291c440885f107e0b144438585080e225c181800b103a2c4430b8e7f099d002e2e38605004e051c036807d10fe002c04285308017223c5158401047e158c5c58276801300ac20d8019000618144c78027005a01640cb854d0016210c43183930011002e00184070b0a005c302898f004e072c0158205026e0ce430b800b009a0e5407e83550dca04cc30b874b00d620dc58884cf01ca2512035c339135a0e4c18185c700d630b4671406b899e12d441782c9080234a4035404d867221a44858827072603f42e38b11099e0d5416a890280170ce407b83530dca1bb437586fd159e19bc005886912160a341218124801703dc19c83530dd619bc3768acf0dca27ec4d3806d04f208fc121804d001504de2038585067220f442488590726171c0d480fd10320d5406986e50e9626b430b8137096a08fc684885080b3005c0018605131e009c0e583390056006410281fd00b220f4424839301fa0d54372874b026f1814013884305ca2ad430b88590352206406984b510a228ac6a1884080b300ac0fe8017000618144c7802703960ce41028059072a03f41aa86e50dda269c4fd8acf001504ce40d84cf162228f2005c0fd072a21a4302802710c6002c40d806d160e054408c837b10c235a421184b509e1016601581ef002e000c302898f004e072c19c841b003208141c9800900b203f41aa86e50dda1bac37e89fb159e19bc0058827024b234c3f78ab512160c0c63285e30141002e19c82e5156a))) (q (q (ReplayFast.packedGroup 6 0x3dc26d806301d901d60f080210516001c302816f042e086c1b780f709b603b423c807481173834003406b8262040c01840458042011416c401594ba156a003c015000e377c483404382da0ab41d580ac8063297418d8168802b2434003c02102de0d2c003813914ba010c18d817102d2134c020801508dd001e0108007026200c471889588063001c018816102be04d4098802102de133c035808b045a086c00f815d0f15022e00381350062057c0b0806b02de133c01f894080d700d4324842506e60f5a01fc95b1bb6255a018c185006207742b34031800e04d401a8131004205bc0b98041006203b405183d114b60d6403580a9007d00c601081730082001c09a8035026205bc03580310f3e00fc54b4031806201ac0b98007026a00d40108041026202a411182190236022a054c0210082001c0988a6f0229022e23d808b173901ae0b98d3b0042010400381310f3e086c4ac403182e6001c09a8035026200c41b9829700d6136c2c58479044a01d65de853280d700840208007026205bc137803f8f3e086c1b7403187da0532003ca5d0636010c0b8802114ba0c6c01f800706ea09fc1f683d6800f00c44a3803f09aa24ec23f802114ba0c6c0218169102223d406f820501da02bc4ac822b044e226443d833907260d5437286ed0dfa26d46a5800680a703b4194802114ba0c6c02181690082034c26d804d173a0b0c0cf403f8062297418d804302d2137452f803e8063010c26c8031099d010e010828100ea03b41ba403194ba0c6c0b48b2f02de00c44988ed1127900c60108a5f006202041bd889b050606fa018c16f00420ecc01884011bb614344ab8ba30456014a018c021008208140b7878b1292030c035888e8043010c01080a90062251c4c4894080630664099815902e202a4018816901be054412c823f02de134c268896702fe258c5e585c70f8e1f2c27b898b0e5207d2054c0a902de00c401080bd1626251205ec16f0152066405e40c7962624e205ec34b1cf902a60b78031004204cc0cc815902e2010c006838b1292020440a88f91136259429c84d1121e24f4236860909ee0ce43d787b10f721edc37e898b0ede1d5c0f585290a5e06ec43e403182b20cac14c858712b605bc099815104b206640ac817102d20cac14c85870b1625641a58031008604cc006819902b205c40b4832b07ae03b4268804d173a00ec0544031821239f426e4021826606640ac81710086003406384cf06f20f0414c80310042258c2c38958804300c40998151033205640b482590352242c01080c31c4102a60cd83a5011500860b78151047e0664099815902e2010c0068169018e133c1bc80bd149e1ab438080df006203b4057838b0766051c08985ff07c6150c2a081a907020e0c0bd817700420a741d288788043203405a80a918ce1b3c35a84fb00420a920d4c159008604cc006819902d205c40638379078203b4256804d173a00ec0f5819f8116066e224813c822711fc5ab877b0d1e0ce408940bd806205640218133001a06640b880c709aa0de41e082991272161c49a40a181fe0282018c159026605bc0cc8171018e133c26a803112762c4c49e403182b2010c099800d02de05440cc816902e2031c26780df04b208fc1c5847f033623d44088967121a39ec2e384011132158c19c87830ef62744381898b0d1e0d541c18493017a150c2a080310125066e0b78b1306cd065634885a082b30544099804300ea0a1428940c7818e12b40cc8043026600340ca8159033603b41e0807502e20a6426e858b12ad066e0cc837882b306640998043131213740ac4195832a05420ccc15104ba010c0cc4151808604cc0068151006a0f041be4195808626c4099816f04ba0964084819500e605a40ccc13506e62abc0514195818e04cc021819512c606643cf4195895a031c7068194833304c419586310a250426084803e832b04cc021816f12ca0cac0a883d704b203b41b980750c6205c414c858b09ba04244b340c7808605bc0638989031b256c6ed890682bb32d43bf40c78266010c0b7818d02a20f5c12c80ed06e6031c318815d021304240c4418d808604cc0068329078202b20aec6070f5e1ec44c58d3f01760632099c13302b905360cd83d6818f05bc4b38ddb1219010e02183b30cd20fb40a6819504b209740b6831b018e010c0cc816f0a1a1a6c321863f113205fc4b18e4718a21cfa0cdcd6b0069066631f8946808705340ca825d0636031c02181991291031e09c856b018d0666021890f02de05340ca825d063608fc0ce811902b1010e0b78195047e010c0cc81190336067620085111671066e0ca825d033205340b6813104b21d8c08481990086240408c86070f5e1d2c53f83ec833305340ca825d06360562021c14d032a097418d804302b306140b8404382de18140a6819504ba05b418d8259026204d409c837302b200d4051878b07a20a64021803b00e217b41b786290aa505b618d82ad049e05b20cac257051e061603a856682b738341f6414d830a057c0b783ed029a03b41e38075051e0a6412c83730c2218c44b3803f02fe13dc26e890d0696190c4b1836f08da171c0ca8a3b0f3e141c6eb414d87da057c0b78b03033209641bc8131026a05840ad803505320f4430884dd0c8618a40a6836e8333095c1ba8161051d06160c28329078e) (ReplayFast.packedGroup 6 0x22da04bc0970c7e00c40694097803e025c05983b31b6102ce0a386050355025e0a3863f035201da018c605004e007c018820880a3038c1af401f803e038c0988051021a05841ad401f8c7e007c30b849b033d007e04b80e30bd600b431f8131142602cc00f8a31169205ec0c1816d017a1e2c2868565038a2e6200fc01f07ba060a059c0e302fe062c53640978c0a074204ac0050205023608582f880ef02cc464402d88aa06dc0d8815d06be115404b8077000a250442a8907012a00b430b407782ba0724046817307b201f40b182e9051d00b605e84b504d601dc0c3852508aa05741ae826b005a14740ac83d904ca0b841de415988aa0574016807d02ea0f4c17482ed077901de0ae819b08aa064403b815918ad06de30280710c2e133c10441b191a2038c01187ac83570824461415b8886111c250407582b601d200ac01500e904d609a807481030aac04041a9982e01d20cfc33500e9067615582a883372fb403a41998556268a0cbca7b00e906461038074831f325403a4189993201d20c3cc6b00e906161558c3c83071fdc03a417f950601d20bec2ab163105ee582807482f30b0403a4177862e01d20bac31500e905ce18f807482e30aac11c40878556021a0b7c2ab066105b62de807482cf0b3c03a4161845e01d20afc32300e905761d0807482b70e845258b2717da007a033c06703050566131807c82a313347114109867e2baa070c605056e042206cc34702f2038424380d90eaa12e20a6c0a703ae0bfa00ac10b074e2a3c00a83628227044c4ab4141800a255a09dc17101b605ca09cc14b005d04de2bf8d04826b16f41d28643064e07fc54140e3874e01d2044c089172a266c07141339d4a009a071c609004d022601382b90c0e1eec4c880890b6616f441b896d00e9022601380e30c0e1ebc4fd86330b8218d428387bb13220ae42bf813300ea0e3c09a8089106d04d626584770bee14dc1788e248267009c07186071d4620742bf83a70c5e0e4409984cb106d04ce01386071d4620740be8a7b103104c65468074822f2a2403a40bd800a20ca058c5b3068500260e28acf004a1dbc0aa8193032214ac29780b1001210c427480bc822b116430341138746292c662843d028104264b2802705a1040e4ad8027119103ee00e801300360f9a059c0b31065034e188882080a32d2450987a700a21e4a063c32700e9030e04e81d7035e0bf205ec67d01f5028e1ea83d9176a06b416f80a280ff0e8c0f0807e815f0e9403a40ad896a29b2055c3430de102a61cb8d8901fe024a050c98311b1026626484a4811702cc0dc40818c5e16fc250407f87da0f5203dc1a3014501d6002887480e3115c30b40658802092423f848f0e7e1d143a589ad0a221a4c5c88561024e104420985430a82118c032812c80d713540c3406380fe01ec19f80a080a70fb472a404d89921312022c45d15521292021c00512b100f672380fd1521005626a81370029002e005895a806321f41d3809880431b0407d4015832e04ea008c17b02ee045a006c0051191001e0c2800d1586001c02280210022005408c8131006200f402180410f16181c3d7874b00a5010e0088042807b008410d8007008a00c40088015023205bc30387af0e9625045cd8a7f1be900c6010801103c205cc00a8131008a122c0188219174900c6010801103c205cc020801502621e2c3c2804500420104098811902de08ac11387910eea1d8c2008b9b06720e4c3aa89d102cd004600680111af600c2008c15f001a01d401a8297008a122c0038605004205bc0088217043600f426e8175009a136c076819f173900f6010821b00c500c60af800d00ea00d414b8007008a122c0b78605004200f4116803101da13740ba4031845a00c426e847906dd00f63c5800d000e01140b786070f5e1d2c4fd803d02322e6c200876280a729fc3bf403d8f1605bc1ba877f0d5e2f2c029801e801b00341b9802104fe097418d83d10c420f5a018c03d00e1003612e831b0062037c045800d015600840208259000e05bc03580c301022c4c321801e80d7001c0b7889b162601aa045c379078a097418d81eb006200841ac804104fe0a0c002823c80d7190c44b4045808a022c03580a90b32030c098888d0062037c055c0070042081405540a9808a01ac52d831b000e18140108041007a00c40b68135027200d4051829700e20dcc55784dd0a0101ae0458a5b000e00840b7853900d608b40208031023204d401a80a3052e08fc1b98aaf128206740ad890e811700840fe8a97006a01d61d6837c80d7063c03a84d5052e08fc035816f0a721e2c3b18007033a04640c4803080eb01ac0b7853914b60c6c00380151ad6046401a8a97052e1d8c3c5823f0339018e003816f12b62c4c4ab404580420a0c14580070c0a05bc022806300ea08b4020803d06de00c409c893d126238340f080f702e603b40268b9c80eb00840038283051618140b78599042e086c561836f126224f470681e101ee136c0768479033e113a031c00702de04c457e8a5d06ea24c418d893d02e2383402980c6808b01ac02280630efe001c0b786050042081410d821906de177444d8be505ee0e2c3544063808a01ac0b7834b1aea0084031878b04362502031c06b02de0d2c6ba80210516001c04581e109aa35ac03a852100c62c4c00f406383c2)) (q (ReplayFast.packedGroup 6 0x1714304833f0f5e1eec37e86df00c602a410782ba80672d3455e80fd126900be1c589351ada003a015c31d07a6107c17483b480470ce402a839504a2012a001c00b0006241a007c9dd099600fc00780b1004615fc0558477005600bc0658033008a02f403c804d019606d4178862f0716002c01e81e5014e068401d84a901ba0fd40b5805d022e057c53e8881117a210c19c854680bb2e140be816f0432096c101403b893a11340bc803b010d013629a81a703c90116017802b13ba00fc05884cb004615fc31784d5029612940bb810b170900ce015802f0196035c007837706f2098c03d402f807e132c011857f015611dc29b850713ba002c3bc803c8057132c4ee803f0162008c2bf80ab08ee010c007800b007a17ec2fb85c1081e102c20f8045017a00ac017860d0f5e1eec4d389d1006614dc2838114806701dc1bb8b7510fe071c4a0402b801e132c4ee803f0162008c05584770bf60fe4005803d0afe17dc20f8045017a102c207862f071600cc0158065036a01dc0368079009a017203cc1a305ea02640a1406d87160dfc08c811d117a01b43068ad102a501de0d2808280cb132c4ee803f0162008c2bf862f001e02ac23b85fb07f200ac019800b007a17dc20f8045017a103c1c585330a6e132409e8521035e0dfc02ec11d118a0a4c44e404589aa04e2011c9dd007e010c02e400f8016000c265834b007e27741a180230b6618bc005807700b201940178477090a0f845c2815f0bee0e1404f80a7001d00be2648099098a00bc0ab804480cb00fc4ee83430b66132c005807700b211dc24283e1004600cc03c85f7070a027c053800f05c61324032400f807e132c00784d503ca052203cc28b050e05f41b0820301c901de01f89dd09160172032c4770b66277401184cb005e14d40d381ed025e079202ec8c900a3022c49a40438016000a01fc00b008600fc028805d00920e2c1d1806480230e046c4829d0021019600584df000605fc44981850d51017600580031c2d00fe02884cb007e0e8c31780490afe004c00d880f0656014c1af81e1022100fe00580031126002c01f84df00060144024838b02fe11dc02e8ba10d510176265832b0bf617dc1fc818101ee017201fc80f17ae132c195803f00bb302c05e403f83c200fc003808f18a60f64304838b014101462ee8432807f15fc26a82e6807b009c467402b80560e8c0e88842805700f4015884f007e017430687bb132204dc028405d807e00ac427860d0f76264426a8051963a206201fc9dd04e6038a01ec3a3108500ae1d1802b108500de02e84cf13ba002c01b803d02260034269863f07460014483894108da00fc286846910aa0c0c65d87670f2e35e46b985e8807b01941358051024a01742698037099e277431f8005120e2504286803d015e18d420684ed0c5e01d60b68e16807b0ce45d0839300790196092805d09a6133c0058065120e250442a803f0495019626789dd0016050426982ef00ca1624068861480cb21246ed885080bb1814536809480a301645378310807305b40244033800a00cc49a802b0072014441080e302623a1c1af4051807200cc08b8135017a02fc0c74039800a00cc49a8147007204d400d8e3e8073051c03b403381c61bc408b800b0a060c141a18031941a02f42bf81c50a060074009801b07ce0d0c27686070f721dbc29589ed1416141c5aa849b097d003e00784a0805b0acc15e400f88ba0ff423b8091199e14ca005c5dd001e0b4432489b30bba003c16886490c2e00c448385dd001e0b440628039001620cc036826b08ae12d44bb8941005a03c423f8033024a0e5419c8e5301e500c675a803100732cbc42a403180623ad42ee800f05a225dc0628907001620cc036826b1c2e04d41cb8039115e00cc092820d067900e66b48a2f166500c6597898d0bba003c1688649001600e40bf843305a218bc1d18005017a049401889068073177400782d10a062ad470b4031841a00c2019c00d00160672018c1c5073e07da007c60507663ad4081400b9d6a2cbc31d89b1001600c42708b11001e17744bb895b120e2014474885512820924286840105f610bc3a886930e522dc42b085630a8615042e88da90252049c05a80e70ca6048c1f78064801f003c018c5dd01660b42007c4cf00160d9430d803301ee2ed4267861b006603dc0f0805100160d9417e800f16220512007c00f00f204ea005c00b09ae133c0188df90c3600cc07b805d0016133c26b803103c237e430d803301ee014423c80391622148202ec0ed115d014604e81ad05f900ce0f080a50bde030c01c40318c0a040a005c4e10c76002c0928033120e00c45888940806718142ee803305a2009c4d8893c806726c445040318976256a005c5dd00160b4406088ae805b25042928832803f120c0748490801b0144006815d033600c408381010ec6025c028803102ca007c04b805900a2037c0168031020200340ae819b020e13dc588878b08fe124402e876b031202ec7288074806302f4016801f012e051c006815d00a2037c0aa81c50062268406280c7031e0f4c01980d28063007c04b805902aa241c016805109ee037c4ab81c500622c843b389fb0c2a2f2c4e1842c82ab061c00640d3920e2154457806d067e055456b869e8063025c378400d80620032059c6050365002e30280270016) (q (ReplayFast.packedGroup 6 0x241c6038bf500b50036007802f1066002c4ac84690002000c44980ad120e25040388935005a22bc31280b88017000c449800f001a2e8435488550006224c0088833001a2e8400789590016255c1818907104a03bc123401190aa00bc00680031762224a007c0030036003603a80008013264c10280df0b2e053401a8d7d06d1000600188931c2e000449a85030c5e02bc4ee800912b2002c01b89571066241c00b885508d201ac5188dec8013000c4498001126a0ce470b85030c5e02bc1c58c0b157a182c41980df156600cc3d7820517420fd40038065115d000670b8003112603f419c839500022774004800d12b10026457800311260e5419c80fd085223a4402800b0c2a255c0048049006e02b405788331282241c23f8017085a171c200801900aa1b9439f8355174e082c10984f3025a017c0ca40098016255c27b800311260e5419c80fd1b1a0d440758b5f12821b9435087690f8e2c4437e872100ae008c41940019c2e27740018893072a0ce4000862f009213b40848959001e002c4ab8003112603f44748d8d11b2250437286ed162227ec4198c4100110006057800311260e5419c80fd085223a440288d90f8a1b9437686fd0702362403180ff0542024c00882130002199c1f78906801f000c44983950006224c0848959066e23a44028d8d11b2250437286ed16221bf4012883300c60112006c003157a224a001c01511920e8c001800d0092385a006ce17003a004c42a80151192000c1d1839713ba00344ac800f12ae02e4457855711d210a4505804b01be24d43058b130f5e1ec44d386fd13f6262c52980ff17be3104275802104a5007600a88c900060e8c01c8e168027004c4578003001a25641cb803a802709ac001800f12ae005446483ed074600344ac8a0b0d362774020801302e207f400e8833158610242ca8b13093d007600a88c90746000c1f68013001a256400789570d36081420289068027064407c80128007000c0958833038a00344ac80151192065c42a860f0f7619dc50580df161a241a001c00313161ec40134003802a232400f8003001a256400e8855005215bc4574029801a256400a88c90c860e8c17b8a0b0d3606f441980df008206d40b8854515a5007600a88c90c86000c1d1800d12b223a4402832b1caa282c1ae83d3034a037c0158101020a036c41981e7126a027c06684f7174e00a4457837b070a007200fc01f004f003436b401f92ae1ee43b78031003e20cc0e28b21120d007e4ab800d12b2007c49a801511920e8c4748805007e2154181804301be285c01389dc8087005450588c8806313dc49a801f8f761b3433b87af13f600344ac8957002a23241d188e914260d74102802b10aa0c0c5068833038a007c13a80670062282c06f814f0232026c4578043098500c60b880411415004e1e983d502ea01f2006c00b12ae0054464800d074618fc018803700260bc418183d307b221540d2835d0056284c50580db058a29b428f8d2b098e30ca009c01511920e8c0098557008e284c0158785021a2e02023c015119218fc0098469006e20cc018800b12ae01644ee85c7010a241a009c037002a23241d1800d00260054464863f146225040058037008e168c419803112ae27745058c850a1a385c45788e709620392023c63f074600343178a0b0026126c5364031802a232405689410c7e00341d1803100b200dc419800b12ae004c23480b9120e22bc6a1874f0f92010e5e589dc8063002c2bf845700b900be01b8958805708a410c8784802b00544ee402789ee181c3d787b90f6e27ec3b78757180a2f7c3908121016a169c2d2810e803f19cc0304015802a04cc4494015804e0054388801e802b009c612802700a200546068088803f0e743f083b7001e0c1c0a0401d850609fc2fc40038006277200dc3930249004e1ae8a0b0332328a001c643000600bc023804f001e010c01885b30b52183407d801b002600743dd86770c460f9406f808d038a2c3440783f9065613e40158e55003e0f4a018c643000600bc023804f008600c4317404f9bd2300a023c02f000a2f52021c643024a0e8c029402f805e00140058958805f190c001802f02fe02bc09a801d0036004c19c83950c1a011c1ed87af18161bf44fd82b905ee383c03480d51b0100be5d8800510aa003c0018043181620cc00388af1c1a182c4a081510f5d007e0d283b0800700140178e1700160014001895900b2003c27b85dd0c161ebc3dd87b10f72269c4fd867713161dbc56c801f00ae013c05e839901e2071407a806e809f003c32183a309ee051c52582f714160d7406f8041092e046c40288af07de155c05b8854805f001409289350016190c002800f0bba25642198e17005e13dc31780fd08920f7c00589590c86031c0b38205009d01ae22a807080cb0cfc0644011872e0042031c39700c50176002808080ab047c06c404589ee0112029c00b0609013600580e080970394067404581e207140c9403f98aa00fc1ad821914961e1201fcc550202155c3c2403d807a0ecc28c855700fe014c52580350f0a06b4039810702d100f6449803d076614641f683d9072605ca01ec8930766146400388af006e0fb44ac80a300d2182406f87bb00d6274446c893480771d7c46483a307da003c4ab880511d21bc470b84290092168c0b6830305b6) (ReplayFast.packedGroup 3 0xa000400a88c88003000c44980010c7e27741f6895900160e7c6058833000e22bc19b8e0d12820a5442a8d6d126a182426687af0f76269c4e88009069d002e000863f12b2000c4ee889311d2201430487af0f761bf44fd89d106720e5409f40078006224c0038bb110a900064ee800d0006224c007800b181620cc00388af021224d40008e0d128213340ad8e16801f0004312800d0016000c449803d017220cc4578337001e03bc55e400d801625640088935146225040068469031a0132008c00d001e00bc419800b12b211a402680010b46000c44989dd0672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h28 h29 h31 h44 h50 h52 h58 h59 h64 h92 h100 h125 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3925,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z849 65),Z1773,(R u57 Z2928 57)⟩,⟨⟨(R u14 Z267 14),Z4019,(R u14 Z267 14),(R u14 Z267 14)⟩,Z999,(R u57 Z2070 57),Z3384⟩,⟨⟨Z469,(R Z4105 u100 100),Z469,Z469⟩,Z1194,(R u126 Z2369 126),Z3593⟩,⟨(R u14 Z656 14),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2680,Z3791⟩⟩,⟨⟨⟨Z35,Z3945,Z35,Z35⟩,Z899,(R u37 (R Z1888 u5 5) 37),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨(R u71 Z322 71),Z4037,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u29 Z1032 29),(R (R Z2164 u105 105) u122 122),Z3433⟩,⟨⟨Z499,Z4122,Z499,Z499⟩,Z1220,(R (R Z2434 u109 109) u127 127),Z3651⟩,⟨(R u71 Z733 71),Z1537,(R Z2722 u61 61),Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u101 Z1936 101),(R u126 Z3304 126)⟩,⟨⟨Z360,Z4069,Z360,Z360⟩,Z1116,(R Z2218 u105 105),Z3506⟩,⟨⟨Z541,(R Z4141 u50 50),Z541,Z541⟩,(R u57 Z1250 57),(R u57 Z2499 57),Z3708⟩,⟨(R u14 Z769 14),Z1634,Z2806,Z3875⟩⟩,⟨⟨⟨Z155,Z4000,Z155,Z155⟩,Z958,Z2011,Z3326⟩,⟨⟨(R u14 Z441 14),Z4087,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u71 Z1165 71),(R Z2273 u100 100),Z3545⟩,⟨⟨Z581,(R Z4161 u127 127),Z581,Z581⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2618 u52 52) u59 59),Z3755⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),Z2869,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3929,(R u1 Z15 1),(R u1 Z15 1)⟩,Z866,(R Z1813 u100 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4023,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1006,Z2086,Z3390⟩,⟨⟨Z481,(R Z4109 u100 100),Z481,Z481⟩,Z1198,Z2383,Z3615⟩,⟨(R u14 Z668 14),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2688,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3949,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,Z1905,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z331 71),Z4041,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1225,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u71 Z745 71),(R (R Z1547 u78 78) u93 93),(R (R Z2774 u50 50) u62 62),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3987 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R u101 Z1940 101),Z3308⟩,⟨⟨(R u71 Z366 71),(R Z4073 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,Z2250,Z3512⟩,⟨⟨Z548,(R Z4146 u127 127),Z548,Z548⟩,Z1288,Z2580,Z3715⟩,⟨(R u14 Z773 14),Z1642,Z2813,Z3883⟩⟩,⟨⟨⟨Z159,(R Z4005 u100 100),Z159,Z159⟩,Z969,Z2025,Z3331⟩,⟨⟨(R u14 Z447 14),(R Z4091 u50 50),(R u14 Z447 14),(R u14 Z447 14)⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3566⟩,⟨(R Z593 u92 92),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2627,Z3759⟩,⟨(R Z807 u78 78),Z1712,(R (R Z2885 u52 52) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R (R Z1839 u44 44) u52 52),Z3095⟩,⟨⟨(R u7 Z306 7),Z4027,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1018 u92 92),(R (R Z2140 u44 44) u58 58),Z3408⟩,⟨⟨(R Z488 u78 78),Z4114,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1202,Z2392,Z3619⟩,⟨(R u14 Z675 14),(R u29 (R u14 Z1503 14) 29),(R Z2697 u100 100),Z3822⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,(R u37 Z1909 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4045,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1080,Z2185,Z3456⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,Z1229,Z2467,Z3663⟩,⟨(R u71 Z751 71),(R (R Z1605 u93 93) u127 127),Z2792,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨⟨Z387,(R Z4078 u127 127),Z387,Z387⟩,(R u7 Z1132 7),Z2256,Z3521⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4150,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2591 u113 113) u122 122),Z3721⟩,⟨Z777,(R Z1653 u92 92),Z2824,Z3895⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,Z976,Z2030,Z3336⟩,⟨⟨(R u14 Z453 14),Z4095,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1182,(R u14 Z2333 14),Z3572⟩,⟨(R Z597 u92 92),(R (R Z1367 u31 31) u59 59),(R Z2643 u113 113),Z3763⟩,⟨(R u1 Z814 1),(R Z1735 u50 50),Z2906,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,(R u37 Z1873 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4031,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),Z2154,Z3427⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1213,Z2406,Z3635⟩,⟨(R u7 Z710 7),Z1511,(R u37 Z2710 37),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,(R u37 Z1915 37),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u7 Z341 7),Z4065,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1101,(R (R Z2194 u44 44) u59 59),Z3500⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R u57 (R u29 Z1242 29) 57),Z2484,Z3690⟩,⟨(R u14 Z761 14),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u126 Z2797 126),Z3863⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z945,(R u101 (R u71 Z1988 71) 101),Z3322⟩,⟨⟨Z410,Z4083,Z410,Z410⟩,(R u7 Z1148 7),Z2265,Z3528⟩,⟨⟨Z574,(R Z4155 u50 50),Z574,Z574⟩,Z1331,Z2607,Z3750⟩,⟨Z791,(R Z1658 u92 92),(R (R Z2856 u117 117) u127 127),Z3901⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4013,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z994 u28 28) u52 52),Z2057,Z3341⟩,⟨⟨(R u14 Z457 14),(R Z4101 u127 127),(R u14 Z457 14),(R u14 Z457 14)⟩,Z1187,(R u14 Z2344 14),Z3578⟩,⟨(R u29 (R u14 Z605 14) 29),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2674,Z3784⟩,⟨(R u1 Z827 1),Z1758,Z2910,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z859 u89 89) u113 113),Z1787,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z270 u5 5),Z4020,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1000,(R u57 Z2074 57),Z3385⟩,⟨⟨Z470,(R Z4106 u100 100),Z470,Z470⟩,Z1195,(R u126 Z2372 126),Z3596⟩,⟨(R u14 Z661 14),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2682,Z3792⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R u101 Z1889 101),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u71 Z327 71),(R Z4038 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u29 Z1041 29),(R Z2165 u105 105),Z3434⟩,⟨⟨Z500,Z4123,Z500,Z500⟩,Z1221,Z2435,Z3652⟩,⟨(R u71 Z736 71),(R u126 Z1539 126),Z2753,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u101 Z1937 101),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z362 71),Z4070,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1119,(R (R Z2219 u105 105) u123 123),Z3508⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,(R u57 Z1251 57),(R u57 Z2503 57),Z3710⟩,⟨(R u14 Z770 14),Z1635,Z2807,Z3880⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,Z961,Z2022,Z3327⟩,⟨⟨Z443,Z4088,Z443,Z443⟩,(R u71 Z1167 71),(R Z2275 u100 100),Z3550⟩,⟨⟨Z583,Z4162,Z583,Z583⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),(R (R Z2880 u52 52) u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,(R Z1814 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4024,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1009,Z2117,Z3394⟩,⟨⟨Z482,(R Z4110 u100 100),Z482,Z482⟩,Z1199,Z2385,Z3616⟩,⟨(R u14 Z670 14),Z1500,Z2691,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,Z905,(R u37 Z1906 37),(R u126 Z3200 126)⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R Z2169 u122 122),Z3452⟩,⟨⟨Z514,Z4127,Z514,Z514⟩,Z1226,(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨(R u71 Z746 71),Z1584,(R (R Z2778 u50 50) u62 62),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3988,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z928,(R u101 Z1941 101),Z3309⟩,⟨⟨(R u71 Z368 71),Z4074,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1126,Z2252,Z3514⟩,⟨⟨Z551,(R Z4147 u50 50),Z551,Z551⟩,Z1305,Z2583,Z3716⟩,⟨(R u14 Z774 14),Z1646,Z2815,Z3884⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,Z970,Z2026,Z3333⟩,⟨⟨Z450,(R Z4092 u50 50),Z450,Z450⟩,(R u71 Z1174 71),(R Z2299 u61 61),Z3568⟩,⟨Z594,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2630,Z3760⟩,⟨(R Z808 u78 78),Z1723,Z2898,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R (R Z1842 u44 44) u52 52),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z314 7),(R Z4028 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1019,(R (R Z2141 u44 44) u58 58),Z3410⟩,⟨⟨(R Z489 u78 78),Z4115,(R Z489 u78 78),(R Z489 u78 78)⟩,Z1205,Z2394,Z3620⟩,⟨(R u14 Z678 14),(R u29 Z1505 29),(R Z2698 u100 100),Z3823⟩⟩,⟨⟨⟨Z61,(R Z3954 u50 50),Z61,Z61⟩,Z909,(R u37 Z1910 37),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4046,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1082,Z2188,Z3458⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,Z1231,Z2478,Z3665⟩,⟨Z754,Z1606,(R u126 Z2793 126),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨⟨(R u1 Z389 1),(R Z4079 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2259,Z3524⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4152 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2592 u113 113) u122 122),Z3722⟩,⟨Z778,(R Z1654 u92 92),Z2829,Z3896⟩⟩,⟨⟨⟨Z181,Z4010,Z181,Z181⟩,(R Z991 u28 28),Z2031,Z3337⟩,⟨⟨Z454,Z4096,Z454,Z454⟩,Z1183,(R u14 Z2336 14),Z3574⟩,⟨(R Z598 u92 92),Z1384,(R (R Z2644 u113 113) u123 123),Z3764⟩,⟨(R u1 Z817 1),Z1755,Z2907,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R u37 Z1879 37),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u71 Z319 71),(R Z4033 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,Z2156,Z3428⟩,⟨⟨Z494,Z4119,Z494,Z494⟩,Z1215,Z2408,Z3644⟩,⟨(R u7 Z714 7),(R u14 Z1512 14),(R u37 Z2712 37),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3959 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z914,(R u101 Z1932 101),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z342 7),Z4066,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1102,(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨⟨Z535,Z4137,Z535,Z535⟩,(R u57 Z1244 57),Z2485,Z3696⟩,⟨(R u14 Z762 14),(R (R Z1630 u31 31) u64 64),Z2798,Z3864⟩⟩,⟨⟨⟨Z152,Z3996,Z152,Z152⟩,Z947,(R u101 (R u71 Z1997 71) 101),Z3323⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),Z2268,Z3530⟩,⟨⟨Z576,(R (R Z4157 u50 50) u127 127),Z576,Z576⟩,(R (R Z1335 u89 89) u92 92),Z2610,Z3752⟩,⟨Z794,Z1659,(R (R Z2858 u117 117) u127 127),Z3902⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4014,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z995 u28 28) u52 52),(R Z2058 u100 100),Z3359⟩,⟨⟨(R u14 Z458 14),(R Z4102 u127 127),(R u14 Z458 14),(R u14 Z458 14)⟩,Z1189,(R u14 Z2347 14),Z3579⟩,⟨(R u29 (R u14 Z609 14) 29),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2675,Z3786⟩,⟨(R u1 Z830 1),(R Z1760 u100 100),Z2911,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3927 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,Z1788,Z3052⟩,⟨⟨Z289,Z4021,Z289,Z289⟩,Z1002,(R u57 Z2076 57),Z3386⟩,⟨⟨Z476,(R Z4107 u100 100),Z476,Z476⟩,Z1196,(R (R Z2377 u78 78) u109 109),Z3613⟩,⟨(R u14 Z664 14),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2684,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3947,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R u101 Z1890 101),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u71 Z328 71),Z4039,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R (R Z2166 u105 105) u122 122),Z3436⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,Z1222,Z2439,Z3653⟩,⟨(R u71 Z739 71),(R u126 Z1541 126),Z2757,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u101 Z1938 101),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1123,(R (R Z2220 u105 105) u123 123),Z3509⟩,⟨⟨Z545,Z4143,Z545,Z545⟩,(R u57 (R u29 Z1253 29) 57),(R u57 Z2506 57),Z3712⟩,⟨(R u14 Z771 14),Z1636,Z2808,Z3881⟩⟩,⟨⟨⟨Z157,Z4003,Z157,Z157⟩,Z964,Z2023,Z3328⟩,⟨⟨Z444,Z4089,Z444,Z444⟩,(R u71 Z1169 71),(R u37 Z2278 37),Z3563⟩,⟨⟨Z585,(R Z4164 u127 127),Z585,Z585⟩,Z1341,(R Z2620 u59 59),Z3757⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2881 u52 52) u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,Z1819,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z304 7),Z4025,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1015,Z2135,Z3395⟩,⟨⟨Z486,(R Z4111 u100 100),Z486,Z486⟩,Z1200,Z2388,Z3617⟩,⟨(R u14 Z671 14),(R u29 Z1501 29),(R Z2694 u100 100),Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R u37 Z1907 37),(R u126 Z3204 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4043,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,Z2170,Z3454⟩,⟨⟨Z515,(R Z4130 u127 127),Z515,Z515⟩,Z1227,(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨(R u71 Z748 71),Z1585,(R u126 Z2790 126),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3989,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1957,Z3310⟩,⟨⟨(R u71 Z369 71),Z4075,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1127,Z2253,Z3515⟩,⟨⟨(R Z568 u44 44),Z4148,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1309 u28 28),(R (R Z2588 u113 113) u122 122),Z3718⟩,⟨Z775,Z1647,Z2817,Z3885⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,Z971,Z2028,Z3334⟩,⟨⟨(R u14 Z451 14),Z4093,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u71 Z1175 71),Z2329,Z3569⟩,⟨(R Z595 u92 92),(R (R Z1365 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3761⟩,⟨(R Z810 u78 78),Z1725,Z2902,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z887 u50 50),(R (R Z1843 u44 44) u52 52),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z315 7),Z4029,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1020 u92 92),(R Z2142 u58 58),Z3424⟩,⟨⟨(R Z491 u78 78),Z4116,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1210,Z2401,Z3632⟩,⟨Z705,(R u29 (R u14 Z1506 14) 29),(R Z2699 u100 100),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R u37 Z1911 37),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4047,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1095,(R (R Z2191 u44 44) u59 59),Z3469⟩,⟨⟨Z525,(R Z4134 u50 50),Z525,Z525⟩,Z1232,Z2479,Z3670⟩,⟨Z758,(R (R Z1627 u28 28) u31 31),(R u126 Z2794 126),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3993 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,(R u37 (R u7 Z1973 7) 37),Z3320⟩,⟨⟨(R u1 Z392 1),(R Z4080 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),Z2261,Z3525⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4153 u50 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1313 u58 58),Z2594,Z3724⟩,⟨Z783,(R Z1655 u92 92),Z2830,Z3899⟩⟩,⟨⟨⟨Z184,(R Z4011 u50 50),Z184,Z184⟩,(R (R Z992 u28 28) u52 52),Z2034,Z3338⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,Z1184,Z2340,Z3575⟩,⟨Z599,(R (R Z1388 u89 89) u92 92),(R Z2645 u123 123),Z3767⟩,⟨(R u1 Z821 1),Z1756,Z2908,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3942,(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,(R u37 Z1880 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z320 71),Z4035,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u29 Z1025 29),Z2158,Z3430⟩,⟨⟨Z496,(R Z4120 u50 50),Z496,Z496⟩,Z1217,Z2415,Z3645⟩,⟨(R u7 Z720 7),(R u14 Z1514 14),(R u37 Z2716 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,(R u101 Z1933 101),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z343 7),(R Z4067 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1113,Z2205,Z3503⟩,⟨⟨Z538,(R Z4139 u127 127),Z538,Z538⟩,(R u57 Z1245 57),Z2486,Z3699⟩,⟨Z765,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u126 Z2799 126),Z3866⟩⟩,⟨⟨⟨Z153,(R Z3998 u127 127),Z153,Z153⟩,Z948,(R u101 (R u71 Z1999 71) 101),Z3324⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4085,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1161 71),(R Z2270 u100 100),Z3531⟩,⟨⟨Z577,Z4158,Z577,Z577⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2615 u52 52) u59 59),Z3753⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z2859,Z3903⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4016 u127 127),(R u14 Z262 14),(R u14 Z262 14)⟩,(R (R Z996 u28 28) u52 52),(R Z2060 u100 100),Z3380⟩,⟨⟨(R u14 Z459 14),(R Z4103 u100 100),(R u14 Z459 14),(R u14 Z459 14)⟩,Z1191,Z2366,Z3589⟩,⟨(R u14 Z653 14),(R (R Z1392 u92 92) u123 123),Z2677,Z3787⟩,⟨(R u65 Z840 65),(R Z1761 u100 100),(R u57 Z2926 57),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3928 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,Z865,Z1791,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4022 u100 100),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1003,(R u57 Z2080 57),Z3388⟩,⟨⟨Z480,(R (R Z4108 u50 50) u100 100),Z480,Z480⟩,Z1197,Z2382,Z3614⟩,⟨(R u14 Z665 14),(R (R u29 Z1472 29) u61 61),Z2686,Z3809⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3948 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u71 Z330 71),Z4040,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨⟨Z509,Z4125,Z509,Z509⟩,Z1223,Z2444,Z3654⟩,⟨(R u71 Z740 71),(R u126 Z1544 126),Z2769,Z3835⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,Z924,(R u101 Z1939 101),Z3307⟩,⟨⟨(R u71 Z365 71),Z4072,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1124,(R (R Z2222 u105 105) u123 123),Z3510⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R u57 (R u29 Z1254 29) 57),(R Z2511 u50 50),Z3713⟩,⟨(R u14 Z772 14),Z1641,Z2811,Z3882⟩⟩,⟨⟨⟨Z158,Z4004,Z158,Z158⟩,Z966,Z2024,Z3330⟩,⟨⟨(R u14 Z446 14),Z4090,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u71 Z1171 71),(R u37 Z2285 37),Z3564⟩,⟨⟨Z590,(R Z4166 u127 127),Z590,Z590⟩,Z1355,Z2626,Z3758⟩,⟨(R Z806 u78 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2884 u52 52) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,Z1831,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z305 7),Z4026,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1017 u92 92),(R (R Z2138 u44 44) u58 58),Z3397⟩,⟨⟨(R Z487 u78 78),(R (R Z4113 u100 100) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1201,Z2389,Z3618⟩,⟨(R u14 Z673 14),(R u29 Z1502 29),(R Z2696 u100 100),Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z907,(R u37 Z1908 37),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z334,(R Z4044 u50 50),Z334,Z334⟩,Z1079,Z2183,Z3455⟩,⟨⟨Z519,(R Z4131 u127 127),Z519,Z519⟩,Z1228,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨(R u71 Z749 71),(R (R Z1603 u93 93) u127 127),Z2791,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z1958,(R Z3315 u127 127)⟩,⟨⟨Z386,Z4076,Z386,Z386⟩,Z1128,Z2255,Z3519⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4149,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2589 u113 113) u122 122),Z3719⟩,⟨Z776,Z1652,Z2821,Z3886⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,Z973,Z2029,Z3335⟩,⟨⟨(R u14 Z452 14),Z4094,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1177,Z2330,Z3570⟩,⟨(R Z596 u92 92),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨Z811,Z1727,Z2904,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R (R Z1844 u44 44) u52 52),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z316 7),Z4030,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1021 u92 92),(R (R Z2143 u44 44) u58 58),Z3425⟩,⟨⟨(R Z492 u78 78),Z4117,(R Z492 u78 78),(R Z492 u78 78)⟩,Z1212,Z2404,Z3633⟩,⟨(R u7 Z707 7),(R u29 (R u14 Z1508 14) 29),(R u37 Z2703 37),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R u37 Z1913 37),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4049 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,(R (R Z2193 u44 44) u59 59),Z3493⟩,⟨⟨Z526,Z4135,Z526,Z526⟩,(R u57 Z1239 57),Z2482,Z3689⟩,⟨(R u14 Z759 14),(R (R (R Z1628 u28 28) u31 31) u64 64),(R u126 Z2796 126),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3994,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,(R u37 (R u7 Z1974 7) 37),Z3321⟩,⟨⟨(R u1 Z398 1),Z4082,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),Z2262,Z3527⟩,⟨⟨Z573,(R Z4154 u50 50),Z573,Z573⟩,(R (R Z1314 u28 28) u58 58),Z2606,Z3733⟩,⟨Z790,(R Z1657 u92 92),Z2839,Z3900⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4012,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z993 u52 52),Z2051,Z3339⟩,⟨⟨Z456,Z4098,Z456,Z456⟩,Z1186,(R u14 Z2342 14),Z3577⟩,⟨(R u29 (R u14 Z602 14) 29),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2646 u113 113) u123 123),Z3769⟩,⟨(R u1 Z823 1),Z1757,Z2909,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u37 Z1885 37),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u29 Z1028 29),Z2161,Z3432⟩,⟨⟨Z497,(R Z4121 u50 50),Z497,Z497⟩,Z1219,(R (R Z2432 u109 109) u127 127),Z3647⟩,⟨(R u7 Z723 7),(R u14 Z1517 14),(R u37 Z2719 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u101 Z1934 101),(R u126 Z3303 126)⟩,⟨⟨(R u7 Z344 7),Z4068,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1115,(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨⟨Z540,Z4140,Z540,Z540⟩,(R u57 (R u29 Z1248 29) 57),Z2487,Z3707⟩,⟨Z768,(R (R Z1632 u28 28) u64 64),(R Z2802 u117 117),Z3868⟩⟩,⟨⟨⟨Z154,Z3999,Z154,Z154⟩,Z952,(R u101 (R u71 Z2000 71) 101),Z3325⟩,⟨⟨Z440,Z4086,Z440,Z440⟩,(R u71 Z1163 71),(R Z2271 u100 100),Z3534⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2616 u52 52) u59 59),Z3754⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z2862,Z3904⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4017,(R u14 Z264 14),(R u14 Z264 14)⟩,Z997,(R u57 Z2067 57),Z3382⟩,⟨⟨Z460,(R Z4104 u100 100),Z460,Z460⟩,Z1193,(R u126 Z2367 126),Z3591⟩,⟨(R u14 Z654 14),(R (R Z1393 u89 89) u123 123),Z2678,Z3789⟩,⟨(R u65 Z843 65),Z1765,(R u57 Z2927 57),Z3924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
