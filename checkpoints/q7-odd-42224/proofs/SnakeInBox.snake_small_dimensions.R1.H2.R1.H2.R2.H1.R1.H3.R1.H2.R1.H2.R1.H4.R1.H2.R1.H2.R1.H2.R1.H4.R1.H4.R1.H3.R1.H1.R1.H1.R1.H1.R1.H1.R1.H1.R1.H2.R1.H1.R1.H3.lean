import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543314476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 6376104027) (lf 208915598884972)) (node (node (lf 2214731789) (lf 2031811) (lf 2214731789) (lf 2214731789)) (lf 104465887019158) (lf 9445746397716005191840) (lf 3309863)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 131957033582820) (lf 3424613)) (node (lf 2885984291) (lf 62127843418129) (lf 13577312605488510992432) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 13893009460) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 51133398294557) (lf 17249050873)) (node (node (lf 1812111379) (lf 1753295) (lf 1812111379) (lf 1812111379)) (lf 2072763) (lf 15772442787) (lf 3522871)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 62129722712165) (lf 3482023)) (node (lf 29139809902597) (lf 14295916691) (lf 9445818464107210014896) (lf 10201194520))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 139103322218709) (lf 3449251)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 4228309023) (lf 1062975421309026468) (lf 3490121)) (node (lf 14832345243) (lf 1925339) (lf 139104396091627) (lf 3383707)) (node (lf 1368103) (lf 119311307415701) (lf 2056419) (lf 13087506460))) (node (node (node (lf 42334217805837) (lf 131953878499386) (lf 42334217805837) (lf 42334217805837)) (lf 12282388627) (lf 1008928926440472734) (lf 3277079)) (node (node (lf 117110136316053) (lf 131956697071716) (lf 117110136316053) (lf 117110136316053)) (lf 811075) (lf 1071983720075411622) (lf 3227993)) (node (lf 1318945) (lf 15906611405) (lf 1957999) (lf 12214919222)) (node (lf 7046766631) (lf 53332287234073) (lf 1024123) (lf 1597480)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (lf 59926672416811) (lf 14832853203) (lf 17249050875)) (node (node (lf 5435957257) (lf 1695816) (lf 5435957257) (lf 5435957257)) (lf 3691421721) (lf 1859683) (lf 3195179)) (node (lf 1253401) (lf 954875284410613892) (lf 1925227) (lf 3359079)) (node (lf 12013838499) (lf 62128917192721) (lf 132507192107217) (lf 2031751))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 11745452199) (lf 53332555767837) (lf 17249018097)) (node (node (lf 10403111059) (lf 15302516836) (lf 10403111059) (lf 10403111059)) (lf 1482909) (lf 13134568226422340206628) (lf 3211583)) (node (lf 50031738724379) (lf 876623) (lf 59930565189677) (lf 3252619)) (node (lf 55528894275589) (lf 1744981) (lf 9445818463007429755056) (lf 123155503644696))) (node (node (node (lf 22541129293829) (lf 16644489270) (lf 22541129293829) (lf 22541129293829)) (lf 16174686381) (lf 139103053717709) (lf 3514795)) (node (node (lf 46732801122309) (lf 15034138720) (lf 46732801122309) (lf 46732801122309)) (lf 12819292319) (lf 65427854647335) (lf 3293515)) (node (lf 4228128799) (lf 7315529805) (lf 139104127639725) (lf 3506559)) (node (lf 56628540153895) (lf 990909030104334484) (lf 1859763) (lf 14362574876))) (node (node (node (lf 647199) (lf 1597512) (lf 647199) (lf 647199)) (lf 1387137825643986964) (lf 53332690051153) (lf 3162395)) (node (node (lf 7822230220957683957892) (lf 16644882534) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1859779) (lf 57731273498665) (lf 3318163)) (node (lf 53328528777233) (lf 647239) (lf 62129856897071) (lf 589831)) (node (lf 3288670217) (lf 119311441764505) (lf 1007707) (lf 14227767336)))) (node (node (node (node (lf 1597587) (lf 16644407340) (lf 1597587) (lf 1597587)) (lf 11068532859376786243596) (lf 16846151899) (lf 7449862207)) (node (node (lf 82209907429036952849055752) (lf 15301640264) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 34638576050203) (lf 7181492323) (lf 3522861)) (node (lf 88520954929301) (lf 12027736546106338197510) (lf 16040960235) (lf 3359083)) (node (lf 1351717) (lf 132506252353681) (lf 132507057856721) (lf 10200875032))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 51132995575837) (lf 3162371)) (node (node (lf 15944596496403) (lf 16107823216) (lf 15944596496403) (lf 15944596496403)) (lf 2072733) (lf 130307766132963) (lf 3227973)) (node (lf 981886983952629915) (lf 1695949) (lf 68727060930637) (lf 3375485)) (node (lf 99517413499013) (lf 51132995510293) (lf 974899) (lf 16644243480))) (node (node (node (lf 40134926016521) (lf 12482838586) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 1826911) (lf 3211535)) (node (node (lf 117108257235091) (lf 2031830) (lf 117108257235091) (lf 117108257235091)) (lf 17248542897) (lf 128108608643271) (lf 3244369)) (node (lf 6375858207) (lf 7315496973) (lf 139104396091565) (lf 10469212167)) (node (lf 127005338427555) (lf 999917878962176150) (lf 974903) (lf 131951865233436))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 12148056213) (lf 12986944728738600517664) (lf 3522845)) (node (node (lf 87421443301523) (lf 16913465468) (lf 87421443301523) (lf 87421443301523)) (lf 42336097181701) (lf 62129454227529) (lf 3440993)) (node (lf 10805829785) (lf 1695943) (lf 132507192090855) (lf 14228185172)) (node (lf 32438747504683) (lf 136904298930389) (lf 16980599019) (lf 15435874344)))) (node (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 3288719399) (lf 1810525) (lf 1720442135247568958)) (node (node (lf 14026940553) (lf 16912449608) (lf 14026940553) (lf 14026940553)) (lf 16845856939) (lf 15772459235) (lf 3473717)) (node (lf 972865490711134356) (lf 44535120437257) (lf 16040943787) (lf 3375473)) (node (lf 55528894275619) (lf 6107603027) (lf 141303419314385) (lf 102264782405656))) (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 62125695688749) (lf 139103322218715) (lf 3252619)) (node (node (lf 46732801122323) (lf 16913129596) (lf 46732801122323) (lf 46732801122323)) (lf 4228341815) (lf 130307497435301) (lf 3375433)) (node (lf 51129237069837) (lf 1794255) (lf 68726792429613) (lf 3473789)) (node (lf 810742502000967812) (lf 12544200348022960848916) (lf 811091) (lf 98966515908636))) (node (node (node (lf 83572078723204) (lf 14362820666) (lf 83572078723204) (lf 83572078723204)) (lf 12148170915) (lf 123710025195735) (lf 3326223)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 140750240481440) (lf 131407143297191) (lf 3424597)) (node (lf 12819095703) (lf 15906513101) (lf 130307497500845) (lf 11543085063)) (node (lf 1035923583015338118) (lf 1777753) (lf 17181909208) (lf 12080021544))) (node (node (node (lf 1433759) (lf 15435874371) (lf 1433759) (lf 1433759)) (lf 105015642841255) (lf 123710025212121) (lf 3359011)) (node (lf 118208171548823) (lf 55531042086981) (lf 132506789404901) (lf 3539297)) (node (lf 10805780625) (lf 53331750395977) (lf 1076488969238724782) (lf 15033491552)) (node (lf 10994736874783114616866) (lf 1008925627905638552) (lf 16846119099) (lf 98967589650476))))) (node (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 1053944579064430763) (lf 6107586587) (lf 208915598884956)) (node (node (lf 5435957261) (lf 16912449603) (lf 5435957261) (lf 5435957261)) (lf 100617260679318) (lf 9445746397716005126304) (lf 3408169)) (node (lf 6715326495144419672198) (lf 97926681115943859833552900) (lf 136355080093924) (lf 3457381)) (node (lf 87650737709102135901454371) (lf 62128917192777) (lf 13577312605488242360368) (lf 16107044871))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 68725718605853) (lf 141304224686305)) (node (node (lf 5570207763) (lf 15033172047) (lf 5570207763) (lf 5570207763)) (lf 12550840493) (lf 1876069) (lf 3211577)) (node (lf 32437673631771) (lf 99135754527527676485861384) (lf 68727060930667) (lf 3506545)) (node (lf 55528894308389) (lf 14698602707) (lf 8892402629997261095088) (lf 13892780056))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 123709890928797) (lf 3457285)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 11732412989545260630046) (lf 1062977070777794724) (lf 3162443)) (node (lf 14832378013) (lf 1053962173398220994) (lf 132507057873069) (lf 3408255)) (node (lf 25841275035683) (lf 990910679573217476) (lf 2056403) (lf 10469572636))) (node (node (node (lf 9887797112474236461060) (lf 16644522042) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550824099) (lf 1004422578034032798) (lf 3326231)) (node (node (lf 117108525670533) (lf 16644866148) (lf 117108525670533) (lf 117108525670533)) (lf 1614019) (lf 1908841) (lf 3359067)) (node (lf 53328528793625) (lf 14832738445) (lf 62129856929895) (lf 12482723847)) (node (lf 3288670245) (lf 1549291054346862616) (lf 8389615707) (lf 589864)))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 1204359) (lf 1204359)) (lf 11068262641749675245580) (lf 16846135515) (lf 16980599021)) (node (node (lf 3288604689) (lf 14227767368) (lf 3288604689) (lf 3288604689)) (lf 3691323417) (lf 6913040483) (lf 3309867)) (node (lf 2214797333) (lf 1026932878448541828) (lf 7449976939) (lf 3408231)) (node (lf 15235063971) (lf 101553310987325458780586000) (lf 132507192107185) (lf 16912449543))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 12819226795) (lf 68725987057741) (lf 17249018081)) (node (node (lf 12013723795) (lf 15435874383) (lf 12013723795) (lf 12013723795)) (lf 2072757) (lf 13134550210374361710628) (lf 3350935)) (node (lf 10404368998033204142098) (lf 876611) (lf 68726792478765) (lf 3449251)) (node (lf 99517413499043) (lf 48933972369477) (lf 1007735) (lf 125354526933016))) (node (node (node (lf 40133315338245) (lf 138550679928886) (lf 40133315338245) (lf 40133315338245)) (lf 16174686353) (lf 139103053717661) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 15302574180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 860289795624386718) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 6375612447) (lf 5436448781) (lf 139104396091621) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 990910679573102740) (lf 1728691) (lf 123155772080156))) (node (node (node (lf 647215) (lf 14227767363) (lf 647215) (lf 647215)) (lf 12148170917) (lf 53332690018385) (lf 3195163)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 62129454243913) (lf 3342687)) (node (lf 53328528744465) (lf 778319) (lf 7584210991) (lf 1105992)) (node (lf 7046832169) (lf 136904298930391) (lf 1007675) (lf 1753128)))) (node (node (node (node (lf 1597603) (lf 138550008840236) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 14967070875) (lf 1720442135784570974)) (node (node (lf 9731940489) (lf 15435874376) (lf 9731940489) (lf 9731940489)) (lf 11585104751532957909034) (lf 6913024035) (lf 3178801)) (node (lf 84122774184073) (lf 963883583311200390) (lf 15906726115) (lf 3211631)) (node (lf 24741763391523) (lf 1080987069898670284) (lf 132507057856689) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 68725718556701) (lf 3187075)) (node (node (lf 46730922074131) (lf 2031695) (lf 46730922074131) (lf 46730922074131)) (lf 16979959965) (lf 128108474425541) (lf 3211591)) (node (lf 981886983952621714) (lf 1679555) (lf 68727060930605) (lf 3391869)) (node (lf 125906229502117) (lf 12544200349672429731908) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 40134926082057) (lf 12482895930) (lf 40134926082057) (lf 40134926082057)) (lf 3959873587) (lf 6510338139) (lf 3244303)) (node (node (lf 117108525670547) (lf 16913186940) (lf 117108525670547) (lf 117108525670547)) (lf 17248542881) (lf 131407277777063) (lf 3342673)) (node (lf 12819112095) (lf 100344827939109294114897932) (lf 132507057627309) (lf 10470088732)) (node (lf 127005875298467) (lf 972895731106496662) (lf 7986798647) (lf 16644276252))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 99517749035156) (lf 12986944728738600452128) (lf 3178785)) (node (lf 100615582834835) (lf 55531042054213) (lf 62129454227497) (lf 3473761)) (node (lf 15100813471) (lf 1827023) (lf 132507192090799) (lf 1753095)) (node (lf 32438613270563) (lf 123709622493337) (lf 16980599003) (lf 16107044904)))) (node (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 53332555817045) (lf 1720439936224313406)) (node (node (lf 14027202705) (lf 14227767375) (lf 14027202705) (lf 14027202705)) (lf 1532085) (lf 15369789603) (lf 3506485)) (node (lf 972861642219094152) (lf 99135754527527676485877828) (lf 16846250155) (lf 3408241)) (node (lf 29140078370853) (lf 5704933395) (lf 141303419314353) (lf 10201096216))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 123709890977949) (lf 3293443)) (node (node (lf 15944596496389) (lf 14363033684) (lf 15944596496389) (lf 15944596496389)) (lf 4228341807) (lf 1062977070778040516) (lf 3408201)) (node (lf 10478164982626875818004) (lf 1925327) (lf 59930162339885) (lf 3506557)) (node (lf 1026919682631049378) (lf 12544200349672429617172) (lf 811059) (lf 100066027552796))) (node (node (node (lf 24740957921293) (lf 123157785346106) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 123710025195679) (lf 3490065)) (node (node (lf 117108525703317) (lf 16644833376) (lf 117108525703317) (lf 117108525703317)) (lf 565315) (lf 1071984270166999238) (lf 3473749)) (node (lf 14966579351) (lf 14832738501) (lf 139104127393965) (lf 12080021511)) (node (lf 2751782949) (lf 53332287332425) (lf 16712007896) (lf 12214255656))) (node (node (node (lf 927837191354318982) (lf 16107044931) (lf 927837191354318982) (lf 927837191354318982)) (lf 100617327796375) (lf 141302345490593) (lf 3457315)) (node (lf 118209782161559) (lf 55530505150469) (lf 136904835916005) (lf 3309923)) (node (lf 15100813465) (lf 62127843418185) (lf 1974385) (lf 15301640199)) (node (lf 129205167038635) (lf 1117015867454570648) (lf 1135045110511911098) (lf 100067101294636))))) (node (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 2214731785) (lf 16913031292) (lf 2214731785) (lf 2214731785)) (lf 104465886920854) (lf 9445746397715736690848) (lf 3457321)) (node (lf 7895918115861830975622) (lf 125908377247941) (lf 136355549880550) (lf 3506533)) (node (lf 11208532131) (lf 53331750363153) (lf 13577312604388730732592) (lf 16107233392))) (node (node (node (lf 78582687194285503361908741) (lf 14362771508) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449600047) (lf 53332555767885) (lf 17249050865)) (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 12550840477) (lf 59930162520101) (lf 3359035)) (node (lf 32437539397651) (lf 647245) (lf 62129722712109) (lf 3539313)) (node (lf 55528088969221) (lf 14430134419) (lf 9445818464107209818288) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 139103322218701) (lf 3482023)) (node (node (lf 29139004465157) (lf 16644735060) (lf 29139004465157) (lf 29139004465157)) (lf 12819325111) (lf 1892455) (lf 3195211)) (node (lf 14832345237) (lf 1679437) (lf 139104127639781) (lf 3441023)) (node (lf 56627600613411) (lf 990910679573217428) (lf 2056371) (lf 13892812828))) (node (node (node (lf 918828892453707908) (lf 138550948364346) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824083) (lf 1843297) (lf 3490073)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 1630403) (lf 62129454243941) (lf 3211615)) (node (lf 18143888220177) (lf 15906480269) (lf 7584211051) (lf 12483354682)) (node (lf 26940786647049) (lf 123709622509781) (lf 8389615675) (lf 647208)))) (node (node (node (node (lf 1335431) (lf 126455380754476) (lf 1335431) (lf 1335431)) (lf 11068532859376786292772) (lf 14832853147) (lf 16980599005)) (node (node (lf 5436088337) (lf 1753160) (lf 5436088337) (lf 5436088337)) (lf 3557105689) (lf 7181475939) (lf 3440941)) (node (lf 1677893641) (lf 1630279) (lf 7449960491) (lf 3424615)) (node (lf 12013854883) (lf 132506252353741) (lf 141303419363561) (lf 16912539772))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 16040452267) (lf 68725987057693) (lf 17248952545)) (node (node (lf 7748434236364146507923) (lf 15436734566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417373) (lf 13134568224772871192612) (lf 3547567)) (node (lf 10404369013426501148690) (lf 876635) (lf 68727060930661) (lf 3187075)) (node (lf 125905692565667) (lf 51132995624981) (lf 974947) (lf 126454038577176))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 1080961229026328720) (lf 9298167940976811278492) (lf 3178765)) (node (node (lf 86321931657363) (lf 15436791910) (lf 86321931657363) (lf 86321931657363)) (lf 1564849) (lf 108203214782563847118798886) (lf 3457357)) (node (lf 4228112411) (lf 7315497029) (lf 132507057823949) (lf 10200743943)) (node (lf 88859811120685952352403462) (lf 119311441649815) (lf 137454121795762) (lf 125354795368476))) (node (node (node (lf 9961593105864873607174) (lf 1753155) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148170901) (lf 53332689952801) (lf 3244315)) (node (node (lf 10256524826167014998022) (lf 16644964464) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 46734412161093) (lf 62129454243881) (lf 3375457)) (node (lf 10625473221738958618640) (lf 909391) (lf 7449960551) (lf 1695879)) (node (lf 89464347790445215167578120) (lf 123709622509721) (lf 8255266875) (lf 15033172008)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 14698569883) (lf 1720442135784570942)) (node (node (lf 10805715081) (lf 16107044936) (lf 10805715081) (lf 10805715081)) (lf 11585104751532957909018) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 119307817394327) (lf 1035941177349128326) (lf 16846266603) (lf 3285391)) (node (lf 29139809902627) (lf 1008921229322190992) (lf 141303419347153) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 68725718491165) (lf 3195139)) (node (node (lf 29139004465171) (lf 2031823) (lf 29139004465171) (lf 29139004465171)) (lf 1135009372759752860) (lf 130307766132901) (lf 3227975)) (node (lf 1286173) (lf 1794253) (lf 62129722466349) (lf 3416479)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 1007699) (lf 10469310492))) (node (node (node (lf 84122371432581) (lf 13893058618) (lf 84122371432581) (lf 84122371432581)) (lf 3959840803) (lf 6510338079) (lf 3260687)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 2105521) (lf 128108608413863) (lf 3375445)) (node (lf 14966595743) (lf 14027432133) (lf 139104127590605) (lf 327687)) (node (lf 127005875364007) (lf 999917878962077846) (lf 141303956185305) (lf 138548935098396))) (node (node (node (lf 1302663) (lf 15301640259) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 12986944728738332016672) (lf 3211553)) (node (lf 118207768879251) (lf 46734143692805) (lf 57731139051561) (lf 3490145)) (node (lf 10805813401) (lf 1958095) (lf 132507192058031) (lf 1753223)) (node (lf 58827831877675) (lf 136903762026649) (lf 16980598971) (lf 2031656)))) (node (node (node (node (lf 1409392645) (lf 12080185396) (lf 1409392645) (lf 1409392645)) (lf 7449485359) (lf 53332555816989) (lf 141304224751857)) (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532077) (lf 15772475619) (lf 3522869)) (node (lf 972865490711134344) (lf 99135754491495030974873608) (lf 9224444023324234498218) (lf 3441009)) (node (lf 24741763391493) (lf 14430150867) (lf 132506789224625) (lf 13087473688))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 139103053766869) (lf 3326211)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 4228341791) (lf 1062977070778040484) (lf 3424585)) (node (lf 10478164980977407000588) (lf 1794243) (lf 68726792233005) (lf 3539325)) (node (lf 1026915284114751620) (lf 119311307530437) (lf 679987) (lf 102265050841116))) (node (node (node (lf 42334217707533) (lf 125356808634426) (lf 42334217707533) (lf 42334217707533)) (lf 12550856883) (lf 123710025162911) (lf 3178773)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 581699) (lf 1071984270166999206) (lf 3490133)) (node (lf 14966841503) (lf 15906480325) (lf 9298240007368015970476) (lf 12080701492)) (node (lf 3288670247) (lf 53332287332377) (lf 140754200363224) (lf 12482723880))) (node (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 123709890896033) (lf 3211559)) (node (lf 100615985488019) (lf 55531042021381) (lf 136905372803303) (lf 3375461)) (node (lf 15100813457) (lf 62128917192781) (lf 62129856946257) (lf 15301927012)) (node (lf 102816082649251) (lf 1117015867454554264) (lf 2072701) (lf 102266124582956))))) (node (node (node (node (node (lf 1335429) (lf 14362705964) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 14967087323) (lf 208915598770268)) (node (node (lf 3288473609) (lf 647240) (lf 3288473609) (lf 3288473609)) (lf 3691421737) (lf 9445746396616225063072) (lf 3522857)) (node (lf 7896026205551422750854) (lf 125908377182341) (lf 136355549880548) (lf 3539301)) (node (lf 11476967587) (lf 62127843385361) (lf 141303419363565) (lf 2031623))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 68725987057749) (lf 17249050849)) (node (node (lf 10134659219) (lf 15301640271) (lf 10134659219) (lf 10134659219)) (lf 1482925) (lf 13134568226422340206660) (lf 3522875)) (node (lf 50029725442067) (lf 745551) (lf 68726792478821) (lf 3359091)) (node (lf 55528894341157) (lf 14698569875) (lf 9445818464106941382832) (lf 14362542104))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 123709890863261) (lf 3490053)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 12819292335) (lf 61029808136231) (lf 3244363)) (node (lf 8117288054694580748428) (lf 5436448837) (lf 130307900350637) (lf 3473791)) (node (lf 56628003282983) (lf 972894631594852500) (lf 1859795) (lf 116558702215196))) (node (node (node (lf 647185) (lf 589891) (lf 647185) (lf 647185)) (lf 1482805) (lf 53332690051161) (lf 3522841)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (lf 1728707) (lf 57731273498697) (lf 3277151)) (node (lf 53328528777241) (lf 663631) (lf 7584211047) (lf 1597575)) (node (lf 7046766629) (lf 136903762043093) (lf 1007723) (lf 1695784)))) (node (node (node (node (lf 1335443) (lf 131952938975276) (lf 1335443) (lf 1335443)) (lf 11068532857727317475340) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 5436219409) (lf 15033172040) (lf 5436219409) (lf 5436219409)) (lf 171527438139416) (lf 6778806307) (lf 3457325)) (node (lf 84628054144109948558278664) (lf 12027628456416746422278) (lf 109412288176133265261609002) (lf 3457383)) (node (lf 8338730055520019054755) (lf 123709085556881) (lf 132507192074449) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 16644472884) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 68725718556749) (lf 1157563659344281824)) (node (node (lf 1220629) (lf 16107044943) (lf 1220629) (lf 1220629)) (lf 2072749) (lf 13134568226422339960868) (lf 3178821)) (node (lf 120407194820755) (lf 12175328519692063703106) (lf 62129722662957) (lf 3219847)) (node (lf 125906229436579) (lf 46734814781461) (lf 974931) (lf 131951596797976))) (node (node (node (lf 40134925950981) (lf 13087752250) (lf 40134925950981) (lf 40134925950981)) (lf 3691421747) (lf 9298154428528259072156) (lf 3162383)) (node (node (lf 99516071190675) (lf 16107880560) (lf 99516071190675) (lf 99516071190675)) (lf 2105535) (lf 108203214782563847118569510) (lf 3490125)) (node (lf 6375596059) (lf 5167947789) (lf 132507057823917) (lf 10201653272)) (node (lf 100617059360931) (lf 999917878962176198) (lf 974951) (lf 126454307012636))) (node (node (node (lf 1187975) (lf 1753283) (lf 1187975) (lf 1187975)) (lf 99517816152213) (lf 12986944728738600517712) (lf 3490077)) (node (node (lf 10256632915856606773254) (lf 138554572243056) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 55530505183301) (lf 57731273269289) (lf 3408225)) (node (lf 10625756950164884619280) (lf 1712335) (lf 110620845065368920025317422) (lf 14227767303)) (node (lf 1400875) (lf 136903762043033) (lf 8255135803) (lf 15301640232)))) (node (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (lf 8707655931444491223180) (lf 16846119067) (lf 1720442135784439870)) (node (node (lf 11879456905) (lf 2031688) (lf 11879456905) (lf 11879456905)) (lf 11585104749883086422042) (lf 15504023779) (lf 3424565)) (node (lf 720660063086346376) (lf 40136939708425) (lf 16846282987) (lf 3342703)) (node (lf 55528088969251) (lf 1728595) (lf 132507057660081) (lf 100065759117336))) (node (node (node (lf 73735) (lf 12214403126) (lf 73735) (lf 73735)) (lf 26941189365801) (lf 123709890978005) (lf 3227907)) (node (node (lf 46731190509587) (lf 16912449615) (lf 46731190509587) (lf 46731190509587)) (lf 1564735) (lf 128108474179749) (lf 3342663)) (node (lf 15944730714125) (lf 1925325) (lf 68726792429645) (lf 3441021)) (node (lf 125906229436549) (lf 12544182333624451366932) (lf 1007667) (lf 94568469331996))) (node (node (node (lf 79174032212100) (lf 116560715481146) (lf 79174032212100) (lf 79174032212100)) (lf 12282405043) (lf 12913153249393756454942) (lf 3293455)) (node (node (lf 86321931657349) (lf 126458870415456) (lf 86321931657349) (lf 86321931657349)) (lf 2105505) (lf 127008828350631) (lf 3391829)) (node (lf 10671579287) (lf 14832771277) (lf 139104127590573) (lf 1105960)) (node (lf 819750800901554310) (lf 999917328870719638) (lf 17181909224) (lf 11543085096))) (node (node (node (lf 1433735) (lf 15302418532) (lf 1433735) (lf 1433735)) (lf 93696104730988573316399126) (lf 12986944727638820388896) (lf 3244321)) (node (lf 100615985504407) (lf 55530236715013) (lf 62129453998121) (lf 3514795)) (node (lf 15100813469) (lf 1712209) (lf 1080995317913600174) (lf 15033171975)) (node (lf 58827831894059) (lf 136904298930329) (lf 16846250171) (lf 16912449576)))) (node (node (node (node (lf 4630618117) (lf 12080242740) (lf 4630618117) (lf 4630618117)) (lf 7449468971) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 1204243) (lf 1753167) (lf 1204243) (lf 1204243)) (lf 1532061) (lf 15504007331) (lf 3359031)) (node (lf 972865490711117960) (lf 99135754527523827993837576) (lf 1941613) (lf 3457393)) (node (lf 55528357437477) (lf 14698586323) (lf 9445818464107210014928) (lf 10201137176))) (node (node (node (lf 1122439) (lf 14362787894) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 123709890928845) (lf 3350935)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 4228309039) (lf 1044961022799544484) (lf 3457353)) (node (lf 10478164982626875768844) (lf 1925315) (lf 132507057873125) (lf 3359103)) (node (lf 1026919682631049348) (lf 121510330785941) (lf 13651140118577370775602) (lf 10469531676))) (node (node (node (lf 24740957888517) (lf 126456320278586) (lf 24740957888517) (lf 24740957888517)) (lf 12282388643) (lf 1008928926708908190) (lf 3211543)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (lf 680003) (lf 1044962122311188646) (lf 3539285)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 9298226494919463764140) (lf 12214255623)) (node (lf 57727649128487) (lf 48933972287513) (lf 2056315) (lf 548904))) (node (node (node (lf 1140957193) (lf 2031683) (lf 1140957193) (lf 1140957193)) (lf 104465887019174) (lf 9445746397716005191888) (lf 3227943)) (node (lf 118209782145171) (lf 97926090784102505085681668) (lf 136905372803301) (lf 3391845)) (node (lf 1335331) (lf 53331750395921) (lf 13577312605488510992464) (lf 15435874311)) (node (lf 837765199746654370) (lf 1794139) (lf 1711436586065690716) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p2446897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af639586bc8ca71bdc32940918dee024231dc6f70c7519ee37b86c086a71c841a9464f8e42193a012c721004919e6390871e8cb71c8438746578e421afa287c7410a1d10163a0840483071d040c1450f8e22143a24ac6fb09291016371840486a71b341a946538d9e0d4a197c6c9065d060e33c81828c9f19ec0c140918cb60242036c65700d9191e327806c8c87194c03640258c86009231dc6470049000631d80008c7b18f400046c586da1b122bcc2e11399073601d81cc839700ec0e5449585c21252180c2db060115be1b6856e88af0dac22b430385b60c0a17fc2db05fd0c4601e8310861f00f4187438b86ce0e2a077c03901dd03b601c80ec86130b8c1844057807e015a1cac36f07290e4e1b78392820b010408241078082041a081c0410205076602181d883af010c0eb445f86e6117a185c2e3061515de1ba857688c70dcc231446186e61182189c2e506250c561ba8578845b0b9418a4059807e0162100c22d0401285e4e486028cab1954036498d8002263432f46358c6a000250ac57f0b0a159412189408d4f1ab435346a58e821a92509c0ff0501245e3a089169423121c24183ed08c519b61d380ac8c6f04ac00086370cd91b16197856f0d8a1cbc3894a0f88a20f3a506c1010501282e4e28602941303ec1ea4a078f22068c3d54a0586ae0d842d24a03875e0eca339c06d02da193c3968672940301cc03882ca8e2b178430146558e2a19524ffc1a3101527f609a844e875f16e41d784aa93f700b425f49f981f604624fbc0f3022d03a601880e893eb0adc2b0861493e7102420383ce93e30b24163807a93df069c0cd87ee91ef0cdc47b49ed86ea0dbc2d349eb8056045a4f4c3830b09279e24b84da8403146410049e584a209a24f1c7370bfd27862f086168c631cb431880008d631ca435849df8bc217fa4eec3d307aa0e8c22f49db8bca10b430146cb8d960cba4ecc385064125561418281045e25524ebc3a50159275613989d38b960f1a4e8c5b70b7618144e7c70309512736248849311f1272e21383b4939316d41da49b185e626c24e3c605138b1b741da49c38c5627061f585d8937f1804349c92d0b090916122869300d926f638184a6936f059c23b49658bfe1c0e4b2870292af0f844db466592ae1992333c52d0c01192e32586668ca3194403649b38916132a342c18f056e26ca322c6450d0926ee07a80ac86bf0d7c26049b989f212f24dbc38308ed26d607f82828d8f1b1c19749b383de0a4a36bc6d7134926c624584a6935f03ec1e9413385e613c425740a9815204ca4d6c3ef0bb526ae06389a9885226924d3c4ab0b720eda4d2c3db05e60eea4d1c3ef0bb1268617583ba8d2f0fdc2ec415781f60a02099c1570265190634b86990c82191439b87030c0a16cc254499f89ee0e0c190499d81f60a0a4cdc5e5057217444be86009333138c25781a703461f5a4cbc4a90b66180232ec4ff037f18a42eb41bb8376001c0df40cb8002032c318872d0cb9265618283c2932715c424e84da932303dc03d491d923a1a924c7c53f093212ea361c0df078d091e125824700f518ce31986c3065d2636397863493170e242c249898bc2180230dc25104d224343004089863e022418d46198c3616ac30c49878bd60a4a4c2c5b10b6e185a4b4c82f0346238a324c4270c9209a42db85bd0c060ee436ec7370db31cac36c46498d2e1a6c32086490e6e1b744b449838ace15fa4c0c49b097925fe362832e8cdf1924337463f8cc60cbc31f86ca921f243c44b497d8c2e1cfc398497b884e11da4bcc6210bad25de162828091ff122c47f491b923609a24bac567099925ce24b84ba92e30d741ad860e92df178429c860092db10cc4b5c5e50c0525a61dc85b50c05259e30e85d692a708444a9860092cb1c8439c496387ea258631085d892bf05ec1fb811c92bb12ac38186450d3209a247fc8ff0955256e38187210db52566163828492af1bdc39d495582a601ea338c64b0ce1254e39c868f8e421a3a39ac585095e1c6c37fc7350dfd25461cf83c4929f10cc302466b8e5e19aa346c68d0d2d24c606a894e8d1b1cac34646d788ee24c436b46898e5e1a223b8c771113a01ea4a7c3a101591c063958700909f213c3b28014929b1fcc31487f4929720c4310882e92930aac41249478c261cfc376494587ce17624a1c2b90c2d158e2b48563128301b419786510e5e1b1249fc27f05060564082493d85d60f1a49dc5c7077a12fa49cc4fb0bad1bd637b86f4926f175425b83c6926b0fd42ed493388e21cce39989318e6a1bba497c39d07a524b6484871a9257160430989298e7e1c62386c72b0e191a8632586a0924f138c2ed473f8e821cfa492c2570501248e2b3858092430f9c2ed491f873e173234ec64b0d391c9e1ce83ce8b7f16fc3018727123b1d04398491b92161a6a48cc0d107420f1248bc7270b7d245620c85fe8d6f1adc32cc06d0c7e1962489c42d08e124462a781b30979243e1f7888c921b23d439b490b8c921b72484c7350e65241e1fa85d88e131d04384469f8e821a7a482c005001e06f2481c13f0276017c09281231203000403686350e5e194231cc0010c6f18e431b48ff8d3223f6390870291f71cd436b48f980020cbc31b87290d8d23de1a0844e91eb190434b48f38bca1802349c64f0e5a1a4a19fc33f0029) (ReplayFast.packedGroup 6 0x1c4e389856e95071b1c247863895031b1c35a830e94ff127c0e984dc934f1bfc47d82fd034a269a53ec2b90c2929ee15482a70f6d29e629885fe94ef0d9c1b5846e8dc7096c3714a7585be0b6c1d94a7386ce0db42bf4197891e065a538c8a710ea1dec4a04a6f89361302536c8b90026002400886fa94d7114430b4a6985d61302533c54b0c1d156e2a8855b1162004c00480110029299616082bf0ca1065e0cb84a894c705a423b4a278b0a289c1c48650836720240d988d494c3106c2384a5f86ce0db42c1472985ce0ba42e646338d9618cc31e86af04aa1ca4180447586ce0dac23a442186fa10942374401873204a42108405073210041da4a5d8732106c2298404931b2634077414b8292052c30b4a5b86da0dac3094a5785be0b8448b4a478bd611545234a55832e123c1d78916944f16142c0837d144d0d462f582bb0ad61852103c3510fee081c3fa48ff8fce23fa103c7dd040e0aac3ec4a1d88aa1daa103c7e9040e1e4247fc00900260044360487d8bd6245a103c251018618842eb84e3055e1f5c10387f30cba13f43f789ef0fc61fc417988ff04d1081e31085d9040e08e63f683eb0fd5081e12886210bb20abc3eb87e307b2030c3ef87550fca0e0c50e823504720b6415882b70f6a10a40b3847710fa1bb413486a5040e261a50ec2510c42175c2ec82af0fae1f8c1c183d909c6030c50e87250d3a09a44f789390fe2159c5148a4585621ed250ec5850b0614bc3f789390ace1fc21a8c351118e1ecc4788a4511de0a344188a1d0c52175c32e85d909c613f447283d9113223ac52c82f3091612ac382890b0776234c1f588dd0852286a522ca55118e296c3d98a57143a17641ec85d709c629144728939055223ac3ea88990ace1f84514c16708520e0c5144a4594b21f841ec84e31489296e52d8a57847e295a52dc7b3143a18ac46e83dd14b6239415487d502ce10a444c84f7070611dc37986790b06159c47584fb1449296e3d9862b11ba0f742798a59148b226402982f307060c8c35d88fb0dfe291252cc19f14af0a9c4094a558f660a344184a4d89ee27a21a8c35105562932529c28d0f6129462e788e8949f159c2e78612949b1ec4525c28d105d1486290848d095129261cc841b0769291e15e8616925713b42b3892a946324a42c0435186a21e94155828d10450d46518828d06a129161ef8a1e90d3002443449ff833627fa51fca3f07a50d46518862106a20aac41682af0cba0ac43fc85d90bae20a43dc819f07b2138c27e80bf103a20ac179848b09561c1448583bb085220941f588268da7122c27484a88c7f18f4369450b8dfe1aea1a8c621110228c41558817055e1fe42ec85d7047e138c15887b9104a02fc1ec881f10320fac413881d02ce10a4029838308ee1be437986710c9619e409d813f021e16142c180a5024604a41a880ef0a1618fa521c5550a8a221641088849483067c254410584fe0a0c0ac80a7020928fe080845f079d28a65148582947b125c27d84bc947717ac5114a3988520eea51bc4db09be08c42bb4a318f3228ac51887a6946b02e406488f8946713fc2eb4a318c42094415787930bb2175c0cd83eb09c61ea43cf8a330f560bcc39a87af09fa1eb424584ab14621c1a39ac23f0a5e0e0c39a4a338bae138c1578793033613fc49c87af0f5a08fc1c182510ace160c3928a318d3a09a406382b10f1d28be17984aa945b106c21286ca92471bfc38d892294570aac3ca4379870a0de450c4a298e461bd423b4a278aca1ab2512c4970cae19e42c285830a3e158425d84db05d60c3418d4a238b9e159c30a488191020a2c3d94a218d7a1c7250fc4f505e6269a50ec0bf14370aa43ea47c18f8217623cec0090f39286622984551281273627b889691030a2c44049bb83e6124c0c1497f847a016c108490187360ed2442c01300220024370488185560a1c3ca487d8d3619bc34a86a5027604fc091812900b6018432c89030d9607cc2f6829290ef14bc099468b86fa2502000c0010d1607e2439c61d10df13f42eb486980260044366483580a60f844cf481b8f520fac3d347e191ba1f061f588d28f3b004c00886e88f1b07c4480477985ea0eea3b6c23f0b091dae1b486b706211d9e27d84970ea712fc25e835d06111d060f989868123016c1c280908e5f12642e6472d84ca098c19e472b81a226ea394c48f122d1c863f7852d0fe51c7e08f811707d2041a388c7b503461f3230dc5e50c3500563c280148e1f1de438746fb8f1a1bea37bc74f0ded1ba63c486e88dc71d8437146e18eba1b82367c7750d9d1b363a986cc8d931df436446c18eae1b02355c76b0d550d0e3b6834285cb0114172431386e20c4a116c37104590c461b48310861f0da4187431185ba0c42187c2dd061d0d0e3b383428027004c1a1400980120d0a008c0110685005643e80148e1f21cc00a46fb910a005237bc79d00291ba644080148dc720d400a46e190360052367c86f00291b363e080148d9321dc00a46c18fc20052355c86900290cf619e801485cb0b9400a42e785ce0052199c33300290b8e171801485d30ba400a463d8d5618f2331c6ab0cc50cbe374832e80db1ba403640018dd2000235fc7290dc119fe394867e8d6b1ca435a46ad8e5e25fa31ac72f0c69191e39686468cd31cb433446878d5a1a1a348c6ad0d21)) (q (ReplayFast.packedGroup 6 0x1074229846e82a318c435782fe811f086c23b8471011e0544321467f8cfe190a10cc21d043213324dec4f912e524460d184ae90cb13e448848638ae2127426e486181a6218a078c0f1022d034e06987dc90bb0e741f383c490b32424213871490a7148c50c48518a5a2622285c2eb0646142c257484f8492153c25d84bd0b5206d41aa8308909b101c22f48339462185215fc58514420c8a069c2bf01a60a2c41942bf90a20afc3ee47658a160c6a3b1c6070b7226f218ec17501b6046215fc79910b20fbc2ec884f0f321d9442d885907de176c5728865158e0afc42e84e301a620cc1c1852d0d2608fc3fe82a7050e205a0f2c31d03ca12ba15fcae510ca21641f7876510b62b1c2ed84e301a620cc3b1884d10a613ec27f885f057e2182576c5e10bfe24b44c142bf8ace17841c185d30c062ad439887390a4614c439f86791446184c57882bf04862862563c42710ae0e7457d47658c562bb23a4c4fb0bb5034e06985d915e62c840698b1b102e1d94519885d0bae13f442f848b10a21f7427185d915ca219442c83e710ae2b1c21389a50db623f455d87488ecb214458d881710c21f7458f87fd047e0aa43de876501a6175c27185d915ca2194591885707e2216c1c1842d0d252c8e3b280d30bae138c572886508661a4c1c18b2190b6270c42c4b1f96360a9c40b476596361d9440b4b1d847e1a4e349860696372c6c579828d0fb92c6e06985d895f31c0439b8988958f030c05f8ac7102d2bae1de8acb0b992a8627685690b052a762b58565128124ce49986028e671ccc3014a91870613ac4c1491382ce244a3b2cae50eca2192069c0d3109f18a443040d381a6215c4288ae510ca18ac42d8aeb0f322be43b1884d10a61f7427b828d021a205c3b2c5330e930a9c3fe4163953a0c8a086c383084e17842ff87370e721cec36c86790dea15fc54b84770ad6159408581631491038e29682f309e22a840868a9081a72164315885b07ce176c428838309c60e7457288650bc22bac3cc8af90eca1f7402980d309f6217c11685670b9e1c9c51f8451080e184c1e1874905d619ec19140d38fba214442c839d10ca17842bd87650ec62174280852d143a106421683c3078a1ef407180d306162b2c4278335066e127c2fd85cc963314b427889be962f0bb418d4b098e66181a575c62b15d6176c42c80fb10aa1d940ae8b0909aa0a0c142826104be0b4c4f8884f00aa047258ac5ff0e6611ba57dc419085a0f1406d87bc936713942e7856713652be6315885b15f21e641ec885107b6215c42c839d01f62bec2ed83d116122c04164845f09f60cd42038b1386160f0a57cc62b15f2216a57dc3d910b621543b280fb02ba176c57d822c96231c0c3034b0f8b8e26ba586c42d0e292c2e2b38ac296130fbc42a8765138608b40ae410387a60f3c0ad80a7020505761ea83d313ba172c0ae8a0c95eb28f4326caf50975018e323864d00c52c1601983350615179e2f38b0495c32b8418d4b07873a0f0a582c5e912812c0e50c876b05de0c6a580c0df078e2bfe016811a95fb17a43094afb87b221441f083db0f32215c07d8acd09aa0a1257cc3e110a11a2e1c4868a95ef16e425646d383461b4a51ac41b084a28d257ac03506112bce575879895e30e0c27b858295df14bc2c04aed8bb22bae1f7885895cb21643108ae513461e62572c7dd051a2b92574c7010e3a260a573c3e107061b5e05f816708521b5a572c2ab102d2b8e4ad83b295c3195c3794ad984e6275412d825915b12b7e24b84de95bb172c1e24adb80a60c8a56cc30705c5271605f8433138a25b256bc3e70e4d296617984f5134a256c25747c194b218ac3e04ad584ae09fa4bbc25d12ed1f063e08a588d6f133426581c70d6e0c3a52cca5910960a2c3fb4a5991ba29643fb4ad384ae2a7c4928283030a0b1c0ec4a5994b210a40b380bf051a20c412b889911de0f74029838308ee1bb437c86ef0e7e192c47d810f134a03ac472828109f60adc16288eb1476219252cc429017e138c27e84ff0fee23ac44c88e50916269417986db051a23f44188a5909552b461e28acf80660c2a4c8c9f104fe0a040ea8990950b14a45424acd81f624ba565c25f04c20b8a564c5e1084e2872563c2a90f792a4e1c183df00a614b454982f30b66129c2858322958b184c494857e95872624560c92d0b012afe55d8539157b23f439c8600956b180452ac92d0afd29261ed83bb14920bb44a043af87b6109c30187370e021b6439882f309ea269455a8ab1076614dc29385bd0b5e0e6c1d786cb14aa069431e4a89817e10cc544896c957714e45204ab989be136c55bc23103ad2ad617984f51567129c2dc83b295630e6420f8a870c052abe2998aad847e26fa555c23b06a224a42c14947928e11ba554c809055a1f2a553c7b9055a1fe2552c8d713862332551c80713862022550c3dd084e2a242ff4a9f84ae09ca54ec6570db52a6e4b6873315292a6612d82590dd12a5e1ee838902d625ea54ac3df0706059c4bd45638b0a16041c4837d0ac52a4e1ee852d09e6014c1798a90943b0e0c27b85ff0e6e1ce439d86bd0cf21bd44cf85850afe11bc11d82430ace2872548c427070617fc19186bd0e6d2a3e1d3825b0b992a364848602951704a452e4a898e6e1b641dd4a878e6e1b641d94911892e2442542c48d1481) (q (ReplayFast.packedGroup 6 0x24843f480c3084e0afc1e6897701a6285c4b581910e6e12fc36c89a0857f125c26d8a37066e144457a41e3892e0fe418984db146e145c28884bb060e2baa0c5c9f1141a01ea0b1c7d902170a340f18825051a2d240858979106214cc3fc851f02c617843ae8b4d09ee014c1c183e11242208c21382bf05d612ec0c5849704590afe213838307c20c8c35d86bd11f61bc4596418b8eba130c25d818b036a125c174882b1682173c5a141e3851a042c4bc88310eb6206440f8b4d09ee0f844128921021a208a0b1c10b051a25e44188b4d1052038c41189211049042e5a8816302162aac2ec410b82c62d441468b4d00a60f845a484fb0bb220ac0f188530216097406941e3848608ec4e54163857e2d441468b4d00a60f845a485d502c61d2441480e3104620941ce81e282c71784410875d070611942bd8501105608b42e78567104a057407f81630b8e12cc1e78a3f08a2101c4a383c3084e208a0b1c75b09ee0e0c2858397073a208c2138ac90a3e14cc3fc816305d613040d681b50dc1058e0b183b28a1717843ae84650b9a0f3c51f825f08a2101c19e8947084e208c18383c2857f2d44146875d169211942e18a970baa078c1168825079e104451f41e38bc22d3427b828d00a60e0c1f087491052038c296882303c60afc2c282eb0e360f0c484891483c714b42f0875b09ee0e0c0f18a1d0832142c1e14a978b8a2d441468b4d00a60f842ec810b048608ec4e5882b12722a5a4e5c5e10eb6206440f83830b9e159c41289451046109c56489470a4614c450c410b96a20a345a684f707060f845a4885301a60b1413f81c1155613ec41585cf0ace2bc441287190e361c8c4a2870911f61bd441184cd12f616e408589ca95570a345a68a979052038c5ac485389ee014c1f08853105624e4414852d16b5214e3ad8819103e13dc029838307c2173c2b38af11556209438c871d0e46251439f86bd0dea208c59c832305da2a5c4298ac896a30a344a58b4d10622d5c41589391052176427b805307c22d445a98b5b87062d6c15f4b518a5e2d425adc2f316b3208c1f3882496af20944a288230ace13dc1f08b5314522d5615887b896a708fc5a8c2af0ff12d3e2e583ce969b1f8c146881c9697069c297867c90b3178451188590e852d265a3881505161f625a3c289051a1f6a071c3e10bc2038a5a2c7ef10520a1c421455d842a14442ae49a9817e26a25a1c56708a2251a5a0c3a501fe0f5a59fc4e7091628ba59ec5db07ce1e9a59dc2ef05ee23e259cc5e10c252c961528b2496130f841c18b089567181439b86d90e022aca59bc1a704d12cd63e482ad100d2cce15787929623109c58889b0964b2c943004b31878e0f141ad830a965f01040218282965b25ec08583ba9613059c2168b0908ed2cae273848b05e61b6438089a5095602bc0c8827292fb25f45054b298a662622496c92d0bfd2c9e1ae85a8964b17940694b238a5a2b0a344c0bf08661a22590c0bf0866282a58fc90b0e6e2b92340c52d15f21a024bec5bd12f9285e50b89e4963318a431088ee962718a4473497d942e09a23eec621118d1cb631480148e430f141e180d505c51c7e34e89e48d1317844e346818a5a19f624584e509510a6629685e10531199631488d888f718a446141fd84c207f214cc5ff0b9e0a620fec9f103fa01ea235c0eb02c2043a1b1c665021d0a662b387310e120a621abc629119d0b7e12982b904ed0a6624584e5099907f607e828083f30b7c16d83b883ef1b1c0fb864283970b2422f41138e7219e4398873f09ca159c4c1846b0c2501b61ec806d0bb61fd2055c25f03a60a0a036c7e3163e0f643ab847b0fea253431587ed07b61fa41ce806d015624bc58083d1045a13442e6841108be01c40b880f980ae0472055c06d073a1f6c2e886210c5218ac12780f901ea072c07a80f9073a1fdc3ab86c1015626243908749093608b42e68ad70822117a088c0db10b902ae07a86c101f20e743f187ed07061fdc2f084e30eae1f9c398873d0e6e1ce439f869d0e0219e405583cf045a2c6c3a484d10fde1c842e68585046a07e413283c7078602bc088811301b6113419b836306ae09a42fd809d032201ec0fe818e84cb138c175830b095e0cdc0c885fb0532063a0fcc33508162c4a055c45108be184c20885670b9a127c3f8406d873a1f6c2e886210fee178431587ed0c521d5c13280eb015603e40368ad708a2117c203885d01be036c39687b50fba276c15c897c80db18843fb862b0fda18a43ed84e30fc61d5c11684c50e921fbc390806d05ca072e06f83c7005a0b5c38f406d8ba20e0c2f0824f0eaa1f940bf82630fba0ae458c8989156a266c10e87310aca115434f86a504ee261c0e5867d0d021a24036824103f109961ce8757125e2c041e8822d08a21d24390899b01a6099413186c0963f1e443fa83e10c561fb223dc7e308f603ec1ec87570fce0a0c58d815d0c561fd223dc0fb07b2172c12f8261135e0f441728b010fd20f6c3f6847b00530464014811c963713541164a178d3623d44858737142d2bee12f82e495e7031c05e87a4936b0114189486984c226d23e2c7c510d10d9645a85450aaa1e72115c22b045e063a1afc36506bd2b964e485fe958f0edc2dc84a695070e0c2374a31891a2a0a510c0f70509273e07d83e9125d18c64e7896e883b) (ReplayFast.packedGroup 6 0x1fc442a828d1111215614687eb1386215244ec267017922263f984fd037d21561468267017a1fb241dc4f5112d208620885cc8fc30d5c3f088cc83f712742fb81fa9007251446747e78be217cc23541e3892e13ec3a4892115ea078c02184de8fc321bc46747a38b5a1e8a3e2c4f309511e8e29784f3148119fe3f088f08c3b0f140198aca89a30e2453144c987d22cb2263c38309d6109c576437589ca2a7210ac2150fcd0dce1f783d4842b085445a43718a6618020e6c67f03990cc62988a4a842b0854410828d050e1e8c41d833111410ce64e8826886630dc41b983ef14110c7e07083f5126a2b6449b81af036e0e8417342158662188445c85e10c56229410a857b06ea22b418f8a8111120e0c557833886eb0cc431088b9042a0ce41b7c56709da08fc2998ac286630cc44e0433b85e614b41d986dd0bfd0cc62688821042a0dc41b985d70bb2138c4508ad707de227444487a3066222a45248339854e200a198c21506720cec198831f054e22b44018567047e255415487c4863f13ec4f34215916a085445289c31141085645888b506ea0dbc10a86290b3e1f9c30e88a90b4a0924401819f09fa22b42458889046a138c1b8837313da1e8c1f0805311422b5c44e82f3051a12ac41086fd0e0e1c1439f86870cf607b418f81c103921324263883b04ae042c13f8855056e17ac30a49ed916222d43148b108c3b22d410a88b106de0dd427f86290b3d085645a88b1042a197445442158fce22c419d8331094608542af861d05562084268c28d16350856458833909a208524e0c8a5138222824d8c9650df1085619c89b10a3e08544c487370e022c1431489ec960b0dc41b984fd115a222437c8b0511392cb60708ad893cf0dc41ba89e696371e8c588c9a311412c1656b88a096070fd408f4af5924226d2491c13309e21c0438e83830afd19f6491867c95d70a1c41641a589e6069417e8a7295d31a6447a88fd0e6e265a566c1d304fd2b2614388368447088c10e81ec954f2a9c3f64ab3817a1e42558caab0fe5283e143884a93671c2439f89b3149e0c345074aab851a1eba553c28d0f512a8653a80b90c692a762b38b22952f1fd4549c82f15170a1c42445598af62a0427887ee8a8f151c2ac4393936a13821acc359072515662ac801295032a0427984f711212a0647084f5112929ce29684ae94db0fbc4da49d980a227624d3c0c1134d297605989009497090c11d891e8afb17a422986130afa11ba524c2f30e69291621383ba947f094459b4a298a72067c4a946e384b21b8a50ec617044a184a50cc53905e62aca50bc8fb12122b9250ac3d90bb1277e29c89de939714fc25e490d8bca2794486860481df195433080ee937b1ca419f833d0bf526ee0d081950c7126e63e087d49363154c2a18a6c83f707ec2a185710a3926862e384ba8227173c0894735833e1cd216ec4f11525038e16e80e28c670b6c319456394e628520fcc1f9149111d652f8562811f11d4047495587be28a239ac4f70e6924fe16d8b3a86f30dac1bc493d89ce2c42495c36d15391a2e1b3868a8bdf173c49544018bde100248fc36b1431038e1b580e283fb002c0fe415185b60542048c16901212456597895490b308ec550479d8bc62ac23b5c5ef15151cae12a89ba8abb162c2ae46f989ce26c216fc5d105bd1b5e24b89b88d5317a452e403d807a1daa332c3a50e55156e31586648a93152c4de450b94f62a9a268c5490ab511ae45a879c8897010c58d422d808a08b21dbc40708c50c5e057893c8627046408d809500ad0b0e462839d11a109961ec83e107b61ec44688acd118902f605e821994961fd20b5c2610dd1058e061810d85e60eda085c2c504ba09fa071c453150102f65a484650af604245a683e10216058c3f287570eaa1f7c05e831301c61fdc0b587f109f61d240f189210fd20afc0618427021a0f3428f8977147a034c0c88a1682d702f43ab8465098a08b43f5816b0fd20f9c1ce820795ae081c2038a3e82d7030c0b5420792420f9c1ce8ad7147e0f0c20884b3060e2b2c48f416b8ace173c05e80e30fee17843ef87550fca0e0c1f08275084e216408689470a4614cc298845308aa1f5c35686a902d62a5415687b482d71bb437786f30e1223ec4848679076a25ac2c185b904320b0a071c75707060f8408489790c4213ec3f8822d0fd625143f480c302d6058415887b50852038c23b416b8bfa0a8410340e38ace173c1c183e10dda1be437786f30e121cfc32588fb0cf20eec1da8583072e16d42dc82351446251c26582b708a20c5c16c846b07ad02f61c1857b0fde13c405e84c50a1614044bc87f6817b1fbc3ef87550fca0e0c1f080e304ca10640b587f708961ed41508167017a034c23b82510df21a7413489ef055e1f5a0b5c4f107060f842f0852d0bfe2c5439b87390e76115435e86790dea15fc23b85650ad605ac58142658fde038c3f887ef09e21d5c1c183e108ca1fac4a2892107ce0e7442e86d70c420f0c18684d116361fdc1758033063621a429686c115960c2c35d85cd066a1bfc13246d787ce0e7442e8a3f160a0f0a071c38307c21fa407186d7148a1fda429c52f15d22d2a285c5670bc2130e2968ab487f32cbc49f431382162d3427887ef1692138c2ed8b4d09d6058c08583e108ca15ec08487570fe225e424b87f703c6)))) (q (q (ReplayFast.packedGroup 6 0x72c47888550f62174442488d114c6218407d81f7005e1e243c3887f116616bc2d585b1089604740148119056e277404b809902d602bc3fa88970506074c374809f01a20e9406688c5135e0f443e984d909aa114421985a711da25b4398873d0e6e1a9439f869d0db20a5430c89e5077204a42b289bb05da1b1a104c53500c208420e5c85502221ec42e8884911a203ec0fb82af03962044471820907da0fa446d88c5129a225a104c1a710aa04443d885d110922344531886101f607dc2d685b1089604740148119056e011c0b580af0fea0a0c134889703821a5434c84f50d4a191447e84a9130e08240f641f78f1205e44ee81f70895072e08888550f62174442481cb0cae1fd408888550f62234401785d110920b4c157881103360fb446d83d9039616bc2d882690d36242c3b283b485a7125c07d87890896047401482c913ba05ac04c828303a627ac2e683d10be618344e0845e8397125c46880fb0f1223141618acf07d217cc22583d10c3a072a017c111005e29420fbc17902e2045403d81d5050906060b58acd0dd100be42a81110f621e243c3887f116616bc2d885d11092234407d8a6310c200bc1f6817b0c4e112c08c802911e20adc4ee80af02d601f414188970fea074c37480d1019a23143e9896d08661cc439e87370d4a1a7436c898713ca0ee40c081a105da07da017c85502221ec42e8884911a203ec2d785ab11b6135c1ec83e9118a225c01788f10c5e109c38a8a0b0e6e031c36c87d3169605d4471849709f20b44167828085a31f840b5402f822221543d888d109ae225c1f488c507b2236c2e8884901f61e2431288ed0706253424b88b9133e0b244ee82d305a228bc0b58055022e00cc0178031013a0d642604a2f892e03ec14184d503a627ac2e683d70be6117a4f5c78907460e94173836500aa045c01980310981267e08888db10aa1ec42e8884911a203ec14082850b9613541eb8451022216bc3b2846f0dde23ec1da8657818e195a4a6c11111c6099c3fa8969145e1c144858765169522e631288ed059e1fd42e8884911a203ec3c4828503aa078c2e8884911a203ec140816b09ee125c1c187650fc21b6c512823f055e20423f0c5af07660ed417580af13d612fa3b2c4290caf0ac43e944d7822221543d885d11092234407d815d08960b24169802902d60a0c26b81d30dd20e941e8882108bd112e3c48281050a05ac0ea802903c705e40b8807a8223215408881e316762c120f1c8551272078c4a285d907d60fbc3d487ab0f4a1e7c22587b3084e2d2c36d88fd0f22281c517444b90aa24e40f185d907de1eac4a287a50f3e0bcc1f587a912f213f43c887af0e6a2cca0f1c8550f4e241c0f185d907ee24e422584c50fc1112e46988c90cae22ea0f1c8550f4e241c49c89790bb213f41fb88c9119e22ec465888d0fd629241578806822321543158111160a2c4458d8b488223215431086290c56078c088876507de0f9c3d7844b0f651d963d388d311920fd445d83570caf232c45c888c8223078c42a86210c5218ac2d5899f02221ebc47788d90f0622bc43d88e10ba2211c596894d08f60ebc44a444b8f561ea43d288b90f3d04464cf81e30c4218ac2ed84e30eca195c22581110ba22102088c1110cad112e31580fb02ba112c4ce8285153a0b4c014465790aa1eac32b87908223174408848b5878e1f6e0168b30822316ac42181110fb614b44b288b494c703ec4bb47658bb6138c42a87f70f66239446e88990ba2068c1c1884b165a03ec463815d145e0f6c179830d0ec9267e1ab862111a6078c2ed84e30fd6232c32bc8b503d314b457c41e390aa1884314862b09f61d241ec81e307de24843d9879f057e1e9418687910f521ebc27b842714c60e0c32b899f03d228920f1c74909f62d0c3d381e315f5154e40885530a8611aa5afc54d0a7e11aa5aec0110ded298e2d785ab0e721b6c53185fe93c7109c4f14adf89f62b7a5adc0cd0dd107de2d585b1052a0a4c0928129024618e40fb409b81361682567c8c505862b3c1f485cd078e037c0b54acf918a0b0c1838ace96b3074c26f4b578e5e284245cc3db11712d4e45d83db11192d4602a811e94c70ecc28f8a6295832b043004b4b8b5e0bcc1ed83b29693173c2e8884482231064213842d107a04443dd4b438ba220fa517c5ad145d1876220861d160e17c42f98a10945f13d45174b2d81f62cb44904b3b93462c42543ca870e292cb61ce89cf1602135454e899c96370fbc07d822d02b92c462e788cc960b173c3d64afb94da0afa0f1c74907ea078a576c16b14261ba22a2c54509812b3e0b585cc953b098457d4a6385d625ca30ec441073a0f942e6861d160d290600481b894230c1c18283430022004c17148b58b5a22d24ffc49b0b9927c60e983f882d7097c0b549ed808201141e941638df2256c0b149e7830a075a0b1c3df02c5151e4f789ff0fad146e28d818e842b08542a341fd842a07f20c5c2150315057610a815c932308544c84009842a0022008c2150021004e10a801293bb08544f849c1842a284248ac215122924de10a89dc848f0854123407b842a01ea45cc5af0b56109c19d48b5834614b4254485590aa22c614687f4915b042c430430b805a0c2a454c3c300660f12452c43d089211aa450c3c3078a25c4567488991fa129a42ac28d0b9e) (q (ReplayFast.packedGroup 6 0x15ac39885650d4a1cfc3b5868b14df0af45cc47818fe210a41ec878111ce224c5c58bb68f0319740df88df09c62864449431f855623ac3c082a9054e1f3c4068a6f0f5a24d4483831f0c521402537ca6f0a662c244494a6f962624764a288cc8c030a5448e8600808f011c1914215842a29ba5d6c9090dfe067c5d64b798a5a13c4253487d805e094443e468d833608fc134868d04212cee1d280f507a52bae2168b7894fb0c1c0db8b3b09811e362f58295130e048c092878c8ad315a450f86290d871b0c2ec40f9805203e250fc629120d200e4018aba934f0a1c3f545698ad2230a4b2c11b100714e44b2456990060fd43f985690e920d5c1ce8b2d108e1e140708aea8f0b0f1c598802d05ae047a3bcc0e1023115a63158357045a0fd43f9878512420574280831f15d6211a29dc51f0c990d0e1a180130012004417182e707850d3e29d8211069e12ba267c3ef133a172c4d741c78ad2071c26745b18bd629f227ac4330bfe1cec05f890b07750ec6075839707a502ce27a89a70dfe23ec2d88a1f01660ec2060c0c10ef12e362fb8b8c976f0e0c557423b848608ec4a04bb5863e241a368c6b10da1185e2fb85cc829f0af414a814f0c2d072e21e81ca95ef14e457b421f85760a4c10f8614976709a438085bb0f892ec61f38b069207059c21685390bca181439e86710d2225fc481823783e208dc106455f866a0d042af4abb89ea2aea5d7c62110212eb629c8996975706dc0d782e6975306140c4827e974f0dec1c385e68147028c48b4ba58a9a16a25cec3bd1341284e1308a128f3b14b458446dd917a10961f388c88763109420d83b1173910be29683df05e613c43ce84a70b6616e433386dd085d2e8e0e2818294d3069c0994971893629a2395c9710aaa25ca0c9c193038a1caa5d0c42902752e7e43f8787116611ac1a289408a330a343f542178a22146410b4a5b94b6178445b4b9d946212aa3a0c2550e81193632684bc9737095c0ab4b998bd6048c22a898505292dfe2e185f10be62dfa5cbc0e701aa1ba25cac53d0a561b2a5c9c41f0732282a5c8c1a70c6127b607380d50e1d081e1ce89ed040d2e3e2fc85cc971b17e45084b8b97121fc427b8892971313ac27687e2970f114456b48a991521c82318c5390c61272e24c89ca93e303444f84b85939e23425c1c49709f21b5c25d82d1170300d417144b3878612cc2e64b7f94220f0a5bec0df16a12dee4158b2d10492de6299860696ef25143d34ac781ba06dc1394aa184ae280e0ab88d092b3234c07d87b2839b07343a9442f8a5a0f7c19d842f158d19f60648aa08c3308fc33e403789ce256200cc0370031179e30c85e68c3b13d430e437f86da0dfa2dac5af0b6901fe2e78a02803301fc00c4a3185c228c20fbc39d03ed214e2728852850b097c1424b2d87de2cb2566c25f15991b8e12b86e296eb16e41dc4b738862018409e4b71885e14dc2ff4b6f87d62332563c3df05e613c456384a7016603045184b6d85b60b842534a5f94b624a452f467d89da19f255ec4f115792dae09880ac902f0b7c40b4b5b96b61f4a34bc61f0d2d2af6179852d157a29ca5b4c1c103d92d9e27787f4802b06bc0db801496cb14cc585467d833e14bc33e440381fe1e9a096c403073604b24c0c1af130103be01c80ee956f2adc3774b63874a03fc1e84af785e62bdc2ff4ae795ce1f8a00cc01900c512b617082db095a21d22d8c4f50b612d8605e882c844308842664b5d8e6e1c5232bca670cae15225acc28d0fd92d2e212837d08ed2d262f484530c2d2d0e21987ca967717241394b1b84b6033c139454589321512568cad1160d2bde39b87010db22bdc1d94b1785e6225a30cc36d06d61862588c6790b052c1629684f30bfe1c0c488484d90ba08b456b83d302b62132580c4c504590dfe345856f0d8a1c5c1bf865895f710f4508465b8cb6133a501c56714052be601e8b168bcf24ac2f38614920302e44804ae3875e224a30ec3db0c392b3e3458582956f242438a4a5189f62942535c4ef112d298626f84db030a2ada444c6db0b662222528c4971572137c00381850ecd28d60db81af0dd128be5988035078d280e384873f099a16cc52749f181be1ba24f5c8c902bb03ec0ae491584ae03ec04a80ab0895046e24584e91575025607d811b0232025448a49d788a629824e0c5cb153a26ba4cfc56d09991f861f487e08b6b0e5c2da8a6b07ad256624582f315c612aa4a6c3ef119122e61f787ea90ab1f4c1fa87c68fc323441fa88ba8ecb0fd4361c3ef1175195e1ad84d88c8b117c1eb461d85e61bfc47d81a3095616c450f848d091e28d22d8c2f30dfe23ec50189a489b315242a58309006a1b5a26bc02b00ad112e06780dd0dd10d66015807100ad0b4e1f488d0857f13ec15f42d1893e2d62142c00f13e10936017882483ef03ec1f489cf16020b920e5c4490395078e07d83e9139e00a454e41cd806612fa0e5c00900262d72090c03b039904460f181d512b1033618386c2805f04445288111039623c401788550f621e242d785ab0b62174442488d101f6298c0fb8861019a0f641f483ed112e231446d842712d6282c3988737015e031c35286d9022e1f4c5a588e3049a0adc4ee829500aa04840b5828303a6275c374424d892e07dc16c8281050a0ab4113809705a213e412640cd8222) (ReplayFast.packedGroup 6 0x20242c0c23f108213c4394852d0eee21c445185e113122afc4df873105360aa42dd848f070e1a9406987cb05721e32212c0230f52109444781e902422354135827103221ca4151802b0bc22af419f8179160622f2151c0230f52223c0f4812111aa09c40c88729037a1c3c15180d30bca2af445e83f5074228ba212c12111aa1ca40f481910d0107a601187a90367156c390412182421fb425181b3111e13bc0f485d70ab622ac39441e9894623340d9412180461ea44a6874880471ca43bb88711146048445e81e911aa109411187490dc60f6414d82a9054e0b3c06987cb10122a244e282eb0b5e01d44648023036e06bc4208a130e1d10960f488d5084a197446c44258e520a9c404836f0fd907a609088bd0fda07a439485e10e520aa415387cb101210cc4b241e98e52048445e822303d2223a111c8d90ab621ba103c43314310486090820711aa088c3f6861902fd088e2ad86fa824304840bfc2a7101104863f6812104ae22a2090c4250fda176c27e88d9047e081c46a819f111e014c394852d09c6228c46e817f175a1a0c38d874303da10d42c085e112de18c414581c1070e088c39885bb0b5a210408581210d4a053c06948dd884a081c4f68273145e0e7446448d78af6156a396c23f0a5a2eb45608abf0d061584244872d03d91aae1d086ab12751b761e08272840f0ea436e82071191233639484e309fe1fb446c88ab847e2d92103c7491602081a43bc19f10ed1ca646e87290556209a454c28b108120362a586d68f13095c56347298e52236a3bec5f1093a15c428e47758e821e323b8cb01139d1d8e4da84de8e5b0704270472991ba18845ac87a90e43268c46446fb87521b742ec442f83a61d5c4fa827e83d31ddc451887103d1010e2b0804283d307a421746f79386209a367c0e10dcd081e1f3839d040e203400181028d930e742e646c191da15a43d7400380062ed2355c003175519160018b808b6f000c4554599800622a2088c0030221132600184c88b2b000c4de44c580061c820c5c0030315115e0018aca867f000c3ba433d80062b6219dc0030e510b8e00182e285d3000c174433380060cf2173c003067d0b7600182e6848f000c199422d800627720a5c003048d01ee001807a80ef270407d802880eb125c27d84be807300e44c6406f88aa052c23840458c5217544224043847e1602020c9af01f60fb4322403f8866031c00682690d3623d458f400d8b6e16f44e3400b884e13c4179852d0ec60cea001c03f0006003400586cf0f12011402083e7125d00fe001800d00161b0401f807700ea01bc3b8822d0d560c242ca878900ea011400680030082002c02186f70d9e0fbc49b4043801a000c00587890c421bec2f085950e1e109c22b85d10e5a0e0c1ed8075008a010416e86c900861b3c2b38947126e11442ea83d71342147c4968a90845b0034001800b0b321bdc3c4822d0bb21e22116c3ef0d9d010e3be8043045908ce262823290df21bc116472b8e5608b2460c993045922ae5c1822c8caf195c116480d898a2032449ca6104590afe15f822c9113294411644d989b208b2439c873045902ae055822c90cb24541164285850a08b2088c111045906060c0822c85a30b441164393872608b2431cb2d0459217e566822c83f707ec11647678ece08b2426c8650459211651b822c905725cc11647f190c608b236bc6d7045915262a4822c8e931d241164781957208b23bac99104591d862628ad28ebb28f4116475794fe08b23a7ca25045907460e8822c83ab075411644d589aa08b20e9c1d3045915d62ba822c89a7134c11645718ae208b224fc49f04591406262850089f713ec1164503898a140a0ecc4c503b11386270822c89bb137411644df89be08b226dc4db0459127624e822c892f125c1164315898a0c5227cc4f9045913f627e822c8a0b131428246e3927208b2021c789008a010c56f459988ae0a2c3ab433b85e60f6c213833b11120eca01fc03f0ead16563c489c30ee900fe19a85950e9e1e2403a8045007e01044af845f06e61dd22cac28b08ad133e29f859e88af1dd43b080450086115c3a784cf0f11115e22b875d051a1d5a22bc76100061b8c59743718b32165425e422d845a23a218fc5e506e108ce1198314845b2a9422b831f105608b442282870fe108b64748781045a11940ae88cc901b0e7442647cf884e25aa3d6c19b12351dfe1f789ae8bc7178c5c946eb8a662c7222bc7ad08ae239c18f80bc88af2034375885f063e20ac3bf87cf04a2115c3f881a3051a1eb44748893120e230443cc0c7123626aa3bfc8e90efe0ac4475477f923a2304375885f0bca1fc422b88ab10f21dfc57146eb854223ac2f08457063e20ac3f888ab10f21dfc44983af11820a3447489070f591b9e1ce83e907891b96128829688af235c46f425b84b624c221ac5330ed90e062f589428097012c0124023857214cc2f282531312266c30087310e7a1cec091812502521a9439f869108ae261c3a0821f0dca1b9c37581f50c7a1ab432a805f086a09041c086530046084246bc65d11d1203631488e88d17067c48140cf819e27da18fc8e9063e235c31585d9063e2dbc46b431f863e230414d82a905560a9c42f87cf11d61a2c406478187de2332345c5e510f21dfc3f887810bb2176c58984e312da08fc2998aaf1582))) (q (ReplayFast.packedGroup 6 0x176406383ef06d60abc3d6880686d70f6451c83f686d317d443083290b8a1fd41b482b7057221241468a030f61060614080f303010da63f385c10be60d94260889705d60d1419481b10fea23142fa88610bbe019c3c3887f04a20ac415787d31022031c0cd82690d2a1a64352829505261d04094812503ea23e402f804f00490d9e4d1882486530aac0d885f30b8217f44a58823148620bc3ec82b1097a13fc27d85d90f72138c416881d055e159c3fc823f064e20944aa83ef0f290c9e37b8824864b1eec063883c8547267426a8040836317cc2f885c1142206c430584c0836317c42f98a110b860c941938449079206c415181af01aa091a151c2a3105d06c619384490be217cc5088bb103622522193c5f10be606c41558884864b17cc2f885c30062002422483c8836306c4151c8b105450ba610c87b085471ec42f888a505a62dfa0d8c5f10be628441d481b1051a23fc2248bb10fd5072e0e58227851a1fa20e5c1b10f4a231431086c2836317cc2f88a110362188448381cb17621e9a0d8c7b10c1a1f845bf415d80262902099c40f104101ae20a84170b9901a621988fb03620eec28f897080cf22cc033889b05d222dc443806b00d2190421383db02b901a650a806909c6221c033889b05d222dc1b483670fca04cc2138a770de21af444f83211346014c3d0406b80d61904099c6230bb101ae2d5888705d222dc033889b084e0f6c3998a7680d3221c17488b700ce226c2eb8641084e0f6c53b86ef121201a42d5860280d3175c17488b70bc2221c033889b05d222dc1b5836d06ce190421383db128d019e44f8887116604cc40f862f073a0f9c03383e10f4203842ec80030f09019e45983e7073a221c099881f0c5e0da41b3806701c224d437383c709c610641758ae114ed019e3d087e511660f9c033888700a6249c44382e9116e0da41b382270641019e4598329064e0c94035806900ce130c53885cf09f60a8a261c5cf1166130c151c2a31165130e2d582e9116e0db41b384e309fa130c457462f8c5e190621288b28c6305ec08c462f8c5622ca316c39d15a118ae1f885d88c4f0fac2ec42e985d20aac40f462387d6227a23fc6210dc5055623f848702aa05f430fc07b029615d42d346018bca180210fc5eb043d053e2f5814e8c3b0ba430e41c789da071a2d8c52f14d112162e885b0870317441c0446588ca18ba1fec46507f91136232844c87f711941fd439588ca0e5222fc46508bd1186232846080031214000448389060002240c481000111fe23f8000890f121c000417d82fa00020b9c1730001116622c8000887710ec00044398872000221bc437000105ee0bd800087cb0f9400043ed87da000223ec47d00010e3e1c7800087230e44000445d88ba000222dc45b00010e361c68000887f10fc0004447888e0002222c4450001110e221800088f311e400045818c5a00021f9c3f300011106220800087ef0fdc00044e98c460002212c62b00010fae1f5800087e30fc4000417782ee00021a3c61f00010bfe313800085d304cc459422786d60db417441338fca04cc14687a08267089c09982ff115e13f431485dd07de227a17fc7e5026600bc2bd82ff114e14b4279836b06da0d9c2f08ac485ff13ec0eec93501b1057653b86ed0e7e296a099c1dd0266229c24588b306d60db401787e509d2057438687451672089e11388b6826704cc0eec7a1051a1f92099c8b306da0da401787e50cba22bc2768133116e178417f8a5f0e8e077432d413391661f94143883916021a5c099889e85ff17f452d42e98d721cfc59c42a39242227a113c6211166268c44f415d86d20db4265401789b62114288882a80031fb446d8017104e0a343d480010c521c82011c9d1004504ce1f7815c8003236446d87ed002e209c1438841051a1ea409982050e520a7442d8aa9000222f44b680c70e7a1a744f2894d034623543a48b0113d5000646d8017104e1fb41438841051a1ea449a8001044e2352000c4e30e52005c41382510bca00bc3f68133040a228c4388777034614b44288ae913ca1cc439b80c5016a1a9439f8701111e087c5398521032e000449f81290dc9089e27d8b01139e2322111c2f3077216e45bc41e981c209ca099c133104e005c46d41b390d20b1c0ec41b1921223ec2198ae483570d1c17f86d1071505fe11389e68267236c55381b3154e202409988d5129a1ca429985db0e92138c0bf4133901204cc4208aa7111e13c40d387290a6617843408989157a1cdc39c88bd0e0219e449a886313321fb44da843506321cb20bfcb0b047e1fb2099c2870fd9048624d82e881b31d2453682be808703dc07c40238c8209a200bc0230f521ca400b800704b205fc24f82230af6036445e80e107ea000c1398b310fda235454081ab030a0e742968809136a2eb4270871b008503660bf8017000e0ea406c88d5035e1d9a06cc72902fe088c01187a9111e005c12c852d05e613c409087370db21c0409984a7032216e413980af01b22d0c1dc417f8fda1ca40f484ed02fd048639481b10c0d005e01187a90366008c3d4812116361c3c06e8a9f0e52223c00b88d500061fb427b82a302ff22ac0bf42a38e9229b4444401780461ea40908b1b0e1e037454f8017054e20242c087ec83632c945a14121884a048446a81e9111e1fb415180170362) (q (ReplayFast.packedGroup 6 0x29ea3f3c28b06711e4e40087d70dde204c2f983390da21dc453d829b15361ff20e2c1c512e91b4636883388ee320143f688108eb313ec41546ef8fae0ce415586d1851a1fe22f9caa310210ce640885f3084a17cc2a3880f0ee20ce440287930fae2044368880b01b2178421387ff0eb2173c2b386ef0a62148c40083db0706251c393ca4b15e22a3438d46ef8bc217fc39c867915222002368c5f30ee20ce440285470fce203a2f9c6ef102110f621e85f3073e228219cc79306721b4440843398f26151c4078771067220441fa87270ff20b5c001840f073a201a1bac5e10cce1ce433c87310e7e1c2429685670b9e122c1ba8a91148e090c3284727901210941fa8b01100e1c9c49786e702b627cc22f48098fae202414387fa9013218c4034771975e204a2a3c62910210ce606d87b701c21fe4057881107ea1f5c212842d161a1cf434e82870ff624d427187710e92202c2a3852d06711dc63b888068fdb251440347e7801620021a7c8510e621cf439b86910e020d3a318c3f30c611f9602f805b0fc3094c03347db8b02170416c451b834e2572250c4a10a3617323e5c16706c62c32103c3df040d085e10b85768f5b04a409186408f5316ec2d982948f430e4404e478d8722121a3c2c5e112f91dde1648a208eeb05ec1f9811e8ecf1a04469434385ce0ccc123844d06851d1621285d88e67160447645b594161d0c2da472d93e22312394c3ed11a11c8601984568e1f0fbc46546f782d60cfa365c3a105b91ae609d84828d6f0fcc220891888e3023432d8470811b023423844bd892e12f2237c1f503e21902046c08d08dd1ac62c0817b05b11916314886e8c3f125c26e45df8882183a0d5c67911fa12bc0d585848847231421185d7054e20142ef88c30fd208fc27d84e305562d9446345df84ce177a078c05701e1108e21188c48c2311143074423844e187c15588c6880b260c4948a3a869f1cfc35285e10a5e067c11f84f3155e2afc51487a3150a065c1a784af158616ec2dc808306a2007c0a7892b00c61adc2fb84230c22101230fc2a7100a22fc46188c50bae222c27185e10a5e1fa455683830c4e22ea2fbc12502521a5a2fac9b509b5177e22488c48b8305cc0be807a899f010453344bb80e60e52113c57b0ad2089a24ac2871079089e22482270f491126314882310de06fc27184ff0fd222fc245844910ae17ac15382ab100a2afc46344498536208a197c1770876120a0fdc3eb1369028e1978697092a028a0c3c4970ae2272c4c7853f0bee14740fd800f030e1912021c0710085103e0708a2f023e1f6c4ea413b8b0205f40b9861e81630494058813a86d3095c2e643258ae2133a0e5c6b1071d06c615581b1064a072c4114325855e0c92194c3f70bb10c9602085fd064a252c3fc87d905621ee44bc881d09c613fc27d882d047e0ca41b387948653159c41289550ded0c96194800f06d2170435c86450976010427d84ff036218842fa80d3065206442ef85c505621124128828d0d96103c06382690d2a0c94377440f881e1e3a192c5d9064a1c363d786fb9346233a192c2510e7e08fc2b386fb15e2288c2428725056e1a7413480c7064a1e3c0ab87c88df70fdc40d46b98082188435c84498cba112235cc0410c421ae414686ef8f261b464d188068d730ca40208621001e1ae414686cb8f3e1b1e4d1888c8d73010431082b10bea034c194818504a200bc0c885df0b8a0a3414386e30cba17641ec86b913460fdc41f87c9085209fc06382b7045a09a403e86950d361a9452b890b0ee60eec17a80668d7313bc3d7878f0f2e08fc2b380c707f209a41f5869907062c42033c0670ee908ee033823a8d17019c34546b780ce1e32059c06701651ab60338b948d2f019c47c40ef80ce03ba00cc067003119ce0338a308cb7019c339424580ce091232cc067127d19560338a2c80c7019c03141f980ce07e2328c0670d6d0ebe03383ae8c8f019c513464380ce2992320c067128118ce0338632865f019c197462f80ce1ab2311c0670d95183603386588c13019c32a457980ce19422abc0670c8d0e3e03386c68547019c321428380ce15e20aec28305020b1c2ab404b95161fd2020c1b105560ca40c885f30be217d42ef82b1055e05741a28861118a204441787d304a2031c13486950d321a94020884905720a5444b8125009501060d882ab105e17d443082510652064415887d3118a031c134869b12160abc2f885f30fea0574306860906d2170c2e285c10082294c44b80c7067e01c40bc838f07b610a41dd88d105d60a8c25d438f80e20e3c241848707da118a020c5f30b8617143058b0100822342305c2ab05d116ae52987f48083055c16480408aaf06140ec44d588ba120a261c38d090d003e002800f0371012e033878710fe0a541498741024604a40f881f5173e23e402d82f5009512d63fa87b106d70a2c42443698be217cc19484b50aaa00441b48a4312f228d21b4c3290be617c42aa80090026155c13381b886530ca40d881cb06520da42e0860b097a13fc304836b08931fcc1b68791113a105611c85d886db268c3f5436b86520da42e0860b098218242fa886106d60db4158840f93461f221b6c2b1051a1e3a1b5c2eb04a2031c1b585d906da1b7c34e8269051a066c599436d87b2031c1dd842907d60a343d3436b84a2) (ReplayFast.packedGroup 6 0xce20dac1b50671084e1098338854f0ab419c4169854e0ce200ac8ed118623bc1128015108e0aa43e8816906e70a6c430416993b6233c398873f0702114434f82b904a617443f9887b0f0622541ed816903922c0413b828b01d60dcc3d740158a4e23b414d8861119e0e1454f8015142603fc16787610dc50e16467889507b6109c38a873b0dea1cdc36c87310e7e1a9413a85e10fe602bc5228a0b05d60e5c2de85af0736053c10f82a904e21f4403a8b0101de1dfc3d740ef80a6185c3e5838501dd149e47084a5912a17843f9887b0f060eba112c22511d90dfe1f6848082d310a412987310e761a9439f876b0dea092410f814f090a14342b7837f0e2e11dc0b4860c844b109431388ce8333179421983bb0dbe1b6434e8737033227920d4c8ed0a4e129429b87370db206a411288e0894b1bec4764199833212944a74537961a2c62293c8ed119e10944d14225935622520d4c8ed035223b45588433018e1bec21288cf07de1d243f98895050e2c041ed8847076a0e5c4d741a996321be438641998db21cdc36a8199035200bc2f28251129e245c293853704491be614687f28caf0b8c1e3411d95fe0c4a053c11d014e047a10ac21506710d261c189d904860d242c242af8f62188415786450f5e1e7c23f87ab0f22195c370cb770f49195e2a8854f94921dc2157c2af0f621e7c32e86570f5615443d389450f4a153c382890b05621e3c15589ab0f290abe3d887af0f22154415582a1055e0ac43ca879906721e3c0cd823f16ee1e7c3c88af313ca1a642b3867915e11b6e11f8aee8caf281c51546518a5e1db22a8c5510f61179e22c84808aa30d1c044454f8cba1eac59f879e8a37094428d44918cc61ab210ec54f0671071e2c2821d0afd038e276856707060e241be84550ca2124448f80e3038d142e1f6817b073a103a1a4c311007a1acc02883490c5d139e291823b159d13362a484cf15f61752249c2271185120e41d88e2885710e4222846a86cf160409d85a90906116c0a54327939a23b2191cb5f10561fc450841ad835a0ce2190c79f09ee1eba131c7c309ee1f420e5c2870165022631387a6810f02cc4174085885629e200dc3830c5e1904359831101120c84043801b010a1fb44bd81ca8493094c15c8986838b124c0e240b384c620b43228327104a0d9c3ca8263105a1f642f388290916207427385cf0c521d6c4a2882301661c2c19183390492158426682ad0f7226a40ed86db11fa2cfa191c3670f2a1f642f38829103a08a40cf87d71061092640e85e71052139c4128263105a18a44a2882305e61f641b3879500a60f843ad80b30d760c8c1bb82490b4a147c2a886f910621c042f089e281670f8447d80b31352067c285436784c620b431483668bcf098c32e882c8bab06c432b4263864e079605e87950bce20941f781e516022cec2ea85e10fb21c9c4118ad7073a273c497845102e2033440a80eb149e117c37081c90e9610443508263102d1c9e40e85e70ace173c2ea85e1070620643ad83db084e251c26385310a461c9a2f3c5d5017a1e542bd881d0bce1cd41fa882301b2002c41445e78baa02f43ca881d0dc6241c414800b1045175605e85e70f290ef61de85d5092e0c1c02284db08ae145c39747358e921cd200bc497002d1fee28884da8be713ec2f947f9884e17fa3f6c52d13d11f9e12483388faf2cfc382890b13522d5239ac42503ca1e543148b6084ff074c13f41e59052079440e85d9129618a441684250016208c29685e10fae2dea0f2c367084a20a41b3894b0c5220b43ec88250bc220542e8881d0016208c1c1852d09e2079415c88610e6a10642ff87390cf210d414e4735960e0bac39a829d853a0ce2230c17108c2117c19a84070c5905c6038817102b603e22f3c94b06cd079600588230a5a178440c875b03ca1d0c48485ff083210b437380db0f7107961c1852d09e2178430a89e10ad61144229845515ae0c342f385850ac60bbc21585ff0e6e1af438081e48bcf278422a84530bc218542b5871b0e3a242435e85ff0856119c4ec85e68faf20b440e8a91104a1c641ce89b28f6f0a8443042298bc20f6c213819f15ed0806212862a83ff08040ff822909b91e763e3800b0f851e4e31387c88ee30abc19c46f18f920c0e1f5896083970b6c0e583028ddf1fac3c889cf0fd1106e2298afc8767106c1d9422587360e6434b4221844a088231bc5eb052a1d042fb409b81360e522f6c49f03a60e4a196c24113150536128832d03ea17b43728293029a18da376c3e10f611b460d384ae8cb711a42bf4617885a26da2fac3a1073a041a1a6c39d07ca0f12131c49b04c617321a4c34d06920c8a283c5070be917a61f28b06811b114c2f489d7143a0234037865a893b127430b45f3892e136c42288930a221d722a3c15b08bd0ce619c82a90ee10ce64088793100a1b442a3880f0dde204c2f983390f6e10b40b3880107c20e0c3ce89571612202c37686f10a3e1cfc35e87e709f620ac3eb82eb09ee2b6a3f3c6ef10261b4440885e10a8e203c4038b01170e293a3c9c6ef102617842f984270c061cec37a877110021b442a3880f0dde204c2f98339152a29ea3b8c6d10a8e203c2f980bd06711b463eb86d10fae1e4c40788110ee221bc2f986ef1026109c32e880110161f9c3fd825705362cac3fe873713b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c13189e8802f1b8c3a484fb01862bd400b85f283cb030c1f881fb057d07760ee8793084a077606187d1007e02cc0b485330f6a08fc2f085ef08a21f243e18b01098e2b5c3e340d38f6a00fc059816901861f443df875105360d3c069403f81861f440ee87cd0f6a1c442f081e5007e1f1c55e87c283bb1ed40ee81e50f920fbc4d18b01084a089c14380fb0f75089e1e983d5074605c422f421587ee1d12103c5230661077627d80c303ba079200bc3bd002d07963c7828d0f6906fe24b87490dc601143fd875c837b14b433387030f89052627887e280ab14b425185d90bb61094271815103ca015439e87370d3a1c0425481490b76186c59b829d10c101562ec84250bfa23cc430825d021625dc19f81d301e605e408f829d00aa06f457586cc8293176c27185d90a5a17f425484890b6605240ba8119023e03cc07d89b50fd606f413d84e10ac22b0411f82a6837b0cfc02a829f0b2a0b3c13f41498bb6138c29684a9091e29cc01084a3095a09d42ec842502a2079408481490eaa1ed405a86350d460a3a0a8c5d902d2095c54f833f059e0b5c5d48b51037905262ed84e30a5a12a424785ad091229cc01082eb094612b429085d9084a17f44cb81bf0e621ce439d842d016a031c39f86790dea05441c187ed05de15fc0e382430ac2081c3b786390cb2292c1518b49029211ca103c5d9084a218c1e583c7136a172c1cf83a109c20cfc22681d302f22df4123415185d61da4445815107ea0d141e383cb073e11320dfc79d007f068c1d482870fa621543dd803f120e1f4421286210faa14b40df80af01be034430d83430f7a0b1442f8619053906fe3e989070c421f5401f87d1075221540df84190dce1f220dfc5e1160a0bac1e3839d0f91058e25d85a2825706b410a4115871a2e92077c12b0cd615e2061c62901de189c061803f0af603bc32e87ab0c522514249879b0e9a04542f08233075e1e42077c03f0f4e030e31480c3044e25140778519016503be154811502c603bc21686290186089c4a287c881df045407781690a7219142f085ff0e6e1c0408d86290d8e030e322811501de058c2f08233084e030c05981690a7226c2061c4270186269436c8b5c81df19141198163022a15ec31485cf037e09d432e844911962514249828d01660a6c11c886108aa081c21383e10f9e1cdc36c8a5d0e761bd4398873f0d4a178405f8b2101de16f410f423982c604542bd86290cba232c4a28493084e08cc1f085e11266059c103c2a90f9906fe224865d0e1a210a0ccc6dd097d058e0b182270c5218aa0b1c1bf0c5213fc0b186271195058e27e84e304660f7c08a82f3040e0a3406187df0eaa058c153829d0f6a066443041638186122c17981a70a7225742de8162840f08cc27181150bc218a405981690c4e081c15487c8846708cc32e8890846708cc01f8b4d0f3d08ce08a81690c8a25bc39b870102361f8a08ac6290bb204541f587eb047215ec08a83f1092600fc119844f855e1eca11cc239022a00fc37c844f0aa11be601f87b30faa0a3415480b2847308e408ac1150cba1fbc08a86f90e1619742bd8493007e1eac15887cd046708cc370470d807e0a2c3d5470b822a197447246f98c5225144698115089200fc32e844f0f551b8614680b2889318a451987ee822b045422486290d8f089c28dc9450fd5112608a87f7022a1b1c2248771018621cc24581a712ce138c3f182f3167e146c38280d312160a7c4d487b48d8f045401f8790822b18a401f81150f660ac443987710f1e067c3cf86e1167e1c1448582ab135602ca227c28d08930aac0594233837e0aac3e04115851a045405982ab1435045614680b30c5204d408a89450bae112415589b8822b0a3405982ab11a500fe32e8629007e268c465403f889e08cc01f80b302d2268c43786170af614e42b4893d111900fe01f8861089e08cc08a857b0c2e1b1c15385690f9e1cdc36c82870fc626ac3da46c7834e15ec2f28569050e109c3f183db15ed00fe2278233022a15ec14f829d120e124c13a829b016627bc5a282870fc61fdc3da83db0a7200fa227c9a3022a0aac4d380b284670fdc08a827502f6177427e859d0d62287c363839114020004243829f0542101c47b844f04662812363c3f70bba1674358817b0c1a045413a80f9014e268c08340a7800a015c0534115822a235c1fb85dd0b3a1ac4363822d0c4e20fa363c11507ee235c0bd85dd0b3a1ac430683910002121c20389a308c51836038815901f116760bd814b0b3a05c400041158c8a0454314836c822b183406982a10c521b1c30680d3053a1b5416281148dab1b5442141158c5225dc07b814b05b204542ec46d5906e08a4425460d8c521b54059860d0d8f241c113460d8d8e13bc30686170ee2268c465848b05e6146c15880c70f91183636383db04a200bc21385e50c1a268c4658773075d1b562ec890707de108c4878169119608a415586179346234a05bc39b016e0ed2306ca570daa29d22b7c6210fa9157e3108898878718a400a40d581ce03542ca435d86ba0d841e143398a4e2c6a102c2ab11dd07fe10281fe842f085c19c400f840a003a2a1c84d067114de102855e8a4f08144824385909e0ce2032c20500c90ace1598338837b08140de41b9840a06e2101c205040506ee10281ba856b081415a42ad8a86) (ReplayFast.packedGroup 6 0x17843fc87390cf21cdc38087310e7e002c48784a310ce1da444685db09c61f8c0d2823f086a2a140cb86db0f460d3c1c4837d0ad6218448f8a63054a278436a803f0582190c3238635024e1aa200dc169113229243fb400780060ea4061800707de0fdc02a816900da01e4465801b01b101e6155805480db0aac00a4055800e0fbc06188cf00aa02cc00383ef049a01b446583f700060fbc1d480c301b21dc42b384ed047e066c487886d0ee62bc438c87250e461a94384873f0d3a071420d87b7070609440a7835104d2032406380b90c7a18e40a686550c460a8c176853500ba194a036c0550006001c1f783f70752030c03680d911a6109c2b383d90e2a1ce439d890f10da1dcc33c86f515222bc41038a8280db1c3c00340559172001a00dc90f11a614cc26340078e8a000c003842701860ea4084805501b22384448877b10ea15643f783db00da15ac2b280790a6605a4059802f0e2a1ce433c85310bc21cc439b873b0e7e1af437a806f0afa006a03cc3db0706109c2f085ff162a1cdc39c845508a61af433c856306922be2036c383084e17840368a550bfd01b61ed8383084e178429985310a4605a4043802f128e11542298a4b0c5e160c35986750e361c74391831112121af437a89d9161a05b44bd40558006001c21385cf160201542ed84e300da159c03c88670ed21f8c11380fb106e072438a87310e721c2439f807f0cf2106c22a80e30afe216429884e680f3159c59d85cf084e17841ed84c70706147c2998531128e05a4228845301660f3c5a78a090b8e0e5c2e183a300f21dec421824f0b9e17845438a0b0b7e0bd405c828280f3109c54382eb098204ac0da833a80db2c04001800700aa030c2fe83a90fe6005411380b301f60a1c42340558186233c44683a916a6173c21385e10ace131c1c184eb0a6614c4291894710da1dcc22a8ab712f61c5439887390e7e19e451185830436292c0458244800f2584003403b8186233a003c8e5000e109430b4007818623bc00183a901b22c0444c810911a6089c3fb80eb12b2212c0e581c90ace05a411f8af10e321a7c16f83728007001c02a806d007602cc15580790006239203cc169033e128c06182ab11de0fd42ec80db02260e743b3403b800e023c03683f500aa00ec03c84a308c20424469839d07a22564507408f92c601b203cc06d12c601b41fa8055000e23943a48b0111a60e744d78a0e80db001c0364055800e0154036c7dd0d8501564b187f7000f1d94003842500761b0a023c487076e000201dc425120d001e00389070d86001e003847b0076218402a80470fd21d2445f885111161ce433c827b0539015614d80b28077001c23d886b0ede178401d80b302d214cc3f4823f069e22fc3a485ef0552023c575803e8077001c3f4803b117e1d24023c0070fd22c0445d822701f6125201dc00708f61dbc29684f303462ba4143837513ca20f40578054800f030c08486c1008e128c14c81090a5a00ec49a84e301b602cc0038863136a1bbc0d1807900a9001e251803b01b602cc49a84e30a5a178414c85ff0e6e1c045b6873b0dea1ce433c800702c2009c1c187ed156a11cc23b845508a6054403687ea82a30a1c48882430ebe0bbc495402795921f8a003c0c3094600ec06d80b3126a138c2f082990a5a17fc39d86f50e7219e439b87010e620b54013839d000e054408c8079815e008a013c52d004e068c48883170045009e017873f0a5a1d543f183830fda1fac0e38027053a0a9c430803f148e091403684d0804f14b42f08383156a15943f5875516da1b44120806d05de247c5414007807614b42e3839d0bea26d403c807102a2008c057811f00ae001c015802703ae13842b082170db61faa0a8c1a30fd5036e070811305ae047c08c81510b9617d41ac81e8808f011c2b480c312420e7406d850110c62d14089c2d7081d036e2f0874916022b5c2288171149e117c3a189f31212036c586803e81b7036c08983ca853310641d78113085a00fa089c0db02ea0c7408f8951005a015c0498147053e02a2023c5e106ae1fac4658749008e293c3a18747121219e414c853302250a66548888c808f1d2427685670b9e1dcc43685e10532011c2ff87310e721c2433c80e30afd011e21683af08d2119c01f82eb1306036c0ba888d0e3a047c35e804685331dcc43685330a62148c525808f02272c3459a408f89da159c2e787310e721c2433c80e30b0500ee2b385cf0bc214b424584e50076129c37e87010e7e1cdc38e86130cb617fa01dc3bd09ca122c29685670b9e178417582db075e17fc14c87310e721cec089803b0e121cfc33c86f500de132c3098a23083615fc23a830f08da1ad404743bd891614b42f08a910e361bfc4848b790bfe0bac1d7c419085a0f2c1a2c0db007d0d0e153803e866310e42f3428f88fa169a13fc443007d09ee11f85331499084e1c186ea83ff10cc0638022830f12642a584f9101a15c43be81870eae07fc1094209847e066c104417782ee00fa131c5331611091e2128626807f00fc3e9423985fe177a119c3e516c507ee12c89fe83bb087436b40d3856e1f6a01fc03f0faa034c2ec80c30fa207743e483ef0f1e0aac05e41dd807e1bc43ea40d38ade00fe06987cd03ba1d240f280c30fa200fc05981690a661ed411f85e1002e1f1c3fc87390cf2)) (q (ReplayFast.packedGroup 6 0x26d44ce85aa81fb030c0728a9281ab03f44158305060e12f424b84db09ba26d40c280d5073a0b8c0dc845701fe1f9c36485a3171a0e54038812f08be2d8c1e082a716d504be07f839d00d604cc05683c116c503f64158307097a125c2c080fd0b421f9c0dc818509b903f62c0882b060e12f424b85750ae21704508839f086e0d9c1c8807b08b612041f283c1136a224c22b85b701fa01ac05640e5838e138c0618a6b006212f424b81af146a2e5c072813d086e0d341b389b50722136c2ba807b025e096c07e8892827b160441584bd092e030c50883230ae2168426d814b02fe26d422e823281cb071c27180c314d600c4415830501ca04f40b88a10827b030c0e38a6b09c600c425e81af172e20ac18386cb153228d424b813d06d201ac205825b078a03cc07f83fa827b138c0e380c314d6125c01884bd035e2e5c41583070d962a640b18a3481cb071c0618a6b09c600c425e81af172e20ac18386cb153228d424b80e5027a058e2e6806b1126102c12d89b5079a0f1209ecb970d962a641b4806b08160b3c12d83c515da03cc1fd40e5818612f451a882b060a28441918571118226d406a82cf142503560bf816313cd00c60e380c314d6125c0c384e30a3e08745af80d50b02161c01884bf031a04f40cc8041073e225c364813308161b3c3d886ed00a6039209ec39f092e030c043819b050e212409e84db0b9a21844da840b039500c624b84b902fa021c14388490eae136c01889b482fb0e7c24b81b7035e2a645cb83c9081617320a1c17d0f4103560e380c316be0e7c10e851f14d6125c44b818709c6050c4da81890b9a04cc2fc840b10c203540eb86cf0f62014c0e886ed033203961e283d1015e0394075803f085a059c1b1860683a31ae41f285890b32120426e81d10b81075e10e851f010e066c0e5c0c30c3602bc37385aa81ab218428f85fd032212e41e480af01aa072a0c4c1c714d6125c27185c5031a12fc0c48031151e28d2018c39f010e06e401883c707d216aa0c6c1c7060e115c54c8a9280c30844106806108dd050e0618b5f073e087428f84970bfa136c26f858b031a064425c8893030a04f443081d702d6095c13c803105b20f240a182b483af0e7c06185cd08160f240578b970397186c043418d892e136c2ba84df01862d7c1cf85fd097e0c1c0c68457027a0b440998595168223420c6c0c303ae06344248a8b0516021c0f487b0838f2a040618482834b13bc5c48894830f061c27181a509ee225c2af85d6834b23b458c85d6830f138c0618a6b11e2189400585490a96133418281718ae2026c19240d5835e09bc06a416f81c20fcc19e40f581ea0c4a0b2c0ff015905861d3806b015a03cc2014151897e09cc17580af148904ee2c0854d022a0e34415814b02760d6c26a413d84ba2e3a06fc0df16fa047c19f802d13a504e622e807a825710fc4ca412788b20dfa074c72909021164468400b8556002c089404d818616a42d285030ae9002e005804987da0102005c4e9001605ec061833111a1010606188d0804b07cc0fa86968017030c00587f5004a120c00584e309d2030c26780410e56110426c4025818629aa005c2b1007e049c061800b0fea0f6409a85410be20aac04382390186231409588e30ee2126401282eb0982003c44b80e907be0a1c2a888d1109205ec4fc402589d215042f882ab010e08e406188c5018e04ac3b8819b054221844f286990d1e1a6c485866f0d2a1a94128860f0832238c24c83d90f0e21fc28483b90b720e641cd88d1004a0134033804905760af45b98640809b066c2f88541018601f411e805b027e082c0b0816503de154428e8a8b0ae601dc0c5404982461a9404382510336030c3c3887f00ce0ae415d829110920a8c0c38ba30c71009602f8025027a04fc027804d0092048c0b783e30d7e19da095c5410be20aac043823901862314063802f0f0e21fc28481a3054221842f5825113ca1a5434d86990d4a242c47e812b0b72122c247877d03de0a4c14b82bb057a04a40928151077210c409c85f70c820124012415185e60be417e8632825721f41d584aa80171edc1558087021a049c2a085f10472030c4628087018e002c4718771025627940cd87f4825717c427485410c1e1064061869b12160eec1da82eb072e15244688b0107da26bc025400b824e15042f882390ee2021c12880c3118a031c0d3800b112d049e27480c308d6111415884cf0ee20a84155803f11c6218404381a704a2049c0bd84c3112e0f641f988c5018e002a093c2ab0227021c086c0c30b55038e24685290951036e149829503e21eb206cc5c9005627ea047c7f50117030c3f9407f8c42146a03cc7e30fd61fd40b480c30fe60aac3fb8533055200fc1238b0900db000c3c8405581e60c4a013c14b0d61006e2c6804680170bcc134895d0d3616e4485810c800f23b4001c003000e002c013855b0186006c25288ee804f268c005803a8037030c31086fa8017002c31089a3111a000c003800b06da153c1a383288017085400380550006002c4468215000e0154001801b016626b41f7852d0016109c27187e3034607fc01f81750046009c05789f880ab1fdc0018007003602cc50782150006001c00d80b30f16220c3fb88990c3a1aec27982f307b60e0c18d830d11a60fbc07d8226803708540b4852f0036) (q (ReplayFast.packedGroup 6 0x35c5ad403787b600da0bbc8490186211a023c391008d057e21f84c282b705240d481268293068c279852d03fd051613f817707e60d140e284870eea0d541854009887e002209fc095038e04ec1798b75095503de2a887b2813702540e381490fe5025604d813f012a238a013c027026a03dc4bb413f91c6030c00188e1017a1eaa083c679152102b64da8892812f025c26b409b91c6025401882ab11ca030c47081690fde2bac39c867904f6224204ac247119501ee47688e309e2225a035c06b0261015600188f08037015409880ac802705ec2c0804101f601dc4ce804301f2004c0ab822f02960e4400080990b4a0cdc18a84f8802705ec2c080410186010c0a5802700020264502850309a6267400d401185721f8417d80da801310dc1f980e10012004c00882dd0cad00062c0817b001608b416483910002101c2318077012a05144fe83bf07e605ec2c0822d05920b141c88b7d0262000423181e3135e26743328b0103a60b92024c49706d1010606187f5001601041b0817b013609d4143808702d200c4024840708f204f44fe87790672056c2858106809309d40bd858106c2002c024813d13fa0fcc07080010ef2047c2cb88b505b2054c2fa40498016030c4788581053621842f2816902f61fd428f84190a6e1814398869f009200042c885890b2e0e4416c80f902a603ac03d822f05be072430f409b82f616040618849013608b41c8813f02831ca4000413f8016030c478809b0bc20b14164817b0832101c23c813f027a118c03b88e3012a25940a288650269026e2c0817b0016030c478836108321ac401387e70496165c07b809b080e11e409e80290bc2238c4b286f6813700040af83f3028210344fe40418016030c04d8341081610240e882190b021fd4145884904ae05a4020853703f6173424b84b103762b5450681d9029608c414782d883a3030c3d841bb845a0b1c1668391062a169a04dc0c306c2002c235809b13fa1ec4069c0c30062086204dc513055a145429f8509018616ac28f8419001615ec13f88f110fe1e1c47180870fea049c0cf828b10920a6c12b88610bca259430283690d921cc439e873707421a94348870107f225fc0ea89b5038e225c46089d1095e0bbc2c980d301b5024604d81de80a3014411e809081370744150886104a217ac312809b0186238c3b881a704ce0ea40f488490fea0a340dd87b1040e09a434a86a503d61cb412f849f03a61a1442f4207818607440f481f390921fd414687b103df02bc08e41eb818604761d488d105860fa407d811d078d07a606182870fe905e615c86a50e7e087c1248741090a07d431a87128137002c0d881790a9613e439585710135079e0d3887883c3030c3fa41df8556021a0e8c2ab03a1075e145812683a315ec09d80870186231406186250baa238c3b8800b031226ac36f869d018e069c4f287b6839b10a40c441cb89f61fec3ac41c5868a09fc1e541bf8a2e15da0d6c39d06ba18b20d2c54707a5051e24b84fb0186137c26d8781046215dc2888980826b04d415a4065826a0192098c135026100fe0a3803e83330acc01f40d781ae00fa0a2c145007d05d60ba803e831b0a7c01f4189856200fa0a0c141007d0536195814c830f097c21741618b36167202ac26102c1006e2c7801a800b001402a4099859e02620c2c5810d71039621480e482a7054c306418389f606fa0bfc4f30ca105f62e781c482f3030c266417187320eca0b2c0e714f903061ef80c082c71b2c262413f8186154a09ec0c316bd034624b839280ab034402a413b912e030c44a412f8f0e030c3c14101820211741e841278f62030c3d740fd90fe030c43d40f18186294a077c38d164d039605f8167027d035610f80ef0529033e0cf848f03e609540cb818303be0832052c14b049603c204dc09b0b3d028e1cf83f3086e0f12007c00f038d005e15588f0801f005c271800f0186000c0d282bf136a0c8414680b312f2175c2ed8015079a13dc1458837059e249204cc22d059a0e442d4400f864e29ac00b84e3001e23c40d886250e561362007c0a5109229ac24b8017118a0c9c2718099010e16ac0f381eb014600fc06380cf1056003c17583850c921602067c5fd043a0ad453188d08147021c01785e10bfa1e1c43f889709460a7c153886104a2003c28f8b5f019e0ffc1ed84270f9e254c3c287310e7a1cdc06486a50e7e1a4436c821f148e08340fa81f30cfa028c02e8578801f1b5c415800f006a16dc17189b501f602aa067c58102ea125c2a6853f16be035409389b509b6137c2ba855d0b121f6c19782790265026624b82a9053600fc43080990f62033c13881cc819f231444b83df04ae125c54f8a35019e20ac1758a88819f2d7c03583a702ca234204cc257092e1e2419f875302f2092c1388a35019e03cc04c8281059e16a45af806b0cd9024e0498116814b09d45498a6b092e005c46283270f0e21fc27182ab0a860aa414d88f1007e21842f0843311a2029439e8b0d0c0a04ec29d40a584a60ae42f085d103c21a84353869104ee1f9414a828b03ce07ac09480a50246084424880ec81ab10ec223846a80630aa401f4017838e00c40d28017064d00c60e384e3018629ac24b8031097a20ac18380e501aa15c450880fd08ae04f40d682e3025e234209ec0c3010e003c0dc85b7030a) (ReplayFast.packedGroup 6 0x14b442881bd0e621cdc2dd848f15161a9439f8019053a037c06280b510c21bdc31c8351029e01f415140838106021c065c00702d102ee2128732810708042d5407f8ee223c2023c2010fe9010e56e8721160d0006358822d00021e3201ec9f3006f06941e740118022023c03c8ab2803b00440038095011e1fdc3f4879115ce0662008c0030fe9001e04a8007006e00440cf803d0bc2011c212801d010e18ac2118abd006e011c021401d806e011c2128011000e025401e85e109e608fc0cf852f17220a1c2dd82e1091e26245148aaf175a2ba431582690e6e1ce41a580830d06007438086d100fe16c418c876f107a07b41a781c1115901fe3b481ab071602e431f4047800e00f42f08095002213cc5db807f0022001c04a8047007901fe003803d0bc2025400884f3006e02f4557838300061e7a023c76910ce0d3c1b9403d800e025400884f3047e067c01b803d084a01fc0238087048e000c2ec80f707e200ac05d805310ee1c1c34381ed0382032c4258257020a0fe42938a9e8197011c0ef40bb808e02ec0434097851a0aba023c047007b001c04a801109e608fc0cf80370a5e01fc04b800301960e0c0bf87190e4a1c6c38e873f0d0e1bfc35e87a305561ecc4258053106a07b40e08ad502160adc116886100fa101452383510079032e04b80bb8556226204bc007006e000c04b80b1817a1eca04bc007017a0aba03fc011006e01fc043800305160aac3d9407f850e004603c80108087091c4464011806e025400380870086178400884250c561f8c04b87e880871fdc01b807f008501ee05e879e802300dc00180110f21010e0438043008f011c01b8303000614642a84043810e01ec021889880f7021c003809503121f8c3f485b112b626aa02bc67f0bb9011e01b84250cfe1762021c095000e0e0c4298043034e14bc44188c705e616c449183db008d010e2bd809a806f001c04a887f0f0e00dc3fa834f10c2010c14d808680871e1c43f8037000e02543fa834f10c208fc30c857b00f62e445918a8b0b5612242b08a630a0d00de47882ab00ae23c4058818908820bfc3fa878710fe0254003852f010e086407b817b07e61adc240843d0542218401b82871092010c06f846302d61ba40e9899c816323c40ef8095000e14bc44b83830af601ec3fa823f0b0a1c740cf8057050e07cc00c4057912e001c04a88c500ae17843fa819f1579025e0d38abc80af23c40ef8897000e025446287f510ee1c1c34e8a49033e23c414680f70312031c4f28a8b009b23445318860808f1c14380856b0aca19ec48586f50e3a0c6c0b8832d062200f43598455084218ba015c7dd0845006647a8bb2802302f4003c011000e0892008c0c311a2006400380c30162231402b8079038e02540cf8011008e04ec09780fd0056178429c83e5073a013420c8437087e200c30289d108d6123439887370d4a1c0425782eb05de0bdc1e38b9704b21274430828b0c6e05dc15b81d315a901361f28581035a18b4261838d02e617040a5804c80af004400c80c301622314003802b0bc2025403c8503051625940bb841911a216041f2839d0bd218b4080814b01dd011e069802b800e160406180190f6205ec05888c507e603843bc811f0a16103c2e58273012e00ac358805702b2011a058c0190062030c0088079001e02540cf85390866277c39b8701162e12ba010c78d01f1001e00c80fd025e001c09380bb0fe6008405880bb040a006205dc007024e04bc07e8019002200840f080b186e602544b7873d0d2214e40cf897f0e6e1c0433887310e7e1a942168167019e29bc058868b017618d411b85788143174409780fd10c2094c0bc401180320aac0dd4007800e006406180a1037600443fa817703c62314070811c8023008405081bb012a10b42f086030e6e1c0439e86910e621a9429c8019025e03f4047819f001e25fc25789d101c60dcc008809481430aac00c40218062006604380a1010e16ac4768087003200843fa80cb0bfa009c078c28702ed009e01382c50269032e04a8539034e10b406581c713a1032e04a8b0d0e7a1a7414381770196231414687b103de2cda065c42d012a14e40d380c714b2225a010c087004202860f4808a804300840dd808711da231404887f501e20a1c0bb809f96022e1201bc095034e1b4c01b871f0e0d00de05a80c504a217ac04a81a70da61bf438386a503261a4409b863912fe07c403382bd054500860dd8019010e0ea401080c303522ac2010c09511da002c0438019012200dc44b4019810e023c0f481e7010e074404788ed118a00642c081450b5500662d5809512de1cf434e828702ee1cdc380811b0e621cfc46288ed0bc214e4017812f01fa04240ba83450276071c55d891105de00640cb85bb05ee2cdc065809f05a6037c08c86e901f6061c2c685ec8033025429c896f0e6e1c04488817502121cf434386910e621cfc35281a7005e063443082510c36291c067821f0042032c05087a9056e0b6411a814b04221ddc00c8b6883d30a34001812683cf021c0e885e1012a14e4047812f031a218409d81c705e6244437e87070e021a7439b8a3f16e2181405c80c9075a107c339887c83c70254114889683a306240dd41c5850e021a0ddc8f1018623ba0d4c0c30352124a01bc1a70852079c2de8036826f083c09b829681af)))) (q (q (ReplayFast.packedGroup 6 0x2d6008801d000a23141ed84270fea066c3c280af018e05d405a40cf89ee084a05ac0110fea012446880fb016a055a055c0ab11e2021c017800500221fd4462887f0f0e0ba414e886104a217941a180c7086602ec15b822d00fa1c54398873d0d4a1cfc34e821f029e0a544f282a3024a26ea05dc01102f60074468802981f60fb401440ab91e2021c008829d10c217941288897000a23141ed8427005e1e1c38a87310e6e1a9439f86d9043e291c48080ab056e08b430a8b49130e01f428680d5018e07e2055c2e900220a7443088f1010e00bc00288c5084e1c54398873f148e0944352821f0e761bd439c86790e6e1b6446880fb0222225c1ed87f510fe1e1c00e813d028a23b423284f707060d0c16c841d018e134411a86470a4607e2054c133030901ce00280fb07da02ac01480a8804703ec1f6802300e603e205ac0d9022d004642480110556033a008c8490ba20014462887f0f0e23c454b87f5096a0a6c0b4886104a60ae444b80310866034400884f70a6608fc18f860115861a4c39881230252037a008c01102f6001408588ed017603d409b80ef01a602d403f80cb022a112c05240d1800a23144788a97006210cc44b88490536218415c825302d21fd42e8887f0f0e0ffc06884f70a6608fc18f860115861a4c398812301bf15ac39f8ba681a30cd400284b5002205ec08588ed017603d4069804101d1008e2e083ed004501ae09a806b0c21004600882ab152d02a618481b90151012600288c5084e138c07a821311d9004654b87f5000a23144788427109221fc0b480310e2a225c14d8010801309ec299892c800b0024001800501a204d402488d081a32a5c15580048093002408589cf07d20e7436480a3153900760b58180800b00740028008806b2c341a1401d90fe03ca004c009006a00740788b3c806b03c4061810b0bae2bd42ed813f09b6011406883410a22056c06f803508ae038a00ec009003a2d1c059401d81e2030c00e85db15ea04740688048801321fc30585ab001103ce02580088047160407a815509020e4409c40098216002406180b301e200742ed8257023a2bd406885cc803b03c457a814680130024478400f821621a43b140098012021c0188257001e038408d833f153e0a6c038806d0d96012401185fb0262007417340238236105c199801d81e6096a007c0230f6223b400e8285172e2a7c0c8800e81a3042c26f84db03aa06fa007c01d00f205a411f8533001e2ca4561873d0ac21a1c06888970382014c0f6401d84ae05a4085839d003a01b40e9818f0942031414d807304050006090800082b7072c0004049809200020acc16f000104ae0958000828f051c00040d981b200020a8c15100010346068800082930794000414583ba000208ac115000104fe0c18000827b06d40004137827a000209ac1b100010476355800080d301a4000411b8f12000208cc47f0001042e24b8000820b0dc400040f589f20002078c4fb000103be36b800080eb01d400040e396ae000206fcb9d0001034e3268000819b12cc00040cb946a000205ac981000102b63a980008153151400040a3819a0002050c4c90001026e1af8000812f0d9400040958e9e0002041c4bf000101fe0db800080db06bc0004007800e0c02035c5550001015e2608000808f126c0004023800213e412b8169092e0ea416188d1003a06bc0e98757031e128414d857504050076000803104ae2e5c54f829b036e28d457680ff04b60b24035400991e2000404380df092e1ec4070801d02de0fcc0518631036e06bc0b186cb053609ac00483c701520b9c25b866501590076000808701be05a43d880e110920a6c44b87f5006210b40088aeb0c0e23b428f86d702ca28d4468801987d203d2008c42d10c20ae412985d10f0e178439887390d4a1cfc33c87e504920a54242821f07022d2413d81f5024a1b141bc80a10a7a0bc41a9400789460006003801d003223140b480b300020044146807e803301b40118047000e015c0b4808700320a3404f87b0808f00640038169010e032c00180970196008e04d8003012a001c0b480870032068c05a8001008e049c069852d0bc210b401180af0105032e02b80470f62001600288d080db001c3b84057819600040368057017a05da036c0cb010e0a1c0658087051201b43fa40df86d61fd2002c3e901f6001405581f68137030c04d40cf838a1fd2041c0830f4d01fe03f87a481070f9c1ce885d078e10641758b0480af21240018796803b00041d48083003a001c02b816901660a340038771019d034e02a87b2819f015c04180030f65011e00c8007051a011a062c257045a062c0e78ad4816b001c1a140198022000600c80010fd2000400c88c5016a1e9400381690dc102d6000801900ff000c4624019800e015c212807f010603dc1a187710031020e003805702d202cc04a85e10106022c2968343018e10cc4a787370db21c0411187e28107001c02b81690166030c04a828d02b60d0a03fc00300af001c03f87f5000e05a4043809512d20a744308343018e10cc0a489e50d361a6448588fd027d011e0b4808680331f0402b4001800e0d0c041800302f60fcc023800700fe006405d88ed0fce057c0008047000e020c001807f07e605a4043817b01e200662f0800702d2021c01780030f0e21fc4b480950d02) (q (ReplayFast.packedGroup 6 0x1164016813700ad0026002801d003e13bc011842d0042084c00f8023005e03f409781770006008408480110536218400c80091189006646880110752038416183e90142028c00c80ca805f001400e801f09de008c216802907061bac0104029803e075c0bb402380620042010c1690021007e03c8010803b001400887e3003705a41b7813a80230044001801a8023006c00884250112006c00880b3084a0a3420a4011800a008c014838309d600740088035089d004600285670bc2004200ec005004600a427583830ace007400d80b3005e1dc401a879b0e9a1ecc3d285e100420f6c21384c7128e148c3c8845508a6292c317838f15e219d438c871b0e4623ec48486f512022c344bd801f137605b402782f50192020431d4035817a008a014c07b0047006c05980c31556022a00ec0051602006c00e8027004600a2019c027111900a60028b010036007401d802795ae0e741f38921006e00f4208804301990076002801b01862c0400e88cf004702f43d34021800a17840428531020e1ce200fc0050ace1c2439f817d08361a5a00ec39d07ce00f408183c48037006c1748a97003a00145808b85000a15ec28288d1000a05ec58083ed01f601dc0148b0f02ba02b200ec2e9152e006c476801391a216040bd83ed01f6004c010401b800a006c44b83db010e21fc3c3801d0b9e1dc40c481cd0542031c43082510bd61fd45b3819b13ca1a5434d86a50e121dac0c9890b016e0eec1da82ed05ea16e401286390dca0144149812304420a8a00ec0050036173c3c3887f11e2225c2f0842707b600742b384eb0706131c00889470a62148c22a8453006a1fd439c823b16210076002801b112e0f6c47884270bc2021c43f87870b9e23b400e87150e621cf439b87390e762344352873f0d3a1b6437a806f12020434084804b14c61fd4430819b04a2064c10f89e5018e032433e808d029a11c431e85790d2e0de435682ed00ba0d4a00ec0050036225c1ed88f1084e1784043887f0f0e173c00e87150e621cdc46887090db224040258a6306861fd45b38861018e1dac3c28a0b148a076c0d081950b720bb44cf8696803b044c476401b918a2a5c174809f000900462998ab4801b00140d98aec801700141b787f48013001412981c90ba61794216871505721cc439e869f0d4a1cfc0c9876b0d220b7c5378295043e0494076865f0cc2198c31a86090d5a06744bf40058016046400580f1000a042c2eb85db0036002c078800d0bb60f640a480c3000a00540b48011001e10a400387b31132059c1c189570de601e411f84f70129001e21481690bc22bac29987310e7a1cec39f86710dea001c3cf800900f1001e21484d10bc202fc0b38b2109ea2c24072891316962e842d7801f000e1da422a86af0cd2155c1a8812c801f231c44582630f49003600580f1000a042c2eb85db0036002c07885db07b205240598011000a2bcc006800f0852002c58687850e6e064436c807505d62912008c031001603c4002810b0bae176c008801b94da136c02283370a22034a008c00b01e2175c21280b30686003400784270022049c3cf80cf0f21004614680bd011d0036006800a801f02c40dd400d800a030c3d280bd1185002e00582ab00462184478800b002205a4018889700361fd443f87870bc2003408d86f702f6007403e82b7059e003c4768533047e13dc4c48aaf15821cc41bb837b0aca1a9439f80db130a11440a0400f8022002c08d801d04ae1bdc08580f50722026402080a9026d003647885e1004621840058169006200144628433112e1fd443f87870f6202fc1ef800f11da14cc11f84f713121a2427a8a17001a2abc56085e30e6216bc1768743070e24ac352814e801f002c00881690062006c07a8581004e01fc0658059001e07542e081fd0722092c04e811500c9009e0058011000a042c54f80ad0066020a011c29b0015006e47888970016004412b81690062001446283db084e1fd443f827502162c3402487310e7a1cdc46886a50e7e192c36c80b702a201b403f80cb15da0e9407f82b7058a0b244308a6f0e82008c3d8844b0035008e1ed80bf02ce014c0608039021d002e0138023007e002c3fa800511da06244628087018e08fc0cd813510fe1e1c17f82a110c209444f286950d321a94347804d0c1e147c04b868d12fe0ffc02f8067057a0182026c011004e008c01f82190f620bfc035817b085601cc468403f810e1fd4013819b00460014462887f0f0e0244476823f05422184128803f018e10a44f288970d2a1a6c34c83db0d4a242c3478401139202dc1da83bb041216e417a8025041a082c14b852500b6048c2fb81f90386193a01fc1890045009e3b88023816a23c404380ab00221fd40cd8005118a16ac01180c70866009c4768533121a0132011c08711e202ac05a85ab00221fd40cd8897005e0014462878701720adc162822d10c201f42f08251004623b429984f7047e262455788330c36254c398837b0ad60324352873f029e018a011c011045a05ec08580f50b02092c1c885a9008204dc0118185136a104c16884df01ae09f4049803e817302d404380bb0b5502d600887f5010e23c444b80ab000a231421383db033600bc3c388b10f62178438a80b50f0a1cc439d82b7058a08b406380b90d4a1cfc37a8b4910c201f4037825101a9) (ReplayFast.packedGroup 4 0x157c58c87b311a6159c27580270056008c4aa823f00f1001e004801102d2001c2eb807909c600c42168015042600140048011000201e4061800f1602009c4674015800a006c008400f800a17f4008816906de0052003c005001200045808007004e003c3d38023002205a41318356801f00145808001001200cc003c0050012008c2fe801102d20f0c0078533098e001c1ee879e8013004400b88d1000a004400480010f6200c444b842d0bc20f843fa80531602003454f80af003a108c1fe8018801b0004008806d00fe0034065401d800a0e74000889707c21fd402980110062095c58080af172e011c06280710f9603ac1eb813308bd0026008801711a200142fe8465002200c421685e1112e1ec41f087f500a62c0400488c507fa02fc00cca0b07621f2a004c001002200c40b482d705aa0b3c50980cb153e2e5c0738047018a0164082809d01360192000c0010012015415580108013000400880090556212a004c0011102007a000c005003e00042768011115605a2000c009002200a4001817b053623b4000807f04e2032c05286b114021ca40534001801200a40018729002200a40048159000623b400c80dd16360004056844b04da0a6c0b086b10456054c1654019800623440028011000609cc54c85c902f62c041f68b4f023e))) (q (ReplayFast.packedGroup 3 0x23b2006c8d10022000414d8861112e1fd43d8887f0f0e008c0b4800d153e02bc00588c5000a17845908a8912da178c2dc839b05ea0bb4398802503261a5c2b6852b0a1d002e0008011001a2a7c0038169073a0f945cb80e7020204ac0628059029601940a14009800e00440b48581001623b2003c0070006002400b80108013001c0018005000e008c21680011602002444b826511a20014008800104ae008c2f08b01173603ec4ce800d139e0adc1638a9f0846076405780690b6900260088001000e0b3c550400780220024003800f0bae0aac3d988d3004625143e08422801f00140038009002200040b48b010c42) (q (ReplayFast.packedGroup 2 0x108c15580050002008c47887c10bad0016000800705fe109447840038002001c0088201002d00060028011000e05a403c800106de0892000c0090002001c001801280130014003801102d20024061822506de01e2004c011112e002401187b1001e00341ef842300162342007c0050fea13bc00881691156) (ReplayFast.packedGroup 0 0x44155800300020152001c001000e03dc0088003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446897 : (runProg 6 (evenMask 217) (s2446897,get4 s2446897 0) p2446897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h94 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4005 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R u37 Z2278 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4098 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1390 u92 92) u123 123),Z2484,Z3505⟩,⟨Z538,Z1735,(R (R Z2696 u84 84) u100 100),Z3778⟩,⟨(R u1 Z817 1),Z2027,(R Z2881 u64 64),Z3930⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1146 7),Z2336,(R u96 Z3303 96)⟩,⟨⟨(R u1 Z392 1),(R Z4117 u43 43),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 (R u94 Z1530 94) 96),(R u121 Z2532 121),Z3579⟩,⟨Z599,Z1843,Z2754,Z3830⟩,⟨Z878,(R u121 Z2100 121),Z2907,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2367,Z3333⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R u63 Z1572 63),(R Z2592 u122 122),Z3658⟩,⟨(R u94 Z688 94),(R u101 Z1901 101),Z2781,Z3881⟩,⟨Z917,Z2158,(R u121 Z2939 121),Z3967⟩⟩,⟨⟨⟨Z267,Z4061,Z267,Z267⟩,(R u121 Z1277 121),(R Z2433 u127 127),Z3427⟩,⟨⟨Z482,Z4154,Z482,Z482⟩,(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3727⟩,⟨Z758,(R u101 Z1939 101),Z2806,Z3906⟩,⟨(R u28 Z979 28),Z2241,(R u63 (R u57 Z3106 57) 63),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1080,(R u101 Z2307 101),(R u94 Z3188 94)⟩,⟨⟨(R u7 Z341 7),(R Z4104 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1397 28),Z2488,Z3519⟩,⟨Z546,(R Z1760 u100 100),Z2700,Z3784⟩,⟨(R u65 Z845 65),Z2031,Z2888,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1167 71),Z2342,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z424 65),Z4121,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 (R u94 Z1538 94) 96),(R Z2563 u58 58),Z3608⟩,⟨Z609,(R u37 Z1880 37),Z2760,Z3854⟩,⟨Z884,Z2117,Z2911,Z3953⟩⟩,⟨⟨⟨Z153,(R Z4047 u60 60),Z153,Z153⟩,(R u96 Z1223 96),Z2372,Z3337⟩,⟨⟨Z460,(R Z4140 u43 43),Z460,Z460⟩,(R u96 Z1585 96),Z2614,Z3668⟩,⟨(R u7 Z713 7),(R u37 Z1908 37),Z2788,Z3885⟩,⟨Z926,(R Z2168 u122 122),(R u121 Z2943 121),(R Z3972 u43 43)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4080 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1313 u30 30) u58 58),Z2437,Z3441⟩,⟨⟨Z491,(R Z4159 u60 60),Z491,Z491⟩,(R u101 (R u65 Z1704 65) 101),Z2651,Z3756⟩,⟨Z773,(R u37 (R u7 Z1971 7) 37),Z2813,(R Z3915 u100 100)⟩,⟨(R u28 Z987 28),Z2253,(R u63 (R u57 Z3117 57) 63),(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4014 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1102 u30 30),(R u101 Z2316 101),(R u63 Z3231 63)⟩,⟨⟨Z360,(R Z4108 u100 100),Z360,Z360⟩,Z1461,(R u57 Z2499 57),Z3534⟩,⟨Z573,(R Z1791 u43 43),(R u101 Z2729 101),Z3801⟩,⟨Z864,Z2057,Z2897,(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1174 71),Z2347,Z3317⟩,⟨⟨Z441,Z4125,Z441,Z441⟩,(R u96 (R u94 Z1542 94) 96),Z2568,Z3635⟩,⟨(R Z649 u69 69),(R u101 Z1889 101),Z2767,Z3873⟩,⟨Z907,Z2135,(R u57 Z2922 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z160,(R Z4053 u100 100),Z160,Z160⟩,(R u57 Z1242 57),Z2382,Z3384⟩,⟨⟨Z470,(R (R Z4144 u43 43) u60 60),Z470,Z470⟩,(R u96 Z1641 96),Z2623,Z3691⟩,⟨(R u7 Z725 7),(R u37 Z1915 37),Z2794,Z3897⟩,⟨Z956,(R Z2219 u123 123),(R u63 (R u57 Z3012 57) 63),Z3976⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1331 94),(R Z2458 u64 64),Z3458⟩,⟨⟨Z520,(R Z4165 u60 60),Z520,Z520⟩,Z1725,Z2659,Z3760⟩,⟨(R u96 Z790 96),(R u101 (R u71 Z1997 71) 101),Z2833,Z3922⟩,⟨Z1025,Z2261,(R u121 Z3136 121),(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1135 7),Z2329,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4112 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 Z1482 94),(R u121 Z2519 121),Z3568⟩,⟨(R Z595 u92 92),Z1831,(R u101 Z2742 101),Z3826⟩,⟨Z873,(R u57 Z2070 57),Z2902,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,Z2358,Z3322⟩,⟨⟨Z450,Z4129,Z450,Z450⟩,(R u63 Z1566 63),Z2586,Z3652⟩,⟨Z661,(R u101 Z1895 101),Z2771,Z3877⟩,⟨(R Z911 u84 84),(R Z2142 u58 58),(R u57 Z2926 57),Z3962⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4057 u43 43),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u121 Z1270 121),Z2409,Z3390⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R u96 (R Z1657 u92 92) 96),Z2639,Z3710⟩,⟨(R u71 Z748 71),(R u101 Z1934 101),Z2798,Z3901⟩,⟨(R Z966 u84 84),Z2223,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4093,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1378,Z2462,Z3477⟩,⟨Z526,Z1729,Z2674,Z3764⟩,⟨(R u96 Z801 96),Z2022,(R Z2858 u127 127),Z3926⟩,⟨(R Z1046 u5 5),(R Z2271 u100 100),(R u121 Z3150 121),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1073 u69 69),(R u37 Z2294 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1391 u92 92) u123 123),Z2485,Z3509⟩,⟨Z540,Z1737,(R (R Z2697 u84 84) u100 100),Z3780⟩,⟨Z833,Z2028,(R Z2884 u64 64),Z3931⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),Z2339,Z3304⟩,⟨⟨(R u1 Z396 1),Z4118,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u94 Z1531 94),Z2541,Z3582⟩,⟨Z602,Z1844,Z2755,Z3831⟩,⟨Z879,(R u121 Z2102 121),Z2908,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1201,Z2368,Z3334⟩,⟨⟨Z456,Z4136,Z456,Z456⟩,(R Z1574 u32 32),(R Z2593 u122 122),Z3661⟩,⟨(R u94 Z694 94),(R u101 (R Z1904 u69 69) 101),Z2783,Z3882⟩,⟨Z918,(R Z2164 u122 122),(R u121 Z2940 121),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4062 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1279 121),(R Z2434 u127 127),Z3430⟩,⟨⟨Z484,(R Z4155 u60 60),Z484,Z484⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3733⟩,⟨Z765,(R u101 Z1940 101),Z2807,Z3907⟩,⟨(R u28 Z981 28),(R (R Z2248 u43 43) u60 60),(R u57 Z3111 57),(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1097 u30 30),(R u101 Z2310 101),(R u94 Z3193 94)⟩,⟨⟨(R u7 Z342 7),(R Z4105 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z1402 28),(R u57 Z2490 57),Z3524⟩,⟨(R u28 Z558 28),(R Z1761 u100 100),(R u37 Z2703 37),Z3786⟩,⟨(R u65 Z847 65),Z2033,Z2889,Z3935⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1169 71),Z2343,(R u96 Z3309 96)⟩,⟨⟨(R u65 Z427 65),Z4122,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 (R u94 Z1539 94) 96),(R Z2565 u58 58),Z3613⟩,⟨(R Z621 u5 5),(R u37 Z1883 37),Z2762,Z3861⟩,⟨Z895,Z2119,(R u57 Z2919 57),Z3954⟩⟩,⟨⟨⟨Z154,Z4048,Z154,Z154⟩,(R u96 Z1228 96),Z2374,Z3339⟩,⟨⟨Z462,(R Z4141 u43 43),Z462,Z462⟩,(R Z1605 u127 127),Z2615,Z3670⟩,⟨(R u7 Z714 7),(R u37 Z1909 37),Z2790,Z3886⟩,⟨Z940,(R Z2169 u122 122),(R u121 Z2944 121),Z3973⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 Z1319 94),Z2440,Z3443⟩,⟨⟨Z493,Z4160,Z493,Z493⟩,Z1712,Z2653,Z3757⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R u63 Z2815 63),(R Z3916 u100 100)⟩,⟨(R u28 Z988 28),Z2255,(R u63 (R u57 Z3118 57) 63),(R (R Z3991 u43 43) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1107 94),(R u101 Z2317 101),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4109 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1469 u30 30),(R u57 Z2503 57),Z3545⟩,⟨Z574,(R Z1813 u100 100),(R u101 Z2732 101),Z3820⟩,⟨Z865,(R Z2058 u100 100),Z2898,Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),Z2348,Z3318⟩,⟨⟨Z444,(R Z4126 u60 60),Z444,Z444⟩,(R u94 Z1546 94),Z2570,Z3644⟩,⟨(R Z651 u69 69),(R u101 Z1890 101),Z2768,Z3874⟩,⟨Z908,(R Z2138 u58 58),(R u57 Z2923 57),Z3958⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,(R u57 Z1248 57),(R u63 Z2385 63),Z3385⟩,⟨⟨Z473,(R Z4145 u43 43),Z473,Z473⟩,(R u96 Z1642 96),Z2627,Z3696⟩,⟨(R u71 Z739 71),Z1931,Z2795,Z3898⟩,⟨Z958,(R Z2220 u123 123),(R u57 Z3014 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1338 u92 92) u122 122),(R Z2459 u64 64),Z3469⟩,⟨Z522,Z1726,Z2660,Z3761⟩,⟨(R u96 Z794 96),(R u101 (R u71 Z1999 71) 101),Z2836,(R Z3923 u43 43)⟩,⟨Z1028,Z2262,(R u121 Z3137 121),(R Z3995 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1137 7),Z2330,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 (R u94 Z1527 94) 96),(R u121 Z2523 121),Z3569⟩,⟨(R Z596 u92 92),Z1839,(R u101 Z2746 101),Z3827⟩,⟨Z875,(R u57 Z2074 57),Z2903,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,Z2359,Z3325⟩,⟨⟨Z451,(R Z4132 u43 43),Z451,Z451⟩,(R u63 Z1568 63),(R Z2588 u122 122),Z3653⟩,⟨(R Z675 u30 30),(R u101 Z1896 101),Z2772,Z3878⟩,⟨(R Z912 u84 84),(R Z2143 u58 58),(R u57 Z2927 57),Z3963⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,(R u121 Z1271 121),Z2412,Z3397⟩,⟨⟨Z479,(R Z4150 u60 60),Z479,Z479⟩,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3712⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z2799,Z3903⟩,⟨(R u28 Z972 28),Z2234,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4095,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1381,Z2471,Z3483⟩,⟨Z529,Z1731,Z2675,Z3773⟩,⟨(R u96 Z803 96),Z2023,Z2859,Z3927⟩,⟨Z1058,(R Z2274 u100 100),(R Z3155 u127 127),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2299,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z339 7),Z4100,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1392 u92 92) u123 123),Z2486,Z3512⟩,⟨Z541,Z1755,(R (R Z2698 u84 84) u100 100),Z3782⟩,⟨(R u65 Z840 65),Z2029,(R Z2885 u64 64),Z3932⟩⟩,⟨⟨⟨Z61,(R Z4026 u43 43),Z61,Z61⟩,(R u7 Z1149 7),Z2340,(R u96 Z3305 96)⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1532 94),Z2548,Z3589⟩,⟨Z605,(R u37 Z1873 37),Z2757,Z3832⟩,⟨Z880,(R u121 Z2106 121),Z2909,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1203 u32 32),Z2369,Z3335⟩,⟨⟨Z457,(R Z4137 u60 60),Z457,Z457⟩,(R u96 Z1580 96),Z2594,Z3663⟩,⟨(R u94 Z697 94),Z1905,Z2784,Z3883⟩,⟨Z921,(R Z2166 u122 122),(R u121 Z2941 121),Z3970⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4063,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1280 121),Z2435,Z3437⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3752⟩,⟨Z769,(R u101 Z1941 101),(R u63 Z2808 63),Z3908⟩,⟨Z982,Z2250,(R u57 Z3112 57),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1098 u30 30),(R u101 Z2311 101),(R u94 Z3194 94)⟩,⟨⟨(R u7 Z343 7),(R (R Z4106 u43 43) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1408 28),(R u57 Z2493 57),Z3530⟩,⟨(R u28 Z560 28),Z1765,(R u37 Z2716 37),Z3787⟩,⟨(R u65 Z851 65),Z2051,Z2890,Z3936⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1171 71),Z2345,(R u96 Z3310 96)⟩,⟨⟨Z436,Z4123,Z436,Z436⟩,(R u96 (R u94 Z1540 94) 96),(R Z2566 u58 58),Z3620⟩,⟨(R Z625 u5 5),(R u37 Z1885 37),Z2764,Z3866⟩,⟨Z897,Z2124,(R u57 Z2920 57),Z3955⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R Z1231 u84 84),Z2379,Z3372⟩,⟨⟨Z467,(R Z4142 u43 43),Z467,Z467⟩,(R u96 (R u94 Z1634 94) 96),Z2616,Z3675⟩,⟨(R u7 Z719 7),(R u37 Z1911 37),Z2791,Z3895⟩,⟨Z943,Z2205,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4087 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1320 94),Z2444,Z3445⟩,⟨⟨(R Z515 u43 43),(R Z4162 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1723,Z2654,Z3758⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1974 7) 37),(R u63 Z2817 63),Z3920⟩,⟨Z993,Z2256,(R u57 Z3123 57),(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 Z1117 94),(R u101 Z2320 101),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4110 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1470 u30 30),Z2511,Z3563⟩,⟨Z579,(R Z1814 u100 100),(R u101 Z2734 101),Z3823⟩,⟨Z866,(R Z2059 u100 100),Z2899,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2349,Z3319⟩,⟨⟨Z446,(R Z4127 u60 60),Z446,Z446⟩,(R u94 Z1551 94),Z2580,Z3645⟩,⟨Z652,(R u101 Z1891 101),Z2769,Z3875⟩,⟨Z909,(R Z2140 u58 58),(R u57 Z2924 57),(R Z3960 u84 84)⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,(R u57 Z1253 57),(R u63 Z2392 63),Z3386⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R u96 (R u94 Z1647 94) 96),Z2630,Z3707⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z2796,(R Z3899 u84 84)⟩,⟨Z961,(R Z2221 u123 123),Z3095,Z3978⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,(R Z2460 u64 64),Z3470⟩,⟨Z523,Z1727,Z2663,Z3762⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z2000 71) 101),Z2839,(R Z3924 u43 43)⟩,⟨Z1032,Z2265,(R u121 Z3138 121),(R (R Z3996 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4022 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1139 7),Z2333,Z3301⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,(R u96 (R u94 Z1528 94) 96),(R u121 Z2525 121),Z3570⟩,⟨(R Z597 u92 92),Z1841,Z2748,Z3828⟩,⟨Z876,(R u121 Z2093 121),Z2904,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,Z2361,Z3327⟩,⟨⟨Z452,Z4133,Z452,Z452⟩,(R u63 Z1569 63),(R Z2589 u122 122),Z3654⟩,⟨(R Z677 u30 30),(R u101 Z1898 101),Z2773,Z3879⟩,⟨(R Z913 u84 84),Z2145,(R u57 Z2928 57),Z3964⟩⟩,⟨⟨⟨Z263,Z4059,Z263,Z263⟩,(R u121 Z1274 121),Z2415,Z3412⟩,⟨⟨Z480,Z4151,Z480,Z480⟩,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3713⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z2803,Z3904⟩,⟨(R u28 Z975 28),Z2236,(R (R Z3104 u92 92) u122 122),(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z334,Z4096,Z334,Z334⟩,Z1384,Z2476,Z3500⟩,⟨Z531,Z1732,Z2678,Z3775⟩,⟨(R u96 Z804 96),Z2025,Z2862,Z3928⟩,⟨Z1060,(R Z2275 u100 100),Z3158,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4009 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,(R u101 Z2304 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4103 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1396 28),Z2487,Z3515⟩,⟨Z545,Z1758,(R (R Z2699 u84 84) u100 100),Z3783⟩,⟨(R u65 Z843 65),Z2030,Z2887,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1161 71),Z2341,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z415 65),Z4120,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 (R u94 Z1537 94) 96),(R Z2562 u58 58),Z3596⟩,⟨Z606,(R u37 Z1879 37),Z2758,Z3833⟩,⟨Z882,(R u121 Z2109 121),Z2910,(R Z3952 u43 43)⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u96 Z1217 96),Z2370,Z3336⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R u96 Z1584 96),Z2613,Z3665⟩,⟨Z700,(R u37 Z1906 37),Z2786,Z3884⟩,⟨Z924,(R Z2167 u122 122),(R u121 Z2942 121),Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4079 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1288,Z2436,Z3439⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u101 (R u65 Z1703 65) 101),Z2650,Z3754⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),(R u63 Z2811 63),Z3914⟩,⟨(R u28 Z985 28),Z2252,(R u63 (R u57 Z3116 57) 63),(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1101 u30 30),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z344 7),(R Z4107 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u28 Z1419 28) u32 32) u60 60),(R u57 Z2497 57),Z3531⟩,⟨Z568,(R Z1787 u43 43),Z2722,Z3789⟩,⟨Z859,Z2052,Z2891,Z3939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4031 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),Z2346,(R Z3311 u127 127)⟩,⟨⟨Z440,Z4124,Z440,Z440⟩,(R u96 (R u94 Z1541 94) 96),(R Z2567 u58 58),Z3632⟩,⟨Z638,(R u37 (R Z1888 u5 5) 37),Z2766,Z3868⟩,⟨Z899,Z2126,(R u57 Z2921 57),Z3956⟩⟩,⟨⟨⟨Z157,Z4052,Z157,Z157⟩,(R u57 Z1239 57),Z2380,Z3382⟩,⟨⟨Z469,(R Z4143 u43 43),Z469,Z469⟩,(R u96 (R u94 Z1636 94) 96),Z2619,Z3677⟩,⟨(R u7 Z720 7),(R u37 Z1912 37),Z2792,Z3896⟩,⟨Z954,(R Z2217 u123 123),(R u63 (R u57 Z3010 57) 63),Z3975⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4088 u43 43),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1322,(R Z2456 u64 64),Z3456⟩,⟨⟨(R Z519 u43 43),Z4163,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1724,Z2657,Z3759⟩,⟨(R Z783 u32 32),(R u101 (R u71 Z1988 71) 101),Z2829,Z3921⟩,⟨Z1023,Z2259,(R u57 Z3124 57),(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,Z1125,(R u101 Z2322 101),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4111 u60 60) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1472 u30 30),(R u121 Z2516 121),Z3566⟩,⟨(R Z593 u92 92),Z1822,(R u101 Z2740 101),Z3825⟩,⟨Z868,Z2064,Z2901,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4038 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1183,Z2356,Z3321⟩,⟨⟨Z447,Z4128,Z447,Z447⟩,Z1553,Z2583,Z3651⟩,⟨Z657,(R u101 Z1892 101),Z2770,Z3876⟩,⟨Z910,(R Z2141 u58 58),(R u57 Z2925 57),Z3961⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4056,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u121 Z1265 121),(R Z2404 u43 43),Z3388⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,(R u96 (R u94 Z1648 94) 96),Z2636,Z3708⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z2797,(R Z3900 u84 84)⟩,⟨(R Z964 u84 84),(R Z2222 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4092,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1367,(R Z2461 u64 64),Z3471⟩,⟨Z525,Z1728,Z2666,Z3763⟩,⟨(R u96 Z800 96),Z2011,(R Z2856 u127 127),Z3925⟩,⟨Z1038,Z2268,(R u121 Z3149 121),(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1145 7),Z2335,Z3302⟩,⟨⟨Z387,(R Z4116 u43 43),Z387,Z387⟩,(R u96 (R u94 Z1529 94) 96),(R u121 Z2529 121),Z3572⟩,⟨(R Z598 u92 92),Z1842,Z2753,Z3829⟩,⟨Z877,(R u121 Z2096 121),Z2906,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,Z2366,Z3328⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,(R u63 Z1571 63),(R Z2591 u122 122),Z3656⟩,⟨(R Z678 u30 30),(R u101 Z1899 101),Z2780,Z3880⟩,⟨(R Z916 u84 84),Z2150,(R (R u57 Z2929 57) u58 58),Z3966⟩⟩,⟨⟨⟨Z264,Z4060,Z264,Z264⟩,(R u121 Z1276 121),(R Z2432 u127 127),Z3424⟩,⟨⟨Z481,Z4153,Z481,Z481⟩,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123),Z3715⟩,⟨Z754,(R u101 Z1938 101),Z2804,Z3905⟩,⟨Z977,Z2238,Z3105,(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4097 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1389 u92 92) u123 123),Z2482,Z3501⟩,⟨Z535,Z1734,Z2684,Z3776⟩,⟨Z811,Z2026,(R Z2880 u64 64),Z3929⟩,⟨(R Z1070 u69 69),Z2276,(R (R Z3179 u58 58) u64 64),Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446897 ok2446897)
