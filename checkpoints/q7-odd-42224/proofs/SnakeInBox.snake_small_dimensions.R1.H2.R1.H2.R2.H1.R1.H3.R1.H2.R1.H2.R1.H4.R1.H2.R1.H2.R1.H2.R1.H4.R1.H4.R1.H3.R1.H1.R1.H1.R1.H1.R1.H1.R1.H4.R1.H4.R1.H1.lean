import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 3959840803) (lf 1024123) (lf 286725)) (node (lf 86321931657363) (lf 16979959965) (lf 3391789) (lf 86321931657363)) (node (lf 14966579351) (lf 12544200349672429731860) (lf 3408241) (lf 14966579351)) (node (lf 100617059377319) (lf 15369789603) (lf 125355869110316) (lf 100617059377319))) (node (node (lf 1122313) (lf 1499191) (lf 208915598770268) (lf 1122313)) (node (lf 1677910035) (lf 106115691372703) (lf 3326265) (lf 1677910035)) (node (lf 88521223381137) (lf 15101272277) (lf 3441021) (lf 88521223381137)) (node (lf 1044931881915941000) (lf 15638241449) (lf 138550679928886) (lf 1044931881915941000))) (node (node (lf 1187857) (lf 31339772813337) (lf 3252619) (lf 1187857)) (node (lf 119307817394327) (lf 1153027620231053472) (lf 3375445) (lf 119307817394327)) (node (lf 29140078338083) (lf 68725718556701) (lf 102264782405656) (lf 29140078338083)) (node (lf 8707655931444491223180) (lf 139104127639781) (lf 125358553464916) (lf 8707655931444491223180))) (node (node (lf 10134659219) (lf 16980123835) (lf 3375385) (lf 10134659219)) (node (lf 981886983952621714) (lf 14832738501) (lf 3375461) (lf 981886983952621714)) (node (lf 95119098552453) (lf 1843297) (lf 138548935098396) (lf 95119098552453)) (node (lf 35737416572945) (lf 2023603) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 1335443) (lf 12148170915) (lf 1007723) (lf 1335443)) (node (lf 117110136283283) (lf 35738356244527) (lf 3375413) (lf 117110136283283)) (node (lf 53330676293663) (lf 990910679573217476) (lf 3539313) (lf 53330676293663)) (node (lf 26940786663461) (lf 128108474425541) (lf 105565196386356) (lf 26940786663461))) (node (node (lf 92919001325701) (lf 11437260579666835849238) (lf 25636585566) (lf 92919001325701)) (node (lf 100615582834835) (lf 1581121) (lf 3375425) (lf 100615582834835)) (node (lf 8265006124671624773776) (lf 6376104027) (lf 3359103) (lf 8265006124671624773776)) (node (lf 58827831877675) (lf 1941613) (lf 125356808634426) (lf 58827831877675))) (node (node (lf 5436219409) (lf 35737953542169) (lf 3482023) (lf 5436219409)) (node (lf 7969714099905612644488) (lf 125358554316997) (lf 3539285) (lf 7969714099905612644488)) (node (lf 24741763391493) (lf 139103053766869) (lf 123155503644696) (lf 24741763391493)) (node (lf 11879702695) (lf 202317388120112) (lf 138553766936676) (lf 11879702695))) (node (node (lf 15944596496403) (lf 12550774941) (lf 3277083) (lf 15944596496403)) (node (lf 10478164982626875768844) (lf 6510223377) (lf 3506533) (lf 10478164982626875768844)) (node (lf 125905424130181) (lf 12986944728738600452128) (lf 105564391079976) (lf 125905424130181)) (node (lf 97318524526761) (lf 1859763) (lf 97318524526761) (lf 97318524526761)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 16980598971) (lf 2483200005)) (node (lf 99516071190661) (lf 4362592311) (lf 3506485) (lf 99516071190661)) (node (lf 53330676293661) (lf 990910679573102740) (lf 3539315) (lf 53330676293661)) (node (lf 92919941079177) (lf 1062977070777794724) (lf 125356405981236) (lf 92919941079177))) (node (node (lf 24740957921293) (lf 855784546461073558) (lf 17249050849) (lf 24740957921293)) (node (lf 1253401) (lf 11806208975238511067168) (lf 3547567) (lf 1253401)) (node (lf 3422904355) (lf 51133398294557) (lf 3473791) (lf 3422904355)) (node (lf 102816082649251) (lf 68726792478765) (lf 123158187999296) (lf 102816082649251))) (node (node (lf 11879456905) (lf 11585104751532957909034) (lf 3162383) (lf 11879456905)) (node (lf 972865490711117960) (lf 181426532859980) (lf 3539287) (lf 972865490711117960)) (node (lf 29140078338053) (lf 121510330736797) (lf 94568469331996) (lf 29140078338053)) (node (lf 12819226791) (lf 1007699) (lf 12819226791) (lf 12819226791))) (node (node (lf 29139004497941) (lf 12953493661) (lf 3227943) (lf 29139004497941)) (node (lf 4228128799) (lf 696403) (lf 3457383) (lf 4228128799)) (node (lf 1368103) (lf 9445746397716005191840) (lf 125355600674856) (lf 1368103)) (node (lf 106114751733905) (lf 17249001689) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 11074183301) (lf 11363446580124630417428) (lf 1711436586065690716) (lf 11074183301)) (node (lf 117108525670533) (lf 4228341807) (lf 3424567) (lf 117108525670533)) (node (lf 53330676293649) (lf 6510288981) (lf 3219847) (lf 53330676293649)) (node (lf 792726454291169416) (lf 860261) (lf 1490998) (lf 792726454291169416))) (node (node (lf 148437157003280) (lf 1107989974220062870) (lf 3162371) (lf 148437157003280)) (node (lf 84628054252200188107194376) (lf 11806208975238511067168) (lf 3260747) (lf 84628054252200188107194376)) (node (lf 8338730055520019054755) (lf 53332555702301) (lf 92369177608216) (lf 8338730055520019054755)) (node (lf 11068262641749675245580) (lf 8389500973) (lf 1835104) (lf 11068262641749675245580))) (node (node (lf 1543675923) (lf 9224227823600260169882) (lf 3293455) (lf 1543675923)) (node (lf 50029725442067) (lf 7315529805) (lf 3408225) (lf 50029725442067)) (node (lf 99517145063587) (lf 6510338079) (lf 1277980) (lf 99517145063587)) (node (lf 35737416605737) (lf 1666398938913718322) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 29139004465157) (lf 16980123805) (lf 3457321) (lf 29139004465157)) (node (lf 10805829783) (lf 14698586323) (lf 3441003) (lf 10805829783)) (node (lf 3691323431) (lf 6778806307) (lf 102266124582956) (lf 3691323431)) (node (lf 3959857203) (lf 17181884648) (lf 3959857203) (lf 3959857203))))) (node (node (node (node (lf 141839281831940) (lf 3959840787) (lf 8389615723) (lf 141839281831940)) (node (lf 99516071190675) (lf 1135012671697354924) (lf 3457325) (lf 99516071190675)) (node (lf 1318945) (lf 12544200348022960848916) (lf 3441009) (lf 1318945)) (node (lf 95668787273890) (lf 128658163130530) (lf 138550008840236) (lf 95668787273890))) (node (node (lf 22541666164741) (lf 11437260579666835947558) (lf 17249050845) (lf 22541666164741)) (node (lf 2080579607) (lf 105015911309487) (lf 3359035) (lf 2080579607)) (node (lf 106113677893785) (lf 123709622493337) (lf 3473789) (lf 106113677893785)) (node (lf 1400875) (lf 15638233256) (lf 105565599039546) (lf 1400875))) (node (node (lf 2214731785) (lf 35737953558569) (lf 3285391) (lf 2214731785)) (node (lf 119307280507017) (lf 55531042086981) (lf 3391829) (lf 119307280507017)) (node (lf 55528357404707) (lf 68725718491165) (lf 105563317338136) (lf 55528357404707)) (node (lf 3288719403) (lf 139104127590605) (lf 138552693194836) (lf 3288719403))) (node (node (lf 10403111059) (lf 12550840493) (lf 3408153) (lf 10403111059)) (node (lf 1286173) (lf 15906480325) (lf 3391845) (lf 1286173)) (node (lf 125905692598437) (lf 53332690051105) (lf 94569274638376) (lf 125905692598437)) (node (lf 4362477609) (lf 2056403) (lf 4362477609) (lf 4362477609)))) (node (node (node (lf 10872832132) (lf 12148170899) (lf 1007707) (lf 10872832132)) (node (lf 86321931657349) (lf 35738356244511) (lf 3391797) (lf 86321931657349)) (node (lf 35736342732825) (lf 990910679573217428) (lf 3359091) (lf 35736342732825)) (node (lf 89464347826477860678582308) (lf 128108474179749) (lf 1474612) (lf 89464347826477860678582308))) (node (node (lf 92919001391241) (lf 105015642841255) (lf 25636585534) (lf 92919001391241)) (node (lf 100615985504407) (lf 35738356228145) (lf 3408193) (lf 100615985504407)) (node (lf 1335331) (lf 1810525) (lf 3383707) (lf 1335331)) (node (lf 10994520702001000833058) (lf 8389501035) (lf 138550948364346) (lf 10994520702001000833058))) (node (node (lf 9731940489) (lf 31339638497305) (lf 3514795) (lf 9731940489)) (node (lf 972865490711134356) (lf 116561924366468) (lf 3359063) (lf 972865490711134356)) (node (lf 55528357437477) (lf 121510733455517) (lf 125354526933016) (lf 55528357437477)) (node (lf 12819243183) (lf 202317387923504) (lf 12819243183) (lf 12819243183))) (node (node (lf 29138736029715) (lf 16980074669) (lf 3522845) (lf 29138736029715)) (node (lf 8117288054694580748428) (lf 1513262256791060496) (lf 3359079) (lf 8117288054694580748428)) (node (lf 99517413499013) (lf 12986944727638820388896) (lf 1376296) (lf 99517413499013)) (node (lf 106114751783081) (lf 1728691) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 16846250171) (lf 4630814725)) (node (lf 117108257235077) (lf 4362592303) (lf 3522869) (lf 117108257235077)) (node (lf 35736342700049) (lf 1540282755513466902) (lf 3252619) (lf 35736342700049)) (node (lf 128104984289447) (lf 6644359207) (lf 138550545711156) (lf 128104984289447))) (node (node (lf 24740957888517) (lf 1107989974220161190) (lf 17249050817) (lf 24740957888517)) (node (lf 84626873552489231146975240) (lf 1441187619047669808) (lf 3162443) (lf 84626873552489231146975240)) (node (lf 87650737709102135901454371) (lf 68725718605853) (lf 3506559) (lf 87650737709102135901454371)) (node (lf 1053937981860438178) (lf 8389501029) (lf 125357211287616) (lf 1053937981860438178))) (node (node (lf 14026940553) (lf 11585104751532957909018) (lf 3211535) (lf 14026940553)) (node (lf 1269787) (lf 1794253) (lf 3277149) (lf 1269787)) (node (lf 55528894341157) (lf 139103053717661) (lf 98966515908636) (lf 55528894341157)) (node (lf 1450033) (lf 1007667) (lf 1450033) (lf 1450033))) (node (node (lf 46731190542357) (lf 16980123829) (lf 3375401) (lf 46731190542357)) (node (lf 6375612447) (lf 6107603027) (lf 3506535) (lf 6375612447)) (node (lf 30239321546787) (lf 9445746397715736690848) (lf 138549740404776) (lf 30239321546787)) (node (lf 864788446912544912) (lf 16577798361) (lf 864788446912544912) (lf 864788446912544912)))) (node (node (node (lf 13221666949) (lf 1387137825643986964) (lf 208915598884972) (lf 13221666949)) (node (lf 117110136348821) (lf 4228341791) (lf 3473719) (lf 117110136348821)) (node (lf 87046200935750735069642768) (lf 5973385241) (lf 3375485) (lf 87046200935750735069642768)) (node (lf 1044931881915957412) (lf 7047258153) (lf 116560447045686) (lf 1044931881915957412))) (node (node (lf 1302673) (lf 9076653868811560468630) (lf 3187075) (lf 1302673)) (node (lf 84122774184073) (lf 1441187618644951072) (lf 3342667) (lf 84122774184073)) (node (lf 1351717) (lf 68725987057693) (lf 94568200896536) (lf 1351717)) (node (lf 11068532859376786292772) (lf 68726792429645) (lf 1867876) (lf 11068532859376786292772))) (node (node (lf 3422724115) (lf 12953542837) (lf 3326223) (lf 3422724115)) (node (lf 10404368998033204142098) (lf 7315628109) (lf 3490145) (lf 10404368998033204142098)) (node (lf 99517413499043) (lf 778331) (lf 116558702215196) (lf 99517413499043)) (node (lf 3288703017) (lf 2056439) (lf 3288703017) (lf 3288703017))) (node (node (lf 46732801187861) (lf 12148121757) (lf 3195179) (lf 46732801187861)) (node (lf 12819112095) (lf 14295916691) (lf 3195245) (lf 12819112095)) (node (lf 10846928735012546469922) (lf 876643) (lf 1409068) (lf 10846928735012546469922)) (node (lf 3557187619) (lf 17181884632) (lf 3557187619) (lf 3557187619))))) (node (node (node (node (lf 1204357) (lf 12282405043) (lf 8389615707) (lf 1204357)) (node (lf 117108257235091) (lf 1135012671697289372) (lf 3522861) (lf 117108257235091)) (node (lf 35736342749213) (lf 119311307415701) (lf 3457393) (lf 35736342749213)) (node (lf 100067236438178) (lf 1876069) (lf 100067638165556) (lf 100067236438178))) (node (node (lf 22541666230281) (lf 11437260579666835947542) (lf 1153060609606910172) (lf 22541666230281)) (node (lf 3691192343) (lf 105015911309471) (lf 3522875) (lf 3691192343)) (node (lf 106113677861009) (lf 14564368537) (lf 3506557) (lf 106113677861009)) (node (lf 32438613270563) (lf 7315742763) (lf 1523770) (lf 32438613270563))) (node (node (lf 3288604689) (lf 35737953558553) (lf 3350935) (lf 3288604689)) (node (lf 88520954912905) (lf 125908377247941) (lf 3424597) (lf 88520954912905)) (node (lf 55528894275619) (lf 105180088500219139439820828) (lf 1245208) (lf 55528894275619)) (node (lf 3288719399) (lf 139104127590573) (lf 125359358771296) (lf 3288719399))) (node (node (lf 7748434236364146507923) (lf 12550840477) (lf 3424537) (lf 7748434236364146507923)) (node (lf 51129505521691) (lf 13758931085) (lf 3424613) (lf 51129505521691)) (node (lf 99517145063557) (lf 53332690018385) (lf 98967321215016) (lf 99517145063557)) (node (lf 4362477585) (lf 2056371) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 2483101701) (lf 12550856883) (lf 1007675) (lf 2483101701)) (node (lf 99516339658901) (lf 4362592315) (lf 3424565) (lf 99516339658901)) (node (lf 53328528777241) (lf 972894631594852500) (lf 3391859) (lf 53328528777241)) (node (lf 89464347826477860678582280) (lf 1062977070778040484) (lf 116560312827956) (lf 89464347826477860678582280))) (node (node (lf 83572548509828) (lf 100617327796375) (lf 210014908956734) (lf 83572548509828)) (node (lf 86871620378770) (lf 35738356228129) (lf 3440961) (lf 86871620378770)) (node (lf 2617548835) (lf 68725987057755) (lf 3408255) (lf 2617548835)) (node (lf 10994736874783114616866) (lf 7315742765) (lf 1572928) (lf 10994736874783114616866))) (node (node (lf 10805715085) (lf 35737953443865) (lf 3547567) (lf 10805715085)) (node (lf 972861642219094152) (lf 125358017388676) (lf 3424599) (lf 972861642219094152)) (node (lf 29139809902597) (lf 139103322218709) (lf 138548666662936) (lf 29139809902597)) (node (lf 11745452199) (lf 202317119488048) (lf 11745452199) (lf 11745452199))) (node (node (lf 29139004465171) (lf 16980074653) (lf 3178785) (lf 29139004465171)) (node (lf 2214846491) (lf 14027423888) (lf 3408231) (lf 2214846491)) (node (lf 125906229502117) (lf 141302345474209) (lf 116559507521576) (lf 125906229502117)) (node (lf 106114751766697) (lf 1126035161941164210) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 1387139475112869924) (lf 16846119099) (lf 10000343173)) (node (lf 117110136316053) (lf 4362592287) (lf 3359031) (lf 117110136316053)) (node (lf 53328528744465) (lf 1540279456575832086) (lf 3449251) (lf 53328528744465)) (node (lf 128104447402121) (lf 196819561496614) (lf 102266795671606) (lf 128104447402121))) (node (node (lf 42334217805837) (lf 1107989974220161174) (lf 17248821441) (lf 42334217805837)) (node (lf 84628054252200188107210772) (lf 1441187619047669792) (lf 3195211) (lf 84628054252200188107210772)) (node (lf 11208532131) (lf 68725987057749) (lf 3539327) (lf 11208532131)) (node (lf 1053944579064422562) (lf 7315693613) (lf 138551351017536) (lf 1053944579064422562))) (node (node (lf 11879587985) (lf 12819325099) (lf 3244303) (lf 11879587985)) (node (lf 32437673631771) (lf 1925325) (lf 3318163) (lf 32437673631771)) (node (lf 55528894275589) (lf 1826911) (lf 100066027552796) (lf 55528894275589)) (node (lf 35737416622121) (lf 811059) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 29138736029701) (lf 12953428125) (lf 3408169) (lf 29138736029701)) (node (lf 6375596059) (lf 5704933395) (lf 3539303) (lf 6375596059)) (node (lf 2751782947) (lf 9445746396616225063072) (lf 98967589650476) (lf 2751782947)) (node (lf 1466419) (lf 17248887001) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13221798021) (lf 1387139475112755220) (lf 208915598884956) (lf 13221798021)) (node (lf 117110136283269) (lf 106115691405495) (lf 3506487) (lf 117110136283269)) (node (lf 88521357631641) (lf 6510288921) (lf 3391869) (lf 88521357631641)) (node (lf 1044928033423917192) (lf 860201) (lf 123157516910646) (lf 1044928033423917192))) (node (node (lf 1433745) (lf 35737953558581) (lf 3195139) (lf 1433745)) (node (lf 119307280507029) (lf 12953575601) (lf 3178833) (lf 119307280507029)) (node (lf 24741763391523) (lf 68725718556749) (lf 98966247473176) (lf 24741763391523)) (node (lf 11068532859376786243596) (lf 68726792429613) (lf 2064508) (lf 11068532859376786243596))) (node (node (lf 3422773267) (lf 12953542829) (lf 3522835) (lf 3422773267)) (node (lf 87421711769747) (lf 14027432133) (lf 3514795) (lf 87421711769747)) (node (lf 125906229436579) (lf 778271) (lf 123155772080156) (lf 125906229436579)) (node (lf 4362477613) (lf 2023651) (lf 4362477613) (lf 4362477613))) (node (node (lf 46732801122309) (lf 16980025517) (lf 3244331) (lf 46732801122309)) (node (lf 10671579287) (lf 119860996235410) (lf 3285391) (lf 10671579287)) (node (lf 96218610196643) (lf 811043) (lf 116559775957036) (lf 96218610196643)) (node (lf 3557187603) (lf 16510681304) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 1335429) (lf 12550840499) (lf 8389615675) (lf 1335429)) (node (lf 99516339626131) (lf 1564735) (lf 3178801) (lf 99516339626131)) (node (lf 35736342749209) (lf 121510330671253) (lf 3482023) (lf 35736342749209)) (node (lf 1384489) (lf 13134568226422340206628) (lf 102266661453876) (lf 1384489))) (node (node (lf 92918464454789) (lf 11437233557518980268054) (lf 8255168575) (lf 92918464454789)) (node (lf 3691175955) (lf 864796144299262110) (lf 3350935) (lf 3691175955)) (node (lf 123708011454617) (lf 15101272217) (lf 3539325) (lf 123708011454617)) (node (lf 58826892337187) (lf 13355992207901063921706) (lf 123157785346106) (lf 58826892337187))) (node (node (lf 5436088337) (lf 35737953542185) (lf 3449251) (lf 5436088337)) (node (lf 720660063086346376) (lf 125908377182341) (lf 3490133) (lf 720660063086346376)) (node (lf 29140078370853) (lf 123709890978005) (lf 116558433779736) (lf 29140078370853)) (node (lf 4228243495) (lf 202317388120144) (lf 138553498501216) (lf 4228243495))) (node (node (lf 1220629) (lf 16980074677) (lf 3473689) (lf 1220629)) (node (lf 10478164982626875818004) (lf 6510223437) (lf 3457381) (lf 10478164982626875818004)) (node (lf 125906229469349) (lf 12986944728738600517664) (lf 100066832859176) (lf 125906229469349)) (node (lf 91880723694654925561987088) (lf 1859795) (lf 91880723694654925561987088) (lf 91880723694654925561987088)))) (node (node (node (lf 1409392645) (lf 12282388643) (lf 8255266875) (lf 1409392645)) (node (lf 117108525703317) (lf 35738356211759) (lf 3473717) (lf 117108525703317)) (node (lf 35736342732817) (lf 990909030104334484) (lf 3424627) (lf 35736342732817)) (node (lf 89464347826477860678565896) (lf 1044961022799544484) (lf 123157382692916) (lf 89464347826477860678565896))) (node (node (lf 92368641532036) (lf 105015642742935) (lf 25636356158) (lf 92368641532036)) (node (lf 100066162565266) (lf 35738356162593) (lf 3522881) (lf 100066162565266)) (node (lf 2885984291) (lf 68725718605909) (lf 3441023) (lf 2885984291)) (node (lf 10994736881380318601250) (lf 68726792478821) (lf 116561118134336) (lf 10994736881380318601250))) (node (node (lf 10805715081) (lf 11511025036863824265240) (lf 3383707) (lf 10805715081)) (node (lf 972865490711134344) (lf 876635) (lf 3490135) (lf 972865490711134344)) (node (lf 55528894308389) (lf 123709890928797) (lf 92369446043676) (lf 55528894308389)) (node (lf 12819226795) (lf 1007715) (lf 12819226795) (lf 12819226795))) (node (node (lf 46732801122323) (lf 12953493677) (lf 3359011) (lf 46732801122323)) (node (lf 2214846487) (lf 1728595) (lf 3424615) (lf 2214846487)) (node (lf 125906229436549) (lf 8302034753247350751392) (lf 123156577386536) (lf 125906229436549)) (node (lf 97318390276241) (lf 2023607) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 13221568645) (lf 1387139475112869908) (lf 2072701) (lf 13221568645)) (node (lf 99516339626117) (lf 4228341815) (lf 3408183) (lf 99516339626117)) (node (lf 53330676293657) (lf 1777753) (lf 3187075) (lf 53330676293657)) (node (lf 128104447385737) (lf 1908841) (lf 105565330604086) (lf 128104447385737))) (node (node (lf 918828891648401540) (lf 1107986125593821334) (lf 141304157438144) (lf 918828891648401540)) (node (lf 84628054252200188107210760) (lf 1441187619047604256) (lf 3244363) (lf 84628054252200188107210760)) (node (lf 11476983971) (lf 53332555767837) (lf 85772107743256) (lf 11476983971)) (node (lf 1417261) (lf 8389501005) (lf 1736788) (lf 1417261))) (node (node (lf 1204243) (lf 16845889723) (lf 3260687) (lf 1204243)) (node (lf 32437539397651) (lf 15705260236) (lf 3375457) (lf 32437539397651)) (node (lf 95119098552483) (lf 794719) (lf 105563585773596) (lf 95119098552483)) (node (lf 4362477615) (lf 679987) (lf 4362477615) (lf 4362477615))) (node (node (lf 46732801155093) (lf 16980123821) (lf 3424553) (lf 46732801155093)) (node (lf 6375858207) (lf 679955) (lf 3359083) (lf 6375858207)) (node (lf 3154452519) (lf 827491) (lf 100067101294636) (lf 3154452519)) (node (lf 3691421747) (lf 140753999036632) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 7231862348606289805445) (lf 99517749035156) (lf 1711436586065690716) (lf 7231862348606289805445)) (node (lf 1237015) (lf 106115691372719) (lf 3522871) (lf 1237015)) (node (lf 106113677910169) (lf 53332287332377) (lf 3416479) (lf 106113677910169)) (node (lf 1044931881915957384) (lf 7047258153) (lf 125356540198966) (lf 1044931881915957384))) (node (node (lf 11678236816) (lf 31339772813353) (lf 3227907) (lf 11678236816)) (node (lf 88520954929289) (lf 141300197744817) (lf 3342673) (lf 88520954929289)) (node (lf 29139809902627) (lf 51132995575837) (lf 100065759117336) (lf 29139809902627)) (node (lf 15906250925) (lf 110016824868412175078228012) (lf 123159530176596) (lf 15906250925))) (node (node (lf 82814444134824463330082835) (lf 12953542813) (lf 3178773) (lf 82814444134824463330082835)) (node (lf 981871590655615122) (lf 14832771277) (lf 3539297) (lf 981871590655615122)) (node (lf 99517413531813) (lf 14967062686) (lf 125354795368476) (lf 99517413531813)) (node (lf 3288702993) (lf 2023635) (lf 3288702993) (lf 3288702993))) (node (node (lf 83418980732527781374738436) (lf 16980025501) (lf 3309867) (lf 83418980732527781374738436)) (node (lf 12819095703) (lf 1744981) (lf 3375473) (lf 12819095703)) (node (lf 100616656707747) (lf 15772459235) (lf 123156845821996) (lf 100616656707747)) (node (lf 3959873587) (lf 17181769944) (lf 3959873587) (lf 3959873587))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9f42b146cf84fe153a366c28d0d4d1b2e206845a8d931aac2fa82b48d8f0bc422e46c5881a1b0e1ab84288d831a9c304c60907911afe146852a8cf30a3433c423b82e2027c11d46bd8b321aee1f783f88d7317942e684ab0d6f0a3415a46b58952180c21746b3828e1902358c293052a1152357c3c307820b5a356c4a90c061aae206828d089d1a8e0f186a28d53045c085855c83a307440c146a7881a10aa352c1e3081a0a3421585f5049a0aca351c28d05651876206828d0c391a86206828d0d3f078c30e437d89c614041e441a5881a1a6a08ac07709f502e60128115017104ce0d2837d026513ee05284fa8d3b07fc2068639093214bc227469b8bf610aa34cc077042d1a5e0f182b88cff07fc31c452b83b20aca28fc603085514662de85158b5a144e139858a8a230c642a4450f8cfe0aca286c4470171141e07e8063015d14160eb83ab0c2913ee0fb84dd042e173424b44f983f607f421f44dd83ee089226ac1f70445129e1ab80c48943129c250403989aa00e2238c51308e112d628c84b48007146400144b18a3213ea02fc4b100bd1216258848488df1454237445d8a3e1172267c4dd099d13de283850489e3141c27844598a561162099c52b02650f6628883d888df143c1ec445d8a1a0f621d3c4f9074d116627b83a6826711bc099405f88ba017a01cc4590071115622a80388d0b0c6c34241b9841a06e232ac1ff0ca91a1617880a50625115e22b8038891b0d04246443d83fa07ec0a6843e800710f40014027804e0662252c4b10949128e29584a28c630154318445b8a56116a23cc479042d145e20e84c7043911b6342841c86b70d741ad861488a300e4228851708d9123603d848c89fb100420e445789fa115a235c1f70ce9086610c846b03151a1e1788686854308d411980ab0c910a7e150829f007d1a560fb85e88c5307c4314466185e20c52246c217091a198420e40c5880210b2027c04f002a0314016469389d6146a2f9c217097717cc18042d189760b42348c43707f5089e0fb82268d1f0f7c184468d86a60c2a317c237046a0744317468b8462064410f44e7843e0fac186441f87a60f5420f84e7070d1a26124821c88f30f5c180446b88d611e2343c41f0d0b195c180461382fe184a31cc0a50449121e1d0838e83cf079c243803889cf18e427344658a2a1192229c45300711a0e31583868917122c05c4681850e0b0233fc4ad093219d2224c44908f119f601c84bd0a2e114233dc43307f111de28a8476896f12dc168467982160ad233bc31f022e02d2070c06301c1176e143823289a70c9c1fd40bf817e066225cc17f046505260a4818e8887134c16884430971038607e80e0856302d415884478bb61192171c48d091e111c224852109ce107c1e78386859719b40b4819d071a0e3c1718017059519d60bc82228ce70e1c1e7841a8ce30f4c30e40df87da096417c80fd01bd178608b85e1083519be03b821c899714ac265445f824a07c41604439874205a40ce407f800601fc21c851708bd19b60b482c7071d19ae14882b28967024c186443b887612cc168466986ae10ba333c1f9042919961bb83868cc7100420d46618a2a148219cc291073a0ce232fc2f1062519761bb83948cb71034128465987a610b232bc521098b14542624655852e0892329c3d308391946179832f060512d625a82d08a53059c10f444f86ae10b21d2c3ef046906f61ab844f0a5210b20dcc181054608c20d7c1b9037a0e940d7464f8c06146a326c19f026a0682325c29d046919260c0803e8c8f0c9404780cc8c8b0fbc1fe46438c4a0aea1e2c3c50719190615d863f8c4a087231ec2e305c21092310c3270c4118ee20083bd0835120e0de8483083518e628385228c6f05fc10782368c5718ac273462d830218b414f863587c208e2319c17f041e08c2318c1cb0c5f03ec01f462d853e08c2315c21b08d71124247444d889a11aa241c5230a0e120a314c1eb007d138e28f84e28c4f0be418544818a3e1202312c5cd095511ee28c847a8c47162c0b385ba8c4310c41ff44e58a2a139230fc2730b79187630382b28c370fbc1fd461987420ffa30bc5f5056d135e30184d68c2b00e416884530a3212d2309c233046e03fc056461187c2087a1a7c34f0615183e190834d061517862f082ba89b7137426d438b87ea0e2c186460d864a0ff228ec3670a3a147c26c460b889214141e446098c0613fa303c42b0beb17d429444ef8a2a13ba24fc44d093d181619b811106cd180e29585288c03082400545ff86ae0d9a2fec10b057517ee29784998a2a12622fcc3130bef14bc266c515099917d629584a889271134249448b8916147c231450b87b21074285852b0a3517ce22584908be3021417d830a8bdf0e3c2f5838c8bdb0d0420e45eb85c60b2a22dc50b07b1111601c844508b517a60a382148bcf053c10a44c78ba21482225c44b098d17960fc82168bc70bc418045e18956177e28f851c8bbb0c941fd44eb8a5613aa24ac52b0929176e28a84ac8883000c01c843d0a32114a21fc003088210fa2ecc50709cd175e0fb8216895f113425744c38a3e130a2eac00305a210fc28984b68ba70d3421245d1888e12322e7c4070835173628f848a890f114428b848686d705640b2800a867305e4121839507aa088a173c2e706720daa2e5c1dd0565) (q (ReplayFast.packedGroup 6 0x87a2fec325000a0fbc1ef809300521c2407c80ae8bd7029418e86f6897300ec01580af019d0e9e19a84ba85bb09342fe429d85ba0bb20cec29d041a08ca013c161004d0146028802d03390a8e1068181054608ca0dac1b5038315ac125858a836b0e9c1f786e50b1606d42de867b074216ec13c855900e207042708305072309dc2bd430582a60ed438f41c187de19ec1d085bb09d6180c32e866902e20a1c1f7867b074216ec1bb8397046607d413b857b02a60ed434141b588020fbc05884b90f160ea41d983b90b7615ec1d081ed02c61c840d0838d0722060400b802d06fe012c0e0825d036907261d086190e6a059c37983dd002a0e3c1c683050bd500560038015003206160d081c90309193e32786a68f1f0ecc3b3466d851a18ae13385a48973002425c40ff846e03fc11943a78b3209042c541a983520e9a1a8c3b502a618ac38f434b85f60dac1f5821e813319b4163809906fe0d441a582d685c3177c1958420859b0c3418582e10599021e1058087043d1dc62d68245848a1662372c5ad0492162a309c3b30dca1dc225cc20f0c250c3e10784b8813319b404c83e7061d1e362c782490b611e2e3938662815b0ee4331406380c602b23b9c7730b191e261d983990eaa0f2414384ff046613ac0b8865c8e4b10041dc87248f0f09b42d2430182220cdc180477b84fe1dec08885368eab10041d987548f0b0bc4236478387321b9a3c0c1f3034111b6039834108d91dfe206828d0efb181c15b477b84ce1694355828d0c2d11be0ff846e8eef0ab428e471585e20d5c3bb81710e291de62d781dd0af91cce1d987330ee11dde32e84f309de027c2978235050e19a23bac5df08311dce12485ae8d2710041ab86928ee30ecc38fc3770e3d0c0618083668a230ecc20085108edf0d5c3b6c33709ad1c061dc85768a23144420c46938676043428e44f386ae197427984ef099e14bc38083128a23146c275865c855f0ecc0e1c6930cb904be097831b063a16fa097c5110a8d03f608c82af04a204bc0e18440815b03f405643658a4613dc28d860307320f1c1b284288ed700bc06747698196005406747678802198c305851b0556147a2b4c7670ad2092429c4767848e092c2a147658b2e15a411e85668b2f091c11f85968ec715b418c856e8d3b15ac12385ac83370d0434e4051833601440ce476180f601c42a3475f82220d5c200833b0a391d7612482b48c6b078c12382b2846318d4118440587a210a211cc577028e159a0f8c1f103d60a7c01f80ab04710cce19984048eb702ac06740f981a203e4066475988e21152201c14502aa13e4001806d80da085a1d8c4030762106a3abc11705751d561cc86088ea70cd418f84ba8ea3146c331474f83ee100434d86388a0b07941db85048e7b085c39e841c869f0bec1a7474d822e0c7c19a836689af10b426b83668e970cbc30a46098c1210aa287c24303ee143a24cc1f7048612bc249849f09320aca3a4c08f06211d1e39384188e331c64215474587420ff23a1c123011e032a202c40508390b6e20e841b05b60cb425b44998446062410a4363880207dc24c82230312085424485d10c0614841b144998802125c24c85df0a5e0d8e20e836301891d0614882430a1e078c338473f87de177239ec06706560c2a344c689042a01d427c473b88a61154001873989f201ac10b46658766053c332473787de1cd61d083f8897701dc25d85270a42124c2628478897701dc329841d0d320f4425d473389ca1484331473180ce0872397c293052a1852395c3ab0e551cb60eb85050c2a1cae201841a8e4b1c943314729843a10f410b472786ae1c96392851a8a3b147420e47258c0610a200cc01500320672391c017003a0672390c3a102c6066a38fc399070d1c76331871b8a3e146a1d7c3af0cc50c0618084d88e330ecc32786628d271a4c331465d8732197238bc09502da139a383c33b09f91c0e38186dc893b127424c84cf0a5e1c1a38ac233046e0a1c04f85f9085d018606780d100c202ba389c1e3056d1c460f282ba8e171024385470f83c60aea386c40b0d851c2e20586148e13024c186801701990d261a4830a87af029418e863907ae0c4a383c31307a2113a2fac5f50cd11c16088807b05761c0e31282168bcf07dc2f3430189860c02380c3d10d851bfe31286988dfb116c244450f83c60a4428746fb86420fea37cc2090c251bde08680b48deb0e341c883dd060a0ff2379c1670742087c1f083f88de30fbc21183fa89cf087c273820b04120b1c005450d82120ad2006c0750c820aec006850c844b07dc14882248c97083432545db82e2176a377c01b05991bb61e9842a8dd7083c374c2110015028e05180a108811b9e1d9860b8cc6182c29146e58bb2148c20d46e3840a087a2fec1e30bf91a7618d85e285170a5c34e41a583fe0a5c0d2867481db0a2c15a80ed04a507560ea829305650d761ae86148887078408982ba868b110c1a246e1810e025e04b800a897b0cf41db8418829312f417540238046052236fc11308a908ee11d818c8cfb19f417546dd822e0ad236dc09f04691b6627c84b68daf053421f86b08dab044415a46d384fa09fc2a8428983aa0a2415940f380ee1792078c0f101e610b214cc40d053210aa08ac241022911be237852e8d7301dc35c442587521092368c2b703ba) (ReplayFast.packedGroup 6 0x7417d800b026a03fc11982a7009a00f401780d0854b0c6430241cb8372099c2d2827f051a10340848357089e14cc26d85590c0a16da0dcc5ad03721cfc21b856b039606e2141c2810ae9072e0e5858a84af13ac301865d0bb619a20e5c3ef0c1a12cc1cb826d048e072c2ac41f383c61e220dcc01f03720fbc34841b98ad6007c0dc41ef84d615d20dcc1b903d3091c2c541b987de0ff40d7826d0b160e5c0dc855b0397078c07d85090a6a0f241e686690d860ba416c87e083730c643e541af8d4216920cfc4ab0bbe03720b1c2470e0e03ec293400f88fa1734240824703b2051c3e485e905261ac40fd8031035d00060a381d9048e1f7408c845308f6000429380ac800300042498485001e0872087c6ab0b0d03ee24984af01f601b63e981fd00d903ee0ea810f056a1f5415d40dd87721082007c00f035d02f60ab819903d207bc01f401f8b72073400f80dd07de020c04880bd0c6e002a06ec3250dc6059c2db820507de015200fc3ef039a007c05e86370b5a0c9418b80dd0183022c040800a803f16b400f80c081bb01942c5401f803e0c942db8357013e0c5c32f84cd0a5e1aac2d2870304da16f202ac7150b75007e2d681cd003e0154060c5ff0b1501963e585b680ab0fbc1088235046e060400283250fc61f9c01f80c7054a03740c8819500ca0f9c17785ef0b4a01540fc858a80ab1034355852d08ba0ddc2dd401f839a0fbc31b800b005203040e683ef0c6e031c00f804d046208d40c083e903ea002c2d2840d064a0c5c0dc8055033e0ddc355852d08ba0bc42db40558e6a0e840d08055086e058c0f9404d81f61f14153401f839a031c06083ef0c6e083411a862f0c62013400583250372007c0d083a105920b4c16a82fd0706095c1f641b9864a0c5c0b4816106fa067e2c887cd0b8103060e683ef0c6e1f940e683ef0c6e06e42d287e3062e031c08180c1023a0f9432482a7033e08ac0e5839707ea0e840cc85bb00160ddc09d828d081a05841ab86ab09ae14b419584e3070e0a0a0dcc7e3037218cc152803e8fcf1f8c3f3407f802201fa3f3c11d007d18ce3f186330c92047406387e58052002a3f1c02b0242031a3f0c40908161cba3b6c52d06ee1172324c6490461067e106822b054e072c0cf41cd8b5a16e40e683250b6e1f3c18b827f04ce1694206828d06ae1564088876c839b16b40e685b88f7b1e4430e41cd8b1607343f041d1841a1ef40e882348fc31f3c3ef41cd8ad607342ffc5ff0fbf0c942db45ff862e1f2a261c47909b217fa23cc5cd098611e23e4c1d90f91073613684b2826f073409b47dd83b20aea3edc2630fb30acc15a81d902221542351c6a30ae5178e19b807b0bc51f5e02c807e8fab0784358410f820a043c22a47d388a201e2286c2950a1901e603c82148fa31aac2d540fd81fa0aca3e7c7030b791f2e3e585588f9b157c3e5c35706011a8e381856c896716943558535095e1a8a060c0c109651f2615984a90956180c2e686590bd11f1e0a381d9048e075415982bb052a046422a84f9042a174429080ac8e930a34359c6ad0da90c0617883008c6b18d429a405b83b21aca001c401066a107429384930a36180c10a821d00b607ec03e8003087e114c3588359018912ce090862e82cb087c0b282cc860301ec18042c7858e12ca1e2c125023e00fa0b1c16307890a3e14781d7056506361a987488087010c0c647c5807a04a2084c3190b6d03f608480fc81cb039412947c38bbe13f231ac4af0c691f062ec8214884b07743ab4387884a0e1a3dfc3e707520e32377c077049219da31ec309061618f4377464383ba190c34c43bf877e0f223dec20d046d12761ab849c8f7712bc15a47b988620fea3dbc4710d611ed608c87108f4b07743d247b387de10dc39a47b1825a11021a1c3b70686108220dc3b908351ebe0bc865c80f301e410e406f88a213e403782168f5b097c2d246178c2e1a9a1c5c095064a1834273838b02ba05bc3d5c2fb00151e1618d87848f530e743d3c1db0f4b0ee430546578cae10623d1c2610b491e8613585a48f3f10a4194841c887b10f43374653828e087205bc1ff0ca500861f780210e8a0c5c36d80b6844708f40fb829104451a5611f869486fb162c3cf837d0af51e7e0ee857a86fb0ed4182839906f9140e18284e50a060e643cec3b503ba0f223cdc1f7047a085238fc0ff054600fa339c37d0e3d189631285d68453125411445d9891e17442ec85210ce51e6620086070c69165e29083d509ca0e1a2c4c5970b12090c2c2419d87de067221dc06f0005052621d81488f2f180c253479583c615923c9c3a307f91e460f1856e8f1706d429e45b3889e1672287c5910b3e143c2d9472d873a0e642b8472780e2042c3204653852e088a1ddc5cd0bbe194c10b407980f213e21d7c2910b3d0cb620083af0cc610741dd832d0c29073e07f82330272073c1534451829a04fc21f411b88a2046a33ac6590ce91c8601580c68e2b0c6438a46a3848e1a8a2f3c23f0bcd1c2612480f28e070cd437cc4010def1c9c20e46b983ca1cb21b1c23f06c519961248702801b09240064443873a1992004c0090df1080612486b883931cdc0e44183849a110a099c2010265009e0f78026826f04dc0c143d98c72127c1ec46f3813e040c06546e587ba17ba21cc029030a10e2341c09102ca))) (q (ReplayFast.packedGroup 6 0x1a4201cc01f0002159c148800f0ae600e411b854e8073007c00085670522003c2b980c505fe073405880e3094e14d42578493093e00e413285a50caa0ad404f8103011900e62b281f7042a089411185d7025a029c03f4001803e000412185988003003c06281cd003e000401c80c90522019414880d30daa154c04a84a70fb614d42d2849f0caa1bcc15a40d38b26158435987db0b4903262d085850aaa044419d8237004e098c2bb81d9033e0aea01cc001001e03140e6801f00720a4406480d30f2e12a2069c1cd001e000400f80c500720a4429580d30b4a0a4415c40d384ca09a42ba40c98b260d5c1328179016e169201cc5a10b0a100413280270b6614d429684af0bbe14ac159850d03aa15dc0f08717065a167a000c00f003e000401c8291003e003c00080390192065425440c98daa0a0c2b040398b42058c2aa4001801e007c01c8291051a0a5414980270b4210041348577000212ac2ef841a800315dc00087c680730314071800f05fe007c05880d3007212a425584950b9a0894111817303ee08542eb814d0fad00e60fb80e30a560a0c06483570b4a1f4420680b705121adc159850d0a6a05cc0c481190926127c252821d08ae00e4112825104a60164234847f01b60b3c0d6428385660d8c15a40c984d20322069c5a10c6a129a064c52b05660ad41b18582801f007c0078567052203243b2856504ce16943558535095e09fc2a781110da1032600f800f0ace0a4406281cd0192159413385a50d661b3a064c3570ace0a44064854f0d6a1b52064c56703ee0a44047818d06a609b42d2840d0d5614d4257849f094a1adc11282530206027c06980c901d6005c02581af85020b9401b400f803e003c121858904ce1694013827f0d56155429a8111095e1c4a007c01f001e06bc2d2802705060b54359827d0aa50b5635586b30a6a154425786be8507169413f810f0a6a12bc35f8282857305e41ab80b6835f099c2c28357052209b435a82b8801f003c0d785a50522126416a41af84da09ac14887d900cb12a41ab8064801f007c1ab81af004e09b42aa81110e1e12ac2e68027051a01b400782fd84d615da0d7c1af06ae0bf4088826d0aa90ae62a981110f2a0ae211bc1110625031606285ac8213127426e40c5803e03142b3856d0522042408882370aca1a8c1ab856d05221d8c19cc337022205fc26b42378eca08da084c0c50d460d5c08441298e1610aa084c0c50a9e04a406281090a9d04863dd84de8213031400f8567052210bc29a84af0eca172c1408562818b0314090810886270ad425581598bbe1c1a090c35704860a440ac806509510426062801f0b360d5c00f8121021216141898267004d0c4e21782a5854a14ca17ec1e30d6a0ae2084c33702221d9403d80fb09be14d41b481e305d21c1432081fb03fa1b5c32c40c586ae042406240b7881a02dc2fd842c85ab14d435542a784fe0a0a046c08d01950426148842f0a6a14c424f84f10671031600f859b0aaa0d5c062406f88020cd420e8527095e0754249845500de000a062c01f0212162413f85a1066a0c6420087770189042618c801f054e009c08482d504ca161216ac5a1066a100414982950a3a04643588453000604fc0a6845109f210ec17a85f2854f0a9c2d08335018b0314164c7c30a590a9e13f85850f920a042bb42a589b609561ab82a4846f01ec31282b4832b1254235417f881a18aa0acc1110d2d04a613f856482431c0c2d0410984da009a032c4950c0619d201ec16f02ba002a013c291051a165200fc01f007a009c02683ef0e8a16ec2dc83ef0b6e081438a404d840a013403280c0809b00a404a821f02b2059c02640c1812a087c3418159001502f62758603072a0f3c21440bb82fe0c3c1c081cf04aa04e2032c08301520332013c5ad0b72162c01e83ef003e1d140138029005601943068195032e02f405480ab017600fc16682a307ce0fac0e7800a817b18dc374823680cb03040848064804f030401e83ef003e1d1405e81090e7e16ec21b82a7015202ac1be80270592002a013c09301a204a401381710cba13bc29786cd0f4102f6060803d07de007c3a281210b760a9c04f80a901560b54279837d001605c405e42d587de1d142dd82a70156027c04980d105aa04a2177c42306150b56279837d02e2009a164c17f01790a9e0668637010a024c005412180ca030601e801f024200a401582a702120302153c02b00520fbc3a2860d011e0b241668195032e02a41f383eb00161c7c0e740c1803e00f41f780c1013e02ac189803e81830fbc31b80c101961ba43174121803e00f41f78745054e042439f808f01f203442dd84370242072c01f82ef0546169420681f90eda1aaa153c01f007a0fbc153873f011e0b2407c80d1013e10dc09081cb007e0bbc15185a506ae17e435542a7803e00f41f782d50156027c3a28383007e0484068835700ce0fbc06082fd02fe0c3c05e84d1099a0a1c2bd84930a5e16ec0a982a687070fbc189c2a30b4a0d5c3558533099e0bf632f85b685ab0fbc066863701810b4e20283128593023c06680cb0fc600a4375862e854f196410d41cb811e1a320dcc1dd056d03ee12380fa807b16e41f7801f07f600f421b40ff82d6056c026c7ab059900f600f81b9003a072c2d6401d84fe0fbc10280950de2099c10f83110616) (q (ReplayFast.packedGroup 6 0x15e148859880831b943a240318062151414685a5041a0fbc010832705560aa40f480410e8a1e242dd40418d3a1592018c031008100d60a583b50ce500c607682ab052210042a2810f004e02442b3805d0276059c1b5859f00ae18ec1de8527090612140dd8031006709942aa403188020a541498341006600d401886b1087e0de40d381310c2a0bcc285405d855a009c103805d043d02461dc839d0ecd01762008291004e09942aa8341083a149c22682950526019c048808301ce03a4005812b006600d401886b1088a10fc17a80d900ba0b441bd850a821f15140768021064e19141cb83b90ecd0426131857681db0a342d282630af5008601085b8811b10043c2406f8d520ad2020c28d0b4a099c2de402180820aa417f80210b79010615482ff008201bc19a87c309b101060108065008101be1ab874c80430084037808d01da042c336827d0afe077415b84a90c061a9c31540ed811a01bc13f855c811b01bc010831f022e099c2d2840d051a1dbc13385a5051a103408b86d303ba1df2037c0210006163c037828705220a342c285a507de0834136826b046a154c2ba809f00e607740da8677088e1d5a037c11700de154c0da812104a901be13682a7036a10942548603021d0086032812f00ca000c29e866d0a9209fc04685368007000c2d7806f00ca150c2d8831f00420e9c2da40c9838e0e52037c065000616c406480210a8616bc2d180f30912180c03740c98b6200842a185af063e01dc1368557021a0cdc261406f8d8a168a02cc3a1019100862a182130369000e001802100ca151c2df82130ee6170c02282910b360a342d2820d07de0a1c200843700b201bc2b68737046604442e0406f83c605343ab85e109560eac2e685df05b61ce422840598522166c1498295080201640f181e50ada1ac439b86890b821744290832c80b31d5c2f084ab075617342ef868905b5011620086070db9000e010806500061694206828d008a080438480590226041c24485d10b8e180c2908299097a04a2001c021086e03b41438291052a0a4c001824900ee04243a9831f0b420fbc106806e8213000c21b85c70b3a0fbc10681090e6e17141198111876605c40e14109849215bc3c880b9027e053408486630a4e12bc24981830e75042603b8249076e0eac07e84ab03061cec30a85d1065e148427e40fd8b9a0eec10b832f0db102e62008077049219bc32085d10226148427e84bd0e561d2a037c0b90ae61cdc2e4823500de08ca05cc1170492078c3ab8641001a12ac256813f0b9a119405c873a80df027c0b886ef0cba13c42334003886e01942a4854d0a7e0cd410684fd0a4e12bc07e85390ad21ed4037800281fb0fbc39b854b046605c4288406f829a01ba076c02100ca011402c8065008a01dc12484370b8e10043cc856f01da16742eb80f98a3e1222076c4010e6e1c642e240458a920106381854c804300842df80650a8e01042d285bf051a151c08b82130ee61b22020c11704261dcc135826d008215f43bc855b050e0a44212872700e2166c2568153028e0fbc10684650b8215b411a8745013e0c5c05a40418ab601c410987730ab61b5425585cd0952180c376821680730294084402180ca00e42a4802104d60a042d3828d0089008603b82490afe077407685a504da157435480450e4e190c02d82bb050e0a4414a8293027605040a9815103ea07f42b784ad0b3a1714220846507de0e8402082a300421e02076c2490e120a342e884ad0b95011612486a90eba12a425586030b9a1bb434c4039808a045c10085a501da09ac1368291050e092407c84ab084a00e42a840f9863e01dc12485cd08f21a6419b81f50aaa154421284ad08ca0fbc36d867681db011402cc11700ee1d7433284a907a606f2022c0650a89004600884dd00b208f415982b509aa01140e287b081b70fa410f40c1800e030203cc10500f1019603285b8814f1034366861d0a6a07940eb84af0926129415a821701da029a060c3a10871029e03d811a80cb01942d6407d85f20d22032c07d0002029c0328095064a0304069c3e107be034a060c4370bb901962c5807d0002029c0328291047a16f411b8325086e15642ee83ff011e0f7c2fe83a10599029e03e8001014e0c942c5809501820f841f582ef0bb9030604a80c105f6034e10f816702c9029e03e8001003e166414881f7047a034c053855881a70c9404781cb031a0d4c06982fb0a0e02bc01d811d01f203ac01481ae81a70c9404781cb0c8e032c1f383eb07be0bec01481030fce183400582b502fa065c09c84a9034606c4251865b0b4901e62298455080601e203ec07d0b6d031621b81c880fb1f3c032807d0b5e0a44062858d04fe099c13e855b0b4a1de40888616818b16bc148823d018a029c2ad40c58b5e09b414085a50ef21872053c5f50da901f62d6831900ca0a44053806500fa156413f858a80fb01f43c387ca80fb0a4411e81f700f9029e152866880fb042435580a70a6a12bc24984a50bca01f406240cd8952172a064c37f07820e32062c40d0d6e03f4333408d86ae0ce2032c01f0b3100e61ab83190601003e07c80af0199000600085b10ade007c3a0859c800316b40628001003e00e43b28565012a159c00781cd00c901fe1f582fb007a087a032c5730522129c29685df08021074195830b07be) (ReplayFast.packedGroup 6 0x1ea404885a503c61b9c3bf85c10b02040c19286e302d6032c0ad80db8152002a048c1870e5a078c3738090819b02542db405d8012151c02e853704f61ea429d405d87de100420b8205055201741ce81e30f4a14ec0b682630dc6150404e8089051a1a9c3bf800b0a6a14b42988381008212942ef84f102e20e541ea80e50839030612682490ac902e60b680fe816f09043a7403583b600d2053c1690181016e123805a812f09243934021875a008203cc3190bc5010610781ce806709243444031852e02da010c40f0351004e092872080231b9c0f181208013008407d804107420044218800900621cdc31080f906c20bfc29f80a705221694136826b0a6e14ec3b0817280230044004803100420d8400985bc8023008407d8041001201e401980110b7900ce019859880f3015c019c0e70a8900460188401085614d42578493093e0042004c0fb008200c4010800908621cdc019831b00a2161414880a5019a169409486cc80a310c40e4403388620e840e486210a79002601080fb0082002402882f1063600cc2cc85bd0062100421585350a5a14cc25785df099e0ad414784bd09fa1cac3428113065e0d72019c0090522009c2d08585080211b401940518012162c17f80150a8900261d0838507de191407385bd0b16151431183170802002437182f108da1564043809680330e840b380510032036c16540418b7604140208021006202e403c8377020e169420681f9029603ca083c12f023101e61b085990522029c03c816281730ddc010843100620fbc095854505e2041c2d2840d0171041e018820d04da041c03c85588233140c17e40cd84da07bc2a981dd021601cc1584041820a0104018813105e20ddc0aa858507320a4408c83d3081a18e42d28495019a07ba08cc29108560f6429881ff09ee04642d241558b320a441cc817d07a6103431c85a50936098c0aa417d852210ac298827d02ab13dc3ce857a8263008421883ef07f20e5c2c5827d0cda15ec0ee83b502fe1822020c021020a04c420b8599052201042c540f9825e166205cc1f90dfa03ca009c013080203e405c410780620a1c1498295046605c432e84f5095e124c08340f981f203ca082c1050b7502e603b8401085614d429684af0bbe0eec15980b9056905160fb8698820f19bc34c8155028a13e439d81070e2104160be85bc80f301ec03c84c90a6a10ac1e983d10812102c10b85d1095a0acc15a81e503ae041430a82c3067e0c0a03cc4af09260acc15a81e503ae01e20bec0fb025b061c090c3b30802198c39987830a3607940eb84eb0c061974215812d0522048207dc0fb0ad505ce31285ca82971224178845a82730fbc3dc40fd8e82161207dc0fb082e00c40a5813903c61d0430e85990b4a0fbc10680fc82cb09ac2bd41638b4a05361368558827303ec01881390b15052e01080fb0862151409581498e82166209cc6a10c5504c6218812b0a8904be148811482570fbc26941298bf61952083c1070dbd04761318562808712ac23a8043057503f60f1803101fa0acc33886fe81fb01dc1ce81e300620a1c149829501661ac408e848f09ee0f241e682d90e1603f208ec43d0d3102ce0898183004a12b42328477047602ca07ec02106c200c40f1839d00ee0a4c14a80fd027e05340a781470d62114c258845109f21cec17a8489091e116c27b837b077d03f610e85cd023902e625e832f03ae041c094401388020a34149829501720794358801301fa04a628281e508a611ec0ee86b9096a146c293837b08b2124c0d581fb0d31004e03b832f0026145a05cc0b901fb0cf418d84ba817301dc05c8113057612ac07e831b001902e614a8293017210043588445097e004c39783ab0e56148c27b82eb0795004e03b832f083a149c2908493098a1a64328801309f1047623a8501031e0f34012867c81df1d042d040118f36137415a85d701de004207ec5df0e5603f207dc0fb0ad5029e0fc828d014d03ee2de811d0062078c30e85a5073a078c30583b90af609a42c580fb0ab104863db817a81f7100407d85270bd9047601885bd0ad6078c1ce861d0b4a182c13183b90af5043e200869e8177078c3c1409184c6160202ec54d03e6152a018c0310492162c15480310ee20084048843100ba1cdc13e86bb072e15ec2dd879d09fe180c13386cd0b49017602e803081230aa40188771040a0fbc124805d0b7a100404885bb0c461d1437180bb062e0bc423686e10ab1006600c805080bb09342b54047830a1c8a018c031008e043c2a2805d0237166411e858a82331e740f7405d80420bfc02e8015864e005202ec05d00830bc42cc85bd0b7618ac1bb840d08de1a9a00ac16707421d1402080150c210176200842b0a5a177c04885ed015a0172020c16707420102087c047021d04463b285890ac9043e2cc82430ad503b601580d0808f011c2a2802107de0c9c07387b90b7602442de4047808e0aa434e858a81d310c426940e787de0c9c3a240d9876a1b0201ac39b006902461cc878e80bb157c13d8580808f00842a2832707de1ee42de84010062151401083270c8a0e5c109822106c210ac29a852d0a6212bc2ef84f7097a017430483cd0756107415b832f008e052202ec4bd03c61074395824f065e1284168403185221664018854500420fbc19387b90b7900c614880310b31)))) (q (q (ReplayFast.packedGroup 6 0x62001c01100020a1c14682910b4a0054016800d0cda166415480090b16000c1d0841101620fbc106826d061e0a8c322823500821aa40b283170ab2027c03181b700e202d412c84630366173402c813b0439000e2cd800308621cda006c00100220a342d282910b3200b433680330b16005420883ef041a09b4020820d07de15ac354804f05260a1c0f1803d0ab201c404b82dd001a02cc09f84ad0146119405a404188620c841a685d307ee1abc17c807e806700242b6858d04da09ac2ad857d021601c402d402d8cda162c2dd850302c9009e190805c8033122c10e401581620aa4124824507de19b43c5858f08621bec0048772802316f40218001003e005401380190b4a00b41548771051a01141548771051a0e842ce81ff002218e42c7849502ce12a433c855d0132026c0438601043d0066154802d0ee2013c00c8041018a00ca020c057012900ce2008585052202941ab807d089d006615487710162167414880a50022163c00c803302e208a4254403384ca01ba016c2a90f65009e00a8001004e01042d240278ad6009c0168032809f0c742dc40278b720c74013858b04ca1562013c0e3004d0106020856a809b1ab436e4041849a0a34022824d0f7900ce124810e805b15ac20085b906ae00cc29a8428804f1d7c2c7856f04c615fc0ec824d0d520aec25585df0b721c1c2ac40158086007c190802d07421914013800100ae0924200842b0c0600542cc402d8002009c020801f0002009c01e8361052200b2020c24908021a7c2b5403d873a15aa016c29304920bfc200802d095212ac27586030b9a177c214866309fa1cac1db8329096e0d142388071042e0f540fd839500da05ea016c56b0802078c0c1860b076e0eac019872f0a4e14d43cf4027803e0c840218001055200f41d086450ee201042d28027005a1614200869b0cfd00b619083a10c8a1dc4058801902ce05c42738745013a022404d86f507ba0e3c183800b050a06fc326804f005a014c1b7835500621662020c04106420e84322858505521dc41488401085614d4257866b056a0774085857504d2154a020c321074219140b38207043e1bd41d484010b320a4438e403d800200f42d2804100ca01342b24065848a1004026828d0856187429a81dd095e158c33c8064809b09143504041807a169400f83210002010406086a10ac901061f785a5051a007c200804300020aa43228205072e02ec05c842b04f605b402685350a5a14c42a7809d011212bc25285df09e2042c0058679056e0e040208171072a0f543b3833304a6035428240bb8b4a1a94000403d800202ec01e82450802032c2b38291085614d4257866b03ba0472065c7a90e82042205dc01f0b160c843228263072e02e413187a90af502e63d2856280670924257849303061ac4019845100d61ca205bc6630b2e1f0204ac24900890246124810b00e218fc15a40438b7a010c2dd407d893a17dc1eb406584f6153a021c0bb0241004614880b6800300041548545003a007c00880430742019431083a10c8a162c08d85bd0742191420085990522147c00a40438002151400f80110b160aa4032801d008610c439f81110ad6078c3a0839d0d42169413584110472174c1d483c307820f2416b850900fa124c39840438b7a15ac0008545003e00440a4858b055200741f780430c1901fe184838907d9010e1cb82470802078c34f86a10f4a182c14382930b4a0eac1db820d046a08cc0548171026e15ec03f80910656107428d85df017a010c1ad409186160c2404782c50712037c209841505ad00460088545003e0aa4032801d0b7a0176218834d00ba1ee2008c5bb025a00042a280110ae20aa400e850f07de1e4a008c72d002101fe1f383e304d2037a02ec3df07b618f201ec0fd0ac9007e00485b6803b0c9c032401583ee1004244851b0f361cf4331813b0f7d00062a2801d05520054000801f00ca0c9404a805d0ae60d2c05c803d0616024403f85dc803f0aa400f806480ff0db4068403d864a0254069401f812a1004192801f007a02e438d807e81731d140b3861080ff025403f87170616158c19580dc807b009c14882070a52159a00fc01f0079024601482cc807b02542008325024210ac2b8852d0696177c185830d065610841dc858102be087c30882090416177401e800a803f04841d740018a8a005400e82a9030e007c000809501de017607483df0c1d00f61b6803c809b02e410f403d802e034200fc545002a0c9400e801f007a10043a081e3073a182438b8700807b00743a081e30eaa167a00fc095004e0a44103821f03c60e7413187830aee167c1dc803d079217c41708500802b00242a2801d0552166c1488065003e15b400a85c1073204842e1826704fa16942be877901b1007e3a0859a803b151402e80090552032c00f8325009a15cc048801c803f0fbc2e180e9003d032e1f780090a8a0174065873f064a0e2c02681210ae1032e154856d00ca039c09085c080bb002402e80cb07de061c154806502560c9c07485c307161e4a065c00900ba151c2a681e301221dec2a44091864204e202ec0cb05520174032820500120334048821f02ba05b40b787a90aa2002c2be8325069d032e1f780e300ba105c0c3820500120aa40668091043e05740b6816f050a036c0e840918012017406681870e5a) (q (ReplayFast.packedGroup 6 0x100400b809d01620fbc00680b90076014c030402f880208fc02181a50f5a1562014c0050e06003e2de80970866186c2cc85bb08661864018856a800b16dc002800f012e16f4219873f00621662009c17900a211d42e68694800b16dc00085ad001e004c014839104c216942b5832500aa0f7c219873f0c320014033801b0b7500a600785bc8027000428c400f8fbe025c0078401013a02c42db873f0bba004c1ef85fd0c320b3404284b9001a0d54214852d0bbe1074195868f053a02d200bc355059210a2009c09d0bba0f7c39f83ff01620e8c1638013010a005c06780af007601340064017805e00ec02980b5017202cc1af40138162004c185802f016600ec029835f0171003e2db8097001e005c014806a802f0cac03e80170676156200bc08f02461d0c0688627002e00bc02580eb04be0382014c40107721bdc19d8074801f1be4005832b067601f42f88559011e048c3a1807f001e141c01480eb01020b9401b407d86560cec188808f0ab101d6040855880730d0403d807c800f0e8404e87350d7618641ee809b090e17bc00380388033006405d40698b16017e00080590b5900de0db803680b309bc2bd40258406035c03482f700be134418a400d813e02e405b82df05d9000e219827904ee09842ac857b0b4a07e40a38317000615142ee80c50b6d000e0fc814703b601c4125810d001a194c10c8025091212442e881770946180c26d802100061c341738614806316f4139858b047e01642de4009801216b42de84330d7a05e405e84730a2608fc028803100ea15ea045c3ff064a1c0c2db402186f60082044c3350ee9021e19a8418810709742bd404d8076047c080804c80db0274036408184ea15ea03cc75902f501d612e82770b5501ce1f8808280930f241e3804903cd01be0bc822680db026c1fd406b88021d1a02cc1a50f45011618e8692807f193c02c401b83f20d42009c0b101460342005c01b0276004c00585b70e7e0114219802b8b761ccc2de40138036065c01580c30c89002e1f7800b0b761cdc06087cf0139002e17880130b16006c1bb806d007e002c09a8157033a15ec03585a4807f0ddc17880130b160fbc054862d0c9600fc1e285a50102033c02d8559013e130403c406d8026162c1f7801b02c215ec182806d09d209e402a844b01961562036c5bd00ea006a009c01b00260daa02ac43307f500fe31683c5018d00ae00d819100560a7c118401b8126021c01f80cf0036027a01fc055030201bc01f405580de01cc31482bd00d900fe055822f08be00fa00dc06f00360fbc2ee873700aa16da043c099011101be04e84330b7a1004045806f02e20d5c214853107de1d14278808680df01bc0cc809380560a7c00d83ef0541022e045829f057e00ac049408b811602ac061862901270fd40d0408b80360e92043c65d0b75006e06a801b03320684044822d04560b041fa80ce803718a408f80d50156031c033875b07c207c40c983e90dd6024c045801b071e081418b83e103e2064c0f6820d01a6161c2c885750b1a154c043867b0b25034e1f081f1032605c40f6820d01b216a420680d30a5a1b0c04f40d38bbe08341f0867b01a5036610681f50cba0ddc27684e3060a15e42be840d0d8d0356108820f0fc9034e2e485a900b21602039c199011200ac039409983d60f12041c3f50131004e04180a9002503361d08098818b01ec06240cb80f2027a062c21b0922112c03c40c188661cd205fc2790ab1011e2068046809f090402740bb8482051205cc3730b7102de1b885b8816b0dd42dc40b3868e16e2058c1270b71028e19185b8813f0c9c2dc409d886a16e204dc3210b71026633d8097800216b204ac1530e6502461d9839f029e02da020c5df008101f620f807c81130f140c080bf0c5901161d08044810f0ef420383410d0d01fe09280ec802708143168013078a0a7c34580c680fb0b8c10d407582761cca019c3410cae00ca039c29f058101460ed805080df0afc314806d815608c2035c05b09c20c12032c35901e20d9a031c0710bad0046200801080bb0e4c22d404186661cac1a185cd00810166203841a808301b425b4015852e0162008c041002201d400a402383b6008a001c29b00050036086800c80b707e4365404d8ed21daa002c2cd061a00140264059894e056429640578996180c1694051828e062a027c0710bd5013600b800e808f0a6c12980f5085901161f7860c808707dc246404187620b6a01cc017008d004627c821700d60042019c073033500b60fb81f90b29009e0fc85f2803f04f40ba8132803312242658684802b054410e4011887e13e40a082148007103406a83590cb2094a000c019000600440008015004e1694016801f0af60a042ac87490b71009e016826b0af6007e2e584a90c0619a42dc4015802a009c00c801f00060044000832108620e841fb83df0c1e019c15487370ee2162c27d84310e6e1662013c01900060044000802700661694016804d0b7100ce01680330b32013c2c580390b7100ce0a6820d07de16ec01685b90daa095c254402d81620aa4124878b0f19009e00f8027002100660088015003e0064001800104ce16942dc86ab022e14d4257827d037215ea00cc051004d00560018011000200542d286a50ad500562b5826704da09ac2c585590af6051c048400d80e2) (ReplayFast.packedGroup 5 0x162c2a283570e4a16f400082610ad6169420686c30a6a00b405f4029872216f401b85448023162c2cc8029006216642c58545036a0d5c052831d0516015c2d284890a3600440a685bc806316642c58075005300a42a2402d89260022006c4c7017500060068000800f001c000402b8c32000200dc737000100160b38001806a025c2dd800500b2162c000814f005500060028001003600b42dd8399006a16f4200833b0e0e1e0c15783b30a36148c29281c506ca180c27b84db00ca0122014c31d06ae013c0528028805b00c401685b6806300042d680050076000c00280010b5a16ec20083b300ea00cc2a2401b8002006a016c09700060014034802d0b760e7c2dd802d029e00c41d985d90122179c12580390a7d00c60028069000a00e401f8545005a00c42dd403f87221682016c001000a00b42d6803b872216f2016c0050b760ecc2d6803900b2162c04185a5005a173c1cc82af0f06146c29181c50946180c27b8047009100e61f7806c806f011403a4035800216b40028390803716b403a80058b7600d400085ad0b76006c01c840106ee0e6401b84eb0c0619742158429019203dc12d85a50c261e0c002814303be01e201cc0010b5a187c00dc5bb0b16054c399858b000216b42dd80030a8a16f401c826100e2006c2d24039800202fc2d640378b760ed43a840318016126c27887ae803b151400e859880170294005402f82f20142014c05708c1004e11f8012804b0284012401d8482018a004c24b001100361f780cc801708fc037400980e2194a002c297007d000e00480010a2a00140018009001616940068391012d00361bb830509c20bc402d400b8012000413085ac8013000c00280010012162c00585bd08020ecc043851b0a42148c275860309ca13dc1bb8399060a110c214842b078e0f241ac80c905d2079a005c5bd0016001400180090b16025c04e80830b4a07e400183b30b9e146c2518603008e0a6429184f7013e0ffc0028075072e0ecc0008039029e0122005c0030b7a001400480950b15002600085ad0f9e027c05885bd013a0ffc1cb805f04b61b9c2d281d30d0200fa001c005001a027c001805f001200a42de86c3077202242964009801a007413980038016162c006802f003a027c002839d082e0d5c00483f3000500be002800d0f9e027a014c4010b79002e2c5800d0b76027c002801d05fe15ac00583a1014e16640fb802907f21b9409d802f04c2169420686c30a6a124c10d807b017d00be04f808b0b7900a604f80730f9d003e3d3805e801b003c01485bb000a00042d6809d0c32186c1fd856b0b32003401783410b16005e1388558801b))) (q (ReplayFast.packedGroup 3 0x1664004800104b600542d24009802e00060018001013a162c2a2800b002216dc03b800d0d76006c30d8397038215ac18b81db028e1ea42de82f1017e098400485a50912123c2e881f9003e0084013805b08920864198833f0726008c01285d4801b162c0008545001600442db809d0b32090400685bd017e0074244848f0892004c01e802f0ad5004e26584950b1609040fb802b062e029408a801905e21984113842700b9003600680ac802302742c5803901361664015803d002615aa005c54500020e442de800b0b6e023403a400b872216f42c5809d0072026c2cc802b048215ac03a8041092e002a000c0290022) (q (ReplayFast.packedGroup 1 0x9cc2de80030002001402c809d00361ea42b540038006000430f8009008a1512002c00104e616f4002839d001e0002002c00b000215ac00280068017) (ReplayFast.packedGroup 0 0x970002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h36 h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1253 57),(R u63 (R u57 Z3106 57) 63),(R u1 Z6 1)⟩,⟨Z467,(R u94 Z1546 94),Z3528,Z467⟩,⟨(R u71 Z749 71),(R Z2140 u58 58),Z3827,(R u71 Z749 71)⟩,⟨Z948,(R u121 Z2523 121),Z4011,Z948⟩⟩,⟨⟨Z141,Z1341,(R (R (R Z3184 u30 30) u58 58) u64 64),Z141⟩,⟨(R u43 Z497 43),Z1585,Z3587,(R u43 Z497 43)⟩,⟨Z795,(R u124 Z2261 124),Z3876,Z795⟩,⟨(R Z1022 u92 92),(R u124 Z2688 124),Z4048,(R Z1022 u92 92)⟩⟩,⟨⟨Z334,Z1397,Z3322,Z334⟩,⟨Z579,(R Z1657 u92 92),Z3707,Z579⟩,⟨Z869,Z2348,Z3944,Z869⟩,⟨Z1125,Z2784,Z4134,Z1125⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1530 94),Z3432,(R u65 Z415 65)⟩,⟨(R Z651 u69 69),(R u101 Z1936 101),Z3775,(R Z651 u69 69)⟩,⟨Z902,Z2435,Z3978,Z902⟩,⟨Z1199,(R u121 Z2938 121),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1270 121),(R u63 (R u57 Z3116 57) 63),(R u65 Z31 65)⟩,⟨Z476,Z1555,Z3563,Z476⟩,⟨Z768,(R Z2164 u122 122),Z3832,Z768⟩,⟨Z971,Z2570,Z4019,Z971⟩⟩,⟨⟨Z181,(R Z1366 u59 59),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z181⟩,⟨Z522,Z1606,Z3614,Z522⟩,⟨Z808,(R u37 Z2278 37),Z3880,Z808⟩,⟨Z1032,Z2753,Z4059,Z1032⟩⟩,⟨⟨(R u7 Z344 7),Z1406,Z3335,(R u7 Z344 7)⟩,⟨Z594,(R (R Z1759 u97 97) u100 100),Z3715,Z594⟩,⟨Z876,Z2361,Z3953,Z876⟩,⟨(R u71 Z1161 71),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4156,(R u71 Z1161 71)⟩⟩,⟨⟨Z441,(R u94 Z1534 94),Z3446,Z441⟩,⟨(R Z678 u30 30),(R u56 Z2031 56),Z3782,(R Z678 u30 30)⟩,⟨Z906,(R Z2459 u64 64),Z3984,Z906⟩,⟨Z1209,(R u121 Z2943 121),Z1209,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),(R u121 Z3138 121),(R u1 Z43 1)⟩,⟨Z480,(R u63 Z1560 63),Z3569,Z480⟩,⟨Z774,(R Z2169 u122 122),Z3841,Z774⟩,⟨Z999,(R Z2593 u122 122),Z4028,Z999⟩⟩,⟨⟨Z261,(R Z1388 u92 92),(R u124 Z3302 124),Z261⟩,⟨Z546,(R Z1627 u30 30),Z3620,Z546⟩,⟨(R u1 Z828 1),Z2336,Z3884,(R u1 Z828 1)⟩,⟨Z1060,Z2762,Z4072,Z1060⟩⟩,⟨⟨(R u71 Z366 71),(R Z1469 u30 30),Z3382,(R u71 Z366 71)⟩,⟨(R Z598 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3724,(R Z598 u92 92)⟩,⟨Z881,Z2373,Z3961,Z881⟩,⟨(R u71 Z1172 71),(R u57 Z2924 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z452,(R u94 Z1538 94),Z3501,Z452⟩,⟨(R u7 Z713 7),(R u57 (R u43 Z2067 43) 57),Z3789,(R u7 Z713 7)⟩,⟨Z917,Z2484,Z3993,Z917⟩,⟨Z1225,(R u124 Z3084 124),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1312 u58 58),(R (R Z3179 u58 58) u64 64),(R u65 Z69 65)⟩,⟨Z484,(R u63 Z1568 63),Z3575,Z484⟩,⟨Z778,(R u43 Z2224 43),Z3868,Z778⟩,⟨(R Z1017 u92 92),(R u56 (R u51 Z2648 51) 56),(R (R Z4038 u36 36) u100 100),(R Z1017 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1392 u92 92),Z3317,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z572,(R Z1631 u64 64),Z3666,Z572⟩,⟨Z859,Z2344,Z3940,Z859⟩,⟨(R Z1097 u30 30),(R u56 Z2768 56),(R (R Z4107 u36 36) u100 100),(R Z1097 u30 30)⟩⟩,⟨⟨(R u1 Z389 1),Z1499,Z3388,(R u1 Z389 1)⟩,⟨Z606,(R u37 Z1908 37),Z3759,Z606⟩,⟨Z892,(R u63 Z2392 63),(R (R Z3968 u36 36) u100 100),Z892⟩,⟨Z1193,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1193,Z1193⟩⟩,⟨⟨Z457,(R u94 Z1542 94),Z3512,Z457⟩,⟨(R u71 Z736 71),(R u121 Z2096 121),Z3805,(R u71 Z736 71)⟩,⟨(R u51 Z926 51),(R u57 Z2497 57),Z4001,(R u51 Z926 51)⟩,⟨(R u57 Z1242 57),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1254 57),(R u57 Z3110 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z469,(R u94 Z1548 94),Z3531,Z469⟩,⟨Z758,(R Z2142 u58 58),Z3828,Z758⟩,⟨(R (R Z966 u67 67) u115 115),(R (R Z2537 u97 97) u115 115),Z4015,(R (R Z966 u67 67) u115 115)⟩⟩,⟨⟨Z155,(R Z1363 u59 59),(R u94 Z3200 94),Z155⟩,⟨(R u43 Z500 43),Z1590,Z3589,(R u43 Z500 43)⟩,⟨Z796,Z2262,Z3877,Z796⟩,⟨Z1023,(R (R (R Z2696 u100 100) u115 115) u120 120),Z4050,Z1023⟩⟩,⟨⟨(R u7 Z339 7),Z1399,Z3324,(R u7 Z339 7)⟩,⟨Z581,Z1729,Z3708,Z581⟩,⟨Z871,Z2349,Z3945,Z871⟩,⟨(R u7 Z1132 7),Z2796,Z4138,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1531 94),Z3433,(R u65 Z424 65)⟩,⟨Z652,(R u101 Z1937 101),Z3776,Z652⟩,⟨Z903,Z2439,Z3980,Z903⟩,⟨(R u56 Z1200 56),(R u121 Z2940 121),(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1271 121),(R u63 (R u57 Z3117 57) 63),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z477,Z1556,Z3564,Z477⟩,⟨Z770,(R Z2166 u122 122),Z3833,Z770⟩,⟨Z992,Z2583,(R (R Z4022 u36 36) u100 100),Z992⟩⟩,⟨⟨Z184,Z1378,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z184⟩,⟨Z525,Z1611,Z3615,Z525⟩,⟨Z811,Z2329,Z3881,Z811⟩,⟨(R Z1044 u5 5),(R u56 Z2755 56),Z4063,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z361 71),Z1408,Z3337,(R u71 Z361 71)⟩,⟨(R Z595 u92 92),(R (R Z1760 u97 97) u100 100),Z3716,(R Z595 u92 92)⟩,⟨Z877,Z2362,Z3954,Z877⟩,⟨(R u71 Z1163 71),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z443,(R u94 Z1535 94),Z3458,Z443⟩,⟨Z700,(R (R Z2033 u36 36) u39 39),Z3784,Z700⟩,⟨Z907,(R Z2461 u64 64),(R (R Z3987 u36 36) u100 100),Z907⟩,⟨Z1213,(R u121 Z2944 121),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,(R u121 Z3149 121),(R u1 Z45 1)⟩,⟨Z481,(R u63 Z1562 63),Z3570,Z481⟩,⟨Z775,(R (R u43 Z2193 43) u59 59),Z3854,Z775⟩,⟨Z1003,(R u51 Z2610 51),Z4032,Z1003⟩⟩,⟨⟨Z264,(R Z1389 u92 92),(R u124 Z3303 124),Z264⟩,⟨Z567,(R (R Z1628 u30 30) u64 64),Z3661,Z567⟩,⟨Z833,Z2339,Z3885,Z833⟩,⟨(R Z1072 u69 69),(R u56 Z2764 56),Z4073,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1470 u30 30),Z3384,(R u71 Z367 71)⟩,⟨Z599,(R u101 Z1891 101),Z3746,Z599⟩,⟨Z882,Z2374,Z3962,Z882⟩,⟨Z1182,(R u57 Z2925 57),Z1182,Z1182⟩⟩,⟨⟨Z453,(R u94 Z1539 94),Z3508,Z453⟩,⟨(R u7 Z714 7),(R u57 Z2070 57),Z3791,(R u7 Z714 7)⟩,⟨Z919,Z2486,Z3997,Z919⟩,⟨(R Z1232 u120 120),(R u124 Z3086 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1313 u30 30) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z485,(R u63 Z1569 63),Z3577,Z485⟩,⟨Z780,(R u43 Z2227 43),Z3873,Z780⟩,⟨(R Z1018 u92 92),(R u51 Z2651 51),Z4041,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1393,Z3318,(R u71 Z320 71)⟩,⟨Z574,(R (R Z1632 u30 30) u64 64),Z3670,Z574⟩,⟨Z864,Z2345,Z3941,Z864⟩,⟨(R Z1098 u30 30),Z2770,(R (R Z4108 u36 36) u100 100),(R Z1098 u30 30)⟩⟩,⟨⟨(R u1 Z395 1),(R u94 Z1527 94),Z3390,(R u1 Z395 1)⟩,⟨(R Z621 u5 5),(R u37 Z1913 37),Z3762,(R Z621 u5 5)⟩,⟨Z895,(R u63 (R u43 Z2394 43) 63),Z3971,Z895⟩,⟨(R u56 Z1195 56),(R u121 Z2935 121),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z459,(R u94 Z1543 94),Z3519,Z459⟩,⟨(R u71 Z739 71),(R u121 Z2100 121),Z3811,(R u71 Z739 71)⟩,⟨(R Z938 u3 3),(R u57 (R u51 Z2499 51) 57),(R (R Z4005 u36 36) u100 100),(R Z938 u3 3)⟩,⟨(R u57 Z1244 57),(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R u57 Z3111 57),(R u65 Z21 65)⟩,⟨Z470,(R u94 Z1550 94),Z3534,Z470⟩,⟨Z761,Z2158,Z3829,Z761⟩,⟨(R (R Z969 u67 67) u115 115),Z2541,Z4017,(R (R Z969 u67 67) u115 115)⟩⟩,⟨⟨Z158,(R Z1364 u59 59),(R Z3205 u122 122),Z158⟩,⟨(R u43 Z503 43),Z1591,Z3596,(R u43 Z503 43)⟩,⟨Z801,(R u124 Z2265 124),Z3878,Z801⟩,⟨Z1028,(R u37 Z2710 37),(R (R Z4053 u36 36) u100 100),Z1028⟩⟩,⟨⟨(R u7 Z342 7),Z1400,Z3328,(R u7 Z342 7)⟩,⟨Z583,Z1755,Z3710,Z583⟩,⟨Z873,Z2351,(R (R Z3948 u36 36) u100 100),Z873⟩,⟨(R u7 Z1135 7),Z2797,Z4147,(R u7 Z1135 7)⟩⟩,⟨⟨Z436,(R u94 Z1532 94),Z3434,Z436⟩,⟨Z656,(R u101 Z1938 101),Z3778,Z656⟩,⟨Z904,Z2440,Z3981,Z904⟩,⟨(R u56 Z1202 56),(R u121 Z2941 121),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1274 121),(R u63 (R u57 Z3118 57) 63),(R u1 Z38 1)⟩,⟨Z478,(R u63 Z1557 63),Z3566,Z478⟩,⟨Z771,(R Z2167 u122 122),Z3835,Z771⟩,⟨Z995,(R Z2589 u122 122),Z4025,Z995⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1381,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z541 u67 67) u107 107),Z1612,Z3616,(R (R Z541 u67 67) u107 107)⟩,⟨(R u1 Z814 1),Z2332,Z3882,(R u1 Z814 1)⟩,⟨(R Z1046 u5 5),(R u56 Z2757 56),(R (R Z4067 u36 36) u100 100),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z362 71),Z1411,Z3339,(R u71 Z362 71)⟩,⟨(R Z596 u92 92),(R (R Z1761 u97 97) u100 100),Z3719,(R Z596 u92 92)⟩,⟨Z878,Z2367,Z3958,Z878⟩,⟨(R u71 Z1167 71),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z446,(R u94 Z1536 94),Z3469,Z446⟩,⟨(R u7 Z707 7),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3786,(R u7 Z707 7)⟩,⟨Z908,Z2477,Z3990,Z908⟩,⟨Z1219,(R (R u121 Z2945 121) u122 122),Z1219,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1310 u30 30) u58 58),(R u121 Z3150 121),(R u65 Z63 65)⟩,⟨Z482,(R u63 Z1563 63),Z3572,Z482⟩,⟨Z776,(R (R u43 Z2194 43) u59 59),Z3861,Z776⟩,⟨Z1006,(R (R (R u51 Z2616 51) u55 55) u59 59),Z4034,Z1006⟩⟩,⟨⟨Z267,(R Z1390 u92 92),(R u124 Z3309 124),Z267⟩,⟨Z569,(R (R Z1629 u30 30) u64 64),Z3663,Z569⟩,⟨(R u65 Z840 65),Z2341,Z3886,(R u65 Z840 65)⟩,⟨(R Z1075 u69 69),(R u56 Z2766 56),Z4077,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1475 94),Z3385,(R u71 Z368 71)⟩,⟨Z602,(R u101 Z1892 101),Z3756,Z602⟩,⟨Z884,Z2382,Z3963,Z884⟩,⟨Z1187,(R u57 Z2927 57),Z1187,Z1187⟩⟩,⟨⟨Z454,(R u94 Z1540 94),Z3509,Z454⟩,⟨(R u7 Z720 7),(R u57 Z2074 57),Z3792,(R u7 Z720 7)⟩,⟨(R u51 Z921 51),Z2487,Z3999,(R u51 Z921 51)⟩,⟨Z1235,(R u124 Z3095 124),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1314 u30 30) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u65 Z71 65)⟩,⟨Z486,Z1580,Z3578,Z486⟩,⟨Z785,(R u43 Z2230 43),Z3874,Z785⟩,⟨(R Z1020 u92 92),(R u56 (R u51 Z2654 51) 56),Z4043,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1395,Z3319,(R u71 Z321 71)⟩,⟨Z576,(R u94 Z1634 94),Z3689,Z576⟩,⟨Z865,Z2346,Z3942,Z865⟩,⟨(R Z1102 u30 30),Z2771,(R (R Z4112 u36 36) u100 100),(R Z1102 u30 30)⟩⟩,⟨⟨(R u1 Z404 1),(R u94 Z1528 94),Z3410,(R u1 Z404 1)⟩,⟨Z626,(R u101 Z1932 101),Z3763,Z626⟩,⟨Z899,(R u63 (R u43 Z2401 43) 63),Z3973,Z899⟩,⟨(R u56 Z1197 56),(R u121 Z2936 121),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨Z460,(R u94 Z1544 94),Z3521,Z460⟩,⟨(R u71 Z742 71),(R (R Z2112 u97 97) u107 107),Z3823,(R u71 Z742 71)⟩,⟨Z944,(R u57 (R u51 Z2503 51) 57),Z4008,Z944⟩,⟨(R u57 Z1245 57),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1268 121),(R u57 Z3112 57),(R u65 Z22 65)⟩,⟨Z472,Z1553,Z3545,Z472⟩,⟨Z764,Z2161,Z3830,Z764⟩,⟨Z970,(R Z2563 u58 58),Z4018,Z970⟩⟩,⟨⟨Z179,(R Z1365 u59 59),(R u63 Z3227 63),Z179⟩,⟨(R u43 Z509 43),(R Z1603 u127 127),Z3613,(R u43 Z509 43)⟩,⟨Z803,(R u124 Z2268 124),Z3879,Z803⟩,⟨Z1030,(R Z2722 u55 55),Z4058,Z1030⟩⟩,⟨⟨(R u7 Z343 7),Z1405,Z3333,(R u7 Z343 7)⟩,⟨(R Z593 u92 92),Z1758,Z3713,(R Z593 u92 92)⟩,⟨Z875,Z2356,Z3951,Z875⟩,⟨(R u7 Z1146 7),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4151,(R u7 Z1146 7)⟩⟩,⟨⟨Z440,(R u94 Z1533 94),Z3436,Z440⟩,⟨(R Z675 u30 30),(R u56 Z2025 56),Z3780,(R Z675 u30 30)⟩,⟨Z905,(R Z2458 u64 64),Z3982,Z905⟩,⟨Z1203,(R u121 Z2942 121),Z1203,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1276 121),(R u57 Z3123 57),(R u1 Z40 1)⟩,⟨Z479,Z1558,Z3568,Z479⟩,⟨Z772,(R Z2168 u122 122),Z3837,Z772⟩,⟨Z996,(R Z2591 u122 122),Z4027,Z996⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1384,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z545 u67 67) u107 107),Z1614,Z3619,(R (R Z545 u67 67) u107 107)⟩,⟨(R u1 Z817 1),Z2335,Z3883,(R u1 Z817 1)⟩,⟨(R Z1049 u5 5),Z2758,Z4070,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1418 u60 60),Z3341,(R u71 Z365 71)⟩,⟨(R Z597 u92 92),(R u37 Z1885 37),Z3722,(R Z597 u92 92)⟩,⟨Z879,Z2368,Z3960,Z879⟩,⟨(R u71 Z1169 71),(R u57 Z2923 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z450,(R u94 Z1537 94),Z3477,Z450⟩,⟨(R u7 Z710 7),Z2064,Z3787,(R u7 Z710 7)⟩,⟨Z910,Z2483,Z3992,Z910⟩,⟨Z1220,(R u124 (R u121 Z3029 121) 124),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1311 u30 30) u58 58),Z3158,(R u65 Z65 65)⟩,⟨Z483,(R u63 Z1566 63),Z3574,Z483⟩,⟨Z777,Z2223,Z3866,Z777⟩,⟨Z1012,Z2647,Z4035,Z1012⟩⟩,⟨⟨(R Z296 u69 69),(R Z1391 u92 92),(R (R Z3314 u120 120) u127 127),(R Z296 u69 69)⟩,⟨Z571,(R (R Z1630 u30 30) u64 64),Z3665,Z571⟩,⟨(R u65 Z849 65),Z2342,Z3939,(R u65 Z849 65)⟩,⟨Z1076,(R u56 Z2767 56),(R (R Z4105 u36 36) u100 100),Z1076⟩⟩,⟨⟨Z387,(R u94 Z1477 94),Z3386,Z387⟩,⟨Z605,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3758,Z605⟩,⟨Z891,(R u63 (R u43 Z2388 43) 63),Z3965,Z891⟩,⟨(R u56 Z1191 56),(R u57 Z2928 57),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z456,(R u94 Z1541 94),Z3510,Z456⟩,⟨(R u7 Z725 7),(R u57 (R u43 Z2080 43) 57),Z3801,(R u7 Z725 7)⟩,⟨(R u51 Z924 51),(R u57 (R u51 Z2490 51) 57),Z4000,(R u51 Z924 51)⟩,⟨(R u57 Z1239 57),(R u124 (R Z3099 u122 122) 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1338 u92 92) u122 122),(R (R Z3183 u30 30) u58 58),Z87⟩,⟨Z493,Z1584,Z3579,Z493⟩,⟨Z790,Z2236,Z3875,Z790⟩,⟨(R Z1021 u92 92),(R u56 Z2660 56),Z4044,(R Z1021 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1396,Z3321,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z577,Z1641,Z3696,Z577⟩,⟨Z866,Z2347,Z3943,Z866⟩,⟨(R u94 Z1117 94),Z2778,Z4133,(R u94 Z1117 94)⟩⟩,⟨⟨Z410,(R u94 Z1529 94),Z3412,Z410⟩,⟨(R Z647 u69 69),(R u101 Z1933 101),Z3764,(R Z647 u69 69)⟩,⟨Z901,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3974,Z901⟩,⟨(R u56 Z1198 56),(R u121 Z2937 121),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨Z462,(R u94 Z1545 94),Z3524,Z462⟩,⟨(R u71 Z748 71),Z2117,Z3826,(R u71 Z748 71)⟩,⟨Z945,(R u121 Z2519 121),Z4010,Z945⟩,⟨(R u57 Z1248 57),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
